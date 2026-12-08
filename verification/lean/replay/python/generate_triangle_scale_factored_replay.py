"""Generate per-polynomial modular factorization checks for a scale trace."""

import argparse
from itertools import combinations
from math import prod
from pathlib import Path
import sys

from flint import fmpz_poly

from generate_triangle_boundary_residues import coefficient_blocks
from generate_triangle_scale_replay import angular_image, evaluated_blocks, lean_list, module, trace_resultant
from generate_triangle_terminal_bezout import terminal_pair


def shared_factors(polynomials, prime):
    count = len(polynomials)
    factors = {}

    def add_factor(poly, exponents):
        if poly.degree() <= 0:
            return
        key = tuple(map(int, poly))
        if key in factors:
            _, previous = factors[key]
            exponents = tuple(a + b for a, b in zip(exponents, previous, strict=True))
        factors[key] = poly, exponents

    for i, poly in enumerate(polynomials):
        unit_inverse = pow(int(poly.leading_coefficient()), -1, prime)
        add_factor(poly * unit_inverse, tuple(int(i == j) for j in range(count)))
    while True:
        for (a_key, (a, u)), (b_key, (b, v)) in combinations(factors.items(), 2):
            common = a.gcd(b)
            if common.degree() > 0:
                del factors[a_key]
                del factors[b_key]
                add_factor(a // common, u)
                add_factor(b // common, v)
                add_factor(common, tuple(x + y for x, y in zip(u, v, strict=True)))
                break
        else:
            return [value for _, value in sorted(factors.items(), key=lambda row: (len(row[0]), row[0]))]


def indexed_definition(name, codomain, entries, default):
    cases = "\n".join(f"  | {i} => {entry}" for i, entry in enumerate(entries))
    return f"private noncomputable def {name} : ℕ → {codomain}\n{cases}\n  | _ => {default}\n"


def generate_assembly(output, stem, prime, pairs, stages, named, basis, certificates):
    count, size = len(stages), len(basis)
    conditions = ("scale", "content", "leading")
    degrees = [len(pair) - 1 for pair in pairs]
    text = f"""
local instance : Fact (Nat.Prime {prime}) := ⟨by decide⟩

open scoped BigOperators

"""
    determinants = [f"(polynomialSylvesterMatrix (pair{i}.reduce {prime}) (pair{i+1}.reduce {prime}) "
                    f"{degrees[i]} {degrees[i+1]}).det" for i in range(count + 1)]
    text += indexed_definition("D", "Residue[X]", determinants, "1")
    text += indexed_definition("degree", "ℕ", [str(n) for _, n, *_ in stages], "0")
    text += indexed_definition("gap", "ℕ", [str(m-k) for m, _, k, *_ in stages], "0")
    for offset, label in enumerate(conditions, start=1):
        text += indexed_definition(label + "Value", "Residue[X]", [f"scalar {label}{i}" for i in range(count)], "0")
        text += indexed_definition(label + "Unit", "Residue", [str(int(named[3*i+offset][1].leading_coefficient()))
                                   for i in range(count)], "1")
        text += indexed_definition(label + "Powers", f"Fin {size} → ℕ", [f"{label}{i}Exponents" for i in range(count)], "0")
    step_cases = "\n".join(f"  · exact scaled_step{i}" for i in range(count))
    nonzero_cases = "\n".join(f"""  · intro he
    have hn : (scalar scale{i}).coeff {int(named[3*i+1][1].degree())} ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale{i} = 0 at he
    exact hn (by rw [he, coeff_zero])""" for i in range(count))
    factor_cases = ""
    for label in conditions:
        factor_cases += "  · intro i hi\n    interval_cases i\n"
        factor_cases += "".join(f"    · exact factored_{label}{i}\n" for i in range(count))
    result_unit = int(named[0][1].leading_coefficient())
    text += f"""
private theorem steps (i : ℕ) (hi : i < {count}) :
    scaleValue i ^ degree i * D i = contentValue i ^ degree i * D (i+1) * leadingValue i ^ gap i := by
  interval_cases i
{step_cases}

private theorem scales_ne_zero (i : ℕ) (hi : i < {count}) : scaleValue i ≠ 0 := by
  interval_cases i
{nonzero_cases}

theorem first_determinant_eq_recorded :
    (polynomialSylvesterMatrix (pair0.reduce {prime}) (pair1.reduce {prime}) {degrees[0]} {degrees[1]}).det =
      scalar determinant0 := by
  change D 0 = _
  apply determinant_eq_of_factored_scaled_steps scaleValue contentValue leadingValue D degree gap {count}
    (scalar determinant0) sharedFactor (C ∘ scaleUnit) (C ∘ contentUnit) (C ∘ leadingUnit)
    scalePowers contentPowers leadingPowers (C ({result_unit} : Residue)) determinant0Exponents
    steps scales_ne_zero (by simpa [D, scalar, determinant{count}, polynomialOfCoefficients] using det{count})
  {factor_cases.strip()}
  · exact factored_determinant0
  · have he : (∏ i ∈ Finset.range {count}, scaleUnit i ^ degree i) * ({result_unit} : Residue) =
        ∏ i ∈ Finset.range {count}, contentUnit i ^ degree i * leadingUnit i ^ gap i := by decide +kernel
    simpa only [Function.comp_apply, map_prod, map_mul, map_pow] using congrArg C he
  · intro j
    fin_cases j <;> decide +kernel
"""
    module(output, stem + "FactoredAssembly", stem, [stem + "ScaledSteps", stem + f"Det{count}", *certificates], text)


def generate_evaluated_factorization(name, prime, unit, coefficients, carry, base, basis, counts):
    entries = [f"private def left : EvaluatedBivariateIdentity 1 {base} := .rows [{evaluated_blocks(coefficients, base)}]",
               f"private def carry : EvaluatedBivariateIdentity 1 {base} := .rows [{evaluated_blocks(carry, base)}]"]
    expression = f"(.rows [{evaluated_blocks([unit], base)}])"
    for j, ((factor, _), exponent) in enumerate(zip(basis, counts, strict=True)):
        if exponent:
            entries.append(f"private def factor{j} : EvaluatedBivariateIdentity 1 {base} := "
                           f".rows [{evaluated_blocks(factor, base)}]")
            expression = f"(.mul {expression} (.pow factor{j} {exponent}))"
    entries.append(f"private def rhs : EvaluatedBivariateIdentity 1 {base} := {expression}")
    definitions = "\n\n".join(entries)
    unfold = ", ".join(["rhs", *(f"factor{j}" for j, count in enumerate(counts) if count)])
    return f"""
    def {name}Exponents (i : Fin {len(basis)}) : ℕ := #{counts}[i.val]

    {definitions}

    theorem factored_{name} :
        scalar {name} = C ({unit} : Residue) * factorPowerProduct sharedFactor {name}Exponents := by
      have he := EvaluatedBivariateIdentity.reduce_eq {prime} left rhs carry
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      have hLeft : left.expression.reduce {prime} = C (scalar {name}) := by
        simp only [left, EvaluatedBivariateIdentity.expression, reduce_blocks,
          EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, {name}]
      have hRight : rhs.expression.reduce {prime} = C (C ({unit} : Residue) * factorPowerProduct sharedFactor {name}Exponents) := by
        simp only [{unfold}, EvaluatedBivariateIdentity.expression, reduce_mul, reduce_pow, reduce_blocks,
          EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, ← map_mul, ← map_pow]
        congr 1
        simp [factorPowerProduct, {name}Exponents, Fin.prod_univ_succ, sharedFactor, sharedFactorCoefficients,
          scalar, polynomialOfCoefficients, map_ofNat, mul_assoc]
      rw [hLeft, hRight] at he
      exact C_injective he
    """


def generate(profile, other, directory, output, evaluated=()):
    prime, alpha, _ = terminal_pair(profile, directory)
    pairs, stages, determinants = trace_resultant(
        angular_image(profile, directory, other, prime, alpha), angular_image(profile, directory, 3, prime, alpha), prime)
    stem = f"FiniteTriangle{profile.capitalize()}ScaleReplay{other}"
    named = [("determinant0", determinants[0])]
    for i, (_, _, _, scale, _, content, leading, _) in enumerate(stages):
        named.extend((name + str(i), poly) for name, poly in (("scale", scale), ("content", content), ("leading", leading)))
    basis = shared_factors([poly for _, poly in named], prime)
    size = len(basis)
    data = stem + "SharedFactors"
    source = ",\n  ".join(lean_list(poly) for poly, _ in basis)
    module(output, data, stem, [stem + "Input", "PolynomialSylvesterFactoredChain"], f"""
    def sharedFactorCoefficients : Fin {size} → List ℤ := ![{source}]

    noncomputable def sharedFactor (j : Fin {size}) : Residue[X] := scalar (sharedFactorCoefficients j)
    """)

    certificates = []
    for index, (name, poly) in enumerate(named):
        unit = int(poly.leading_coefficient())
        counts = [multiplicity[index] for _, multiplicity in basis]
        exact = fmpz_poly([unit])
        expression = f"(.rows [[{unit}]])"
        factor_norms = []
        for j, ((factor, _), exponent) in enumerate(zip(basis, counts, strict=True)):
            if exponent:
                lift = [int(v) for v in factor]
                exact *= fmpz_poly(lift) ** exponent
                factor_norms.append(sum(map(abs, lift)) ** exponent)
                expression = f"(.mul {expression} (.pow (.rows [sharedFactorCoefficients {j}]) {exponent}))"
        coefficients = list(map(int, poly))
        carry, remainder = divmod(fmpz_poly(coefficients) - exact, prime)
        assert not remainder, name
        carry = list(map(int, carry))
        bound = sum(map(abs, coefficients)) + unit * prod(factor_norms) + prime * sum(map(abs, carry))
        base = 1 << bound.bit_length()
        certificate = stem + "Factored" + name[0].upper() + name[1:]
        imports = [data] if index == 0 else [data, stem + f"Data{(index - 1) // 3}"]
        if name in evaluated:
            body = generate_evaluated_factorization(name, prime, unit, coefficients, carry, base, basis, counts)
            module(output, certificate, stem, [*imports, "EvaluatedBivariateIdentity"], body)
        else:
            module(output, certificate, stem, imports, f"""
        def {name}Exponents (i : Fin {size}) : ℕ := #{counts}[i.val]

        private noncomputable def rhs : BivariateIdentityExpr := {expression}
        private def carry : BivariateIdentityExpr := .blocks [[{coefficient_blocks(carry)}]]

        theorem factored_{name} :
            scalar {name} = C ({unit} : Residue) * factorPowerProduct sharedFactor {name}Exponents := by
          have he := reduce_eq_of_packed {prime} (.rows [{name}]) rhs carry 1 {base}
            (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
          have hRight : rhs.reduce {prime} = C (C ({unit} : Residue) * factorPowerProduct sharedFactor {name}Exponents) := by
            simp only [rhs, reduce_pow, reduce_mul, reduce_rows_singleton, ← map_pow, ← map_mul]
            congr 1
            simp [factorPowerProduct, {name}Exponents, Fin.prod_univ_succ, sharedFactor, scalar, polynomialOfCoefficients,
              map_ofNat, mul_assoc]
          rw [hRight, reduce_rows_singleton] at he
          exact C_injective he
        """)
        certificates.append(certificate)
    generate_assembly(output, stem, prime, pairs, stages, named, basis, certificates)


def main():
    sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser()
    parser.add_argument("profile", choices=("golden", "independent"))
    parser.add_argument("other", choices=(4, 5), type=int)
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--evaluated", action="append", default=[], metavar="NAME",
                        help="pre-evaluate coefficient blocks of a selected factorization")
    args = parser.parse_args()
    generate(args.profile, args.other, args.directory, args.output, args.evaluated)


if __name__ == "__main__":
    main()
