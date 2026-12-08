"""Generate modular Sylvester pseudo-remainder certificates from the angular quotients."""

import argparse
from collections import defaultdict
from math import prod
from pathlib import Path
import textwrap

from flint import fmpz, fmpz_poly, nmod_poly

from finite_triangle_golden_audit import mod_image, read_eliminant
from finite_triangle_independent_audit import integer_lift, mod_image as independent_mod_image, zpolys
from generate_triangle_terminal_bezout import boundary_divisor, independent_second_difference, terminal_pair


def angular_image(profile, directory, degree, prime, alpha):
    path = directory / f"{profile}-g{degree}.txt"
    if profile == "golden":
        return [mod_image(row, prime, alpha) for row in read_eliminant(path)]
    rows = defaultdict(dict)
    for (a, h, q), coefficient in integer_lift(path.read_text(), 12).items():
        rows[h][a, 0, q] = coefficient
    return [independent_mod_image(zpolys(rows[h], 12), prime, alpha) for h in range(1 + max(rows))]


def trim(polynomials):
    while polynomials and not polynomials[-1]:
        polynomials.pop()
    return polynomials


def pseudo_remainder(left, right, prime):
    degree = len(right) - 1
    leading = right[-1]
    remainder = left[:]
    scale = nmod_poly([1], prime)
    quotient = [nmod_poly([], prime) for _ in range(len(left) - degree)]
    while len(remainder) > degree:
        shift = len(remainder) - 1 - degree
        current = remainder[-1]
        quotient = [row * leading for row in quotient]
        quotient[shift] += current
        remainder = [row * leading for row in remainder[:-1]]
        for i, row in enumerate(right[:-1], start=shift):
            remainder[i] -= current * row
        trim(remainder)
        scale *= leading
    content = remainder[0]
    for row in remainder[1:]:
        content = content.gcd(row)
    normalized = [row // content for row in remainder]
    assert all(row * content == original for row, original in zip(normalized, remainder, strict=True))
    return scale, trim(quotient), content, normalized


def trace_resultant(first, second, prime):
    pairs = [first, second]
    steps = []
    while len(pairs[-1]) > 1:
        left, right = pairs[-2:]
        scale, quotient, content, remainder = pseudo_remainder(left, right, prime)
        m, n, k = len(left) - 1, len(right) - 1, len(remainder) - 1
        sign = (-1) ** ((n + k - 1) * k)
        steps.append((m, n, k, scale, quotient, content, right[-1], sign))
        pairs.append(remainder)
    assert len(pairs[-1]) == 1
    results = [pairs[-1][0] ** (len(pairs[-2]) - 1)]
    for m, n, k, scale, _, content, leading, sign in reversed(steps):
        result, residual = divmod(content**n * sign * results[-1] * leading ** (m - k), scale**n)
        assert not residual
        results.append(result)
    return pairs, steps, list(reversed(results))


def lift(poly):
    return fmpz_poly([int(c) for c in poly])


def divide_carry(poly, prime):
    carry, remainder = divmod(poly, prime)
    assert not remainder
    return carry


def row_carry(left, right, scale, quotient, content, remainder, prime):
    difference = [lift(scale) * lift(row) for row in left]
    for i, row in enumerate(quotient):
        for j, g in enumerate(right, start=i):
            difference[j] -= lift(row) * lift(g)
    for i, row in enumerate(remainder):
        difference[i] -= lift(content) * lift(row)
    return trim([divide_carry(row, prime) for row in difference])


def norm(rows):
    return sum(abs(int(c)) for row in rows for c in row)


def positive_base(bound):
    bound = int(bound)
    return 10 ** len(str(bound))


def coefficient_blocks(values):
    values = list(map(int, values))
    if len(values) <= 16:
        return [str(values)]
    pieces = []
    for start in range(0, len(values), 32):
        block = values[start:start + 32]
        digits = [2 * c if c >= 0 else -2 * c - 1 for c in block]
        bits = max(1, max(digits).bit_length())
        code = 0
        for digit in reversed(digits):
            code = (code << bits) + digit
        pieces.append(f"decodeCoefficientBlock {1 << bits} {len(block)} {code}")
    return pieces


def lean_list(values):
    pieces = coefficient_blocks(values)
    return pieces[0] if len(pieces) == 1 else "(" + " ++\n    ".join(pieces) + ")"


def lean_blocks(row):
    return "[" + ",\n    ".join(coefficient_blocks(row)) + "]"


def lean_rows(rows):
    return "[" + ",\n   ".join(map(lean_blocks, rows)) + "]"


def evaluated_blocks(values, base):
    values = list(map(int, values))
    chunks = [values] if len(values) <= 16 else [values[i:i + 32] for i in range(0, len(values), 32)]
    blocks = []
    for chunk, source in zip(chunks, coefficient_blocks(values), strict=True):
        value = 0
        for coefficient in reversed(chunk):
            value = coefficient + base * value
        blocks.append(f"⟨{source}, {value}, {len(chunk)}, {sum(map(abs, chunk))}, "
                      "by decide +kernel, by decide +kernel, by decide +kernel⟩")
    return "[" + ",\n    ".join(blocks) + "]"


def module(output, name, namespace, imports, body):
    imports = "".join(f"import SaariVerification.{item}\n" for item in imports)
    code = f"""{imports}
namespace SaariVerification.{namespace}

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

{textwrap.dedent(body).strip()}

end SaariVerification.{namespace}
"""
    (output / f"{name}.lean").write_text(code.replace("\ndef ", "\nnoncomputable def ")
        .replace("\nprivate def ", "\nprivate noncomputable def "))


class ScalarProducts:
    """Check each modular multiplication before forming the next one."""

    def __init__(self, output, stem, data, stage, prime):
        self.output = output
        self.stem = stem
        self.previous = data
        self.stage = stage
        self.prime = prime
        self.count = 0

    def multiply(self, left, right, result=None):
        left_name, a = left
        right_name, b = right
        product = a * b
        carry = divide_carry(lift(a) * lift(b) - lift(product), self.prime)
        bound = norm([a]) * norm([b]) + norm([product]) + self.prime * norm([carry])
        base = positive_base(bound)
        step = f"factors{self.stage}Multiply{self.count}"
        name = self.stem + step[0].upper() + step[1:]
        self.count += 1
        if result is None:
            result = step + "Values", product
            output_data = f"def {result[0]} : List ℤ := {lean_list(product)}"
        else:
            assert product == result[1]
            output_data = ""
        body = f"""
        {output_data}

        private def leftBlocks : List (EvaluatedCoefficientBlock {base}) := {evaluated_blocks(a, base)}
        private def rightBlocks : List (EvaluatedCoefficientBlock {base}) := {evaluated_blocks(b, base)}
        private def productBlocks : List (EvaluatedCoefficientBlock {base}) := {evaluated_blocks(product, base)}
        private def carryBlocks : List (EvaluatedCoefficientBlock {base}) := {evaluated_blocks(carry, base)}

        theorem {step} : scalar {left_name} * scalar {right_name} = scalar {result[0]} := by
          exact modular_multiply_of_evaluated_blocks {self.prime} {base} leftBlocks rightBlocks productBlocks carryBlocks
            (by decide) (by decide +kernel) (by decide +kernel)
        """
        module(self.output, name, self.stem, [self.previous], body)
        self.previous = name
        return result, step

    def power(self, value, exponent):
        assert exponent > 0
        factors = {1: (value, f"pow_one (scalar {value[0]})")}

        def build(n):
            if n in factors:
                return factors[n]
            left, right = n // 2, n - n // 2
            left_value, left_eq = build(left)
            right_value, right_eq = build(right)
            result, eq = self.multiply(left_value, right_value)
            name = self.previous + "Power"
            lemma = eq + "Power"
            body = f"""
            theorem {lemma} : scalar {value[0]} ^ {n} = scalar {result[0]} := by
              calc
                _ = scalar {value[0]} ^ {left} * scalar {value[0]} ^ {right} := pow_add _ {left} {right}
                _ = scalar {left_value[0]} * scalar {right_value[0]} := congrArg₂ (· * ·) ({left_eq}) ({right_eq})
                _ = _ := {eq}
            """
            module(self.output, name, self.stem, [self.previous], body)
            self.previous = name
            factors[n] = result, lemma
            return factors[n]

        return build(exponent)


def generate_evaluated_relation(output, stem, i, prime, left, right, remainder, scale, quotient, content, carry):
    """Check a whole pseudo-remainder relation with locally evaluated blocks."""
    step = len(left)
    base = positive_base(norm([scale]) * norm(left) + norm(quotient) * norm(right)
                         + norm([content]) * norm(remainder) + prime * norm(carry))
    inputs = {
        "Scale": [scale], "Left": left, "Quotient": quotient, "Right": right,
        "Content": [content], "Remainder": remainder, "Carry": carry,
    }
    modules = []
    for label, rows in inputs.items():
        name = stem + f"Relation{i}Evaluated" + label
        values = ",\n  ".join(evaluated_blocks(row, base**step) for row in rows)
        module(output, name, stem, [stem + f"Data{i}", "EvaluatedBivariateIdentity"], f"""
        def relation{i}{label} : EvaluatedBivariateIdentity {step} {base} := .rows [{values}]
        """)
        modules.append(name)
    body = f"""
    theorem relation{i}_evaluated :
        C (scalar scale{i}) * pair{i}.reduce {prime} =
          quotient{i}.reduce {prime} * pair{i + 1}.reduce {prime} +
            C (scalar content{i}) * pair{i + 2}.reduce {prime} := by
      let a := EvaluatedBivariateIdentity.mul relation{i}Scale relation{i}Left
      let b := EvaluatedBivariateIdentity.add (.mul relation{i}Quotient relation{i}Right)
        (.mul relation{i}Content relation{i}Remainder)
      have he := EvaluatedBivariateIdentity.reduce_eq {prime} a b relation{i}Carry
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      have hLeft : relation{i}Left.expression = pair{i} := rfl
      have hRight : relation{i}Right.expression = pair{i + 1} := rfl
      have hQuotient : relation{i}Quotient.expression = quotient{i} := rfl
      have hRemainder : relation{i}Remainder.expression = pair{i + 2} := rfl
      have hScale : relation{i}Scale.expression.reduce {prime} = C (scalar scale{i}) := by
        simp only [relation{i}Scale, EvaluatedBivariateIdentity.expression, reduce_blocks,
          EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, scale{i}]
      have hContent : relation{i}Content.expression.reduce {prime} = C (scalar content{i}) := by
        simp only [relation{i}Content, EvaluatedBivariateIdentity.expression, reduce_blocks,
          EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, content{i}]
      simpa only [a, b, EvaluatedBivariateIdentity.expression, reduce_mul, reduce_add, hLeft, hRight,
        hQuotient, hRemainder, hScale, hContent] using he
    """
    module(output, stem + f"Relation{i}Evaluated", stem, modules, body)


def generate_scaled_step(prime, i, m, n, k, relation):
    return f"""
    theorem scaled_step{i} :
        scalar scale{i} ^ {n} *
            (polynomialSylvesterMatrix (pair{i}.reduce {prime}) (pair{i + 1}.reduce {prime}) {m} {n}).det =
          scalar content{i} ^ {n} *
            (polynomialSylvesterMatrix (pair{i + 1}.reduce {prime}) (pair{i + 2}.reduce {prime}) {n} {k}).det *
            scalar leading{i} ^ {m - k} := by
      have hLeading : (pair{i + 1}.reduce {prime}).coeff {n} = scalar leading{i} := by
        rw [pair{i + 1}, reduce_blocks, reduce_rows_coeff]
        rfl
      have h := polynomialSylvester_det_scaled_step (pair{i}.reduce {prime}) (pair{i + 1}.reduce {prime})
        (pair{i + 2}.reduce {prime}) (quotient{i}.reduce {prime}) (scalar scale{i}) (scalar content{i})
        {m} {k} {n} (by decide) (by decide)
        ((Nat.add_le_add_right (reduce_natDegree_le {prime} quotient{i}) {n}).trans (by decide))
        ((reduce_natDegree_le {prime} pair{i + 2}).trans (by decide))
        ((reduce_natDegree_le {prime} pair{i + 1}).trans (by decide)) {relation}
      rw [hLeading] at h
      norm_num at h ⊢
      exact h
    """


def generate(profile, other, directory, output, factored=False):
    prime, alpha, terminal = terminal_pair(profile, directory)
    second = alpha if profile == "golden" else independent_second_difference(prime, alpha)
    boundary = boundary_divisor(prime, second)
    first = angular_image(profile, directory, other, prime, alpha)
    second = angular_image(profile, directory, 3, prime, alpha)
    pairs, steps, results = trace_resultant(first, second, prime)
    terminal_quotient = terminal[other - 4]
    assert results[0] == boundary * terminal_quotient
    stem = f"FiniteTriangle{profile.capitalize()}ScaleReplay{other}"
    final_module = f"FiniteTriangle{profile.capitalize()}FinalCoprime"
    field = f"ZMod {prime}"
    body = f"""
    abbrev Residue := {field}
    noncomputable def scalar (xs : List ℤ) : Residue[X] :=
      (polynomialOfCoefficients xs).map (Int.castRingHom Residue)

    def pair0 : BivariateIdentityExpr := .blocks {lean_rows(pairs[0])}
    def pair1 : BivariateIdentityExpr := .blocks {lean_rows(pairs[1])}
    def determinant0 : List ℤ := {lean_list(results[0])}
    """
    module(output, stem + "Input", stem, ["PackedPolynomialIdentity", "PolynomialSylvesterRemainder"], body)

    scaled_steps = []
    relations = []
    for i, (m, n, k, scale, quotient, content, leading, sign) in enumerate(steps):
        p, q, r = pairs[i:i + 3]
        a, b = results[i:i + 2]
        carry = row_carry(p, q, scale, quotient, content, r, prime)
        relation_base = positive_base(norm([scale]) * norm(p) + norm(quotient) * norm(q)
            + norm([content]) * norm(r) + prime * norm(carry))
        body = f"""
        def pair{i + 2} : BivariateIdentityExpr := .blocks {lean_rows(r)}
        def scale{i} : List ℤ := {lean_list(scale)}
        def quotient{i} : BivariateIdentityExpr := .blocks {lean_rows(quotient)}
        def content{i} : List ℤ := {lean_list(content)}
        def leading{i} : List ℤ := {lean_list(leading)}
        def determinant{i + 1} : List ℤ := {lean_list(b)}
        """
        previous = stem + (f"Data{i - 1}" if i else "Input")
        data = stem + f"Data{i}"
        module(output, data, stem, [previous], body)
        relation = stem + f"Relation{i}"
        if factored:
            assert sign == 1, "the certified traces decrease the right degree by one"
            generate_evaluated_relation(output, stem, i, prime, p, q, r, scale, quotient, content, carry)
            relations.append(relation + "Evaluated")
            scaled_steps.append(generate_scaled_step(prime, i, m, n, k, f"relation{i}_evaluated"))
            continue
        body = f"""
        private def carry : BivariateIdentityExpr := .blocks {lean_rows(carry)}

        theorem relation{i} :
            C (scalar scale{i}) * pair{i}.reduce {prime} =
              quotient{i}.reduce {prime} * pair{i + 1}.reduce {prime} +
                C (scalar content{i}) * pair{i + 2}.reduce {prime} := by
          have h := reduce_eq_of_packed {prime}
            (.mul (.rows [scale{i}]) pair{i})
            (.add (.mul quotient{i} pair{i + 1}) (.mul (.rows [content{i}]) pair{i + 2})) carry
            {m + 1} {relation_base} (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
          simpa only [reduce_mul, reduce_add, reduce_rows_singleton] using h
        """
        module(output, relation, stem, [data], body)
        factors = stem + f"Factors{i}"
        products = ScalarProducts(output, stem, data, i, prime)
        scale_power, scale_eq = products.power((f"scale{i}", scale), n)
        content_power, content_eq = products.power((f"content{i}", content), n)
        leading_power, leading_eq = products.power((f"leading{i}", leading), m - k)
        left_result, left_eq = products.multiply(scale_power, (f"determinant{i}", a))
        assert sign == 1, "the certified traces decrease the right degree by one"
        right_partial, right_eq = products.multiply(content_power, (f"determinant{i + 1}", b))
        _, final_eq = products.multiply(right_partial, leading_power, left_result)
        body = f"""
        theorem factors{i} :
            scalar scale{i} ^ {n} * scalar determinant{i} =
              scalar content{i} ^ {n} *
                ((-1 : Residue[X]) ^ {(n + k - 1) * k} * scalar determinant{i + 1}) * scalar leading{i} ^ {m - k} := by
          have hSign : (-1 : Residue[X]) ^ {(n + k - 1) * k} = 1 := by norm_num
          rw [hSign, one_mul, {scale_eq}, {content_eq}, {leading_eq}, {left_eq}, {right_eq}, {final_eq}]
        """
        module(output, factors, stem, [products.previous], body)
        assembly = stem + f"Det{i}"
        body = f"""
        theorem det{i} :
            (polynomialSylvesterMatrix (pair{i}.reduce {prime}) (pair{i + 1}.reduce {prime}) {m} {n}).det =
              scalar determinant{i} := by
          have hLead : (pair{i + 1}.reduce {prime}).coeff {n} = scalar leading{i} := by
            rw [pair{i + 1}, reduce_blocks, reduce_rows_coeff]
            rfl
          have ha : scalar scale{i} ≠ 0 := by
            have h : (scalar scale{i}).coeff {scale.degree()} ≠ 0 := by
              rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
              decide +kernel
            exact fun he => h (by rw [he, coeff_zero])
          apply polynomialSylvester_det_of_pseudo_remainder_step _ _ (pair{i + 2}.reduce {prime})
            (quotient{i}.reduce {prime}) (scalar scale{i}) (scalar content{i}) (scalar determinant{i + 1})
            _ {m} {k} {n} (by decide) (by decide)
          · exact (Nat.add_le_add_right (reduce_natDegree_le {prime} quotient{i}) {n}).trans (by decide)
          · exact (reduce_natDegree_le {prime} pair{i + 2}).trans (by decide)
          · exact (reduce_natDegree_le {prime} pair{i + 1}).trans (by decide)
          · exact ha
          · exact relation{i}
          · exact det{i + 1}
          · rw [hLead]
            exact factors{i}
        """
        module(output, assembly, stem, [relation, factors, stem + f"Det{i + 1}"], body)

    if factored:
        module(output, stem + "ScaledSteps", stem, relations, "\n".join(scaled_steps))
    i = len(steps)
    m = len(pairs[-2]) - 1
    assert pairs[-1][0].is_one() and results[-1].is_one()
    body = f"""
    theorem det{i} :
        (polynomialSylvesterMatrix (pair{i}.reduce {prime}) (pair{i + 1}.reduce {prime}) {m} 0).det =
          scalar determinant{i} := by
      have hDegree : (pair{i + 1}.reduce {prime}).natDegree = 0 := by
        exact Nat.eq_zero_of_le_zero ((reduce_natDegree_le {prime} pair{i + 1}).trans (by decide))
      rw [polynomialSylvester_det_constant_right _ _ _ hDegree, pair{i + 1}, reduce_blocks, reduce_rows_coeff]
      simp [scalar, determinant{i}, polynomialOfCoefficients]
    """
    module(output, stem + f"Det{i}", stem, [stem + f"Data{i - 1}"], body)
    product_carry = divide_carry(lift(results[0]) - lift(boundary) * lift(terminal_quotient), prime)
    base = positive_base(norm([results[0]]) + norm([boundary]) * norm([terminal_quotient]) + prime * norm([product_carry]))
    side = "left" if other == 4 else "right"
    body = f"""
    def boundaryResidue : List ℤ := {lean_list(boundary)}
    private def carry : BivariateIdentityExpr := .rows [{lean_list(product_carry)}]

    theorem boundary_product :
        scalar determinant0 = scalar boundaryResidue * scalar {final_module}.{side} := by
      have h := reduce_eq_of_packed {prime} (.rows [determinant0])
        (.mul (.rows [boundaryResidue]) (.rows [{final_module}.{side}])) carry 1 {base}
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      have he := congrArg (fun x : Residue[X][X] => x.eval 0) h
      simp only [reduce_mul, reduce_rows_singleton, eval_mul, eval_C] at he
      exact he
    """
    boundary_product = stem + "BoundaryProduct"
    module(output, boundary_product, stem, [stem + "Input", final_module], body)
    det_module = stem + ("FactoredAssembly" if factored else "Det0")
    det_theorem = "first_determinant_eq_recorded" if factored else "det0"
    body = f"""
    theorem modular_scale_resultant :
        (polynomialSylvesterMatrix (pair1.reduce {prime}) (pair0.reduce {prime}) 8 14).det =
          scalar boundaryResidue * scalar {final_module}.{side} := by
      rw [polynomialSylvester_det_swap _ _ 14 8 (by decide), {det_theorem}]
      norm_num
      exact boundary_product
    """
    imports = [det_module, boundary_product]
    if factored:
        prefix = f"FiniteTriangle{profile.capitalize()}"
        imports.append(prefix + "CanonicalBoundaryReplay")
        t, z = (9, 33) if profile == "golden" else (79, 102)
        rewrite = "boundary_eq_canonical" if other == 4 else prefix + "ScaleReplay4.right_boundary_eq_canonical"
        body += f"""
    local instance : Fact (Nat.Prime {prime}) := ⟨by decide⟩

    theorem modular_scale_resultant_canonical :
        (polynomialSylvesterMatrix (pair1.reduce {prime}) (pair0.reduce {prime}) 8 14).det =
          finiteTriangleScaleBoundary ({t} : Residue) {z} * scalar {final_module}.{side} := by
      rw [modular_scale_resultant, {rewrite}]
    """
    module(output, stem, stem, imports, body)


def main():
    import sys

    sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser()
    parser.add_argument("profile", choices=("golden", "independent"))
    parser.add_argument("other", choices=(4, 5), type=int)
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--factored", action="store_true",
                        help="generate evaluated steps for the shared-factor determinant proof")
    args = parser.parse_args()
    generate(args.profile, args.other, args.directory, args.output, args.factored)


if __name__ == "__main__":
    main()
