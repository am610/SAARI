"""Generate Lean certificates for the slope factors and their boundary product."""

import argparse
from math import prod
from pathlib import Path
import sys

from flint import fmpz_poly

from generate_triangle_terminal_bezout import boundary_factors, independent_second_difference


def lift(p):
    return fmpz_poly([int(c) for c in p])


def witness(prime, left, right):
    g, u, v = left.xgcd(right)
    assert g.is_one()
    a, b, u, v = map(lift, (left, right, u, v))
    carry, remainder = divmod(a * u + b * v - 1, prime)
    assert not remainder
    values = [list(map(int, p)) for p in (a, b, u, v, carry)]
    sizes = [sum(map(abs, row)) for row in values]
    bound = sizes[0] * sizes[2] + sizes[1] * sizes[3] + 1 + prime * sizes[4]
    return values[2:], 10 ** len(str(bound))


def coefficient_blocks(values):
    blocks = []
    for start in range(0, len(values), 8):
        row = values[start:start + 8]
        digits = [2 * c if c >= 0 else -2 * c - 1 for c in row]
        radix = 1 << max(1, max(digits).bit_length())
        code = 0
        for digit in reversed(digits):
            code = radix * code + digit
        blocks.append(f"decodeCoefficientBlock {radix} {len(row)} {code}")
    return ",\n    ".join(blocks)


def generate_canonical_boundary(profile, prime, t, z, factors, output):
    stem = f"FiniteTriangle{profile}ScaleReplay"
    exponents = (24, 24, 16, 144, 136, 136, 5)
    rows = [list(map(int, row)) for row in factors]
    product = fmpz_poly([1])
    expression = None
    for i, (row, exponent) in enumerate(zip(rows, exponents, strict=True)):
        product *= fmpz_poly(row) ** exponent
        term = f"(.pow (.rows [factors {i}]) {exponent})"
        expression = term if expression is None else f"(.mul {expression} {term})"
    residue = fmpz_poly([int(c % prime) for c in product])
    carry, remainder = divmod(residue - product, prime)
    assert not remainder
    carry = list(map(int, carry))
    bound = (sum(map(abs, map(int, residue))) + prime * sum(map(abs, carry))
             + prod(sum(map(abs, row)) ** e for row, e in zip(rows, exponents, strict=True)))
    base = 1 << bound.bit_length()
    encoded_carry = coefficient_blocks(carry)
    polynomial = " * ".join(f"scalar (factors {i}) ^ {e}" for i, e in enumerate(exponents))
    body = f"""import SaariVerification.{stem}4BoundaryProduct
import SaariVerification.{stem}5BoundaryProduct
import SaariVerification.FiniteTriangleBoundaryResidues

namespace SaariVerification.{stem}4

open Polynomial BivariateIdentityExpr
open scoped BigOperators

local instance : Fact (Nat.Prime {prime}) := ⟨by decide⟩

set_option maxRecDepth 65000
set_option maxHeartbeats 35000000

private def factors : Fin 7 → List ℤ := !{rows}

private theorem factors_eq (i : Fin 7) :
    scalar (factors i) = finiteTriangleScaleBoundaryFactor ({t} : Residue) {z} i := by
  rw [scalar, ← polynomialOfCoefficients_boundaryFactor, map_polynomialOfCoefficients]
  congr 1
  fin_cases i <;> decide +kernel

private def rhs : BivariateIdentityExpr :=
  {expression}

private def carry : BivariateIdentityExpr :=
  .blocks [[{encoded_carry}]]

private theorem rhs_reduce : rhs.reduce {prime} = C (finiteTriangleScaleBoundary ({t} : Residue) {z}) := by
  rw [finiteTriangleScaleBoundary_eq_prod]
  simp only [rhs, reduce_pow, reduce_mul, reduce_rows_singleton, ← map_pow, ← map_mul]
  change C ({polynomial}) = _
  simp [factors_eq, finiteTriangleScaleBoundaryExponent, Fin.prod_univ_succ, mul_assoc]

theorem boundary_eq_canonical :
    scalar boundaryResidue = finiteTriangleScaleBoundary ({t} : Residue) {z} := by
  have he := reduce_eq_of_packed {prime} (.rows [boundaryResidue]) rhs carry 1
    {base} (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  rw [rhs_reduce, reduce_rows_singleton] at he
  exact C_injective he

theorem right_boundary_eq_canonical :
    {stem}5.scalar {stem}5.boundaryResidue = finiteTriangleScaleBoundary ({t} : Residue) {z} :=
  boundary_eq_canonical

end SaariVerification.{stem}4
"""
    (output / f"FiniteTriangle{profile}CanonicalBoundaryReplay.lean").write_text(body)


def generate(profile, prime, second, output):
    factors = boundary_factors(prime, second)
    inv = pow(1 + second, -1, prime)
    t = second * inv % prime
    z = (1 + 2 * second) * inv * pow(3, -1, prime) % prime
    ns = f"FiniteTriangle{profile}BoundaryResidue"
    rows = ", ".join(str(list(map(int, f))) for f in factors)
    cases = []
    for i in range(7):
        for j in range(7):
            if i >= j:
                cases.append(f"  · exact False.elim ((by decide : ¬ ({i} : Fin 7) < {j}) hij)")
                continue
            (u, v, carry), base = witness(prime, factors[i], factors[j])
            cases.append(f"""  · exact modular_coprime_of_packed_bezout {prime} (raw {i}) (raw {j})
      {u} {v} {carry} {base} (by decide) (by decide +kernel) (by decide +kernel)""")
    checks = "\n".join(cases)
    body = f"""import SaariVerification.FiniteTriangleBoundaryResidues

namespace SaariVerification.{ns}

open Polynomial

abbrev Residue := ZMod {prime}
local instance : Fact (Nat.Prime {prime}) := ⟨by decide⟩

private def raw : Fin 7 → List ℤ := ![{rows}]

private noncomputable def reduced (i : Fin 7) : Residue[X] :=
  (polynomialOfCoefficients (raw i)).map (Int.castRingHom Residue)

private theorem reduced_eq (i : Fin 7) :
    reduced i = finiteTriangleScaleBoundaryFactor ({t} : Residue) {z} i := by
  rw [reduced, ← polynomialOfCoefficients_boundaryFactor, map_polynomialOfCoefficients]
  congr 1
  fin_cases i <;> decide +kernel

private theorem coprime_of_lt (i j : Fin 7) (hij : i < j) : IsCoprime (reduced i) (reduced j) := by
  fin_cases i <;> fin_cases j
{checks}

theorem pairwise_coprime : Pairwise fun i j : Fin 7 =>
    IsCoprime (finiteTriangleScaleBoundaryFactor ({t} : Residue) {z} i)
      (finiteTriangleScaleBoundaryFactor ({t} : Residue) {z} j) := by
  intro i j hij
  rw [← reduced_eq i, ← reduced_eq j]
  rcases lt_or_gt_of_ne hij with h | h
  · exact coprime_of_lt i j h
  · exact (coprime_of_lt j i h).symm

end SaariVerification.{ns}
"""
    (output / f"{ns}.lean").write_text(body)
    generate_canonical_boundary(profile, prime, t, z, factors, output)


def main():
    sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate("Golden", 89, 10, args.output)
    generate("Independent", 113, independent_second_difference(113, 100), args.output)


if __name__ == "__main__":
    main()
