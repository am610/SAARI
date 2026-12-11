"""Generate exact modular LU checks at a slope of the scale resultants."""

import argparse
from pathlib import Path

from finite_triangle_golden_audit import mod_image, read_eliminant
from finite_triangle_independent_audit import integer_lift
from generate_triangle_terminal_bezout import boundary_divisor, independent_second_difference, terminal_pair


def angular_coefficients(path, profile, prime, alpha, q):
    if profile == "golden":
        return [int(mod_image(row, prime, alpha)(q)) for row in read_eliminant(path)]
    data = integer_lift(path.read_text(), 12)
    values = [0] * (max(h for _, h, _ in data) + 1)
    for (a, h, k), x in data.items():
        values[h] = (values[h] + int(x % prime) * pow(alpha, a, prime) * pow(q, k, prime)) % prime
    return values


def sylvester(left, right):
    m, n = len(left) - 1, len(right) - 1
    return [
        [0] * i + coefficients + [0] * (count - 1 - i)
        for coefficients, count in ((left, n), (right, m))
        for i in range(count)
    ]


def lu(matrix, prime):
    n = len(matrix)
    upper = [row[:] for row in matrix]
    lower = [[int(i == j) for j in range(n)] for i in range(n)]
    det = 1
    for j in range(n):
        pivot = upper[j][j]
        inverse = pow(pivot, -1, prime)
        det = det * pivot % prime
        for i in range(j + 1, n):
            factor = upper[i][j] * inverse % prime
            lower[i][j] = factor
            upper[i] = [(entry - factor * base) % prime for entry, base in zip(upper[i], upper[j], strict=True)]
    for i in range(n):
        for j in range(n):
            assert sum(lower[i][k] * upper[k][j] for k in range(n)) % prime == matrix[i][j]
    return lower, upper, det


def array(rows):
    return "#[" + ",\n   ".join("#[" + ", ".join(map(str, row)) + "]" for row in rows) + "]"


def generate(profile, directory, q, output):
    prime, alpha, quotients = terminal_pair(profile, directory)
    b = alpha if profile == "golden" else independent_second_difference(prime, alpha)
    t = b * pow(1 + b, -1, prime) % prime
    z = (1 + 2 * b) * pow(3 * (1 + b), -1, prime) % prime
    boundary = boundary_divisor(prime, b)(q)
    assert boundary
    name = f"FiniteTriangle{profile.capitalize()}"
    rows = [
        angular_coefficients(directory / f"{profile}-g{j}.txt", profile, prime, alpha, q)
        for j in (3, 4, 5)
    ]
    parts = [f"""import SaariVerification.MatrixLUReplay
import SaariVerification.FiniteTriangleMonicBoundary
import SaariVerification.{name}FinalCoprime

namespace SaariVerification.{name}ScaleSample

open Polynomial
open scoped BigOperators

private instance prime : Fact (Nat.Prime {prime}) := ⟨by decide⟩
private abbrev F := ZMod {prime}

private def entries (data : Array (Array F)) (i j : Fin 22) : F :=
  (data[i.val]?.getD #[])[j.val]?.getD 0

private def g₃ : List F := {rows[0]}
"""]
    for j, coef, quot in zip((4, 5), rows[1:], quotients, strict=True):
        lower, upper, determinant = lu(sylvester(rows[0], coef), prime)
        assert determinant == int(boundary * quot(q))
        label = str(j).translate(str.maketrans("45", "₄₅"))
        quotient = "left" if j == 4 else "right"
        parts.append(f"""
private def g{label} : List F := {coef}

private def lower{label} : Array (Array F) :=
  {array(lower)}

private def upper{label} : Array (Array F) :=
  {array(upper)}

set_option maxHeartbeats 18000000 in
private theorem lu{label} :
    shiftedCoefficientMatrix g₃ g{label} 8 14 =
      unitLowerMatrix (entries lower{label}) * upperMatrix (entries upper{label}) := by
  have h : ∀ (i j : Fin 22), shiftedCoefficientMatrix g₃ g{label} 8 14 i j =
      (unitLowerMatrix (entries lower{label}) * upperMatrix (entries upper{label})) i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact Matrix.ext h

set_option maxRecDepth 65000 in
/-- The exact modular determinant identity at slope {q}. -/
theorem scale{label}_at_{q} :
    (polynomialSylvesterMatrix (polynomialOfCoefficients g₃) (polynomialOfCoefficients g{label}) 8 14).det =
      (finiteTriangleScaleBoundary ({t} : F) {z}).eval {q} *
        hornerCoefficients {q} ({name}FinalCoprime.{quotient}.map (Int.castRingHom F)) := by
  rw [← shiftedCoefficientMatrix_eq, det_eq_diagonal_product_of_lu _ _ _ lu{label}]
  simp only [finiteTriangleScaleBoundary, eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one, eval_C, eval_ofNat]
  decide +kernel
""")
    parts.append(f"\nend SaariVerification.{name}ScaleSample\n")
    output.write_text("".join(parts))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("profile", choices=("golden", "independent"))
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--slope", default=2, type=int)
    args = parser.parse_args()
    if args.slope < 0:
        parser.error("The slope must be a nonnegative residue")
    generate(args.profile, args.directory, args.slope, args.output)


if __name__ == "__main__":
    main()
