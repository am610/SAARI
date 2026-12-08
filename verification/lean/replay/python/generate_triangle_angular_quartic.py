"""Export exact quotients and profile-modulus carries for the quartic boundary.

Read the existing Lean coefficient rows. For each positive exponent, emit an
integer polynomial identity whose verification in Lean proves the divisibility.
Zero exponents are discharged directly. Run from any directory with python-flint.
"""

import argparse
from ast import literal_eval
from math import lcm
from pathlib import Path

from flint import fmpq_poly as Poly

from check_triangle_angular_boundary import SOURCE, boundary_factors, coefficient_row


def coefficients(poly):
    if poly.denom() != 1:
        raise ArithmeticError("Expected an integral polynomial")
    return [int(x) for x in poly]


def multiply(left, right):
    result = [Poly([]) for _ in range(len(left) + len(right) - 1)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return result


def divide(row, low, modulus):
    values = list(row)
    degree = len(low)
    for top in range(len(values)-1, degree-1, -1):
        for i, coefficient in enumerate(low):
            values[top-degree+i] -= values[top] * coefficient % modulus
    if any(values[:degree]):
        raise ArithmeticError("Nonzero remainder in the profile field")
    return values[degree:]


def data(name, rows):
    chunks = [rows[i:i+12] for i in range(0, len(rows), 12)]
    def literal(entries):
        return "[\n  " + ",\n  ".join(str(x) for x in entries) + "]"
    if len(chunks) <= 1:
        return f"def {name} : List (List ℤ) := {literal(rows)}\n"
    parts = [f"{name}Block{i}" for i in range(len(chunks))]
    blocks = [f"private def {part} : List (List ℤ) := {literal(chunk)}"
              for part, chunk in zip(parts, chunks, strict=True)]
    return "\n\n".join(blocks + [f"def {name} : List (List ℤ) := " + " ++ ".join(parts)]) + "\n"


def module(out, name, imports, namespace, body):
    headers = "".join(f"import SaariVerification.{item}\n" for item in imports)
    (out / f"{name}.lean").write_text(
        f"{headers}\nnamespace SaariVerification.{namespace}\n\nopen Polynomial\n\n"
        "set_option maxRecDepth 65000\nset_option maxHeartbeats 9000000\n\n"
        f"{body}\n\nend SaariVerification.{namespace}\n")


def norm(rows):
    return sum(abs(c) for row in rows for c in row)


def export(profile, out, sample=False):
    mode = "true" if profile == "Independent" else "false"
    modulus, factors = boundary_factors(mode == "true")
    low = factors[6]
    scalar = lcm(*(int(p.denom()) for p in low))
    factor = [x*scalar for x in low] + [Poly([scalar])]
    factor_rows = [coefficients(x) for x in factor]
    prefix = f"FiniteTriangle{profile}ExactAngular"
    normalization = prefix + "QuarticFactor"
    params = f"{{K : Type*}} [Field K] [CharZero K] (a : K)\n    (ha : (triangleTerminalProfilePolynomial {mode}).eval₂ (Int.castRingHom K) a = 0)"
    boundary = f"finiteTriangleScaleBoundaryFactor (triangleChartTNum {mode} a / triangleChartDen {mode} a)\n      (triangleChartZNum {mode} a / triangleChartDen {mode} a) 6"
    proof = ("independent_quartic_numerator a ha" if mode == "true" else
             f"AngularPackedRow.normalized {mode} a ha 6 quarticNumerator {scalar} (by decide +kernel)")
    dependency = "FiniteTriangleIndependentQuarticFormula" if mode == "true" else "FiniteTriangleAngularPackedRows"
    module(out, normalization, [dependency], prefix,
           data("quarticNumerator", factor_rows) + f"""
theorem quartic_numerator {params} :
    triangleAngularExactRow a quarticNumerator = C (({scalar} : ℤ) : K) * {boundary} :=
  {proof}""")

    weight_file = (SOURCE / "FiniteTriangleScaleBoundaryWeights.lean").read_text()
    segment = weight_file.split("let data :=", 1)[1].split("let rows :=", 1)[0]
    orders = literal_eval(segment.replace("#[", "[").strip())[int(mode == "true")][6]
    for j, weights in enumerate(orders, 3):
        imports, cases = [], []
        for n, k in enumerate(weights):
            if k == 0:
                cases.append("  · exact one_dvd _")
                continue
            if sample and (j,n) != (3,6):
                continue
            name = f"{prefix}{j}QuarticRow{n}"
            imports.append(name)
            row = coefficient_row(profile, j, n)
            quotient = row
            raw_power = [Poly([1])]
            for _ in range(k):
                quotient = divide(quotient, low, modulus)
                raw_power = multiply(raw_power, factor)
            quotient = [x/scalar**k for x in quotient]
            weight = lcm(*(int(x.denom()) for x in quotient))
            quotient = [weight*x for x in quotient]
            product = multiply(raw_power, quotient)
            carry = []
            for coefficient, raw in zip(row, product, strict=True):
                q, r = divmod(weight*coefficient-raw, modulus)
                if r: raise ArithmeticError("Nonzero integer profile remainder")
                carry.append(q)
            qs, cs = [coefficients(x) for x in quotient], [coefficients(x) for x in carry]
            rownorm = sum(norm([coefficients(x)]) for x in row)
            bound = weight*rownorm + norm(factor_rows)**k*norm(qs) + norm([coefficients(modulus)])*norm(cs)
            step, bits = len(row), bound.bit_length()
            theorem = f"quartic_{j}_{n}"
            body = (f"namespace QuarticRow{j}_{n}\n\n" + data("quotient", qs) + "\n" + data("carry", cs)
                    + f"\nend QuarticRow{j}_{n}\n\nopen QuarticRow{j}_{n}\n\n"
                    + f"""theorem {theorem} {params} :
    {boundary} ^ {k} ∣ triangleAngularExactRow a row{j}_{n} := by
  apply AngularPackedRow.row_dvd {mode} a ha 6 row{j}_{n} quarticNumerator quotient carry
    {scalar} {weight} {k} {step} (2^{bits}) (by decide) (quartic_numerator a ha)
  all_goals decide +kernel""")
            module(out, name, [normalization, f"{prefix}{j}Row{n}"], prefix, body)
            cases.append(f"  · exact {theorem} a ha")
        if not sample:
            body = (f"theorem g{j}_quartic_orders {params} (n : ℕ) (hn : n ≤ {len(weights)-1}) :\n"
                    + f"    {boundary} ^ triangleAngularBoundaryOrder {mode} 6 {j-3} n ∣ (g{j} a).coeff n := by\n"
                    + f"  rw [g{j}, coeff_polynomialOfCoefficients]\n  interval_cases n\n" + "\n".join(cases))
            module(out, f"{prefix}{j}QuarticOrders", [f"{prefix}{j}", *imports], prefix, body)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=SOURCE)
    parser.add_argument("--sample", action="store_true")
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    for profile in ("Golden", "Independent"):
        export(profile, args.output, args.sample)
