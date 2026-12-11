"""Check the recorded Lean boundary orders by exact division using python-flint.

The input is the two families of Lean coefficient rows and their order table.
All polynomial arithmetic is over Q[r]/(H), with the appropriate profile H.
Run with python3 verification/lean/replay/python/check_triangle_angular_boundary.py.
"""

import re
from ast import literal_eval
from pathlib import Path

from flint import fmpq_poly as Poly


SOURCE = Path(__file__).resolve().parents[2] / "SaariVerification"


def boundary_factors(independent):
    root = Poly([0, 1])
    if independent:
        modulus = Poly([1, 6, 13, 10, -5, -14, -13, -14, -5, 10, 13, 6, 1])
        w = (-1 - root) ** 3
        a, b = root ** 3 - w, root ** 5 * (w - 1)
    else:
        modulus = Poly([-1, -1, 1])
        a, b = root, Poly([1])
    denominator = 3 * (a + b)
    gcd, inverse, _ = denominator.xgcd(modulus)
    if gcd != 1:
        raise ValueError("Chart denominator has no inverse")
    t = (3 * a * inverse) % modulus
    z = ((b + 2 * a) * inverse) % modulus
    zero, one = Poly([]), Poly([1])
    # Each list omits the leading coefficient 1 of the slope polynomial.
    factors = [
        [zero], [-one], [-t], [-t, zero], [t, -2 * one], [t, -2 * t],
        [t ** 2, -4 * z * t, -2 * t + 4 * z * (1 + t), -4 * z],
    ]
    return modulus, [[c % modulus for c in factor] for factor in factors]


def coefficient_row(profile, order, index):
    name = f"FiniteTriangle{profile}ExactAngular{order}Row{index}.lean"
    source = (SOURCE / name).read_text()
    blocks = re.findall(r"List \(List ℤ\) :=\s*(\[\[.*?\]\])", source, re.S)
    if not blocks:
        raise ValueError(f"No coefficient data in {name}")
    return [Poly(coeffs) for block in blocks for coeffs in literal_eval(block)]


def check_power(row, factor, exponent, modulus, label):
    working = list(row)
    degree = len(factor)
    for power in range(1, exponent + 1):
        for top in range(len(working) - 1, degree - 1, -1):
            leading = working[top]
            for i, coefficient in enumerate(factor):
                working[top - degree + i] -= (leading * coefficient) % modulus
        if any(working[:degree]):
            raise ArithmeticError(f"{label}, nonzero remainder at power {power}")
        working = working[degree:]


def main():
    table_source = (SOURCE / "FiniteTriangleScaleBoundaryWeights.lean").read_text()
    table = table_source.split("let data :=", 1)[1].split("let rows :=", 1)[0]
    weights = literal_eval(table.replace("#[", "[").strip())
    total = 0
    for mode, profile in enumerate(("Golden", "Independent")):
        modulus, factors = boundary_factors(mode)
        for order, length in ((3, 9), (4, 15), (5, 15)):
            for index in range(length):
                row = coefficient_row(profile, order, index)
                for i, factor in enumerate(factors):
                    label = f"{profile} pair (2,{order}), row {index}, factor {i}"
                    check_power(row, factor, weights[mode][i][order - 3][index], modulus, label)
                    total += 1
        print(f"{profile}: all 39 rows passed", flush=True)
    print(f"{total} exact boundary factor/row checks passed")


if __name__ == "__main__":
    main()
