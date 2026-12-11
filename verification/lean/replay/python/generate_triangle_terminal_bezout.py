"""Generate packed Lean Bézout certificates from the exact scale resultants.

This checks the terminal residue arithmetic. The proof of correspondence
between these residues and the exact jet resultants is a separate obligation.
"""

import argparse
import gzip
from pathlib import Path
import textwrap

from flint import fmpz, fmpz_poly, nmod_poly


def reduce_field_polynomial(path, prime, root):
    with gzip.open(path, "rt") as src:
        components = [nmod_poly([int(fmpz(v) % prime) for v in line.strip().split(",")], prime) for line in src]
    residue = nmod_poly([], prime)
    for comp in reversed(components):
        residue = residue * root + comp
    return residue


def boundary_factors(prime, second_difference):
    inverse_total = pow(1 + second_difference, -1, prime)
    t = second_difference * inverse_total % prime
    z = (1 + 2 * second_difference) * inverse_total * pow(3, -1, prime) % prime
    q = nmod_poly([0, 1], prime)
    return (
        q,
        q - 1,
        q - t,
        q**2 - t,
        q**2 - 2 * q + t,
        q**2 - 2 * t * q + t,
        q**4 - 4 * z * q**3 + (-2 * t + 4 * z * (1 + t)) * q**2 - 4 * z * t * q + t**2,
    )


def boundary_divisor(prime, second_difference):
    divisor = nmod_poly([1], prime)
    for factor, exponent in zip(boundary_factors(prime, second_difference),
            (24, 24, 16, 144, 136, 136, 5), strict=True):
        divisor *= factor ** exponent
    return divisor


def independent_second_difference(prime, reciprocal):
    w0, w1, w2 = (pow(r, 3, prime) for r in (1, reciprocal, -1 - reciprocal))
    W0 = w0 * (w1 - w2) % prime
    W1 = w1 * (w2 - w0) % prime
    return W0 * pow(W1 * reciprocal**2, -1, prime) % prime


def terminal_pair(profile, directory):
    if profile == "golden":
        prime, root = 89, 10
        assert (root * root - root - 1) % prime == 0
        files = "exact-c34.csv.gz", "exact-c35.csv.gz"
        degrees = 2304, 2480
        second_difference = root
    else:
        prime, root = 113, 100
        modulus = [1, 6, 13, 10, -5, -14, -13, -14, -5, 10, 13, 6, 1]
        assert nmod_poly(modulus, prime)(root) == 0
        files = "independent-crt.0.csv.gz", "independent-crt.1.csv.gz"
        degrees = 2304, 2496
        second_difference = independent_second_difference(prime, root)
    polys = tuple(reduce_field_polynomial(directory / name, prime, root) for name in files)
    divisor = boundary_divisor(prime, second_difference)
    assert divisor.degree() == 916
    assert divisor == polys[0].gcd(polys[1])
    values = []
    for poly, degree in zip(polys, degrees, strict=True):
        value, remainder = divmod(poly, divisor)
        assert not remainder and value.degree() == degree
        values.append(value)
    return prime, root, tuple(values)


def generate(profile, directory, output):
    prime, root, (a, b) = terminal_pair(profile, directory)
    g, u, v = a.xgcd(b)
    assert g.is_one() and a * u + b * v == g
    a, b, u, v = (fmpz_poly([int(c) for c in p]) for p in (a, b, u, v))
    residual = a * u + b * v - 1
    assert all(c % prime == 0 for c in residual)
    carry = fmpz_poly([c // prime for c in residual])
    assert a * u + b * v == 1 + prime * carry
    bound = sum(map(abs, a)) * sum(map(abs, u)) + sum(map(abs, b)) * sum(map(abs, v)) + 1 + prime * sum(map(abs, carry))
    base = 10 ** len(str(bound))
    assert base > bound
    assert a(base) * u(base) + b(base) * v(base) == 1 + prime * carry(base)
    namespace = f"FiniteTriangle{profile.capitalize()}FinalCoprime"
    parts = [f"""import SaariVerification.PackedModularBezout

namespace SaariVerification.{namespace}

open Polynomial

-- Residues of the stripped scale resultants at profile root {root} modulo {prime}.
"""]
    for name, poly in zip(("left", "right", "leftWitness", "rightWitness", "carry"), (a, b, u, v, carry), strict=True):
        data = textwrap.fill(", ".join(map(str, poly)), width=102, subsequent_indent="  ")
        parts.append(f"\nnoncomputable def {name} : List ℤ := [{data}]\n")
    parts.append(f"""
set_option maxRecDepth 65000 in
set_option maxHeartbeats 22000000 in
theorem coprime :
    IsCoprime ((polynomialOfCoefficients left).map (Int.castRingHom (ZMod {prime})))
      ((polynomialOfCoefficients right).map (Int.castRingHom (ZMod {prime}))) := by
  apply modular_coprime_of_packed_bezout {prime} left right leftWitness rightWitness carry {base}
  · decide
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 65000 in
theorem left_natDegree :
    ((polynomialOfCoefficients left).map (Int.castRingHom (ZMod {prime}))).natDegree = {a.degree()} := by
  apply natDegree_map_polynomialOfCoefficients
  · decide +kernel
  · decide +kernel

end SaariVerification.{namespace}
""")
    output.write_text("".join(parts))
    print(f"{profile}: quotient degrees {a.degree()} and {b.degree()}, modulus {prime}, packing base {base}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("profile", choices=("golden", "independent"))
    parser.add_argument("input_directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.profile, args.input_directory, args.output)


if __name__ == "__main__":
    main()
