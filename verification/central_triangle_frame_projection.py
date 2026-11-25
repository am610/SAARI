"""Replay the exact positive-mass exclusion from the reduced frame equations.

Requires requirements-audit.txt and Singular. Two Sylvester resultants are
computed modulo split primes, then recovered as integer polynomials by a
proven coefficient bound. The remaining gcd and field specialization are exact.
"""

import argparse
from collections import defaultdict
import json
import subprocess

from flint import fmpq, fmpq_poly, fmpz_poly, nmod_mpoly_ctx
from sympy import Poly, Rational, Symbol, nextprime, sqrt_mod

from central_triangle_frame_reduce import (
    POSITIVE_FACTORS,
    build_chart,
    check_zero_y_nonzero_b,
    coefficients,
    evaluate_interval,
    frame_equations,
    main_resultants,
    quadratic_resultant,
    reduced,
    resultant_input,
    strip_factors,
    zero_y_coefficients,
)


def split_primes():
    prime = 2**60
    while True:
        prime = int(nextprime(prime))
        roots = sqrt_mod(3, prime, all_roots=True)
        if len(roots) == 2:
            yield prime, int(roots[0])


def modular_resultants(terms, degrees, prime, radical):
    context = nmod_mpoly_ctx.get(("X", "m"), modulus=prime)
    inputs = []
    for polynomial, degree in zip(terms, degrees, strict=True):
        specialization = defaultdict(int)
        for x, mass, power, value in polynomial:
            specialization[x, mass] += value*(radical if power else 1)
        polynomial_mod = context.from_dict({key: value % prime for key, value in specialization.items()})
        if polynomial_mod.degrees()[0] != degree:
            return None
        inputs.append(polynomial_mod)
    return [
        {int(mass): int(value) for (_, mass), value in inputs[0].resultant(other, "X").terms()}
        for other in inputs[1:]
    ]


def reconstruct_resultants(projected):
    inputs = [projected[order] for order in (7, 8, 9)]
    degrees = [int(polynomial.degrees()[0]) for polynomial in inputs]
    if any(power[1] or power[3] > 1 or value.denominator != 1
           for polynomial in inputs for power, value in polynomial.terms()):
        raise ValueError("Expected integer coefficients in X,m with at most one power of h")
    terms = [[(int(x), int(mass), int(power), int(value))
              for (x, _, mass, power), value in polynomial.terms()] for polynomial in inputs]
    norms = [sum(abs(value)*2**power for _, _, power, value in polynomial) for polynomial in terms]
    # The sum of |a|+2|b| over the coefficients a+b*h is submultiplicative
    # since h^2=3. Bounding the determinant by the product of its row
    # sums gives this bound for every integer coefficient of the resultant.
    bounds = [norms[0]**degree*norm**degrees[0]
              for degree, norm in zip(degrees[1:], norms[1:], strict=True)]
    primes = split_primes()
    modulus = 1
    accepted = 0
    residues = [[[], []] for _ in bounds]
    while modulus <= 2*max(bounds):
        prime, root = next(primes)
        plus = modular_resultants(terms, degrees, prime, root)
        minus = modular_resultants(terms, degrees, prime, prime-root)
        if plus is None or minus is None:
            continue
        inverse = pow(modulus, -1, prime)
        inv_two, inv_two_root = pow(2, -1, prime), pow(2*root, -1, prime)
        for (plain, radical), pos, neg in zip(residues, plus, minus, strict=True):
            length = max(len(plain), max(pos, default=-1)+1, max(neg, default=-1)+1)
            plain.extend([0]*(length-len(plain)))
            radical.extend([0]*(length-len(radical)))
            for index, (left, right) in enumerate(zip(plain, radical, strict=True)):
                p, q = pos.get(index, 0), neg.get(index, 0)
                plain[index] = left+modulus*((((p+q)*inv_two-left)*inverse) % prime)
                radical[index] = right+modulus*((((p-q)*inv_two_root-right)*inverse) % prime)
        modulus *= prime
        accepted += 1

    exact = [tuple(fmpz_poly([value if value <= modulus//2 else value-modulus for value in component])
                   for component in pair) for pair in residues]
    for pair, bound in zip(exact, bounds, strict=True):
        if not any(pair) or any(abs(value) > bound for component in pair for value in component.coeffs()):
            raise ArithmeticError("The reconstructed resultant violates its coefficient bound")
    for prime, root in primes:
        check = modular_resultants(terms, degrees, prime, root)
        if check is not None:
            for (plain, radical), expected in zip(exact, check, strict=True):
                specialization = plain+root*radical
                actual = {index: int(value % prime) for index, value in enumerate(specialization.coeffs())
                          if value % prime}
                if actual != expected:
                    raise ArithmeticError("The exact resultant failed the check at an unused prime")
            break
    return exact, accepted, modulus.bit_length()


def mass_polynomial(polynomial):
    terms = polynomial.to_dict()
    if any(x or u or h for x, u, _, h in terms):
        raise ValueError("Expected a polynomial in m only")
    return fmpq_poly([terms.get((0, 0, degree, 0), 0) for degree in range(polynomial.degrees()[2]+1)])


def check_mass_candidates(exact, fourth, fifth):
    quadratic_fifth = strip_factors(quadratic_resultant(fourth, fifth, 0), POSITIVE_FACTORS)
    plain, radical = map(mass_polynomial, coefficients(quadratic_fifth, 3))
    boundary_mass = (plain**2-3*radical**2).numer()
    boundary_mass //= boundary_mass.content()

    norms = [plain**2-3*radical**2 for plain, radical in exact]
    mass_gcd = norms[0].gcd(norms[1])
    mass = fmpz_poly([0, 1])
    quadratic = 3*mass**2-1
    quartic = 2359296*mass**4-1843200*mass**2+390625
    expected = mass**296*quadratic**231*quartic*boundary_mass**6
    if mass_gcd != expected*mass_gcd.content():
        raise ArithmeticError("The exact mass gcd has unexpected factors")
    if 1843200**2 >= 4*2359296*390625:
        raise ArithmeticError("The quartic has not been excluded")

    # A physical main-chart point has a positive fourth-order discriminant.
    constant, linear, leading = coefficients(fourth, 0)
    discriminant = reduced(linear**2-4*leading*constant)
    rad = fmpq(1732050807568877, 10**15), fmpq(1732050807568878, 10**15)
    if not 0 < rad[0]**2 < 3 < rad[1]**2:
        raise ArithmeticError("Invalid enclosure of sqrt(3)")
    small_mass = rad[0]/3, rad[1]/3
    if evaluate_interval(discriminant, ((0, 0), (0, 0), small_mass, rad))[1] >= 0:
        raise ArithmeticError("m=sqrt(3)/3 was not excluded from the main chart")

    variable = Symbol("m")
    polynomial = Poly.from_list(list(reversed(list(map(int, boundary_mass.coeffs())))), variable)
    intervals = polynomial.intervals(inf=0, eps=Rational(1, 10**12))
    if len(intervals) != 1 or intervals[0][0][0] <= 0:
        raise ArithmeticError("Unexpected positive roots of the boundary mass polynomial")
    mass_interval = tuple(fmpq(str(endpoint)) for endpoint in intervals[0][0])
    conjugate = evaluate_interval(quadratic_fifth, ((0, 0), (0, 0), mass_interval, (-rad[1], -rad[0])))
    if conjugate[0] <= 0 <= conjugate[1]:
        raise ArithmeticError("The sign of the radical embedding is unresolved")

    if boundary_mass.factor()[1] != [(boundary_mass, 1)]:
        raise ArithmeticError("Expected an irreducible mass polynomial for specialization")
    minimal = fmpq_poly(boundary_mass.coeffs())/boundary_mass.leading_coefficient()
    unit, inverse, _ = radical.xgcd(minimal)
    if unit != 1:
        raise ArithmeticError("The coefficient of the radical is not a unit at this mass")
    embedding = (-plain*inverse) % minimal
    if (embedding**2-3) % minimal:
        raise ArithmeticError("The specialized radical relation does not hold")
    return minimal, embedding, mass_interval, int(mass_gcd.degree())


def specialization_input(projected, fourth, minimal, embedding):
    def parameter(poly):
        return str(poly).replace("x", "M")

    def specialize(poly):
        terms = []
        for degree, coefficient in enumerate(coefficients(poly, 0)):
            parts = coefficients(coefficient, 3)
            if not parts:
                continue
            value = mass_polynomial(parts[0])
            if len(parts) == 2:
                value += embedding*mass_polynomial(parts[1])
            value %= minimal
            if value:
                terms.append(f"({parameter(value)})*X^{degree}")
        return "+".join(terms) or "0"

    return f"""ring r=(0,M),(X),dp;
minpoly={parameter(minimal)};
poly R7={specialize(projected[7])};
poly R8={specialize(projected[8])};
poly T={specialize(-fourth)};
poly G=gcd(R7,R8);
if (G!=0 && reduce(T^deg(G),std(ideal(G)))==0) {{ print("EXCLUDED"); }}
else {{ print("UNRESOLVED"); }}
quit;
"""


def verify_singular(executable, script):
    result = subprocess.run([executable, "-q"], input=script, text=True, capture_output=True, check=True)
    if result.stdout.strip() != "EXCLUDED" or result.stderr.strip():
        raise ArithmeticError(f"Singular did not certify exclusion\n{result.stdout}{result.stderr}")


def verify(executable):
    frame = frame_equations()
    check_zero_y_nonzero_b(frame)
    for chart in ("b-zero", "axis"):
        equations, factors = build_chart(frame, chart)
        verify_singular(executable, resultant_input(frame, equations, factors, chart, 0, "std"))

    equations, _ = build_chart(frame, "main")
    projected = main_resultants(frame, equations)
    exact, prime_count, modulus_bits = reconstruct_resultants(projected)
    fourth = zero_y_coefficients(frame[4])[(0, 0, 0)]
    fifth = zero_y_coefficients(frame[5])[(1, 0, 0)]
    minimal, embedding, interval, degree = check_mass_candidates(exact, fourth, fifth)
    verify_singular(executable, specialization_input(projected, fourth, minimal, embedding))
    return {
        "all_positive_masses_nonzero_mean_excluded": True,
        "derivative_order": 10,
        "projected_resultant_degrees": [int(max(f.degree(), g.degree())) for f, g in exact],
        "split_primes": prime_count,
        "reconstruction_modulus_bits": modulus_bits,
        "rational_norm_gcd_degree": degree,
        "remaining_projected_mass_interval": list(map(str, interval)),
        "specialized_common_roots_force_Y_zero": True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", default="Singular", help="Path to the Singular executable")
    args = parser.parse_args()
    print(json.dumps(verify(args.singular), indent=2))


if __name__ == "__main__":
    main()
