"""Replay the exact all-degree exclusion of the golden-ratio triangular end.

Build the necessary jet polynomials, eliminate angular momentum with
Singular, and eliminate the exterior scale with FLINT integer polynomial
arithmetic in Q(phi)[q]. Only the last coprimality check is modular. The
divisions by the permitted boundary factors are checked in characteristic
zero and the modular check preserves the degrees of both quotients.
"""

import argparse
from fractions import Fraction
from math import lcm
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from flint import fmpq, fmpq_poly, fmpz_poly, nmod_poly

from finite_triangle_elimination import singular_input
from finite_triangle_jets import build_profile
from rectangle_pilot import require


# The factor list is checked against the nonvanishing product before elimination.
SATURATION = (
    "q",
    "q-1",
    "q-al",
    "q-al+1",
    "q+al-2",
    "q^2-al+1",
    "q^2+(2-2*al)*q+al-1",
    "q^4-4/3*al*q^3+(10/3-2/3*al)*q^2-4/3*q+2-al",
)
EXPONENTS = (24, 24, 136, 16, 136, 144, 136, 5)
ZERO = fmpz_poly(), fmpz_poly()
ONE = fmpz_poly([1]), fmpz_poly()


def first_stage(singular, directory):
    script = singular_input(build_profile("golden"), 6)
    script += "poly forbidden=" + "*".join(f"({f})" for f in SATURATION) + ";\n"
    script += """
if (forbidden*h!=sat) { ERROR("incorrect saturation factors"); }
proc remove_boundary(poly p,poly b)
{
    if (p==0) { return(p); }
    poly divisor=gcd(p,b);
    while(deg(divisor)>0) { p=p/divisor; divisor=gcd(p,b); }
    return(p);
}
"""
    for i in (3, 4, 5):
        script += f'write("angular-{i}.txt",string(remove_boundary(resultant(f2,f{i},w),sat)));\n'
    path = directory / "golden.sing"
    path.write_text(script)
    result = subprocess.run([singular, "-q", path.name], cwd=directory, capture_output=True, text=True)
    require(
        result.returncode == 0 and "?" not in result.stdout and not result.stderr,
        f"the characteristic-zero angular resultants ran cleanly\n{result.stdout}{result.stderr}",
    )
    return tuple(read_eliminant(directory / f"angular-{i}.txt") for i in (3, 4, 5))


def split_outside_parentheses(expression, separators):
    depth = 0
    start = 0
    for index, char in enumerate(expression):
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
        elif char in separators and depth == 0:
            if index > start:
                yield expression[start:index]
            start = index + (char == "*")
    yield expression[start:]


def read_quadratic_coefficient(expression):
    constant, linear = Fraction(0), Fraction(0)
    for term in split_outside_parentheses(expression.strip("()"), "+-"):
        term = term.removeprefix("+")
        if term.endswith("al"):
            scalar = term.removesuffix("al").removesuffix("*")
            linear += Fraction({"": "1", "-": "-1"}.get(scalar, scalar))
        else:
            constant += Fraction(term)
    return constant, linear


def read_eliminant(path):
    """Read a polynomial in (q,h), clearing one rational scalar denominator."""
    terms = {}
    common_denominator = 1
    for term in split_outside_parentheses(path.read_text().strip(), "+-"):
        sign = -1 if term.startswith("-") else 1
        term = term.removeprefix("-").removeprefix("+")
        orders = {"q": 0, "h": 0}
        coefficient = Fraction(sign), Fraction(0)
        for part in split_outside_parentheses(term, "*"):
            match = re.fullmatch(r"([qh])(?:\^(\d+))?", part)
            if match:
                orders[match[1]] = int(match[2] or 1)
            else:
                coefficient = tuple(sign * c for c in read_quadratic_coefficient(part))
        common_denominator = lcm(common_denominator, *(c.denominator for c in coefficient))
        key = orders["h"], orders["q"]
        require(key not in terms, "the resultant terms are unique")
        terms[key] = coefficient
    max_q = max(q for _, q in terms)
    coefficients = []
    for h in range(max(h for h, _ in terms) + 1):
        columns = [[], []]
        for q in range(max_q + 1):
            for column, value in zip(columns, terms.get((h, q), (0, 0))):
                column.append(int(common_denominator * value))
        coefficients.append(tuple(map(fmpz_poly, columns)))
    return coefficients


def multiply(a, b):
    A, B = a
    C, D = b
    ac = A * C
    return ac + B * D, (A + B) * (C + D) - ac


def subtract(a, b):
    return a[0] - b[0], a[1] - b[1]


def negate(a):
    return -a[0], -a[1]


def power(a, exponent, unit=ONE):
    result = unit
    while exponent:
        if exponent % 2:
            result = multiply(result, a)
        exponent //= 2
        if exponent:
            a = multiply(a, a)
    return result


def exact_divide(a, b):
    if b == ONE:
        return a
    C, D = b
    norm = C * (C + D) - D * D
    quotients = tuple(divmod(p, norm) for p in multiply(a, (C + D, -D)))
    require(all(not remainder for _, remainder in quotients), "an exact polynomial division")
    return tuple(quotient for quotient, _ in quotients)


def pseudo_remainder(f, g):
    remainder = f[:]
    degree = len(g) - 1
    power_left = len(f) - degree
    leading = g[-1]
    while len(remainder) > degree:
        shift = len(remainder) - len(g)
        coefficient = remainder[-1]
        remainder = [multiply(v, leading) for v in remainder[:-1]]
        for j, v in enumerate(g[:-1], shift):
            remainder[j] = subtract(remainder[j], multiply(coefficient, v))
        while remainder and remainder[-1] == ZERO:
            remainder.pop()
        power_left -= 1
    if power_left and remainder:
        factor = power(leading, power_left)
        remainder = [multiply(v, factor) for v in remainder]
    return remainder


def polynomial_resultant(f, g):
    """Subresultant remainder sequence over Z[phi,q]."""
    n, m = len(f) - 1, len(g) - 1
    sign = 1
    if n < m:
        sign = (-1) ** (n * m)
        f, g, n, m = g, f, m, n
    gap = n - m
    h = pseudo_remainder(f, g)
    if (gap + 1) % 2:
        h = list(map(negate, h))
    leading = g[-1]
    scalar = negate(power(leading, gap))
    while h:
        k = len(h) - 1
        f, g, m, gap = g, h, k, m - k
        divisor = negate(multiply(leading, power(scalar, gap)))
        h = [exact_divide(v, divisor) for v in pseudo_remainder(f, g)]
        leading = g[-1]
        scalar = (
            exact_divide(power(negate(leading), gap), power(scalar, gap - 1))
            if gap > 1
            else negate(leading)
        )
    require(len(g) == 1, "the scale resultant is nonzero")
    return negate(scalar) if sign == 1 else scalar


def mod_image(f, prime, phi):
    def image(poly):
        return nmod_poly(
            [int(c.numerator) % prime * pow(int(c.denominator), -1, prime) % prime for c in poly], prime
        )

    return image(f[0]) + phi * image(f[1])


def check_resultant_specializations(f, g, resultant):
    for prime, phi in ((11, 4), (19, 5), (29, 6)):
        require((phi * phi - phi - 1) % prime == 0, "a valid coefficient reduction")
        ff = [mod_image(v, prime, phi) for v in f]
        gg = [mod_image(v, prime, phi) for v in g]
        value = mod_image(resultant, prime, phi)
        checked = 0
        for q in range(prime):
            left = nmod_poly([p(q) for p in ff], prime)
            right = nmod_poly([p(q) for p in gg], prime)
            if left.degree() == len(f) - 1 and right.degree() == len(g) - 1:
                require(left.resultant(right) == value(q), "the specialized Sylvester determinant agrees")
                checked += 1
        require(checked > 0, "at least one specialization preserves both degrees")


def check_coprimality(resultants):
    # All eight polynomials are monic and their only rational denominators are powers of 3.
    factors = (
        ([0, 1], []),
        ([-1, 1], []),
        ([0, 1], [-1]),
        ([1, 1], [-1]),
        ([-2, 1], [1]),
        ([1, 0, 1], [-1]),
        ([-1, 2, 1], [1, -2]),
        ([2, "-4/3", "10/3", 0, 1], [-1, 0, "-2/3", "-4/3"]),
    )
    unit = fmpq_poly([1]), fmpq_poly()
    divisor = unit
    for raw, exponent in zip(factors, EXPONENTS):
        factor = tuple(fmpq_poly([fmpq(value) for value in p]) for p in raw)
        divisor = multiply(divisor, power(factor, exponent, unit))
    quotients = [exact_divide(tuple(fmpq_poly(v) for v in r), divisor) for r in resultants]
    for quotient, original in zip(quotients, resultants):
        require(
            multiply(divisor, quotient) == original, "the characteristic-zero strip factor divides exactly"
        )
    prime, phi = 89, 10
    require((phi * phi - phi - 1) % prime == 0, "the certificate prime admits phi=10")
    images = [mod_image(p, prime, phi) for p in quotients]
    for quotient, image in zip(quotients, images):
        require(image.degree() == max(c.degree() for c in quotient), "the quotient degree is preserved")
    require(images[0].gcd(images[1]).degree() == 0, "the two stripped resultants are coprime modulo 89")
    return tuple(image.degree() for image in images)


def audit(singular, directory):
    left, middle, right = first_stage(singular, directory)
    degrees = tuple(
        (max(c.degree() for p in pol for c in p), len(pol) - 1) for pol in (left, middle, right)
    )
    require(degrees == ((122, 8), (192, 14), (214, 14)), "the three angular resultant degrees agree")
    resultants = []
    for other in (middle, right):
        result = polynomial_resultant(left, other)
        check_resultant_specializations(left, other, result)
        resultants.append(result)
    require(
        tuple(max(c.degree() for c in r) for r in resultants) == (3220, 3396),
        "the two scale resultant degrees agree",
    )
    degrees = check_coprimality(resultants)
    require(degrees == (2304, 2480), "the common boundary divisor has degree 916")
    print("Verified the exact golden-ratio triangular end exclusion.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--singular", default="Singular")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="saari-golden-") as working_directory:
        audit(args.singular, Path(working_directory))
