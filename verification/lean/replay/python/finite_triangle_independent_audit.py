"""Exact arithmetic replay for both independent-column triangular profiles.

Form the angular resultants over the profile field, reconstruct the two
scale resultants by bounded Chinese remaindering, and check their boundary
divisions before the degree-preserving coprimality check.
"""

import argparse
from fractions import Fraction
from math import factorial, gcd, lcm
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from flint import fmpz, fmpz_poly, nmod_mat, nmod_poly
import numpy as np
from sympy import isprime

from finite_triangle_elimination import singular_input
from finite_triangle_golden_audit import split_outside_parentheses as split
from finite_triangle_jets import build_profile
from rectangle_pilot import require


MODULUS = [1, 6, 13, 10, -5, -14, -13, -14, -5, 10, 13, 6, 1]


def integer_lift(expression, degree):
    chosen = {}
    denominator = 1
    for term in split(expression.strip(), "+-"):
        sign = -1 if term.startswith("-") else 1
        term = term.removeprefix("-").removeprefix("+")
        q = h = 0
        co = {0: Fraction(sign)}
        for part in split(term, "*"):
            match = re.fullmatch(r"([hq])(?:\^(\d+))?", part)
            if match:
                k = int(match[2] or 1)
                if match[1] == "q":
                    q = k
                else:
                    h = k
            else:
                co = {}
                for raw in split(part.strip("()"), "+-"):
                    m = re.fullmatch(r"(?:(.*)\*)?al(?:\^(\d+))?", raw.removeprefix("+"))
                    if not m and raw.removeprefix("+").startswith("-al"):
                        m = re.fullmatch(r"-al(?:\^(\d+))?", raw.removeprefix("+"))
                        cy, idx = -1, int(m[1] or 1)
                    elif m:
                        cy, idx = Fraction(m[1] or "1"), int(m[2] or 1)
                    else:
                        cy, idx = Fraction(raw), 0
                    require(0 <= idx < degree and idx not in co, "a unique profile coefficient")
                    co[idx] = sign * cy
        denominator = lcm(denominator, *(x.denominator for x in co.values()))
        require((h, q) not in chosen, "a unique resultant monomial")
        chosen[h, q] = co
    content = 0
    intcoeff = {}
    for (h, q), row in chosen.items():
        for k, c in row.items():
            if c:
                num = int(c * denominator)
                content = gcd(content, num)
                intcoeff[k, h, q] = num
    return {k: int(v // content) for k, v in intcoeff.items()}


def field_multiplier_bound(modulus):
    d = len(modulus) - 1
    coeff = [0] * (d - 1) + [1]
    bound = 1
    for _ in range(d - 1):
        last = coeff[-1]
        coeff = [0] + coeff[:-1]
        coeff = [x - last * y for x, y in zip(coeff, modulus)]
        bound = max(bound, sum(map(abs, coeff)))
    return bound


def ntt(raw, root, p, reversal):
    n = raw.shape[-1]
    result = raw[..., reversal].copy()
    length = 2
    while length <= n:
        half = length // 2
        grouped = result.reshape(-1, n // length, length)
        left = grouped[..., :half].copy()
        multiplier = pow(root, n // length, p)
        omega = np.array([pow(multiplier, j, p) for j in range(half)], dtype=np.uint64)
        right = (grouped[..., half:] * omega) % p
        grouped[..., :half] = (left + right) % p
        grouped[..., half:] = (left + p - right) % p
        length *= 2
    return result


def root_of_unity(p, N):
    k = 2
    while True:
        root = pow(k, (p - 1) // N, p)
        if pow(root, N // 2, p) != 1:
            return root
        k += 1


def bit_reverse(N):
    bits = N.bit_length() - 1
    return np.fromiter((int(f"{k:0{bits}b}"[::-1], 2) for k in range(N)), dtype=np.int64, count=N)


def split_primes(modulus, N):
    low = (2**29) // N
    for k in range(low, (2**30 - 2) // N):
        p = k * N + 1
        if isprime(p):
            factors = nmod_poly(modulus, p).factor()[1]
            if all(exp == 1 and poly.degree() == 1 for poly, exp in factors):
                yield p, [int(-poly[0]) for poly, _ in factors]


def transform(data, p, vandermonde, hsize, N, omega, reversal):
    n = len(vandermonde)
    coefficients = np.zeros((n, hsize, N), dtype=np.uint64)
    for (power, h, q), value in data.items():
        coefficients[power, h, q] = value % p
    at_roots = (vandermonde @ coefficients.reshape(n, -1)) % p
    return ntt(at_roots.reshape(n, hsize, N), omega, p, reversal)


def fixed_sylvester(f, g, p):
    n, m = len(f) - 1, len(g) - 1
    matrix = [[0] * j + f[::-1] + [0] * (m - j - 1) for j in range(m)] + [
        [0] * j + g[::-1] + [0] * (n - j - 1) for j in range(n)
    ]
    return int(nmod_mat(matrix, p).det())


def resultant_image(f_values, g_values, p, vandermonde_inverse, omega, reversal, qdeg):
    d, hn, N = f_values.shape
    result = np.zeros((d, N), dtype=np.uint64)
    for s in range(d):
        for j in range(N):
            f = f_values[s, :, j].tolist()
            g = g_values[s, :, j].tolist()
            if f[-1] and g[-1]:
                result[s, j] = int(nmod_poly(f, p).resultant(nmod_poly(g, p)))
            else:
                result[s, j] = fixed_sylvester(f, g, p)
    at_roots = (ntt(result, pow(omega, -1, p), p, reversal) * pow(N, -1, p)) % p
    require(not np.any(at_roots[:, qdeg + 1 :]), "the interpolation respects the Sylvester degree bound")
    return (vandermonde_inverse @ at_roots[:, : qdeg + 1]) % p


def crt_resultants(inputs, modulus):
    d = len(modulus) - 1
    sizes = [(1 + max(h for _, h, _ in data), max(q for _, _, q in data)) for data in inputs]
    qdegrees = [(sizes[0][0] - 1) * b + (a - 1) * sizes[0][1] for a, b in sizes[1:]]
    N = 1 << max(qdegrees).bit_length()
    reversal = bit_reverse(N)
    norms = [sum(map(abs, data.values())) for data in inputs]
    M = field_multiplier_bound(modulus)
    # The coefficient l1 norm grows by at most M per field multiplication.
    bounds = []
    for (a, _), norm in zip(sizes[1:], norms[1:]):
        n, m = sizes[0][0] - 1, a - 1
        bounds.append(2 * factorial(n + m) * M ** (n + m - 1) * norms[0] ** m * norm**n)
    print(
        "sizes",
        sizes,
        "q bounds",
        qdegrees,
        "precision bits",
        [b.bit_length() for b in bounds],
        "points",
        N,
        flush=True,
    )
    results = [[0] * (d * (qdeg + 1)) for qdeg in qdegrees]
    modulus_product = 1
    start = monotonic()
    primes = set()
    for k, (prime, roots) in enumerate(split_primes(modulus, N)):
        primes.add(prime)
        require(d * (prime - 1) ** 2 < 2**64, "the modular matrix products do not overflow")
        V = [[pow(x, j, prime) for j in range(d)] for x in roots]
        inv = np.array(
            [[int(v) for v in row] for row in nmod_mat(V, prime).inv().tolist()], dtype=np.uint64
        )
        V = np.array(V, dtype=np.uint64)
        w = root_of_unity(prime, N)
        base = transform(inputs[0], prime, V, sizes[0][0], N, w, reversal)
        for j, (data, qd, size) in enumerate(zip(inputs[1:], qdegrees, sizes[1:])):
            values = transform(data, prime, V, size[0], N, w, reversal)
            current = resultant_image(base, values, prime, inv, w, reversal, qd)
            inverse = pow(modulus_product, -1, prime)
            row = results[j]
            for i, v in enumerate(current.ravel().tolist()):
                row[i] += modulus_product * ((v - row[i]) * inverse % prime)
        modulus_product *= prime
        if k % 32 == 0:
            print(
                "prime",
                k,
                prime,
                "modulus bits",
                modulus_product.bit_length(),
                "elapsed",
                round(monotonic() - start, 2),
                flush=True,
            )
        if modulus_product > max(bounds):
            break
    else:
        raise RuntimeError("insufficient fully split primes")
    require(modulus_product > max(bounds), "the CRT modulus exceeds twice the exact coefficient bound")
    return (
        tuple(
            tuple(
                fmpz_poly(
                    [
                        value - modulus_product if 2 * value > modulus_product else value
                        for value in data[k * (degree + 1) : (k + 1) * (degree + 1)]
                    ]
                )
                for k in range(d)
            )
            for data, degree in zip(results, qdegrees)
        ),
        primes,
    )


def zpolys(data, d):
    degree = max(q for _, _, q in data.keys())
    require(all(h == 0 for _, h, _ in data), "boundary factors are univariate in q")
    return tuple(fmpz_poly([data.get((i, 0, q), 0) for q in range(degree + 1)]) for i in range(d))


class Polynomials:
    def __init__(self, modulus):
        self.modulus = modulus
        self.degree = len(modulus) - 1
        self.one = (fmpz_poly([1]),) + tuple(fmpz_poly() for _ in range(self.degree - 1))

    @staticmethod
    def q_degree(a):
        return max(p.degree() for p in a)

    def multiply(self, a, b, limit=None):
        qdegree = self.q_degree(a) + self.q_degree(b)
        if qdegree < 0 or self.q_degree(a) < 0 or self.q_degree(b) < 0:
            return tuple(fmpz_poly() for _ in range(self.degree))
        stride = qdegree + 1
        ap = sum((poly.left_shift(i * stride) for i, poly in enumerate(a)), fmpz_poly())
        bp = sum((poly.left_shift(i * stride) for i, poly in enumerate(b)), fmpz_poly())
        prod = ap * bp
        width = min(stride, limit) if limit is not None else stride
        expanded = [prod.right_shift(i * stride).truncate(width) for i in range(2 * self.degree - 1)]
        for k in range(len(expanded) - 1, self.degree - 1, -1):
            for j, c in enumerate(self.modulus[:-1]):
                if c:
                    expanded[k - self.degree + j] -= expanded[k] * c
        return tuple(expanded[: self.degree])

    def subtract(self, a, b):
        return tuple(x - y for x, y in zip(a, b))

    def power(self, a, n):
        result = self.one
        while n:
            if n % 2:
                result = self.multiply(result, a)
            n //= 2
            if n:
                a = self.multiply(a, a)
        return result

    def invert_series(self, a, length):
        result = self.one
        two = tuple(2 * x for x in self.one)
        prec = 1
        while prec < length:
            prec = min(2 * prec, length)
            lhs = [p.truncate(prec) for p in a]
            result = self.multiply(result, self.subtract(two, self.multiply(lhs, result, prec)), prec)
        return result

    def reverse(self, poly, degree):
        return tuple(fmpz_poly([p[i] for i in range(degree, -1, -1)]) for p in poly)

    def divide_monic(self, f, g):
        n, m = self.q_degree(f), self.q_degree(g)
        require(g[0][m] == 1 and all(not p[m] for p in g[1:]), "the exact boundary divisor is monic")
        f_rev = self.reverse(f, n)
        g_rev = self.reverse(g, m)
        inv = self.invert_series(g_rev, n - m + 1)
        q_rev = self.multiply(tuple(p.truncate(n - m + 1) for p in f_rev), inv, n - m + 1)
        quotient = self.reverse(q_rev, n - m)
        require(self.multiply(quotient, g) == f, "the lifted boundary divisor divides exactly")
        return quotient


def mod_image(f, p, root):
    result = nmod_poly([], p)
    for coefficient in reversed(f):
        result = result * root + nmod_poly([int(x) % p for x in coefficient], p)
    return result


def first_stage(singular, directory):
    profile = build_profile("independent")
    require(
        list(map(int, profile.polynomials.domain.mod.to_list()[::-1])) == MODULUS,
        "the exact profile field agrees with the reconstruction field",
    )
    script = singular_input(profile, 6)
    script += """
list factors=factorize(sat/h);
poly product=1;
for(int k=1;k<=size(factors[1]);k++)
{
    product=product*factors[1][k]^factors[2][k];
    if(deg(factors[1][k])>0) { write("boundary.txt",string(factors[1][k])); }
}
if(product!=sat/h) { ERROR("incorrect boundary factorization"); }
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
    path = directory / "independent.sing"
    path.write_text(script)
    run = subprocess.run([singular, "-q", path.name], cwd=directory, capture_output=True, text=True)
    require(
        run.returncode == 0 and "?" not in run.stdout and not run.stderr,
        f"the exact angular resultants ran cleanly\n{run.stdout}{run.stderr}",
    )
    degree = len(MODULUS) - 1
    polys = tuple(integer_lift((directory / f"angular-{i}.txt").read_text(), degree) for i in (3, 4, 5))
    factors = tuple(
        zpolys(integer_lift(line, degree), degree)
        for line in (directory / "boundary.txt").read_text().splitlines()
    )
    return polys, factors


def check_specializations(inputs, resultants):
    prime = 113
    root = 100
    for data, other, result in zip([inputs[0]] * 2, inputs[1:], resultants):
        r = mod_image(result, prime, root)
        for q in (0, 1, 2, 17, 23):

            def specialize(poly):
                coefficients = [0] * (1 + max(h for _, h, _ in poly))
                for (a, h, i), coefficient in poly.items():
                    coefficients[h] = (
                        coefficients[h] + coefficient * pow(root, a, prime) * pow(q, i, prime)
                    ) % prime
                return coefficients

            require(
                r(q) == fixed_sylvester(specialize(data), specialize(other), prime),
                "a fresh fixed-size Sylvester specialization agrees",
            )


def scaled(poly, scale):
    degree = Polynomials.q_degree(poly)
    powers = [fmpz(1)]
    for _ in range(degree):
        powers.append(powers[-1] * scale)
    return tuple(fmpz_poly([p[i] * powers[degree - i] for i in range(p.degree() + 1)]) for p in poly)


def check_coprimality(resultants, factors, primes):
    prime, root = 113, 100
    require(
        prime not in primes and isprime(prime) and nmod_poly(MODULUS, prime)(root) == 0,
        "the independent verification prime admits the chosen profile root",
    )
    images = [mod_image(result, prime, root) for result in resultants]
    require(
        tuple(image.degree() for image in images) == tuple(Polynomials.q_degree(r) for r in resultants),
        "both initial scale resultant degrees survive",
    )
    gcd_mod = images[0].gcd(images[1])
    exponents = []
    for factor in factors:
        image = mod_image(factor, prime, root)
        require(image.degree() == Polynomials.q_degree(factor), "the boundary factor degree survives")
        exponent = 0
        while gcd_mod.degree() >= image.degree():
            quotient, remainder = divmod(gcd_mod, image)
            if remainder:
                break
            gcd_mod = quotient
            exponent += 1
        exponents.append(exponent)
    require(gcd_mod.degree() == 0, "the modular gcd is supported on the boundary")
    scale = lcm(*(int(f[0].leading_coefficient()) for f in factors))
    require(scale % prime, "the integer change of variable is a unit modulo the check prime")
    field = Polynomials(MODULUS)
    divisor = field.one
    for factor, exponent in zip(factors, exponents):
        n = field.q_degree(factor)
        leading = factor[0][n]
        require(
            all(not p[n] for p in factor[1:]),
            "each primitive boundary lift has rational leading coefficient",
        )
        monic = []
        for poly in scaled(factor, scale):
            quotients = [divmod(v, leading) for v in poly]
            require(all(not r for _, r in quotients), "the scaled boundary factor is integral")
            monic.append(fmpz_poly([q for q, _ in quotients]))
        divisor = field.multiply(divisor, field.power(tuple(monic), exponent))
    require(field.q_degree(divisor) == 916, "the common boundary divisor has degree 916")
    print(
        "boundary factor powers",
        sorted((Polynomials.q_degree(f), e) for f, e in zip(factors, exponents)),
        flush=True,
    )
    quotients = []
    for result in resultants:
        quotient = field.divide_monic(scaled(result, scale), divisor)
        projected = mod_image(quotient, prime, root)
        require(projected.degree() == field.q_degree(quotient), "the exact quotient degree survives")
        quotients.append(projected)
    require(quotients[0].gcd(quotients[1]).degree() == 0, "the two exact quotients are coprime modulo 113")
    print("exact stripped degrees", [p.degree() for p in quotients], flush=True)


def audit(singular, directory):
    inputs, factors = first_stage(singular, directory)
    degrees = tuple((max(q for _, _, q in p), max(h for _, h, _ in p)) for p in inputs)
    require(degrees == ((122, 8), (192, 14), (216, 14)), "the exact angular resultant degrees agree")
    resultants, primes = crt_resultants(inputs, MODULUS)
    print("scale resultant degrees", [Polynomials.q_degree(result) for result in resultants], flush=True)
    check_specializations(inputs, resultants)
    check_coprimality(resultants, factors, primes)
    print("Verified the exact exclusion of both independent-column triangular profiles.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--singular", default="Singular")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="saari-independent-") as directory:
        audit(args.singular, Path(directory))
