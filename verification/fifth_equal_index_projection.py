"""Project and isolate the remaining equal-index mass-fraction candidates.

Use the symmetric coordinates of the exact fifth-power resultant.
Interpolate two integer resultants from univariate specializations.
Their gcd has a single factor with roots above four. Descartes' rule
and complex ball root isolation leave one pair of internal mass odds.
"""

from itertools import product
from fractions import Fraction

from flint import acb, acb_poly, arb, ctx, fmpz, fmpz_mpoly_ctx, fmpz_poly

from critical_equal_index_exclusion import symmetric_mass_polynomial
from equal_index_fraction_finiteness import fraction_eliminants, odds_polynomials
from rectangle_pilot import require


def v_coefficients(polynomial):
    """Return the V coefficients as integer polynomials in U."""
    coefficients = [fmpz_poly() for _ in range(polynomial.degrees()[1]+1)]
    for (i, j), value in polynomial.to_dict().items():
        coefficients[j][i] = value
    return coefficients


def interpolate_integers(values):
    """Interpolate integer coefficients from values at consecutive integers."""
    polynomial = fmpz_poly()
    falling = fmpz_poly([1])
    factorial = 1
    for k in range(len(values)):
        if not any(values):
            break
        coefficient, remainder = divmod(values[0], factorial)
        require(not remainder, "Integer ordinary coefficients give integer falling-factorial coefficients")
        polynomial += falling*coefficient
        falling *= fmpz_poly([-k, 1])
        factorial *= k+1
        values = [second-first for first, second in zip(values, values[1:])]
    return polynomial


def singular_projection(polynomial):
    h, hu, hv = map(v_coefficients, (polynomial, polynomial.derivative("u"), polynomial.derivative("v")))
    require([len(row)-1 for row in (h, hu, hv)] == [38, 37, 37]
            and all(row[-1].degree() == 0 for row in (h, hu, hv)),
            "The leading degrees in V are constant on every U specialization")
    require(all(coefficient.degree()+j <= degree
                for row, degree in ((h, 38), (hu, 37), (hv, 37))
                for j, coefficient in enumerate(row) if coefficient),
            "The total degrees bound each resultant degree by 38 times 37")
    resultants = [[], []]
    for u in range(38*37+1):
        first = fmpz_poly([coefficient(u) for coefficient in h])
        for values, row in zip(resultants, (hu, hv), strict=True):
            second = fmpz_poly([coefficient(u) for coefficient in row])
            values.append(first.resultant(second))
    left, right = map(interpolate_integers, resultants)
    require(left.degree() == right.degree() == 853, "The specialized resultants have the stated degree")
    projection = left.gcd(right)
    require(projection.degree() == 747, "The projection gcd has degree 747")
    return projection


def large_projection_factor(projection):
    _, factors = projection.factor()
    require(sorted((factor.degree(), multiplicity) for factor, multiplicity in factors)
            == [(1, 2), (1, 13), (2, 4), (362, 2)],
            "The four stated irreducible factors account for the singular projection")
    expected = {1: (fmpz_poly([-1, 1]), fmpz_poly([4, 1])), 2: (fmpz_poly([-4, -2, 1]),)}
    for factor, _ in factors:
        if factor.degree() in expected:
            require(factor in expected[factor.degree()], "Every small projection factor has its stated form")
    return next(factor for factor, _ in factors if factor.degree() == 362)


def sign_variations(polynomial):
    signs = [coefficient > 0 for coefficient in polynomial if coefficient]
    return sum(first != second for first, second in zip(signs, signs[1:]))


def bounded_variations(polynomial, first, second):
    """Descartes variations for the open interval (first, second)."""
    degree = polynomial.degree()
    denominator = max(first.denominator, second.denominator)
    require(denominator % first.denominator == denominator % second.denominator == 0,
            "The dyadic interval endpoints have a common integer denominator")
    lower, upper = int(first*denominator), int(second*denominator)
    cleared = fmpz_poly([coefficient*fmpz(denominator)**(degree-i)
                         for i, coefficient in enumerate(polynomial)])
    shifted = cleared(fmpz_poly([lower, upper-lower]))
    x, x_plus_one = fmpz_poly([0, 1]), fmpz_poly([1, 1])
    transformed = fmpz_poly([shifted[degree]])
    power = x_plus_one
    for i in range(degree-1, -1, -1):
        transformed = x*transformed+shifted[i]*power
        power *= x_plus_one
    return sign_variations(transformed)


def isolated_sums(factor):
    intervals = ((Fraction(4), Fraction(9, 2)), (Fraction(9, 2), Fraction(5)))
    require(all(bounded_variations(factor, lower, upper) == 1 for lower, upper in intervals)
            and bounded_variations(factor, Fraction(5), Fraction(8)) == 0
            and sign_variations(factor(fmpz_poly([8, 1]))) == 0,
            "Exactly two projection roots exceed four")
    p = acb_poly([acb(arb(value)) for value in factor])
    for left, right in intervals:
        lower, upper = arb(str(left)), arb(str(right))
        left_value, right_value = p(acb(lower)).real, p(acb(upper)).real
        require(not left_value.contains(0) and not right_value.contains(0)
                and (left_value > 0) != (right_value > 0), "The isolated root is bracketed")
        for _ in range(340):
            midpoint = (lower+upper)/2
            value = p(acb(midpoint)).real
            require(not value.contains(0), "The bisection sign is certified")
            if (value > 0) == (left_value > 0):
                lower = midpoint
            else:
                upper = midpoint
        yield lower.union(upper)


def specialize(coefficients, u):
    return acb_poly([acb(sum(arb(value)*u**i for i, value in enumerate(coefficient)))
                     for coefficient in coefficients])


def positive_fraction_pairs(polynomial, factor):
    coefficients = list(map(v_coefficients, (polynomial, polynomial.derivative("u"), polynomial.derivative("v"))))
    pairs = []
    for u in isolated_sums(factor):
        h, hu, hv = [specialize(row, u) for row in coefficients]
        roots = hv.roots(tol=1e-25, maxprec=1024)
        require(len(roots) == hv.degree(), "Every root of H_V is enclosed")
        for root in roots:
            v = root.real
            if not root.imag.contains(0) or v < 2*(u-2) or v > u*u/4:
                continue
            if not h(root).contains(0) or not hu(root).contains(0):
                continue
            require(u*u-4*v > 0, "The candidate gives distinct reciprocal mass odds")
            gap = (u*u-4*v).sqrt()
            first, second = (u+gap)/2, (u-gap)/2
            require(first > 2 and second > 2, "The recovered odds lie in the positive chart")
            pairs.append(tuple(2/(value+(value*value-4).sqrt()) for value in (first, second)))
    require(len(pairs) == 1, "Exactly one internal mass-odds pair survives up to exchange")
    return pairs[0]


def signed_leading_reciprocals(r, s, t):
    first, second = acb(r)-acb(s)*t, acb(r)+t
    squares = (first, second, first-1-r, second-1-r)
    require(all(not square.contains(0) for square in squares), "The four leading crossing squares are nonzero")
    reciprocals = [1/square.sqrt() for square in squares]
    row, column = acb(r), acb(s)
    for tail in product((-1, 1), repeat=3):
        signed = tuple(value*sign for value, sign in zip(reciprocals, (1,)+tail, strict=True))
        z, u, v, w = signed
        if (z+column*u+row*v+row*column*w).contains(0) and (z**5-u**5-v**5+w**5).contains(0):
            yield signed


def signed_pole(potential, fifth, r, s):
    def specialize_odds(polynomial):
        values = [arb(0) for _ in range(polynomial.degrees()[0]+1)]
        for (power, i, j), coefficient in polynomial.to_dict().items():
            values[power] += arb(coefficient)*r**i*s**j
        return acb_poly([acb(value) for value in values])

    p, q = map(specialize_odds, (potential, fifth))
    roots = p.roots(tol=1e-42)
    require(len(roots) == p.degree() and all(not t.imag.contains(0) for t in roots),
            "All potential roots are enclosed and nonreal at this fraction pair")
    candidates = []
    for t in roots:
        if t.imag < 0 or not q(t).contains(0):
            continue
        candidates.extend((t, signed) for signed in signed_leading_reciprocals(r, s, t))
    require(len(candidates) == 1, "One signed pole survives the leading tests up to conjugation and sign")
    return candidates[0]


def verify_fifth_equal_index_projection():
    context = fmpz_mpoly_ctx.get(("t", "r", "s"))
    (_, resultant), = fraction_eliminants(context, ("fifth",))
    polynomial = symmetric_mass_polynomial(resultant)
    factor = large_projection_factor(singular_projection(polynomial))
    print("Verified the degree-362 irrational projection condition.", flush=True)
    potential, fifth, *_ = odds_polynomials(context)
    with ctx.workprec(1024):
        r, s = positive_fraction_pairs(polynomial, factor)
        t, signed = signed_pole(potential, fifth, r, s)
        print(f"One fifth-power fraction pair remains at odds {float(r):.10f}, {float(s):.10f}.", flush=True)
    return r, s, t, signed


if __name__ == "__main__":
    verify_fifth_equal_index_projection()
