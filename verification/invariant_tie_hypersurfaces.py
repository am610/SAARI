"""Verify the irreducible polynomial hypersurfaces of candidate J ties.

Use three real coordinates for two possible pair cuts at unit total
mass. Check the rational factorization and a smooth rational point
for each nontrivial tie polynomial. For two unequal-index candidates,
also locate a tie on the nontrivial factor at a triply repeated vector
whose faster pair has equal masses.
"""

from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly

from rectangle_pilot import require


def tie_polynomial(first_frequency, second_frequency):
    context = fmpq_mpoly_ctx.get(("x", "t", "u"))
    x, t, u = context.gens()
    c, d = first_frequency, second_frequency
    first_denominator, second_denominator = t**3+c, u**3+d
    total = first_denominator*second_denominator
    first_total = t**3*second_denominator
    second_total = u**3*first_denominator
    a, b, c_mass, d_mass = x, first_total-x, second_total-x, total-first_total-second_total+x
    first_a, first_b = a*b, c_mass*d_mass
    second_a, second_b = a*c_mass, b*d_mass
    first = (c*first_a+t*first_b)*(first_a+t*first_b)**2*first_denominator*d*u**3
    second = (d*second_a+u*second_b)*(second_a+u*second_b)**2*second_denominator*c*t**3
    polynomial = first-second
    supported = t*u*first_denominator*second_denominator
    if c == d:
        supported *= t-u
    while not (common := polynomial.gcd(supported)).is_constant():
        polynomial = polynomial//common
    return polynomial, (x, t, u)


def verify_invariant_tie_hypersurfaces():
    for kinds, smooth_point in (((1, 2), (3, -1, -2)), ((2, 2), (fmpq(-3, 2), 1, 1))):
        polynomial, variables = tie_polynomial(*kinds)
        _, factors = polynomial.factor()
        require(len(factors) == 1 and factors[0][1] == 1, f"The {kinds} tie is irreducible over Q")
        require(polynomial(*smooth_point) == 0
                and any(polynomial.derivative(variable)(*smooth_point) for variable in ("x", "t", "u")),
                f"The {kinds} tie has a smooth rational point")
        if kinds == (2, 2):
            _, t, _ = variables
            coefficients = (-576, 0, -80, 336, 60, 40, -60, 0, -5, 3)
            anchor = sum(coefficient*t**degree for degree, coefficient in enumerate(coefficients))
            restriction = polynomial.compose(t**3*(t**3+2)/2, t, t)
            require(bool(restriction) and restriction % anchor == 0,
                    "The nontrivial two-unequal-index tie meets the triply repeated slice")
            bracket = (fmpq(12603, 10000), fmpq(12605, 10000))
            equation = fmpq_poly(list(coefficients))
            require(bracket[0]**3 > 2 and bracket[1]**3 < 4
                    and equation(bracket[0]) < 0 < equation(bracket[1]),
                    "The anchor has four positive masses with one distinct slow mass")
        print(f"Verified absolute irreducibility for the {kinds} tie hypersurface.", flush=True)


if __name__ == "__main__":
    verify_invariant_tie_hypersurfaces()
