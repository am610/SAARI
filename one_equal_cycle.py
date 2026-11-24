"""Verify equal-index cycle exclusions when one bounded pair has equal masses.

The two normalized square columns are (1-r*t, -1-r*t) and
(1+(1-r)*t, -1+(1-r)*t). For the critical branch, a signed reciprocal
sum with zero derivative forces a repeated root of its norm. For the
fifth-power branch, eliminate the two reciprocal products after using
the same choices of signs in the potential and fifth-power equations.
All root counts and interval endpoints are exact.
"""

import sympy as sp

from rectangle_pilot import require


def numerator(expression):
    return sp.cancel(expression).as_numer_denom()[0]


def reciprocal_sum_norm(squares, weights):
    """Clear denominators from the product of the eight signed sums."""
    product = sp.prod(squares)
    terms = [weight**2*sp.prod(squares[:index]+squares[index+1:])
             for index, weight in enumerate(weights)]
    symmetric = 2*sum(term**2 for term in terms)-sum(terms)**2
    return sp.expand(symmetric**2-64*product**3*sp.prod(weight**2 for weight in weights))


def verify_one_equal_cycle():
    r, t, T = sp.symbols("r t T")
    s = 1-r
    field = sp.QQ.frac_field(r)
    norm = reciprocal_sum_norm((1-r*t, 1+s*t, -1-r*t, -1+s*t), (s, r, s, r))
    terms = sp.Poly(norm, t, r).terms()
    require(all(exponent % 2 == 0 for (exponent, _), _ in terms),
            "The signed sum norm is even in the leading ratio")
    potential = sp.Poly.from_dict({(exponent//2, j): value for (exponent, j), value in terms},
                                  (T, r)).as_expr()
    discriminant = sp.discriminant(potential, T)
    require(sp.Poly(potential, T).degree() == 5 and discriminant != 0,
            "The generic norm polynomial has degree five and is square-free")
    leading = sp.Poly(potential, T).LC()
    allowed = sp.Poly(r*(2*r-1)*(r-1), r)
    for factor, _ in sp.factor_list(sp.Poly(leading*discriminant, r))[1]:
        require(not allowed.rem(factor) or factor.count_roots(0, 1) == 0,
                "The critical norm has no interior multiple root or degree drop except one half")

    h = s/r
    a, b = r**2*T-1, s**2*T-1
    f, g = 1/a, 1/b
    x, y = -2*r*f, 2*s*g
    shift = (h**2*x-y)/2
    linear = sp.factor(T*(h*f*x+h**2*g*y))
    constant = sp.factor(h*f*(T*x**2-f)+g*(T*y**2-g)+T*g*y*shift)
    require(sp.cancel(linear-2*T*s*(2*r-1)*(r*s*T-1)*(r*s*T+1)/(r**2*a**2*b**2)) == 0
            and sp.cancel(constant.subs(T, -1/(r*s))+(2*r-1)**2*(r**2-r+1)/r) == 0,
            "The only nonpositive exceptional denominator contradicts the linear equation")
    fourth = numerator(T*constant**2-f*linear**2)
    fifth = numerator(T*(shift*linear-h**2*constant)**2-g*linear**2)
    # The only factors removed in T correspond to t=0 or a zero crossing square.
    forbidden = T*a*b
    equations = []
    for expression in (fourth, fifth):
        kept = []
        for factor, multiplicity in sp.factor_list(expression, T, r)[1]:
            polynomial = sp.Poly(factor, T, domain=field)
            if polynomial.degree() == 0:
                mass_factor = sp.Poly(factor, r)
                require(not allowed.rem(mass_factor) or mass_factor.count_roots(0, 1) == 0,
                        "Discarded mass factors have no admissible zeros")
            elif sp.Poly(forbidden, T, domain=field).rem(polynomial):
                kept.append(factor**multiplicity)
        equations.append(sp.prod(kept))
    resultant = sp.Poly(sp.resultant(*equations, T), r)
    require(not resultant.is_zero, "The shared fifth-power and potential equations have finite projection")
    interior = []
    candidate_polynomial = None
    for factor, _ in sp.factor_list(resultant)[1]:
        for (lo, hi), _ in factor.intervals(inf=0, sup=1, eps=sp.Rational(1, 10**7)):
            if lo == hi and lo in (0, sp.Rational(1, 2), 1):
                continue
            interior.append((factor.degree(), lo, hi))
            require(candidate_polynomial is None or candidate_polynomial == factor,
                    "Both interior fractions belong to the same algebraic factor")
            candidate_polynomial = factor
    interior.sort()
    require(len(interior) == 2 and all(degree == 30 for degree, _, _ in interior),
            "One degree-30 factor gives the two reciprocal exceptional ratios")
    left, right = interior
    require(sp.Rational(3187, 10000) < left[1] <= left[2] < sp.Rational(3188, 10000)
            and sp.Rational(6812, 10000) < right[1] <= right[2] < sp.Rational(6813, 10000),
            "The two mass fractions are isolated in the specified intervals")
    print("Equal-index cycles with one equal pair require a mass fraction in (0.3187, 0.3188) or (0.6812, 0.6813).")
    return candidate_polynomial, equations, T


if __name__ == "__main__":
    verify_one_equal_cycle()
