"""Check two independent mass equations for the single alternating row.

At a 2:1 cycle with exactly one opposite-sign row, choose q=i*beta/sqrt(3).
Write the fast mass root as sqrt(3)*l, so the inertia equations have real
rational coefficients and imaginary coefficients in sqrt(3)*Q. Eliminate
the real center and check the exact multivariate polynomial GCD.
"""

from functools import lru_cache

from flint import fmpq, fmpq_mpoly_ctx
import sympy as sp

from general_cycle_coefficients import symbolic_unequal_index_series
from rectangle_pilot import require


def verify_single_alternating_dimension():
    series = symbolic_unequal_index_series()
    equations = series.constraints((-1, 1), 4)
    context = fmpq_mpoly_ctx.get(("l", "b", "e"))
    mass, radius, fraction = context.gens()
    zero = 0*mass
    root = sp.sqrt(3)
    field = sp.QQ.algebraic_field(sp.I, root)
    imaginary_phase = field.from_sympy(sp.I/root)
    mass_scale = field.from_sympy(root)

    @lru_cache(None)
    def separate_coefficient(terms):
        coefficient = field.to_sympy(field(list(terms)))
        real_part, imaginary_part = coefficient.as_real_imag()
        return fmpq(str(real_part)), fmpq(str(sp.expand(imaginary_part/root)))

    def clear_equation(value):
        terms = []
        for (c, q, qi, l, li, b, bi, e, ei, fi, ai, ti), coefficient in value.items():
            amplitude_power = q-qi
            scalar = field.convert(coefficient, series.ring.domain)
            scalar *= imaginary_phase**amplitude_power*mass_scale**(l-li)
            terms.append((c, l-li, b-bi+amplitude_power, e-ei, fi, ai, ti, scalar))
        lowest = tuple(min(term[index] for term in terms) for index in (1, 2, 3))
        highest = tuple(max(term[index] for term in terms) for index in (4, 5, 6))
        coefficients = [[zero, zero], [zero, zero]]
        for c, l, b, e, fi, ai, ti, scalar in terms:
            require(c in (0, 1), "The inertia equation is affine in the center")
            monomial = mass**(l-lowest[0])*radius**(b-lowest[1])*fraction**(e-lowest[2])
            monomial *= ((1-fraction)**(highest[0]-fi)
                         *(1+3*mass**2)**(highest[1]-ai)
                         *(4+radius**3)**(highest[2]-ti))
            for index, component in enumerate(separate_coefficient(tuple(scalar.to_list()))):
                coefficients[c][index] = coefficients[c][index]+component*monomial
        return coefficients

    third, center = clear_equation(equations["inertia 3"])
    fourth, fourth_center = clear_equation(equations["inertia 4"])
    supported = mass*radius*fraction*(1-fraction)*(1+3*mass**2)*(4+radius**3)

    def strip(polynomial):
        while polynomial:
            common = polynomial.gcd(supported)
            if common.is_constant():
                break
            polynomial = polynomial//common
        return polynomial

    compatibility = strip(center[1]*third[0]-center[0]*third[1])
    fourth_real = strip(center[1]*fourth[0]-fourth_center[0]*third[1])
    fourth_imaginary = strip(center[1]*fourth[1]-fourth_center[1]*third[1])
    require(bool(compatibility) and not compatibility.is_constant(),
            "Third-order inertia gives a nonconstant mass equation")
    require(compatibility.gcd(fourth_real).is_constant()
            and compatibility.gcd(fourth_imaginary).is_constant(),
            "The third- and fourth-order mass conditions have no common hypersurface")
    print("Verified codimension at least two for the single alternating row.", flush=True)


if __name__ == "__main__":
    verify_single_alternating_dimension()
