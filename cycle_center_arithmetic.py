"""Verify the arithmetic obstruction at a single alternating crossing row.

Use the general 2:1 Newton coefficients through order three. Substitute the
forced amplitude q=i*beta/sqrt(3) and eliminate the real center from the
real and imaginary inertia equations. Split the resulting polynomial
over Q(sqrt(3)) and verify the factors used in the positivity argument.
"""

from functools import lru_cache

import sympy as sp
from sympy.polys.rings import ring

from general_cycle_coefficients import symbolic_unequal_index_series
from rectangle_pilot import require


def strip_supported_factors(value, factors):
    for factor in factors:
        while value:
            quotient, remainder = value.div(factor)
            if remainder:
                break
            value = quotient
    return value


def cleared_inertia_coefficients(inertia, fix_imaginary_amplitude=False):
    source_field = inertia.ring.domain
    field = sp.QQ.algebraic_field(sp.I, sp.sqrt(3)) if fix_imaginary_amplitude else source_field
    polynomials, mass, radius, fraction = ring("l b e", field)
    phase = field.from_sympy(sp.I/sp.sqrt(3)) if fix_imaginary_amplitude else field.one
    entries = []
    for (center, q, qi, l, li, b, bi, e, ei, fi, ai, ti), coefficient in inertia.items():
        amplitude_power = q-qi
        scalar = field.convert(coefficient, source_field)*phase**amplitude_power
        if fix_imaginary_amplitude:
            b += amplitude_power
            amplitude_power = 0
        entries.append((center, amplitude_power, l-li, b-bi, e-ei, fi, ai, ti, scalar))
    low_mass = min(entry[2] for entry in entries)
    low_mass -= low_mass % 2
    low_radius = min(entry[3] for entry in entries)
    low_fraction = min(entry[4] for entry in entries)
    denominators = tuple(max(entry[index] for entry in entries) for index in (5, 6, 7))
    equations = {}
    for center, amplitude, l, b, e, fi, ai, ti, scalar in entries:
        term = polynomials.ground_new(scalar)
        term *= mass**(l-low_mass)*radius**(b-low_radius)*fraction**(e-low_fraction)
        term *= ((1-fraction)**(denominators[0]-fi)
                 *(1+mass**2)**(denominators[1]-ai)
                 *(4+radius**3)**(denominators[2]-ti))
        key = (center, amplitude)
        equations[key] = equations.get(key, polynomials.zero)+term
    return equations


def cleared_center_equation():
    series = symbolic_unequal_index_series()
    third = series.constraints((-1, 1), 3)["inertia 3"]
    equations = cleared_inertia_coefficients(third, fix_imaginary_amplitude=True)
    require(set(equations) == {(0, 0), (1, 0)}, "Third-order inertia is affine in the center")
    constant, linear = equations[0, 0], equations[1, 0]
    polynomials = constant.ring
    field = polynomials.domain
    imaginary = field.from_sympy(sp.I)
    conjugate_root = field.from_sympy(sp.conjugate(field.to_sympy(field.unit)).expand(complex=True))

    @lru_cache(None)
    def conjugate_coefficient(terms):
        result = field.zero
        for entry in terms:
            result = result*conjugate_root+field.convert(entry)
        return result

    def conjugate(value):
        return polynomials({powers: conjugate_coefficient(tuple(coefficient.to_list()))
                            for powers, coefficient in value.items()})

    return (constant*conjugate(linear)-conjugate(constant)*linear).quo_ground(2*imaginary)


def verify_center_arithmetic():
    equation = cleared_center_equation()
    ring_x, x, beta, eta = ring("x beta eta", sp.QQ)
    ordinary, radical = ring_x.zero, ring_x.zero
    for (mass, radius, fraction), coefficient in equation.items():
        real_expression = sp.expand(equation.ring.domain.to_sympy(coefficient))
        ordinary_part = real_expression.coeff(sp.sqrt(3), 0)
        radical_part = real_expression.coeff(sp.sqrt(3), 1)
        require(ordinary_part.is_Rational and radical_part.is_Rational,
                "The real-center constraint lies in Q(sqrt(3))")
        if ordinary_part:
            require(mass % 2 == 1, "The rational coefficients have odd lambda powers")
            ordinary[(mass//2, radius, fraction)] = sp.QQ.convert(ordinary_part)
        if radical_part:
            require(mass % 2 == 0, "The sqrt(3) coefficients have even lambda powers")
            radical[(mass//2, radius, fraction)] = sp.QQ.convert(radical_part)

    nonzero = (x, beta, eta, 1-eta, 1+x, 4+beta**3)
    required = ((x**2-(2*eta-1))*(x**2+(2*eta-1))
                *(beta**5*(1+x)**2*eta*(eta-1)-8*x))
    quotient = strip_supported_factors(radical.exquo(required), nonzero)
    require(bool(quotient) and quotient.degree() == 0,
            "The radical part forces the squared fast ratio to match the slow imbalance")

    T = (1-x)*(1+x)*(x**2+1)
    sixth = (1-x)**2*(1+x)**4*(1+x**2)**3*(35*x**2-182*x+279)/480
    positive_expression = (x*T**2*(1+x)**4*beta**10 + sixth*beta**6
                           +80*x**2*(1+x)**2*T*beta**5
                           -2*x*T**2*beta**4+1536*x**3)
    for sign in (-1, 1):
        specialized = ordinary.compose(eta, (1+sign*x**2)/2)
        quotient = strip_supported_factors(specialized.exquo(positive_expression), nonzero+(1-x, 1+x**2))
        require(bool(quotient) and quotient.degree() == 0,
                "The rational part reduces to the stated positive expression")
    print("Verified the real-center arithmetic obstruction in the single alternating row.")


def verify_two_alternating_rows():
    series = symbolic_unequal_index_series()
    coefficients = cleared_inertia_coefficients(series.constraints((-1, -1), 3)["inertia 3"])
    polynomials = coefficients[0, 1].ring
    mass, radius, fraction = polynomials.gens
    imaginary = polynomials.ground_new(polynomials.domain.from_sympy(sp.I))
    numerator = -radius**2*(1-imaginary*mass**3)
    denominator = 3*(1+imaginary*mass**5)
    odd = numerator*coefficients[0, 1]+denominator*coefficients[0, -1]
    factors = (
        mass, radius, fraction, 1-fraction, fraction-sp.Rational(1, 2),
        mass+imaginary, mass-imaginary,
        mass**2+imaginary*mass-1, mass**4+imaginary*mass**3-mass**2-imaginary*mass+1,
        radius**5*(1+mass**2)**2*fraction*(fraction-1)-8*mass**2,
        4+radius**3,
    )
    remainder = strip_supported_factors(odd, factors)
    require(bool(remainder) and remainder.degree() == 0,
            "The odd amplitude coefficient is nonzero for all physical unequal slow masses")

    x, u = sp.symbols("x u", nonzero=True)
    norm = (x**2-x+1)*(x**4-x**3+x**2-x+1)
    require(sp.expand(norm-x**3*((x+1/x)**3-2*(x+1/x)**2+1)) == 0,
            "The rational square condition factors through the reciprocal quotient")
    cubic = u**3-2*u**2+1
    require(sp.factor((u-2)*cubic/(u-1)**4
                      -(1/(u-1)**3-2/(u-1)**2+1)) == 0,
            "The elliptic quotient has the stated Weierstrass equation")
    for prime in (3, 7):
        count = 1+sum((y*y-x_value**3-x_value**2+x_value) % prime == 0
                      for x_value in range(prime) for y in range(prime))
        require(count == 6, f"The rational torsion bound at prime {prime} is six")
    print("Verified the odd amplitude and rational square restriction for two alternating rows.")


if __name__ == "__main__":
    verify_center_arithmetic()
    verify_two_alternating_rows()
