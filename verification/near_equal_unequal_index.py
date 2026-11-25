"""Certify the absence of 2:1 binary poles for mass spread at most 1.0063.

Build the exact inertia equations in the fast mass root, slow radius,
and slow mass fraction. Bound their coefficients on 256 parameter boxes
with Arb. For uniform signs, disjoint Rouché disks for the fifth equation
separate its roots from the fourth equation after the center is eliminated.
For the other signs, the resonance fixes the squared amplitude and the
inertia equations constrain the real center inertia.
"""

from itertools import product
from math import comb

from flint import acb, acb_poly, arb, ctx
from sympy.polys.rings import ring

from balanced_unequal_index import balanced_tie_anchor
from cycle_center_arithmetic import strip_supported_factors
from general_cycle_coefficients import symbolic_unequal_index_series
from rectangle_pilot import require


def polynomial_numerator(value, polynomials):
    """Clear the explicit inverse factors, which are nonzero on the domain."""
    q, center, mass, radius, fraction = polynomials.gens
    entries = [
        ((c, a-ai, l-li, b-bi, e-ei, fi, si, ti), coefficient)
        for (c, a, ai, l, li, b, bi, e, ei, fi, si, ti), coefficient in value.items()
    ]
    minima = tuple(min(powers) for powers in zip(*(powers[1:5] for powers, _ in entries)))
    maxima = tuple(max(powers) for powers in zip(*(powers[5:] for powers, _ in entries)))
    numerator = polynomials.zero
    for (c, a, l, b, e, fi, si, ti), coefficient in entries:
        term = polynomials.ground_new(coefficient)*center**c
        for generator, power, minimum in zip((q, mass, radius, fraction), (a, l, b, e), minima, strict=True):
            term *= generator**(power-minimum)
        for factor, power, maximum in zip((1-fraction, 1+mass**2, 4+radius**3),
                                          (fi, si, ti), maxima, strict=True):
            term *= factor**(maximum-power)
        numerator += term
    return numerator


def coefficients_in_center(numerator):
    coefficients = {}
    for (q, c, l, b, e), coefficient in numerator.items():
        term = numerator.ring({(q, 0, l, b, e): coefficient})
        coefficients[c] = coefficients.get(c, numerator.ring.zero)+term
    return coefficients


def uniform_polynomials(equations, polynomials):
    q, _, mass, radius, fraction = polynomials.gens
    supported = (q, mass, radius, fraction, 1-fraction, 1+mass**2,
                 4+radius**3, 1+mass**10)
    coefficients = [
        coefficients_in_center(strip_supported_factors(polynomial_numerator(equation, polynomials),
                                                       supported))
        for equation in equations
    ]
    third, fourth, fifth = coefficients
    require(set(third) == {0, 1}, "The uniform order-three equation is affine in the center")
    constant, linear = third[0], third[1]
    result = []
    for equation in (fourth, fifth):
        degree = max(equation)
        cleared = sum(coefficient*(-constant)**power*linear**(degree-power)
                      for power, coefficient in equation.items())
        result.append(strip_supported_factors(cleared, supported))
    require([polynomial.degree(q) for polynomial in result] == [6, 8],
            "The amplitude polynomials have degrees six and eight")
    return result


def shift_polynomial(polynomial, centers):
    """Translate the mass parameters so coefficients can be evaluated near zero."""
    coefficients = {}
    for powers, coefficient in polynomial.items():
        real, imaginary = (coefficient.to_list()[::-1]+[0, 0])[:2]
        coefficients[powers] = acb(arb(str(real)), arb(str(imaginary)))
    for axis, center in enumerate(centers, start=2):
        highest = max(key[axis] for key in coefficients)
        factors = [[acb(center**(k-j)*comb(k, j)) for j in range(k+1)]
                   for k in range(highest+1)]
        shifted = {}
        for key, coefficient in coefficients.items():
            for j, factor in enumerate(factors[key[axis]]):
                new_key = key[:axis]+(j,)+key[axis+1:]
                shifted[new_key] = shifted.get(new_key, acb(0))+coefficient*factor
        coefficients = shifted
    return coefficients


def enclose_coefficients(polynomial, parameters):
    powers = []
    for axis, parameter in enumerate(parameters, start=2):
        row = [arb(1)]
        for _ in range(max(key[axis] for key in polynomial)):
            row.append(row[-1]*parameter)
        powers.append(row)
    coefficients = {}
    alpha, beta, eta = powers
    for (q, c, l, b, e), coefficient in polynomial.items():
        coefficients[q, c] = coefficients.get((q, c), acb(0))+coefficient*acb(alpha[l]*beta[b]*eta[e])
    return coefficients


def translate_amplitude(coefficients, origin):
    return [sum(value*comb(power, order)*origin**(power-order)
                for power, value in enumerate(coefficients) if power >= order)
            for order in range(len(coefficients))]


def rouche_separated(tested, other, scales=range(10, 55), excluded_disk=None):
    """Enclose each root of one polynomial in a disk avoiding the other."""
    degree = len(tested)-1
    if tested[-1].contains(0):
        return False
    # Midpoint roots propose disk centers. All subsequent inequalities use balls.
    midpoint = acb_poly([coefficient.mid() for coefficient in tested])
    try:
        centers = midpoint.roots(tol=1e-13, maxprec=512)
    except ValueError:
        return False
    disks = []
    for approximation in centers:
        origin = approximation.mid()
        f, g = (translate_amplitude(coefficients, origin) for coefficients in (other, tested))
        for scale in scales:
            radius = (abs(origin)*scale/1000).mid()
            fifth_tail = sum(abs(coefficient)*radius**power
                             for power, coefficient in enumerate(g[2:], start=2))
            fourth_tail = sum(abs(coefficient)*radius**power
                              for power, coefficient in enumerate(f[1:], start=1))
            if (abs(g[1])*radius > abs(g[0])+fifth_tail
                    and (abs(f[0]) > fourth_tail or
                         (excluded_disk is not None and excluded_disk(origin, radius)))):
                disks.append((origin, radius))
                break
        else:
            return False
    return (len(disks) == degree and
            all(abs(first-second) > r+s for i, (first, r) in enumerate(disks)
                for second, s in disks[:i]))


def resonant_amplitude(parameters, signs):
    mass, radius, _ = parameters
    first, second = (int(sign < 0) for sign in signs)
    if first and second:
        q_squared = -acb(radius**2)*(1-acb(0, mass**3))/(3*(1+acb(0, mass**5)))
        return q_squared.sqrt()
    if first:
        return acb(0, radius/arb(3).sqrt())
    return acb(radius/(mass*arb(3).sqrt()))


def nonuniform_excluded(third, fourth, parameters, signs, physical_center=True):
    center_equation, other = (fourth, third) if signs == (-1, -1) else (third, fourth)
    amplitude = resonant_amplitude(parameters, signs)
    for q in (amplitude, -amplitude):
        constant, linear = [sum(value*q**a for (a, c), value in center_equation.items() if c == index)
                            for index in (0, 1)]
        if linear.contains(0):
            return False
        center = -constant/linear
        if physical_center and (not center.imag.contains(0) or center.real < 16):
            continue
        if not sum(value*q**a*center**c for (a, c), value in other.items()).contains(0):
            continue
        return False
    return True


def verify_near_equal_unequal_index(sign_patterns=((1, 1), (-1, 1), (1, -1), (-1, -1))):
    series = symbolic_unequal_index_series()
    polynomials, *_ = ring("q C l b e", series.ring.domain)
    with ctx.workprec(192):
        centers = (arb(1), arb(4).root(3), arb(1)/2)
        widths = (arb("0.0032"), arb("0.0034"), arb("0.0016"))
        intervals = [
            [arb((arb(2*j+1)/count-1)*width, width/count) for j in range(count)]
            for width, count in zip(widths, (8, 8, 4), strict=True)
        ]
        d, b, c = balanced_tie_anchor()
        anchor = (d.sqrt(), (4*(b+c)/(1+d)).root(3), c/(b+c))
        anchor_box = tuple(parameter-center for parameter, center in zip(anchor, centers, strict=True))
        for signs in sign_patterns:
            uniform = signs == (1, 1)
            equations = series.constraints(signs, 5 if uniform else 4)
            if uniform:
                checks = uniform_polynomials([equations[f"inertia {j}"] for j in (3, 4, 5)], polynomials)
            else:
                checks = [polynomial_numerator(equations[f"inertia {j}"], polynomials)
                          for j in (3, 4)]
                require(all(check.degree(polynomials.gens[1]) == 1 for check in checks),
                        "Both nonuniform inertia equations are affine in the center")
            shifted = [shift_polynomial(check, centers) for check in checks]
            if not uniform:
                third, fourth = [enclose_coefficients(check, anchor_box) for check in shifted]
                require(nonuniform_excluded(third, fourth, anchor, signs, physical_center=False),
                        f"No complex center can satisfy both equations at the anchor for {signs}")
                print(f"Excluded every complex amplitude and center at the anchor for {signs}.", flush=True)
            for box in product(*intervals):
                coefficients = [enclose_coefficients(check, box) for check in shifted]
                if uniform:
                    fourth, fifth = [[coefficient.get((j, 0), acb(0)) for j in range(degree+1)]
                                     for coefficient, degree in zip(coefficients, (6, 8), strict=True)]
                    excluded = rouche_separated(fifth, fourth)
                else:
                    parameters = tuple(center+offset for center, offset in zip(centers, box, strict=True))
                    excluded = nonuniform_excluded(*coefficients, parameters, signs)
                require(excluded, f"Cycle exclusion failed for {signs} on parameter box {box}")
            print(f"Excluded unequal-index cycles for signs {signs} on all 256 boxes.", flush=True)


if __name__ == "__main__":
    verify_near_equal_unequal_index()
