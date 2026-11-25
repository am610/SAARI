"""Exclude both 2:1 ties for a four-body mass vector with one repeated pair.

Compare the invariant on the partition containing the repeated pair
with the invariant on a mixed partition. Bracket the adjacent mass
on the tie and use the Newton coefficients to exclude every phase.
Power-scaled endpoint checks cover the noncompact mass-ratio limits.
"""

from fractions import Fraction
from itertools import product
from types import SimpleNamespace

from flint import acb, arb, ctx
from sympy.polys.rings import ring

from balanced_tie_exclusion import coefficient_model, coefficients_and_orders, dominance, enclose_model
from general_cycle_coefficients import symbolic_unequal_index_series
from matched_binary_cycles import BinaryCycleSeries
from near_equal_unequal_index import polynomial_numerator, rouche_separated, uniform_polynomials
from rectangle_pilot import require


def tie_value(adjacent, remote, unequal_fast, constants):
    """Normalized invariant difference with the correct strict monotonicity."""
    A, B = constants
    change = adjacent-1
    remote_factor = 1+change/(1+remote)
    unit_factor = 1+change/2
    relative_remote = adjacent/remote_factor.root(3)
    relative_unit = adjacent/unit_factor.root(3)
    scale = remote*(2/(1+remote)).root(3)
    remote_change, unit_change = relative_remote-1, relative_unit-1
    square_numerator = (remote_change*(2+remote_change)*scale**2
                        +(remote_change+unit_change+remote_change*unit_change)*scale
                        +unit_change*(2+unit_change))
    square_sum = 1+square_numerator/(scale**2+scale+1)
    first, second = remote**2+remote+1, remote*(remote+1)
    # The secant ratio is written close to one even at extreme remote masses.
    ratio = adjacent**3*(1+change*first/(first+second))/(remote_factor*unit_factor*square_sum)

    base_square = (scale**2+scale+1)/3
    base_product = (scale**2+4*scale+1)/6
    square_change = square_numerator/3
    product_change = (2*scale*remote_change+scale**2*remote_change+unit_change+2*scale*unit_change)/6
    cross = base_product+product_change
    if unequal_fast:
        xx, yy = base_square+square_change, base_square
        gap = (B-A)*scale+(A-3)*square_change+2*(B-A)*product_change
        target = 1+gap/(3*xx+2*A*cross+B*yy)
    else:
        xx, yy = base_square, base_square+square_change
        gap = (B-A)*scale+(3-B)*square_change+2*(B-A)*product_change
        target = 1-gap/(A*xx+2*B*cross+3*yy)
    return ratio-target


def parameters_on_tie(remote, unequal_fast, large, constants):
    left, right = (arb(1), arb("1.006")) if unequal_fast else (arb("0.994"), arb(1))
    if not tie_value(left, remote, unequal_fast, constants) < 0 or not tie_value(
            right, remote, unequal_fast, constants) > 0:
        return None

    lower, upper = left, right
    for _ in range(32):
        midpoint = (lower+upper)/2
        if tie_value(midpoint, remote, unequal_fast, constants) < 0:
            lower = midpoint
        else:
            upper = midpoint
    adjacent_lower = lower
    lower, upper = left, right
    for _ in range(32):
        midpoint = (lower+upper)/2
        if tie_value(midpoint, remote, unequal_fast, constants) > 0:
            upper = midpoint
        else:
            lower = midpoint
    adjacent = adjacent_lower.union(upper)

    fast_second, slow_adjacent = (adjacent, arb(1)) if unequal_fast else (arb(1), adjacent)
    eta = (slow_adjacent if large else remote)/(slow_adjacent+remote)
    scale = ((4*slow_adjacent if large else 4*(slow_adjacent+remote))/(1+fast_second)).root(3)
    return (eta.root(3) if large else eta), fast_second.sqrt(), scale


def endpoint_terms(polynomial, large, nonuniform):
    """Use eta or eta^(1/3) as a bounded variable and clear its powers."""
    terms = {}
    zero = polynomial.ring.domain.zero
    for (q, c, l, b, e), coefficient in polynomial.items():
        exponent = 3*e-b if large else e
        if nonuniform:
            exponent -= q+6*c if large else 2*c
        index = q, c, exponent, l, b
        terms[index] = terms.get(index, zero)+coefficient
    minimum = min(power for (q, c, power, l, b), value in terms.items() if value)
    return {(q, c, power-minimum, l, b): value
            for (q, c, power, l, b), value in terms.items() if value}


def prepare_models(polynomials, large, nonuniform, centers):
    terms, orders = zip(*(coefficients_and_orders(endpoint_terms(polynomial, large, nonuniform))
                          for polynomial in polynomials), strict=True)
    models = [coefficient_model(poly, valuations, centers)
              for poly, valuations in zip(terms, orders, strict=True)]
    return models, orders


class BinaryCycleBallSeries(BinaryCycleSeries):
    """Evaluate the same Newton recurrence on complex balls."""

    def reduce_laurent(self, value):
        return acb(value)

    def normalized_square(self, value):
        return value.contains(1)

    def off_diagonal(self, index):
        return acb(-arb(3)*index**2/2)


def higher_inertia_excluded(parameters, large, signs, q, center, order):
    """Test the next inertia constraints when the lower ones leave a candidate."""
    t, mass_root, scale = parameters
    eta = t**3 if large else t
    beta = scale/t if large else scale
    first_total = 1+mass_root**2
    second_total = beta**3*first_total/4
    pairs = ((acb(1), acb(mass_root**2)),
             (acb((1-eta)*second_total), acb(eta*second_total)))
    require(not q.contains(0), "The slow amplitude has nonzero magnitude")
    ring_ball = SimpleNamespace(one=acb(1), zero=acb(0), gens=(center, q, 1/q))
    inverse_totals = acb(1/first_total), acb(1/second_total)
    inverse_reduced = tuple(total/(first*second)
                            for (first, second), total in zip(pairs, (acb(first_total), acb(second_total)),
                                                             strict=True))
    center_reduced = acb(first_total*second_total/(first_total+second_total))
    cycle = BinaryCycleBallSeries(ring_ball, (), pairs, inverse_totals, inverse_reduced,
                                  center_reduced, acb(beta), acb(1/beta), acb(0, 1), acb(mass_root))
    values = cycle.constraints(signs, order)
    return any(not values[f"inertia {j}"].contains(0) for j in range(5, order+1))


def nonuniform_excluded(coefficients, parameters, signs, large=None):
    t, mass_root, scale = parameters
    imaginary = acb(0, 1)
    radius = acb(scale/arb(3).sqrt())
    if signs == (-1, 1):
        amplitude = imaginary*radius
    elif signs == (1, -1):
        amplitude = radius/acb(mass_root)
    else:
        mass = acb(mass_root)
        amplitude = imaginary*radius*((1-imaginary*mass**3)/(1+imaginary*mass**5)).sqrt()
    for q in (amplitude, -amplitude):
        third, fourth = [[sum(coefficient*q**power for (power, c), coefficient in equation.items() if c == j)
                          for j in (0, 1)] for equation in coefficients]
        if not (third[0]*fourth[1]-third[1]*fourth[0]).contains(0):
            continue
        if large is None or third[1].contains(0):
            return False
        center = -third[0]/third[1]
        if not center.imag.contains(0):
            continue
        center = acb(center.real)/(acb(t)**(6 if large else 2))
        if not higher_inertia_excluded(parameters, large, signs, q/acb(t) if large else q, center, 5):
            return False
    return True


def physical_binary_inertias(parameters, large):
    t, mass_root, scale = parameters
    eta = t**3 if large else t
    beta = scale/t if large else scale
    first_total = 1+mass_root**2
    second_total = beta**3*first_total/4
    fixed = mass_root**2/first_total+second_total*eta*(1-eta)*beta**2
    center_mass = first_total*second_total/(first_total+second_total)
    return fixed, center_mass


def uniform_compact(coefficients, parameters, large):
    fourth, fifth = [[polynomial[q, 0] for q in range(degree+1)]
                     for polynomial, degree in zip(coefficients[:2], (6, 8), strict=True)]
    third = coefficients[2]
    fixed, center_mass = physical_binary_inertias(parameters, large)

    def outside_real_inertia(origin, width):
        q = acb(arb(origin.real, width), arb(origin.imag, width))
        constant, linear = [sum(value*q**power for (power, c), value in third.items() if c == j)
                            for j in (0, 1)]
        if linear.contains(0):
            return False
        center = -constant/linear
        if not center.imag.contains(0) or fixed+center_mass*center.real < 0:
            return True
        return (width < abs(origin)*arb("0.001") and
                higher_inertia_excluded(parameters, large, (1, 1), q, acb(center.real), 6))

    scales = (arb("0.00001"), arb("0.0001"), arb("0.001"), arb("0.01"),
              arb("0.1"), 1, 2, 4, 8, *range(10, 241, 10))
    return (rouche_separated(fifth, fourth, scales, outside_real_inertia)
            or rouche_separated(fourth, fifth, scales, outside_real_inertia))


def is_near_equal(parameters, large):
    t, mass_root, scale = parameters
    eta = t**3 if large else t
    beta = scale/t if large else scale
    second_total = beta**3*(1+mass_root**2)/4
    masses = (arb(1), mass_root**2, eta*second_total, (1-eta)*second_total)
    lower = min(value.lower() for value in masses)
    upper = max(value.upper() for value in masses)
    return lower > 0 and upper/lower < arb("1.0063")


def uniform_endpoint(coefficients, orders, large, endpoint):
    lower_constant, upper_constant = (arb(1)/4, arb(10)) if large else (arb(3)/10, arb(6))
    lower_denominator = 16 if large else 24
    upper_denominator = 8 if large else 24
    fourth, fifth = coefficients
    fourth_orders, fifth_orders = orders
    return (dominance(fourth, fourth_orders, 3, 31, lower_constant, endpoint, lower_denominator)
            and dominance(fourth, fourth_orders, 3, -31, upper_constant, endpoint, upper_denominator)
            and dominance(fifth, fifth_orders, 0, 31, lower_constant, endpoint, lower_denominator)
            and dominance(fifth, fifth_orders, 8, -31, upper_constant, endpoint, upper_denominator))


def verify_endpoints(polynomials, signs):
    uniform = signs == (1, 1)
    centers = arb("1.0015"), arb("1.259")
    partitions = [
        [arb(center+(2*j+1-4)*width/4, width/4) for j in range(4)]
        for center, width in zip(centers, (arb("0.0015"), arb("0.004")), strict=True)
    ]
    for large in (False, True):
        endpoint = arb("0.01" if large else "0.003")
        interval = arb(endpoint/2, endpoint/2)
        models, orders = prepare_models(polynomials[:2], large, not uniform, centers)
        for mass_root, scale in product(*partitions):
            parameters = interval, mass_root, scale
            coefficients = [enclose_model(model, {key: 0 for key in order} if uniform else order,
                                           centers, parameters)
                            for model, order in zip(models, orders, strict=True)]
            excluded = (uniform_endpoint(coefficients, orders, large, endpoint) if uniform
                        else nonuniform_excluded(coefficients, parameters, signs))
            require(excluded, f"Repeated mass endpoint failed for {signs}, large={large}")


def verify_compact(polynomials, signs, constants):
    uniform = signs == (1, 1)
    centers = [(arb("1.0015"), arb("1.42")), (arb("1.0015"), arb("1.259"))]
    prepared = [prepare_models(polynomials, large, not uniform, centers[large]) for large in (False, True)]
    for unequal_fast in (True, False):
        intervals = [(Fraction(2)**j, Fraction(2)**(j+1), 0, j >= 0) for j in range(19, -10, -1)]
        checked = 0
        while intervals:
            lower, upper, depth, large = intervals.pop()
            remote = arb(str(lower)).union(arb(str(upper)))
            parameters = parameters_on_tie(remote, unequal_fast, large, constants)
            excluded = False
            if parameters is not None:
                if is_near_equal(parameters, large):
                    excluded = True
                else:
                    models, orders = prepared[large]
                    coefficients = [enclose_model(model, order, centers[large], parameters)
                                    for model, order in zip(models, orders, strict=True)]
                    excluded = (uniform_compact(coefficients, parameters, large) if uniform
                                else nonuniform_excluded(coefficients, parameters, signs, large))
            if excluded:
                checked += 1
            else:
                require(depth < 38, f"Unresolved repeated tie {signs}, {unequal_fast}, {(lower, upper)}")
                midpoint = (lower+upper)/2
                intervals.extend(((midpoint, upper, depth+1, large), (lower, midpoint, depth+1, large)))
        print(f"Excluded signs {signs} on {checked} boxes with unequal faster pair={unequal_fast}.",
              flush=True)


def verify_single_repeated_tie_exclusion(sign_patterns=((1, 1), (-1, 1), (1, -1), (-1, -1))):
    series = symbolic_unequal_index_series()
    polynomial_ring, *_ = ring("q C l b e", series.ring.domain)
    with ctx.workprec(256):
        cube_root_two = arb(2).root(3)
        constants = 5*cube_root_two/2, 2*cube_root_two**2
        for signs in sign_patterns:
            uniform = signs == (1, 1)
            equations = series.constraints(signs, 5 if uniform else 4)
            if uniform:
                polynomials = uniform_polynomials([equations[f"inertia {j}"] for j in (3, 4, 5)],
                                                  polynomial_ring)
                polynomials.append(polynomial_numerator(equations["inertia 3"], polynomial_ring))
            else:
                polynomials = [polynomial_numerator(equations[f"inertia {j}"], polynomial_ring)
                               for j in (3, 4)]
            affine = polynomials[2:] if uniform else polynomials
            require(all(polynomial.degree(polynomial_ring.gens[1]) == 1 for polynomial in affine),
                    "The center equations used by the verifier are affine")
            verify_endpoints(polynomials, signs)
            verify_compact(polynomials, signs, constants)


if __name__ == "__main__":
    verify_single_repeated_tie_exclusion()
