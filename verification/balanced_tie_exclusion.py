"""Exclude the last 2:1 pole arrangement for four distinct positive masses.

The balanced partition 14|23 must contain an orientation with 14 faster
and share its invariant with the lower 13|24 orientation. Use the balance
and invariant equations to enclose the mass parameters. Apply the exact
Newton coefficients on a compact interval and use scaled Rouché circles
or a rescaled affine-center determinant at the small-mass end.
"""

from fractions import Fraction
from math import comb

from flint import acb, acb_poly, arb, ctx
from sympy.polys.rings import ring

from general_cycle_coefficients import symbolic_unequal_index_series
from near_equal_unequal_index import polynomial_numerator, rouche_separated, uniform_polynomials
from rectangle_pilot import require


def balanced_root(x, mass_square):
    """Enclose the positive root in y for point parameters x and lambda squared."""
    y = x
    for _ in range(6):
        value = y*y*(1+x*mass_square*y)-x**3*(1+mass_square)
        y -= value/(2*y+3*x*mass_square*y*y)
    root = arb(y.mid(), "1e-45")
    lower, upper = root.lower(), root.upper()
    target = x**3*(1+mass_square)
    require(lower > 0 and lower*lower*(1+x*mass_square*lower) < target
            and upper*upper*(1+x*mass_square*upper) > target,
            "The monotone balance polynomial encloses a unique positive root")
    return root


def balanced_range(x, mass_square):
    # The positive root increases with x and decreases with lambda squared.
    return balanced_root(x.lower(), mass_square.upper()).union(
        balanced_root(x.upper(), mass_square.lower()))


def tie_value(x, mass_square, coefficient_a, coefficient_b):
    y = balanced_range(x, mass_square)
    radius_term = 1+mass_square*(y-x)/(1+x*mass_square)
    w = (x**3*y**2*radius_term).root(6)
    increment = w-1
    if not increment > 0:
        return arb("nan")
    relative_product_gap = ((x-1)*mass_square*(y-1)
                            /((1+mass_square)*(1+x*mass_square*y)))
    return ((coefficient_a+(w+1+1/w)**2)*increment-(coefficient_b-coefficient_a)
            +w*(2+coefficient_a+coefficient_b)*relative_product_gap
            /(increment*(1+(1-relative_product_gap).sqrt())))


def tie_parameters(mass_root, cube_root_two):
    """Enclose beta and sigma=x*y for every positive tie in a lambda interval."""
    mass_square = mass_root*mass_root
    coefficient_a, coefficient_b = 5*cube_root_two/2, 2*cube_root_two**2
    left, right = arb("1.0013"), arb("1.0032")
    for keep, sense in ((left, -1), (right, 1)):
        if not sense*tie_value(keep, mass_square, coefficient_a, coefficient_b) > 0:
            return None
    lower, upper = left, right
    for _ in range(16):
        midpoint = (lower+upper)/2
        if tie_value(midpoint, mass_square, coefficient_a, coefficient_b) < 0:
            lower = midpoint
        else:
            upper = midpoint
    x_lower = lower
    lower, upper = left, right
    for _ in range(16):
        midpoint = (lower+upper)/2
        if tie_value(midpoint, mass_square, coefficient_a, coefficient_b) > 0:
            upper = midpoint
        else:
            lower = midpoint
    x = x_lower.union(upper)
    y = balanced_range(x, mass_square)
    return mass_root, cube_root_two**2*x/y, x*y


def rescale_polynomial(polynomial, amplitude_scale=0, center_scale=0):
    """Substitute eta=sigma*lambda^2/(1+sigma*lambda^2) and clear powers."""
    degree = max(term[4] for term in polynomial)
    terms = {}
    zero = polynomial.ring.domain.zero
    for (q, c, l, b, e), coefficient in polynomial.items():
        for j in range(degree-e+1):
            index = q, c, l+2*(e+j)-amplitude_scale*q-center_scale*c, b, e+j
            terms[index] = terms.get(index, zero)+comb(degree-e, j)*coefficient
    minimum = min(l for (q, c, l, b, e), coefficient in terms.items() if coefficient)
    return {(q, c, l-minimum, b, e): coefficient
            for (q, c, l, b, e), coefficient in terms.items() if coefficient}


def coefficients_and_orders(polynomial):
    orders = {}
    terms = {}
    for (q, c, l, b, e), coefficient in polynomial.items():
        orders[q, c] = min(l, orders.get((q, c), l))
        real, imaginary = (coefficient.to_list()[::-1]+[0, 0])[:2]
        terms[q, c, l, b, e] = acb(arb(str(real)), arb(str(imaginary)))
    return terms, orders


def powers(value, degree):
    result = [acb(1)]
    for _ in range(degree):
        result.append(result[-1]*value)
    return result


def small_coefficients(terms, orders, parameters):
    tables = [powers(acb(value), max(key[axis] for key in terms))
              for axis, value in enumerate(parameters, start=2)]
    l_powers, beta_powers, fraction_powers = tables
    result = {key: acb(0) for key in orders}
    for (q, c, l, b, e), coefficient in terms.items():
        result[q, c] += coefficient*l_powers[l-orders[q, c]]*beta_powers[b]*fraction_powers[e]
    return result


def coefficient_model(terms, orders, centers):
    for axis, center in enumerate(centers, start=3):
        shifted = {}
        maximum = max(key[axis] for key in terms)
        factors = [[acb(comb(n, j)*center**(n-j)) for j in range(n+1)] for n in range(maximum+1)]
        for key, value in terms.items():
            for j, factor in enumerate(factors[key[axis]]):
                new_key = key[:axis]+(j,)+key[axis+1:]
                shifted[new_key] = shifted.get(new_key, acb(0))+factor*value
        terms = shifted
    coefficients = {}
    for (q, c, l, b, e), value in terms.items():
        coefficients.setdefault((q, c, b, e), {})[l-orders[q, c]] = value
    model = {}
    for key, values in coefficients.items():
        p = acb_poly([values.get(i, acb(0)) for i in range(max(values)+1)])
        model[key] = p, p.derivative()
    return model


def enclose_model(model, orders, centers, parameters):
    mass_root, beta, sigma = parameters
    beta_powers, fraction_powers = [powers(acb(value-center), max(key[axis] for key in model))
                                    for axis, (value, center) in
                                    enumerate(zip((beta, sigma), centers, strict=True), start=2)]
    midpoint, variation = acb(mass_root.mid()), acb(arb(0, mass_root.rad()))
    mass = acb(mass_root)
    result = {key: acb(0) for key in orders}
    for (q, c, b, e), (polynomial, derivative) in model.items():
        enclosure = polynomial(midpoint)+variation*derivative(mass)
        result[q, c] += enclosure*beta_powers[b]*fraction_powers[e]
    return {key: value*mass**orders[key] for key, value in result.items()}


def dominance(coefficients, orders, target, exponent, scale, endpoint, denominator=12):
    """Verify monomial dominance on a circle scaled by a parameter power."""
    total = arb(0)
    for (q, c), value in coefficients.items():
        require(c == 0, "The uniform coefficients are independent of the center")
        if q == target:
            continue
        gap = denominator*(orders[q, c]-orders[target, c])+exponent*(q-target)
        require(gap > 0, "The other terms have higher lambda valuation on the circle")
        total += abs(value).upper()*scale**(q-target)*endpoint.root(denominator)**gap
    return total < abs(coefficients[target, 0]).lower()


def uniform_small(coefficients, orders, endpoint):
    fourth, fifth = coefficients
    fourth_orders, fifth_orders = orders
    small, large = arb(7)/25, arb(12)
    return (dominance(fourth, fourth_orders, 3, 31, small, endpoint)
            and dominance(fourth, fourth_orders, 3, -31, large, endpoint)
            and dominance(fifth, fifth_orders, 0, 31, small, endpoint)
            and dominance(fifth, fifth_orders, 8, -31, large, endpoint))


def uniform_compact(coefficients):
    fourth, fifth = [[polynomial[q, 0] for q in range(degree+1)]
                     for polynomial, degree in zip(coefficients, (6, 8), strict=True)]
    scales = range(10, 241, 10)
    return rouche_separated(fifth, fourth, scales) or rouche_separated(fourth, fifth, scales)


def nonuniform_excluded(coefficients, parameters, signs):
    mass_root, beta, _ = parameters
    imaginary = acb(0, 1)
    radius = acb(beta/arb(3).sqrt())
    if signs == (-1, -1):
        mass = acb(mass_root)
        q = imaginary*radius*((1-imaginary*mass**3)/(1+imaginary*mass**5)).sqrt()
    else:
        q = imaginary*radius if signs[0] == -1 else radius
    for root in (q, -q):
        third, fourth = [[sum(value*root**power for (power, center), value in equation.items()
                              if center == degree) for degree in (0, 1)]
                         for equation in coefficients]
        if (third[0]*fourth[1]-third[1]*fourth[0]).contains(0):
            return False
    return True


def check_compact(models, orders, centers, signs, cube_root_two):
    intervals = [(Fraction(1, 20), Fraction(997, 1000), 0)]
    checked = 0
    while intervals:
        lower, upper, depth = intervals.pop()
        excluded = False
        if depth >= 10:
            parameters = tie_parameters(arb(str(lower)).union(arb(str(upper))), cube_root_two)
            if parameters is not None:
                coefficients = [enclose_model(model, valuations, centers, parameters)
                                for model, valuations in zip(models, orders, strict=True)]
                excluded = (uniform_compact(coefficients) if signs == (1, 1)
                            else nonuniform_excluded(coefficients, parameters, signs))
        if excluded:
            checked += 1
        else:
            require(depth < 24, f"Unresolved balanced mass box {signs}, {(lower, upper)}")
            midpoint = (lower+upper)/2
            intervals.extend(((midpoint, upper, depth+1), (lower, midpoint, depth+1)))
    return checked


def verify_balanced_tie_exclusion(sign_patterns=((1, 1), (-1, 1), (1, -1), (-1, -1))):
    series = symbolic_unequal_index_series()
    ring_q, *_ = ring("q C l b e", series.ring.domain)
    with ctx.workprec(256):
        cube_root_two = arb(2).root(3)
        centers = arb("1.586"), arb("1.00315")
        endpoint = arb(1)/20
        small_box = (arb(endpoint/2, endpoint/2), arb(centers[0], "0.002"), arb(centers[1], "0.00315"))
        for signs in sign_patterns:
            uniform = signs == (1, 1)
            equations = series.constraints(signs, 5 if uniform else 4)
            if uniform:
                polynomials = uniform_polynomials([equations[f"inertia {j}"] for j in (3, 4, 5)], ring_q)
                transformed = [rescale_polynomial(polynomial) for polynomial in polynomials]
            else:
                polynomials = [polynomial_numerator(equations[f"inertia {j}"], ring_q) for j in (3, 4)]
                require(all(polynomial.degree(ring_q.gens[1]) == 1 for polynomial in polynomials),
                        "The nonuniform third and fourth equations are affine in the center")
                transformed = [rescale_polynomial(polynomial, int(signs == (1, -1)), 4)
                               for polynomial in polynomials]

            terms, orders = zip(*(coefficients_and_orders(polynomial) for polynomial in transformed), strict=True)
            small = [small_coefficients(coefficients, valuations, small_box)
                     for coefficients, valuations in zip(terms, orders, strict=True)]
            if uniform:
                excluded = uniform_small(small, orders, endpoint)
            else:
                restored = [{key: value*acb(small_box[0])**valuations[key] for key, value in coefficients.items()}
                            for coefficients, valuations in zip(small, orders, strict=True)]
                excluded = nonuniform_excluded(restored, small_box, signs)
            require(excluded, f"The small-mass endpoint certificate failed for {signs}")
            models = [coefficient_model(coefficients, valuations, centers)
                      for coefficients, valuations in zip(terms, orders, strict=True)]
            checked = check_compact(models, orders, centers, signs, cube_root_two)
            print(f"Excluded balanced ties for signs {signs} at the endpoint and on {checked} compact boxes.",
                  flush=True)


if __name__ == "__main__":
    verify_balanced_tie_exclusion()
