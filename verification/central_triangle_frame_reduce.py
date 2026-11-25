"""Reduce the saved order-ten real-frame equations, using exact FLINT arithmetic.

Run with requirements-audit.txt installed. Export a saturated reduced system
or a resultant calculation for the main chart (Y != 0 and b != 0). The three
remaining charts can be excluded by exact resultant and interval checks.
"""

import argparse
from functools import lru_cache
from math import gcd, lcm
from pathlib import Path

from flint import fmpq, fmpq_mpoly, fmpq_mpoly_ctx
from sympy import isprime


FRAME_PATH = Path(__file__).resolve().parent / "audit/central_triangle_frame_mass_order_ten_exact.sing"
ORDERS = (2, 4, 5, 6, 7, 8, 9, 10)
FRAME = fmpq_mpoly_ctx.get(("X", "Y", "b", "c", "w", "m", "h"))
REDUCED = fmpq_mpoly_ctx.get(("X", "u", "m", "h"))
X, u, m, h = REDUCED.gens()
RADICAL = h**2 - 3
k = h + 3*m
a = 3*m*k
POSITIVE_FACTORS = (m, m+3, k)


def frame_equations(path=FRAME_PATH):
    source = path.read_text()
    equations = source.split("ideal I=", 1)[1].split(";", 1)[0].split(",")
    return dict(zip(ORDERS, (fmpq_mpoly(eq.strip(), FRAME) for eq in equations), strict=True))


def reduced(polynomial):
    return polynomial % RADICAL


def primitive(polynomial):
    values = polynomial.coeffs()
    numerator = gcd(*(int(value.numerator) for value in values))
    denominator = lcm(*(int(value.denominator) for value in values))
    return polynomial*fmpq(denominator, numerator) if numerator else polynomial


def divide_exact(polynomial, divisor):
    """Divide over Q(h) by multiplying by the h-conjugate first."""
    conjugate = REDUCED.from_dict({powers: (-1)**powers[-1]*value for powers, value in divisor.terms()})
    quotient, remainder = divmod(reduced(polynomial*conjugate), reduced(divisor*conjugate))
    return quotient if not remainder else None


def strip_factors(polynomial, factors):
    for factor in factors:
        while polynomial:
            quotient = divide_exact(polynomial, factor)
            if quotient is None:
                break
            polynomial = quotient
    return polynomial


def cancel_factors(numerator, denominator, factors):
    for factor in factors:
        while (new_denominator := divide_exact(denominator, factor)) is not None:
            new_numerator = divide_exact(numerator, factor)
            if new_numerator is None:
                break
            numerator, denominator = new_numerator, new_denominator
    return numerator, denominator


def coefficients(polynomial, variable):
    by_degree = [{} for _ in range(polynomial.degrees()[variable]+1)]
    for powers, value in polynomial.terms():
        degree = powers[variable]
        by_degree[degree][powers[:variable]+(0,)+powers[variable+1:]] = value
    return [REDUCED.from_dict(terms) for terms in by_degree]


def quadratic_resultant(quadratic, polynomial, variable):
    """Compute the resultant via the linear remainder of the second polynomial."""
    constant, linear, leading = coefficients(quadratic, variable)
    degree = polynomial.degrees()[variable]
    if degree == 0:
        return reduced(polynomial**2)
    term0, term1 = linear_remainder(quadratic, polynomial, variable)
    resultant = reduced(leading*term0**2-linear*term0*term1+constant*term1**2)
    for _ in range(degree-1):
        resultant = divide_exact(resultant, leading)
        if resultant is None:
            raise ArithmeticError("Resultant leading coefficient does not divide exactly")
    return resultant


def linear_remainder(quadratic, polynomial, variable):
    """Return Q,P with Q+P*x congruent to lc(quadratic)^(deg(polynomial)-1)*polynomial."""
    constant, linear, leading = coefficients(quadratic, variable)
    rest = coefficients(polynomial, variable)
    term0, term1 = rest[-2:]
    denominator = REDUCED.constant(1)
    for coefficient in reversed(rest[:-2]):
        denominator = reduced(denominator*leading)
        term0, term1 = (reduced(denominator*coefficient-constant*term1),
                        reduced(leading*term0-linear*term1))
    return term0, term1


def clear_denominators(terms, quantities):
    """Evaluate a sum of monomials in rational quantities with a common denominator."""
    terms = list(terms)
    if not terms:
        return REDUCED.constant(0), REDUCED.constant(1)
    denominator_powers = tuple(
        (max(0, -min(powers)), max(0, max(powers)))
        for powers in zip(*(powers for _, powers in terms), strict=True)
    )

    @lru_cache(maxsize=None)
    def power(index, side, exponent):
        return reduced(quantities[index][side]**exponent)

    denominator = REDUCED.constant(1)
    for index, (num, den) in enumerate(denominator_powers):
        denominator = reduced(denominator*power(index, 0, num)*power(index, 1, den))
    numerator = REDUCED.constant(0)
    for term, powers in terms:
        for index, (exponent, (num, den)) in enumerate(zip(powers, denominator_powers, strict=True)):
            term = reduced(term*power(index, 0, num+exponent)*power(index, 1, den-exponent))
        numerator += term
    return numerator, denominator


def substitute_terms(polynomial, chart, odd):
    """Divide by the chart's nonzero odd prefactor and collect its even powers."""
    for (ix, iy, ib, ic, iw, im, ih), coefficient in polynomial.terms():
        if chart == "main":
            # c=u*b/Y, w=v*b/Y. Divide odd orders by b.
            y_power, scale_power, u_power = iy-ic-iw, ib+ic+iw-odd, ic
        else:
            if ib or (chart == "axis" and iy):
                continue
            # b=0, w=v*c. For Y != 0 divide odd orders by Y*c.
            y_power, scale_power, u_power = iy-odd, ic+iw-odd, 0
        if y_power % 2 or scale_power % 2 or scale_power < 0:
            raise ValueError("A frame monomial violates the chart parity")
        term = REDUCED.from_dict({(ix, u_power, im, ih): coefficient})
        yield term, (y_power//2, scale_power//2, iw)


def check_low_orders(equations):
    expected_fourth = fmpq_mpoly(
        "3*m*(h+3*m)*(X^2+Y^2)+(m+3)*(18*X*m+2*h+9*(m+1))", FRAME
    )
    if equations[4] != expected_fourth:
        raise ValueError("The frame fourth derivative has changed")
    expected_second = fmpq_mpoly(
        "(3*m*(X^2+Y^2+1)+9)*(b^2+c^2)+3*m*w^2-m*(h+3*m)", FRAME
    )
    if equations[2] != expected_second:
        raise ValueError("The frame second derivative has changed")


def spin_ratio(equation, chart, squared_y):
    fifth = list(substitute_terms(equation, chart, 1))
    if any(scale or v not in (0, 1) for _, (_, scale, v) in fifth):
        raise ValueError("The frame fifth derivative has changed")
    pivot = sum((term for term, powers in fifth if powers == (0, 0, 1)), REDUCED.constant(0))
    if pivot != 72*m**2*(m+3) or any(y for _, (y, _, v) in fifth if v):
        raise ValueError("The frame fifth derivative has an unexpected pivot")
    numerator, denominator = clear_denominators(
        ((term, (y,)) for term, (y, _, v) in fifth if not v), (squared_y,)
    )
    return cancel_factors(-numerator, denominator*pivot, POSITIVE_FACTORS)


def build_chart(equations, chart):
    """Return equations and factors known nonzero on the specified physical chart."""
    check_low_orders(equations)
    one = REDUCED.constant(1)
    zero = REDUCED.constant(0)
    fourth_at_zero = zero_y_coefficients(equations[4])[(0, 0, 0)]
    t, t_den = (-fourth_at_zero, a) if chart != "axis" else (zero, one)
    # On the fourth-order equation, 3*m*(X^2+Y^2+1)+9 = speed/k > 0.
    speed = (m+3)*(h-9-18*X*m)

    if chart != "axis":
        v, v_den = spin_ratio(equations[5], chart, (t, t_den))
    else:
        v, v_den = u, one
        if list(substitute_terms(equations[5], chart, 0)):
            raise ValueError("The axis fifth derivative must vanish")

    # The second derivative fixes the scale b^2 or c^2. Its coefficient is
    # E*(1+u^2/Y^2)+3*m*v^2/Y^2 in the main chart and E+3*m*v^2 otherwise.
    if chart == "main":
        scale_num = reduced(m*k*t*k*v_den**2)
        scale_den = reduced((t+t_den*u**2)*speed*v_den**2+3*m*v**2*t_den*k)
    else:
        scale_num = reduced(m*k*k*v_den**2)
        scale_den = reduced(speed*v_den**2+3*m*v**2*k)
    scale_num, scale_den = cancel_factors(scale_num, scale_den, POSITIVE_FACTORS)

    result = {4: fourth_at_zero} if chart == "axis" else {}
    quantities = ((t, t_den), (scale_num, scale_den), (v, v_den))
    factors = (*POSITIVE_FACTORS, scale_den)
    if chart == "main":
        factors += (t,)
    for order in (6, 7, 8, 9, 10):
        odd = 0 if chart == "axis" else order % 2
        numerator, _ = clear_denominators(substitute_terms(equations[order], chart, odd), quantities)
        if chart == "axis" and order % 2 and numerator:
            raise ValueError("An odd axis equation must vanish")
        if numerator:
            result[order] = primitive(strip_factors(numerator, factors))
    return result, factors


def main_resultants(equations, chart_equations):
    t = -zero_y_coefficients(equations[4])[(0, 0, 0)]
    spin, _ = spin_ratio(equations[5], "main", (t, a))
    spin0, spin1 = coefficients(spin, 1)
    # On a physical point a,t>0. To remove a*spin0^2+t*spin1^2 from
    # the resultants, certify that spin0 and spin1 cannot vanish together.
    pivot_mass = m-h/3
    mass_resultant = strip_factors(quadratic_resultant(spin1, spin0, 0), (*POSITIVE_FACTORS, pivot_mass))
    if not mass_resultant or any(ix or iu or coefficient <= 0
                                for (ix, iu, _, _), coefficient in mass_resultant.terms()):
        raise ArithmeticError("The spin pivots were not certified at all generic positive masses")
    special_mass = (X, u, h/3, h)
    constant, linear = coefficients(reduced(spin1.compose(*special_mass)), 0)
    spin0_at_mass = coefficients(reduced(spin0.compose(*special_mass)), 0)
    degree = len(spin0_at_mass)-1
    value = reduced(sum(coefficient*(-constant)**i*linear**(degree-i)
                        for i, coefficient in enumerate(spin0_at_mass)))
    if not linear or not value:
        raise ArithmeticError("The spin pivots were not certified at m=h/3")

    common_factor = strip_factors(reduced(a*spin0**2+t*spin1**2), POSITIVE_FACTORS)
    resultants = {}
    for order in (7, 8, 9, 10):
        resultant = quadratic_resultant(chart_equations[6], chart_equations[order], 1)
        quotient = divide_exact(strip_factors(resultant, POSITIVE_FACTORS), common_factor)
        if quotient is None or not quotient:
            raise ArithmeticError("The expected common factor does not divide the resultant")
        resultants[order] = primitive(quotient)
    return resultants


def zero_y_coefficients(equation):
    by_velocity_degree = {}
    for (ix, iy, ib, ic, iw, im, ih), value in equation.terms():
        if not iy:
            by_velocity_degree.setdefault((ib, ic, iw), {})[(ix, 0, im, ih)] = value
    return {powers: REDUCED.from_dict(terms) for powers, terms in by_velocity_degree.items()}


def multiply_intervals(first, second):
    products = [x*y for x in first for y in second]
    return min(products), max(products)


def evaluate_interval(polynomial, bounds):
    powers = []
    for bound, degree in zip(bounds, polynomial.degrees(), strict=True):
        values = [(fmpq(1), fmpq(1))]
        for _ in range(degree):
            values.append(multiply_intervals(values[-1], bound))
        powers.append(values)
    lower = upper = fmpq(0)
    for exponents, coefficient in polynomial.terms():
        term = (coefficient, coefficient)
        for intervals, exponent in zip(powers, exponents, strict=True):
            term = multiply_intervals(term, intervals[exponent])
        lower += term[0]
        upper += term[1]
    return lower, upper


def check_zero_y_nonzero_b(equations):
    """Isolate the positive mass from orders four and five, then exclude it at order six."""
    import sympy as sp

    check_low_orders(equations)
    fourth = zero_y_coefficients(equations[4])[(0, 0, 0)]
    fifth = zero_y_coefficients(equations[5])
    if set(fifth) != {(1, 0, 0)}:
        raise ValueError("The fifth derivative at Y=0 must be divisible by b")
    fifth = fifth[(1, 0, 0)]
    resultant = strip_factors(quadratic_resultant(fourth, fifth, 0), POSITIVE_FACTORS)
    plain, radical = coefficients(resultant, 3)
    norm = plain**2-3*radical**2
    mass = sp.Symbol("m")
    if any(ix or iu or ih for ix, iu, _, ih in norm.monoms()):
        raise ArithmeticError("The norm must be a rational mass polynomial")
    univariate = sp.Poly.from_dict({(int(im),): sp.Rational(str(value))
                                   for (_, _, im, _), value in norm.terms()}, mass)
    intervals = univariate.intervals(inf=0, eps=sp.Rational(1, 10**12))
    if len(intervals) != 1 or intervals[0][0][0] <= 0:
        raise ArithmeticError("Unexpected positive mass intervals")
    mass_bounds = tuple(fmpq(str(value)) for value in intervals[0][0])
    radical_bounds = fmpq(1732050807568877, 10**15), fmpq(1732050807568878, 10**15)
    if not 0 < radical_bounds[0]**2 < 3 < radical_bounds[1]**2:
        raise ArithmeticError("The radical lies outside the claimed bounds")

    constant, linear = linear_remainder(fourth, fifth, 0)
    bounds = ((0, 0), (0, 0), mass_bounds, radical_bounds)
    pivot = evaluate_interval(linear, bounds)
    if pivot[0] <= 0 <= pivot[1]:
        raise ArithmeticError("The linear remainder pivot can vanish")
    x_bounds = multiply_intervals(evaluate_interval(-constant, bounds), (1/pivot[1], 1/pivot[0]))
    bounds = (x_bounds, *bounds[1:])

    sixth = zero_y_coefficients(equations[6])
    if set(sixth) != {(0, 0, 0), (2, 0, 0), (0, 2, 0), (0, 1, 1)} or sixth[(2, 0, 0)] != sixth[(0, 2, 0)]:
        raise ValueError("The sixth derivative at Y=0 has an unexpected quadratic form")
    # Multiply F6 by m*k and use F2 to replace its constant term.
    offset = sixth[(0, 0, 0)]
    radial = reduced(m*k*sixth[(2, 0, 0)]+(3*m*(X**2+1)+9)*offset)
    mixed = reduced(m*k*sixth[(0, 1, 1)])
    spin = 3*m*offset
    determinant = reduced(4*radial*spin-mixed**2)
    if any(evaluate_interval(p, bounds)[0] <= 0 for p in (radial, determinant)):
        raise ArithmeticError("The sixth-order quadratic form was not certified positive definite")
    return mass_bounds, x_bounds


def singular_input(equations, factors, chart, prime, method):
    variables = "X,u,m" if chart in ("main", "axis") else "X,m"
    if prime:
        for polynomial in (*equations.values(), *factors):
            coefficients = polynomial.coeffs()
            if any(coefficient.denominator % prime == 0 for coefficient in coefficients) or all(
                coefficient.numerator % prime == 0 for coefficient in coefficients
            ):
                raise ValueError("A generator or a saturation factor has bad reduction at the selected prime")
    generators = ",\n".join(str(eq) for eq in equations.values())
    product = "*".join(f"({factor})" for factor in factors)
    return f"""// Frame chart {chart}. Generators from orders {list(equations)}.
// m > 0, h = sqrt(3), and the denominators are nonzero on this chart.
ring r=({prime},h),({variables},z),dp;
minpoly=h^2-3;
short=0;
ideal I={generators},
z*({product})-1;
print("REDUCED_START");
ideal G={method}(I);
print("REDUCED_BASIS");
G;
print("REDUCED_COMPLETED");
quit;
"""


def resultant_input(frame, equations, factors, chart, prime, method):
    if chart == "main":
        resultants = main_resultants(frame, equations)
        return singular_input(resultants, (*POSITIVE_FACTORS, factors[-1]), "main-resultants", prime, method)
    if chart == "axis":
        mass = {}
        for order in (8, 10):
            eliminated_ratio = quadratic_resultant(equations[6], equations[order], 1)
            mass[order] = primitive(quadratic_resultant(
                equations[4], primitive(strip_factors(eliminated_ratio, POSITIVE_FACTORS)), 0
            ))
        return f"""ring r=(0,h),(m),dp;
minpoly=h^2-3;
poly R8={mass[8]};
poly R10={mass[10]};
poly G=gcd(R8,R10);
poly allowed=m*(m+3)*(3*m+h);
if (G!=0 && deg(gcd(G,allowed^deg(G)))==deg(G)) {{ print("EXCLUDED"); }}
else {{ print("UNRESOLVED"); }}
quit;
"""
    generators = ",\n".join(str(equations[order]) for order in (6, 7, 8))
    product = "*".join(f"({factor})" for factor in factors)
    return f"""ring r=(0,h),(X,m,z),dp;
minpoly=h^2-3;
ideal I={generators};
poly G=gcd(resultant(I[1],I[2],X),resultant(I[1],I[3],X));
poly allowed=m*(m+3)*(3*m+h)*(3*m-h);
ideal J=I,z*({product})-1;
if (G!=0 && deg(gcd(G,allowed^deg(G)))==deg(G)
    && reduce(poly(1),std(subst(J,m,h/3)))==0) {{ print("EXCLUDED"); }}
else {{ print("UNRESOLVED"); }}
quit;
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("chart", choices=("main", "b-zero", "axis", "y-zero"),
                        help="axis means b=Y=0, b-zero means b=0 and Y!=0, y-zero means Y=0 and b!=0")
    parser.add_argument("--prime", type=int, default=0)
    parser.add_argument("--method", choices=("std", "slimgb"), default="slimgb")
    parser.add_argument("--resultants", action="store_true", help="Eliminate one more variable before exporting")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    frame = frame_equations()
    if args.chart == "y-zero":
        mass, _ = check_zero_y_nonzero_b(frame)
        approximation = int(mass[0].numerator)/int(mass[0].denominator)
        print(f"EXCLUDED through order 6. Isolated mass near {approximation:.10f}")
        return
    if args.output is None:
        parser.error("--output is required for a Singular export")
    if args.prime and (args.prime <= 3 or not isprime(args.prime)
                       or pow(3, (args.prime-1)//2, args.prime) != args.prime-1):
        parser.error("--prime must be an inert prime greater than 3 in Q(sqrt(3))")
    if args.prime and args.resultants and args.chart != "main":
        parser.error("the b=0 resultant exclusion scripts use characteristic zero")
    equations, factors = build_chart(frame, args.chart)
    if args.resultants:
        script = resultant_input(frame, equations, factors, args.chart, args.prime, args.method)
    else:
        script = singular_input(equations, factors, args.chart, args.prime, args.method)
    args.output.write_text(script)
    for order, equation in equations.items():
        print(f"Order {order}: {len(equation)} terms, degrees {equation.degrees()}")


if __name__ == "__main__":
    main()
