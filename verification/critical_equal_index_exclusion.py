"""Exclude the critical equal-index binary cycles using exact mass projection.

Use the potential discriminant in the two internal mass odds. Invert or
exchange the odds to pass to symmetric variables. Project the singular
points, recover the only possible positive pair of odds, and enclose
every admissible critical root. The surviving signed roots require
negative real center inertia.
"""

import argparse
from itertools import product
import subprocess

from flint import acb, acb_poly, arb, ctx, fmpz_mpoly_ctx
import sympy as sp

from equal_index_fraction_finiteness import fraction_eliminants, odds_polynomials
from rectangle_pilot import require


def symmetric_mass_polynomial(eliminant):
    """Use U=(r+1/r)+(s+1/s), V=(r+1/r)*(s+1/s)."""
    _, degree, other_degree = eliminant.degrees()
    require(degree == other_degree and degree % 2 == 0,
            "The odds polynomial has an even degree in each parameter")
    d = degree//2
    terms = {(i, j): coefficient for (_, i, j), coefficient in eliminant.to_dict().items()}
    require(all(value == terms.get((degree-i, j)) == terms.get((i, degree-j))
                == terms.get((j, i)) for (i, j), value in terms.items()),
            "The discriminant is reciprocal in each ratio and symmetric")
    reciprocal_context = fmpz_mpoly_ctx.get(("R", "S"))
    R, S = reciprocal_context.gens()

    def reciprocal_powers(variable):
        values = [2+0*variable, variable]
        for _ in range(2, d+1):
            values.append(variable*values[-1]-values[-2])
        values[0] = 1+0*variable
        return values

    symmetric = sum(terms.get((d+i, d+j), 0)*left*right
                    for i, left in enumerate(reciprocal_powers(R))
                    for j, right in enumerate(reciprocal_powers(S)))
    context = fmpz_mpoly_ctx.get(("u", "v"))
    u, v = context.gens()
    sums = [2+0*u, u]
    for _ in range(2, d+1):
        sums.append(u*sums[-1]-v*sums[-2])
    return sum(coefficient*v**j*(1 if i == j else sums[i-j])
               for (i, j), coefficient in symmetric.to_dict().items() if i >= j)


def root_and_factor(polynomial):
    projection = polynomial.resultant(polynomial.derivative("u"), "v").gcd(
        polynomial.resultant(polynomial.derivative("v"), "v"))
    require(bool(projection) and not projection.is_constant(), "The singular points have a finite projection")
    u = sp.Symbol("u")
    candidates = []
    factors = projection.factor()[1]
    require(sorted((factor.degrees()[0], multiplicity) for factor, multiplicity in factors)
            == [(2, 3), (2, 3), (31, 2)], "The stated projection factors account for the full gcd")
    for factor, _ in factors:
        univariate = sp.Poly.from_dict({(int(i),): int(coefficient)
                                       for (i, _), coefficient in factor.to_dict().items()}, u)
        intervals = univariate.intervals(inf=4, eps=sp.Rational(1, 10**170))
        for (lower, upper), _ in intervals:
            candidates.append((arb(str(lower)).union(arb(str(upper))), univariate))
    require(len(candidates) == 1 and candidates[0][1].degree() == 31,
            "There is exactly one admissible projection root, on the degree-31 factor")
    return candidates[0]


def complementary_parameter(polynomial, minimum, u, executable):
    """Use the linear gcd in V over Q[U]/(minimum) to determine V."""
    minimum_source = str(minimum.as_expr()).replace("**", "^")
    source = f"""
ring coefficients=(0,u),(v),dp;
minpoly={minimum_source};
poly h={polynomial};
poly hu={polynomial.derivative("u")};
poly hv={polynomial.derivative("v")};
poly common=gcd(h,gcd(hu,hv));
if (deg(common)!=1) {{ print("Unexpected gcd degree"); quit; }}
common=common/leadcoef(common);
poly answer_field=-subst(common,v,0);
ring output=0,(u),dp;
poly answer=imap(coefficients,answer_field);
while (answer!=0)
{{
    print(string(deg(answer))+" "+string(leadcoef(answer)));
    answer=answer-lead(answer);
}}
print("Verified linear gcd");
quit;
"""
    result = subprocess.run([executable, "-q"], input=source, text=True, capture_output=True, check=True)
    lines = result.stdout.strip().splitlines()
    require(not result.stderr and lines and lines[-1] == "Verified linear gcd",
            f"The complementary mass parameter is determined by a linear gcd\n{result.stdout}{result.stderr}")
    terms = [line.split() for line in lines[:-1]]
    require(terms and all(0 <= int(power) < minimum.degree() for power, _ in terms),
            "The complementary parameter is represented in the exact number field")
    return sum(arb(coefficient)*u**int(power) for power, coefficient in terms)


def critical_fraction_pair(discriminant, executable):
    symmetric = symmetric_mass_polynomial(discriminant)
    u, factor = root_and_factor(symmetric)
    v = complementary_parameter(symmetric, factor, u, executable)
    difference_squared = u*u-4*v
    require(difference_squared > 0, "The reciprocal ratios are distinct real numbers")
    R, S = ((u+sign*difference_squared.sqrt())/2 for sign in (1, -1))
    require(R > 2 and S > 2, "The reciprocal ratios allow positive internal mass odds")
    return tuple(2/(value+(value*value-4).sqrt()) for value in (R, S))


def critical_center_excluded(potential, r, s):
    coefficients = [arb(0) for _ in range(potential.degrees()[0]+1)]
    for (power, i, j), value in potential.to_dict().items():
        coefficients[power] += int(value)*r**i*s**j
    p = acb_poly([acb(value) for value in coefficients])
    derivative = p.derivative()
    roots = derivative.roots(tol=1e-28)
    require(len(roots) == derivative.degree(), "All roots of the potential derivative are enclosed")
    retained = 0
    for enclosure in roots:
        if enclosure.imag.contains(0):
            matches = sum(root.overlaps(enclosure.conjugate()) for root in roots)
            require(matches == 1 and enclosure.overlaps(enclosure.conjugate()),
                    "Isolation and conjugation certify a real derivative root")
            continue
        if enclosure.imag < 0 or not p(enclosure).contains(0):
            continue
        t = enclosure
        first, second = acb(r)-acb(s)*t, acb(r)+t
        squares = (first, second, first-1-r, second-1-r)
        require(all(not square.contains(0) for square in squares), "All four crossing squares are nonzero")
        reciprocal = [1/square.sqrt() for square in squares]
        for signs in product((-1, 1), repeat=3):
            z, u, v, w = [value*sign for value, sign in zip(reciprocal, (1,)+signs, strict=True)]
            row, column = acb(r), acb(s)
            potential_sum = z+column*u+row*v+row*column*w
            row_critical = z**3+column*u**3-v**3-column*w**3
            column_critical = z**3-u**3+row*v**3-row*w**3
            if any(not value.contains(0) for value in (potential_sum, row_critical, column_critical)):
                continue
            retained += 1
            inverse_cube = z**3+column*u**3+row*v**3+row*column*w**3
            require(not inverse_cube.contains(0), "The critical inverse-cube sum is nonzero")
            a, b = acb(-1-r), -acb(1+s)*t
            base = (z+column*u-v-column*w)*acb(r/(1+r))/(a*inverse_cube)
            slope = -(z-u+row*v-row*w)*acb(s/(1+s))/(b*inverse_cube)
            require(not slope.imag.contains(0), "Reality determines the squared radius ratio")
            radius_ratio = -base.imag/slope.imag
            center = (base+slope*acb(radius_ratio)).real*15/7
            require(radius_ratio > 0 and arb("-0.904") < center < arb("-0.902"),
                    "The admissible real center lies in the stated negative interval")
    require(retained == 1, "Exactly one upper-half-plane signed root pattern survives the leading tests")


def verify_critical_equal_index_exclusion(executable):
    context = fmpz_mpoly_ctx.get(("t", "r", "s"))
    (_, discriminant), = fraction_eliminants(context, ("critical",))
    potential, *_ = odds_polynomials(context)
    with ctx.workprec(640):
        r, s = critical_fraction_pair(discriminant, executable)
        critical_center_excluded(potential, r, s)
        print(f"Excluded the critical equal-index case at odds {float(r):.10f}, {float(s):.10f}.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", default="Singular", help="path to the Singular executable")
    arguments = parser.parse_args()
    verify_critical_equal_index_exclusion(arguments.singular)
