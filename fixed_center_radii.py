"""Verify the pole balances for two fixed center-of-mass radii.

Use symbolic positive masses and radii to check the inertia and crossing-edge
formulas, the first force corrections, and the final polynomial elimination.
"""

from sympy import Poly, Rational, cancel, diff, expand, gcdex, symbols

from rectangle_pilot import require


def verify_pole_geometry():
    m1, m2, m3, m4, a, b, inertia = symbols("m1 m2 m3 m4 a b I", positive=True)
    x, y, z = symbols("X Y Z", nonzero=True)
    total = m3+m4
    reduced = m3*m4/total
    alpha3, alpha4 = m4/total, -m3/total
    mass_a, mass_b = m1/total, m2/total
    lam, mu = m1/m3, m2/m4

    def components(second, relative):
        center = -mass_a*a-mass_b*second
        return a, second, center+alpha3*relative, center+alpha4*relative

    plus, minus = components(b*x, y), components(b/x, z)
    weights = (m1, m2, m3, m4)
    inertia_formula = sum(mass*p*n for mass, p, n in zip(weights, plus, minus, strict=True))
    p0 = (inertia-m1*a**2-m2*b**2-(m1**2*a**2+m2**2*b**2)/total)/reduced
    k = lam*mu*a*b
    product = p0-k*(x+1/x)
    require(cancel(inertia_formula.subs(z, product/y)-inertia) == 0, "inertia in the pole coordinates")

    common = mass_b*b/alpha3
    require(cancel(common+alpha4*k/(mass_a*a)) == 0, "common value for two bounded edges")
    smaller = -alpha4*k/((1+mass_a)*a)
    larger = (1+mass_b)*b/alpha3
    cases = ((smaller, {(0, 3): "minus"}), (common, {(0, 2): "plus", (1, 3): "minus"}),
             (larger, {(1, 2): "plus"}))
    inverse = symbols("l")
    for coefficient, expected in cases:
        heads = {y: coefficient*x, z: -k/coefficient}
        actual = {}
        for i, j in ((0, 2), (0, 3), (1, 2), (1, 3)):
            p = cancel(((plus[j]-plus[i])/x).subs(heads, simultaneous=True).subs(x, 1/inverse))
            n = cancel((minus[j]-minus[i]).subs(heads, simultaneous=True).subs(x, 1/inverse))
            if p.subs(inverse, 0) == 0:
                actual[i, j] = "plus"
            if n.subs(inverse, 0) == 0:
                actual[i, j] = "minus"
        require(actual == expected, f"crossing-edge cancellation cases: {actual} versus {expected}")

    zero_limit = m1*a**2+m2*b**2+m3*a*(-lam*a)+m4*(-mu*b)*b
    require(cancel(zero_limit) == 0, "simultaneous vanishing forces zero inertia")
    aligned = m1*(1+lam)*a**2 + m2*(1+mu)*b**2
    require(cancel(p0.subs(inertia, aligned)-lam**2*a**2-mu**2*b**2) == 0, "constant in the aligned limit")


def verify_force_corrections():
    m1, m2, m3, m4, a, b = symbols("m1 m2 m3 m4 a b", positive=True)
    k1, k2, d1, d2, d_star, z = symbols("K1 K2 D1 D2 Ds Z", nonzero=True)
    t = symbols("t")
    lam, mu, nu = m1/m3, m2/m4, m3/m4
    h1, h2 = 1+lam, 1+mu
    r1, r2 = m3*k1*z/a, m4*nu*lam*a*k2*z/(mu*b**2)
    p1, p2 = m2*b*d1/a, m1*a*d2/b
    square_13 = 1-z*t/(h1*a)
    square_24 = 1+nu*lam*a*z*t/(h2*mu*b**2)
    k_13 = k1*square_13**Rational(-3, 2)
    k_24 = k2*square_24**Rational(-3, 2)
    first_plus = m3*(-h1+z*t/a)*k_13+p1*t
    first_minus = -m3*h1*k_13
    second_plus = -m4*h2*k_24
    second_minus = m4*(-h2-nu*lam*a*z*t/(mu*b**2))*k_24+p2*t
    for plus, minus, speed, difference in ((first_plus, first_minus, r1-p1/2, r1+p1),
                                           (second_plus, second_minus, -r2-p2/2, r2-p2)):
        require(cancel(diff(-(plus+minus)/2, t).subs(t, 0)-speed) == 0, "speed-square correction")
        require(cancel(diff(plus-minus, t).subs(t, 0)-difference) == 0, "angular force correction")

    root_13 = h1**2*a**2*k1*square_13**Rational(-1, 2)
    root_24 = h2**2*b**2*k2*square_24**Rational(-1, 2)
    potential = m1*m3*root_13 + m2*m4*root_24 - m1*m2*a*b*d_star*t
    expected = m1*a*(m3*h1*k1-m4*h2*k2)*z/2 - m1*m2*a*b*d_star
    require(cancel(diff(potential, t).subs(t, 0)-expected) == 0, "potential at the first correction")


def verify_angular_elimination():
    t = symbols("t")
    first = (t-3)/(t+3)
    second = t**2*(3*t-1)/(3*t+1)
    denominator = (t+3)*(3*t+1)
    sum_constraint = cancel((1-t**2-2*first-2*second)*denominator)
    require(expand(sum_constraint+(t**2-1)*(9*t**2+26*t+9)) == 0, "angular and potential elimination")
    equal_constraint = cancel((first-second)*denominator)
    quartic = 3*t**4+8*t**3-6*t**2+8*t+3
    require(expand(equal_constraint+quartic) == 0, "equality of the two phase coefficients")
    f, g = Poly(9*t**2+26*t+9, t), Poly(quartic, t)
    s, u, common = gcdex(f, g)
    require(common.as_expr() == 1 and s*f+u*g == common, "coprime final constraints")


if __name__ == "__main__":
    verify_pole_geometry()
    verify_force_corrections()
    verify_angular_elimination()
    print("Verified the two fixed center-of-mass radii pole and angular balances.")
