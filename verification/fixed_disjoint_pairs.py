"""Check the rod reduction and force balances for two fixed disjoint pairs.

Use symbolic positive masses and rod lengths. Verify the relative kinetic
metric, the crossing squares at the two types of complex limits, and the
limiting angular and radial force identities over the rationals.
"""

from sympy import Matrix, Rational, diff, diag, oo, simplify, symbols

from rectangle_pilot import require


def verify_rod_coordinates():
    m1, m2, m3, m4 = symbols("m1:5", positive=True)
    u, v, w = symbols("u v w", real=True)
    first, second = m1 + m2, m3 + m4
    cross_weight = first*second / (first + second)
    first_center, second_center = second*w / (first + second), -first*w / (first + second)
    q1, q2 = first_center + m2*u / first, first_center - m1*u / first
    q3, q4 = second_center + m4*v / second, second_center - m3*v / second
    inertia = sum(mass*q**2 for mass, q in zip((m1, m2, m3, m4), (q1, q2, q3, q4), strict=True))
    expected = m1*m2*u**2 / first + m3*m4*v**2 / second + cross_weight*w**2
    require(simplify(inertia - expected) == 0, "inertia in the three rod coordinates")

    pivot, alpha, beta = symbols("I0 I1 I2", positive=True)
    total = pivot + alpha + beta
    relative = Matrix([alpha, beta])
    metric = diag(alpha, beta) - relative*relative.T / total
    require(simplify(metric.det() - pivot*alpha*beta / total) == 0, "kinetic metric determinant")
    require(simplify(metric[0, 0] - alpha*(pivot + beta) / total) == 0, "kinetic metric pivot")


def verify_one_divergent_rod():
    a, b, c, x, y = symbols("a b c X Y", positive=True)
    alpha, beta = symbols("alpha beta", real=True, nonzero=True)
    remainder = symbols("B")
    plus = c + alpha*a*x + beta*b*y
    minus = c + alpha*a/x + beta*b/y
    along = {y: beta*b / (remainder/x - c)}
    expected = alpha*a*(remainder + alpha*a)
    require(simplify((plus*minus).subs(along).limit(x, oo) - expected) == 0,
            "bounded column crossing squares")
    require(simplify(minus.subs(along) - (remainder + alpha*a)/x) == 0,
            "vanishing minus component in the bounded column")


def verify_two_divergent_rods():
    m, n, ratio, a, b, c, x = symbols("m n lambda a b c X", positive=True)
    y, offset = symbols("Y D")
    k1, k2 = symbols("k1 k2", nonzero=True)
    alpha1, alpha2 = 1 / (1 + ratio), -ratio / (1 + ratio)
    beta3, beta4 = -1 / (1 + ratio), ratio / (1 + ratio)
    heads = [c + alpha*a*x + beta*b*y for alpha in (alpha1, alpha2) for beta in (beta3, beta4)]
    along = {y: (offset - alpha1*a*x) / (beta3*b)}
    expected = (c + offset, c + a*x - ratio*offset, c - a*x + offset, c - ratio*offset)
    require(all(simplify(head.subs(along) - value) == 0 for head, value in zip(heads, expected, strict=True)),
            "bounded and divergent plus components")

    mass13, mass24 = ratio**2*m*n, m*n
    force = -c*(alpha1*mass13*k1 + alpha2*mass24*k2) / (2*alpha1)
    require(simplify(force + c*ratio*m*n*(ratio*k1-k2)/2) == 0,
            "angular balance of the inverse cubes")
    radial = (mass13*k1 + mass24*k2).subs(k2, ratio*k1)
    require(simplify(radial - ratio*(ratio+1)*m*n*k1) == 0, "radial sign of the inverse cubes")

    bounded_squares = (c*(c + offset), c*(c - ratio*offset))
    require(simplify(ratio*bounded_squares[0] + bounded_squares[1] - (1 + ratio)*c**2) == 0,
            "positive limiting combination")
    s1, s2 = symbols("s1 s2", positive=True)
    power = Rational(-1, 2)
    potential = mass13*(s1 + c*offset)**power + mass24*(s2 - c*ratio*offset)**power
    curvature = diff(potential, offset, 2).subs(offset, 0)
    expected_curvature = Rational(3, 4)*c**2*(mass13*s1**Rational(-5, 2)
                                           + mass24*ratio**2*s2**Rational(-5, 2))
    require(simplify(curvature - expected_curvature) == 0, "positive curvature at the limiting balance")


if __name__ == "__main__":
    verify_rod_coordinates()
    verify_one_divergent_rod()
    verify_two_divergent_rods()
    print("Verified the disjoint-pair coordinates, kinetic metric, and complex force balances.")
