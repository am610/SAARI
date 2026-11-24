"""Verify identities for a fixed center radius and a disjoint fixed pair.

Use symbolic masses and lengths to check the Jacobi coordinates, the paired
pole correction, and the exact resultant for an equilateral limiting triple.
"""

from sympy import Poly, Rational, cancel, diff, expand, factor, prod, rem, resultant, symbols

from rectangle_pilot import require


def verify_jacobi_coordinates():
    m1, m2, m3, m4 = symbols("m1 m2 m3 m4", positive=True)
    q, u, w, qp, up, wp = symbols("q u w qp up wp")
    pair = m3+m4
    triple = m2+pair
    total = m1+triple

    def components(axis, binary, relative):
        center = -(m1*axis+m2*relative)/triple
        return axis, center+relative, center+m4*binary/pair, center-m3*binary/pair

    plus, minus = components(q, u, w), components(qp, up, wp)
    weights = (m1, m2, m3, m4)
    inertia = sum(mass*p*n for mass, p, n in zip(weights, plus, minus, strict=True))
    expected = m1*total*q*qp/triple + m3*m4*u*up/pair + m2*pair*w*wp/triple
    require(cancel(inertia-expected) == 0, "orthogonal Jacobi inertia")
    require(cancel(sum(mass*p for mass, p in zip(weights, plus, strict=True))) == 0, "center of mass")
    require(cancel(plus[1]-plus[0]+total*q/triple-pair*w/triple) == 0, "edge from body 1 to body 2")
    require(cancel(plus[2]-plus[0]+total*q/triple+m2*w/triple-m4*u/pair) == 0, "crossing edge to body 3")
    require(cancel(plus[2]-plus[1]+w-m4*u/pair) == 0, "edge in the triple")


def verify_two_pair_corrections():
    a, b, m, n = symbols("a b m n", positive=True)
    delta, t = symbols("delta t")
    p = m/(m+2*n)
    x = -1+delta
    edges = ((-(1+p)*a*x-p*a+b/(2*t), -(1+p)*a/x-p*a+b*t/2),
             (-(1+p)*a*x-p*a-b/(2*t), -(1+p)*a/x-p*a-b*t/2),
             (-a+b/(2*t), -a+b*t/2), (-a-b/(2*t), -a-b*t/2))
    heads = [cancel(first*second*t).subs(t, 0) for first, second in edges]
    expected = (a*b/2, -a*b/2, -a*b/2, a*b/2)
    for index, (head, value) in enumerate(zip(heads, expected, strict=True)):
        require(cancel(head.subs(delta, 0)-value) == 0, "leading crossing square")
        relative_slope = 1+p if index < 2 else 0
        require(cancel(diff(head, delta).subs(delta, 0)-relative_slope*value) == 0,
                "relative derivative of the leading crossing square")

    square = a**2*((1+p)**2+(1-p)**2-(1-p**2)*(x+1/x))
    bounded = m**2/square**Rational(1, 2)
    require(cancel(diff(bounded, delta).subs(delta, 0)) == 0, "stationary bounded potential")
    curvature = diff(bounded, delta, 2).subs(delta, 0)/2
    require(cancel(factor(curvature)+m**2*(1-p**2)/(16*a)) == 0, "bounded potential correction")
    k13, k14 = symbols("K13 K14")
    inverse_cubes = (k13, k14, -k14, -k13)
    plus_heads = (b/2, -b/2, b/2, -b/2)
    force = -m/2*sum(head*k for head, k in zip(plus_heads, inverse_cubes, strict=True))
    gamma = (a*b/2)*(k13-k14)
    require(cancel(force+m*gamma/a) == 0, "leading pair-center force")
    require(cancel(8*n/(m*(1-p))-4/p) == 0, "incompatible correction coefficients")


def verify_equilateral_resultant():
    r, s, m, omega = symbols("r s m omega")
    total = r+s+m
    weight = (r, s, m)
    center = r+s*omega+m*omega**2
    positions = [total*omega**j-center for j in range(3)]
    diagonal = sum(weight[i]**4*prod(positions[j]**2 for j in range(3) if j != i) for i in range(3))
    cross = sum(weight[i]**2*weight[j]**2*positions[i]*positions[j]*positions[3-i-j]**2
                for i in range(3) for j in range(i+1, 3))
    numerator = rem(diagonal-2*cross, omega**2+omega+1, omega)
    first, second = (cancel(numerator.coeff(omega, power)/(9*total)).subs(m, 1) for power in (0, 1))
    positive = r**6+r**5+4*r**4+6*r**3+9*r**2+9*r+6
    reversed_positive = cancel(r**6*positive.subs(r, 1/r))
    expected = 82944*r**10*(r-1)**7*(r+1)**2*(r**2-r+1)**4*positive*reversed_positive
    checked = resultant(first, second, s)
    require(Poly(checked, r) == Poly(expected, r), "equilateral mass resultant")
    require(expand(first.subs(r, 1)) == 0, "first coefficient at r = 1")
    require(expand(second.subs(r, 1)-(s-1)*positive.subs(r, s)) == 0, "second coefficient at r = 1")


if __name__ == "__main__":
    verify_jacobi_coordinates()
    verify_two_pair_corrections()
    verify_equilateral_resultant()
    print("Verified the disjoint fixed-radius Jacobi identities, paired limit, and equilateral resultant.")
