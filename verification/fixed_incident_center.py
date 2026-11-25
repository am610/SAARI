"""Check the mixed fixed-radius and incident fixed-distance proof.

Use symbolic positive masses and lengths to verify the inertia identity, the
bounded crossing edges at a pole, and the Newtonian acceleration coefficients.
"""

from itertools import combinations

from sympy import cancel, expand, symbols

from rectangle_pilot import require


def verify_inertia_and_poles():
    m1, m2, m3, m4, a, b, inertia = symbols("m1 m2 m3 m4 a b I", positive=True)
    x, y, z = symbols("X Y Z", nonzero=True)
    m_a, m_b = m1+m2, m3+m4
    total = m_a+m_b
    alpha3, alpha4 = m4/m_b, -m3/m_b
    a_force, b_force = total/m_b, m2/m_b

    def components(second, relative):
        pair_center = -(m_a*a+m2*second)/m_b
        return a, a+second, pair_center+alpha3*relative, pair_center+alpha4*relative

    plus, minus = components(b*x, y), components(b/x, z)
    masses = (m1, m2, m3, m4)
    computed = sum(mass*p*n for mass, p, n in zip(masses, plus, minus, strict=True))
    p0 = (inertia-m_a*total*a**2/m_b-m2*(m2+m_b)*b**2/m_b)*m_b/(m3*m4)
    k = m2*total*a*b/(m3*m4)
    product = p0-k*(x+1/x)
    require(cancel(computed.subs(z, product/y)-inertia) == 0, "mixed-constraint inertia")

    common = b_force*b/alpha3
    require(cancel(common+alpha4*k/(a_force*a)) == 0, "common plus and minus cancellation")
    inverse = symbols("l")
    larger = (1+b_force)*b/alpha3
    for coefficient, expected in ((common, {(0, 2): "plus", (0, 3): "minus", (1, 3): "minus"}),
                                   (larger, {(1, 2): "plus"})):
        heads = {y: coefficient*x, z: -k/coefficient}
        actual = {}
        for i, j in ((0, 2), (0, 3), (1, 2), (1, 3)):
            p = cancel(((plus[j]-plus[i])/x).subs(heads, simultaneous=True).subs(x, 1/inverse))
            n = cancel((minus[j]-minus[i]).subs(heads, simultaneous=True).subs(x, 1/inverse))
            if p.subs(inverse, 0) == 0:
                actual[i, j] = "plus"
            if n.subs(inverse, 0) == 0:
                actual[i, j] = "minus"
        require(actual == expected, f"bounded crossing edges: {actual} versus {expected}")

    offset = total*a/m4
    pole = {z: product/(common*x+offset)}
    h = cancel((minus[2]-minus[0]).subs(z, -k/common))
    require(cancel(cancel(h.subs(x, 1/inverse)).subs(inverse, 0) + total*a/m3) == 0,
            "minus limit of edge 13")
    for i, expected in ((0, inertia+total*a**2-m2*b**2), (1, inertia+total*a**2)):
        scaled = cancel((x*(minus[3]-minus[i])).subs(pole).subs(x, 1/inverse))
        normalized = cancel(scaled.subs(inverse, 0)*common*m4)
        require(cancel(normalized+expected) == 0, "inertia when the second crossing square vanishes")


def verify_relative_force():
    m1, m2, m3, m4, b = symbols("m1 m2 m3 m4 b", positive=True)
    v, d13, d14 = symbols("v d13 d14")
    k13, k14, k23, k24, k34 = symbols("k13 k14 k23 k24 k34")
    positions = (0, v, d13, d14)
    weights = (m1, m2, m3, m4)
    rates = dict(zip(combinations(range(4), 2), (b**-3, k13, k14, k23, k24, k34), strict=True))
    forces = [sum(weights[j]*(positions[j]-positions[i])*rates[tuple(sorted((i, j)))]
                  for j in range(4) if i != j) for i in (0, 1)]
    relative = (-(m1+m2)*v/b**3 + m3*((d13-v)*k23-d13*k13)
                + m4*((d14-v)*k24-d14*k14))
    require(expand(forces[1]-forces[0]-relative) == 0, "Newtonian relative acceleration")


if __name__ == "__main__":
    verify_inertia_and_poles()
    verify_relative_force()
    print("Verified the mixed fixed-radius and incident pair-distance identities.")
