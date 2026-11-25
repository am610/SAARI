"""Check the complex coordinate and force identities for two fixed adjacent pairs.

Use symbolic positive masses and rod lengths. Verify the inertia reduction,
the relative accelerations, and the finite algebra of the pole exclusions.
"""

from sympy import Matrix, cancel, expand, symbols

from rectangle_pilot import require


def verify_inertia():
    m1, m2, m3, m4, a, b = symbols("m1 m2 m3 m4 a b", positive=True)
    x, w_plus, w_minus = symbols("X Y Z", nonzero=True)
    triple_mass = m1 + m2 + m3
    total_mass = triple_mass + m4
    reduced_mass = triple_mass*m4 / total_mass
    alpha, beta = m2/triple_mass, m3/triple_mass

    def components(v, w):
        triple_center = -m4*w / total_mass
        body1 = triple_center - alpha*a - beta*v
        return body1, body1 + a, body1 + v, triple_center + w

    plus = components(b*x, w_plus)
    minus = components(b/x, w_minus)
    inertia = sum(mass*p*n for mass, p, n in zip((m1, m2, m3, m4), plus, minus, strict=True))
    expected = reduced_mass*w_plus*w_minus + triple_mass*(alpha*(1-alpha)*a**2
               + beta*(1-beta)*b**2 - alpha*beta*a*b*(x+1/x))
    require(cancel(inertia - expected) == 0, "reduced inertia identity")
    coincidence = (1-alpha)*(1-beta) - (triple_mass/reduced_mass)*alpha*beta
    require(cancel(coincidence - (m1*m4-m2*m3)/(triple_mass*m4)) == 0,
            "coincidence of the two positive rows")


def verify_accelerations():
    m1, m2, m3, m4, a, b = symbols("m1 m2 m3 m4 a b", positive=True)
    x, d1 = symbols("X d1", nonzero=True)
    k, k1, k2, k3 = symbols("k23 k14 k24 k34")
    coordinates = (0, a, b*x, d1)
    masses = (m1, m2, m3, m4)
    inverse_cubes = {(0, 1): a**-3, (0, 2): b**-3, (1, 2): k,
                     (0, 3): k1, (1, 3): k2, (2, 3): k3}
    forces = [sum(masses[j]*(coordinates[j]-coordinates[i])*inverse_cubes[tuple(sorted((i, j)))]
                  for j in range(4) if i != j) for i in range(3)]
    expected_u = (-(m1+m2)/a**2 + m3*((b*x-a)*k-x/b**2)
                  + m4*((d1-a)*k2-d1*k1))
    expected_v = (-(m1+m3)*x/b**2 + m2*((a-b*x)*k-1/a**2)
                  + m4*((d1-b*x)*k3-d1*k1))
    require(expand(forces[1]-forces[0]-expected_u) == 0, "relative force on the first rod")
    require(expand(forces[2]-forces[0]-expected_v) == 0, "relative force on the second rod")


def verify_pole_algebra():
    a, b, alpha, beta, gamma = symbols("a b alpha beta gamma", positive=True)
    t, offset, p0 = symbols("t B P0")
    c = (1-beta)*b
    k = c*(1-alpha)*a
    p = p0 + k*(t + 1/t)
    y = c/t + offset
    minus = tuple(cancel(p/y + aa*a + bb*b*t)
                  for aa, bb in ((alpha, beta), (alpha-1, beta), (alpha, beta-1)))
    plus = tuple(y + aa*a + bb*b/t
                 for aa, bb in ((alpha, beta), (alpha-1, beta), (alpha, beta-1)))
    require(tuple(cancel(value*t).subs(t, 0) for value in plus) == (b, b, 0),
            "plus limits at the coincident rows")
    require(all(cancel(value-expected).subs(t, 0) == 0
                for value, expected in zip(minus, (a, 0, a), strict=True)),
            "minus limits at the coincident rows")
    require(cancel(plus[0]*minus[0]*t-a*b).subs(t, 0) == 0,
            "leading divergent crossing square")
    negative_plus = -beta*b
    negative_minus = -gamma*beta*b
    k = gamma*alpha*beta*a*b
    require(cancel(k/negative_plus + alpha*a - (1-gamma)*alpha*a) == 0,
            "nonzero minus component in the first negative row")
    require(cancel(negative_minus + beta*b - (1-gamma)*beta*b) == 0,
            "nonzero plus component in the second negative row")

    exponent = symbols("d", positive=True)
    leading = Matrix([[-exponent-1, exponent], [-exponent, exponent+1]])
    require(leading.det() == -2*exponent-1 and (exponent+1).is_positive,
            "no positive angular pole exponent")


if __name__ == "__main__":
    verify_inertia()
    verify_accelerations()
    verify_pole_algebra()
    print("Verified the adjacent-pair coordinates, relative forces, and angular pole identities.")
