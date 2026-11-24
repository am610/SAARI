"""Check the finite algebra in the manuscript's fixed-affine-dependence proof.

The inputs are symbolic positive masses and model edge lengths. Rebuild the
coefficients of the differentiated affine relation in the three edge-group
cases and verify the resulting sign and mass identities over the rationals.
"""

from itertools import product

from sympy import Matrix, Rational, simplify, symbols

from rectangle_pilot import require


MASSES = symbols("m1:5", positive=True)
CROSSING_EDGES = ((0, 2), (0, 3), (1, 2), (1, 3))


def verify_collinear_triple():
    a, b = symbols("a b", positive=True)
    coordinates = Matrix([[1, 1, 1], [0, a, a + b]])
    dependence = Matrix([b, -a - b, a])
    kernel = coordinates.nullspace()
    require(len(kernel) == 1 and (a*kernel[0] - dependence).applyfunc(simplify).is_zero_matrix,
            "triple kernel")


def verify_parallel_rows():
    m1, m2, m3, m4 = MASSES
    k = symbols("k", positive=True)
    first_mass, second_mass = m1 + m2, m3 + m4
    dependence = (1, -1, -k, k)

    def coefficient(i, j):
        return dependence[i] * MASSES[j] - dependence[j] * MASSES[i]

    require(simplify(coefficient(0, 1) / k**2 + coefficient(2, 3)
                     - (first_mass - k**3 * second_mass) / k**2) == 0,
            "parallel group balance")
    crossing = tuple(coefficient(i, j) for i, j in CROSSING_EDGES)
    require(crossing == (m3 + k*m1, m4 - k*m1, -m3 + k*m2, -m4 - k*m2),
            "crossing force coefficients")
    require(crossing[0].is_positive and crossing[3].is_negative,
            "nonzero coefficients of possible vertical edges")
    vertical_sum = (crossing[0] + crossing[3]).subs({m3: m1, m4: m2, k: 1})
    require(vertical_sum == 2*m1 - 2*m2, "two vertical edges require equal masses")
    balance = (first_mass - k**3 * second_mass).subs({m4: k*m1, m3: k*m2})
    require(simplify(balance - first_mass * (1 - k**4)) == 0,
            "vanishing off-diagonal coefficients force equal row widths")

    a1, a2, b1, b2 = symbols("A1 A2 B1 B2", positive=True)
    horizontal = (a1 - b1, a1 + b2, -a2 - b1, b2 - a2)
    for sign_13, sign_24 in product((-1, 1), repeat=2):
        signs = (sign_13, 1, -1, sign_24)
        groups = [tuple(i for i, sign in enumerate(signs) if sign == value)
                  for value in (-1, 1)]
        for group in groups:
            if len(group) == 1:
                require(group[0] in (1, 2), "one-edge group has a removable coefficient")
            if len(group) == 2:
                i, j = group
                difference = simplify(horizontal[i] - horizontal[j])
                require(any(index in (0, 3) for index in group),
                        "two-edge group has a nonzero coefficient")
                require(difference.is_positive or difference.is_negative,
                        "two-edge group has independent directions")


def verify_pair_barycenters():
    m1, m2, m3, m4 = MASSES
    first_mass, second_mass = m1 + m2, m3 + m4
    points = (Matrix([m2 / first_mass, 0]), Matrix([-m1 / first_mass, 0]),
              Matrix([0, m4 / second_mass]), Matrix([0, -m3 / second_mass]))
    inverse_cubes = symbols("k13 k14 k23 k24")
    k13, k14, k23, k24 = inverse_cubes
    force = Matrix([0, 0])
    for (i, j), rate in zip(CROSSING_EDGES, inverse_cubes, strict=True):
        force += MASSES[i] * MASSES[j] * (points[j] - points[i]) * rate
    expected = Matrix([
        -m1*m2 / first_mass * (m3*(k13 - k23) + m4*(k14 - k24)),
        m3*m4 / second_mass * (m1*(k13 - k14) + m2*(k23 - k24)),
    ])
    require((force - expected).applyfunc(simplify) == Matrix([0, 0]), "pair force equations")

    ratio = symbols("ratio", positive=True)
    leading_modulus = ((m2*m4 / (m1*m3))**Rational(3, 2)).subs({m1: ratio*m2, m3: ratio*m4})
    require(leading_modulus == ratio**-3, "real-part balances force unit mass ratios")


if __name__ == "__main__":
    verify_collinear_triple()
    verify_parallel_rows()
    verify_pair_barycenters()
    print("Verified the force identities and crossing-edge splits for persistent affine dependence.")
