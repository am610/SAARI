"""Verify the exact balances at finite complex zeros of pair distances.

The checks use rational Puiseux exponents, symbolic masses and edge-force
coefficients, and the cubic relation at an equal-mass true triple coincidence.
"""

from sympy import I, Matrix, Rational, cancel, expand, prod, rem, solve, symbols

from rectangle_pilot import require


def verify_local_exponents():
    p, q, r, mass = symbols("p q r M", positive=True)
    true_order = Rational(2, 3)
    require(-mass/(true_order*(true_order-1)) == 9*mass/2, "binary collision coefficient")
    require(expand(p*(p-1)-q*(q-1)-(p-q)*(p+q-1)) == 0, "true binary order equality")
    require(solve(q-2+q/2, q) == [Rational(4, 3)], "isotropic binary balance away from linear order")
    require(solve(p-2+3*p/2, p) == [Rational(4, 5)], "opposite-type adjacent order")
    require(solve(r-2-(1-3*r/2), r) == [Rational(6, 5)], "one true coincidence in a triangle")


def verify_triangle_forces():
    m1, m2, m3 = symbols("m1 m2 m3", positive=True)
    u, v, k12, k13, k23 = symbols("u v k12 k13 k23")
    positions = (0, u, v)
    masses = (m1, m2, m3)
    inverse_cubes = {(0, 1): k12, (0, 2): k13, (1, 2): k23}
    forces = [sum(masses[j]*(positions[j]-positions[i])*inverse_cubes[tuple(sorted((i, j)))]
                  for j in range(3) if i != j) for i in range(3)]
    first = -(m1+m2)*u*k12 - m3*v*k13 + m3*(v-u)*k23
    second = -m2*u*k12 - (m1+m3)*v*k13 + m2*(u-v)*k23
    require(expand(forces[1]-forces[0]-first) == 0, "relative force at edge 12")
    require(expand(forces[2]-forces[0]-second) == 0, "relative force at edge 13")

    ratio = m3/m2
    gamma = ratio**-3
    opposite_types = -m2/(m3*gamma)
    require(cancel(opposite_types+ratio**2) == 0, "opposite-type squared-length ratio")
    p, r = Rational(1, 5), Rational(6, 5)
    one_true = -m2*p*(p-1)/(m3*gamma*r*(r-1))
    require(cancel(one_true-Rational(2, 3)*ratio**2) == 0, "mixed true and isotropic squared-length ratio")


def verify_equal_mass_triple():
    for root in (1, -1, I, -I):
        require(root == 1 or expand((root-1)**2) not in (1, -1), "no signed collinear zero-force triple")

    omega, beta, z, mass = symbols("omega beta z m", nonzero=True)
    cubic = omega**2+omega+1
    phases = (beta, beta*omega, beta*omega**2)
    require(rem(sum(q**2 for q in phases), cubic, omega) == 0, "null leading inertia")
    require(rem(prod(z-q for q in phases)-(z**3-beta**3), cubic, omega) == 0, "three signed distance phases")
    squares = tuple(q**2 for q in phases)
    heron = sum(squares)**2-2*sum(q**2 for q in squares)
    require(rem(heron, cubic, omega) == 0, "complex collinearity of the leading shape")
    matrix = mass/beta**3 * (Matrix.ones(3)-3*Matrix.eye(3))
    require(matrix*Matrix([1, -1, 0]) == -3*mass/beta**3*Matrix([1, -1, 0]), "common leading force factor")
    require(-3*mass/(Rational(2, 3)*Rational(-1, 3)) == 27*mass/2, "true triple distance coefficient")


if __name__ == "__main__":
    verify_local_exponents()
    verify_triangle_forces()
    verify_equal_mass_triple()
    print("Verified the finite complex pair and triangle balances.")
