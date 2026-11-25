"""Exact starting checks for planar Newtonian Saari calculations, with G = 1."""

from itertools import combinations

import sympy as sp


def check_zero(expression, description):
    remainder = sp.simplify(sp.expand(expression))
    if remainder != 0:
        raise ArithmeticError(f"{description}: unexpected remainder {remainder}")


def inertia_derivatives(masses, positions, velocities):
    """Compute the first four derivatives of I at a centered, collision free state."""
    total_mass = sum(masses)
    for vectors in (positions, velocities):
        for axis in range(2):
            check_zero(sum(m * v[axis] for m, v in zip(masses, vectors)) / total_mass,
                       "Center of mass frame")

    accelerations = [sp.zeros(2, 1) for _ in masses]
    pairs = []
    for i, j in combinations(range(len(masses)), 2):
        separation = positions[i] - positions[j]
        speed = velocities[i] - velocities[j]
        radius = sp.sqrt(separation.dot(separation))
        if radius == 0:
            raise ValueError("Collision in initial data")
        force = separation / radius**3
        accelerations[i] -= masses[j] * force
        accelerations[j] += masses[i] * force
        pairs.append((i, j, separation, speed, radius))

    first = 2 * sum(m * q.dot(v) for m, q, v in zip(masses, positions, velocities))
    second = 2 * sum(m * (v.dot(v) + q.dot(a))
                     for m, q, v, a in zip(masses, positions, velocities, accelerations))

    # U is the positive sum of mass products divided by distance.
    # For constant total energy H, I'' = 4H + 2U.
    dU = 0
    ddU = 0
    for i, j, separation, speed, radius in pairs:
        radial_product = separation.dot(speed)
        relative_acceleration = accelerations[i] - accelerations[j]
        dU -= masses[i] * masses[j] * radial_product / radius**3
        ddU += masses[i] * masses[j] * (
            3 * radial_product**2 / radius**5
            - (speed.dot(speed) + separation.dot(relative_acceleration)) / radius**3
        )
    return (first, second, 2 * dU, 2 * ddU), accelerations


def triangle_control():
    masses = [1, 2, 3]
    points = [sp.Matrix([0, 0]), sp.Matrix([1, 0]),
              sp.Matrix([sp.Rational(1, 2), sp.sqrt(3) / 2])]
    center = sum((m * q for m, q in zip(masses, points)), sp.zeros(2, 1)) / sum(masses)
    positions = [q - center for q in points]
    velocities = [sp.sqrt(6) * sp.Matrix([-q[1], q[0]]) for q in positions]
    derivatives, accelerations = inertia_derivatives(masses, positions, velocities)
    for q, acceleration in zip(positions, accelerations):
        for component in acceleration + 6 * q:
            check_zero(component, "Equilateral central configuration")
    for derivative in derivatives:
        check_zero(derivative, "Rotating equilateral triangle")
    print("PASS  Unequal mass equilateral triangle: rigid rotation.")


def square_pilot():
    # The columns of A are the half differences of the two pairs of velocities.
    # The horizontal pair has mean w. Centering forces the vertical mean to be -w.
    positions = [sp.Matrix(point) for point in [(1, 0), (-1, 0), (0, 1), (0, -1)]]
    a, b, c, d, p, q = sp.symbols("a b c d p q", real=True)
    A = sp.Matrix([[a, b], [c, d]])
    w = sp.Matrix([p, q])
    velocities = [A * point + (w if i < 2 else -w) for i, point in enumerate(positions)]
    derivatives, accelerations = inertia_derivatives([1] * 4, positions, velocities)

    lam = (1 + 2 * sp.sqrt(2)) / 4
    for point, acceleration in zip(positions, accelerations):
        for component in acceleration + lam * point:
            check_zero(component, "Square central configuration")
    check_zero(derivatives[0] - 4 * (a + d), "Trace condition from I'")
    first, second, third, fourth = [value.subs(d, -a) for value in derivatives]
    check_zero(third, "Third derivative at constant instantaneous size")
    squares = 6 * a**2 + 3 * sp.sqrt(2) * (b + c)**2 + (2 + 8 * sp.sqrt(2)) * (p**2 + q**2)
    check_zero(fourth + lam * second - squares, "Fourth derivative identity")
    print("PASS  All centered planar velocities at the square: fourth derivative identity.")

    omega = sp.sqrt(lam)
    rotation = {a: 0, b: -omega, c: omega, p: 0, q: 0}
    stretch = {a: omega, b: 0, c: 0, p: 0, q: 0}
    for value in (first, second, third, fourth):
        check_zero(value.subs(rotation), "Rigid square control")
    for value in (first, second, third):
        check_zero(value.subs(stretch), "Changing shape control through order three")
    check_zero(fourth.subs(stretch) - 6 * lam, "Changing shape control at order four")
    print("PASS  Rigid square: the first four derivatives vanish.")
    print("PASS  Stretching square: the first three derivatives vanish and the fourth is 6 lambda > 0.")


if __name__ == "__main__":
    triangle_control()
    square_pilot()
