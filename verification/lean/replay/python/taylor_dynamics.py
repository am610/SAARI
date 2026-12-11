"""Exact Taylor coefficients for planar Newtonian motion, with G = 1.

Every stored coefficient is divided by its factorial. No time integration or
finite differences enter the calculation.
"""

from itertools import combinations

import sympy as sp


def inverse_power_coefficients(squared_radius, exponent):
    """Expand S(t)**exponent from the ordinary coefficients of S(t).

    The recurrence follows from S F' = exponent S' F. A positive initial
    squared distance selects the physical branch of the inverse power.
    """
    initial = squared_radius[0]
    if initial == 0:
        raise ValueError("Collision in initial data")
    result = [initial**exponent]
    for n in range(1, len(squared_radius)):
        result.append(sp.expand(sum(
            ((exponent + 1) * k - n) * squared_radius[k] * result[n - k]
            for k in range(1, n + 1)
        ) / (n * initial)))
    return result


def position_taylor_coefficients(masses, positions, velocities, order=8):
    """Return q_i^(n)(0)/n! for each body and 0 <= n <= order.

    The initial positions and velocities may contain exact symbolic variables.
    Centering is the caller's choice. Collisions and mismatched input sizes
    are rejected before the recurrence starts.
    """
    if not isinstance(order, int) or order < 1:
        raise ValueError("Order must be a positive integer")
    if not masses or len(masses) != len(positions) or len(masses) != len(velocities):
        raise ValueError("Masses, positions, and velocities must have equal nonzero lengths")
    masses = [sp.sympify(mass) for mass in masses]
    positions = [sp.Matrix(point) for point in positions]
    velocities = [sp.Matrix(speed) for speed in velocities]
    if any(vector.shape != (2, 1) for vector in positions + velocities):
        raise ValueError("Positions and velocities must be planar column vectors")
    coefficients = [[point, speed] for point, speed in zip(positions, velocities)]
    pair_series = {}
    for i, j in combinations(range(len(masses)), 2):
        separation = positions[i] - positions[j]
        if separation.dot(separation) == 0:
            raise ValueError("Collision in initial data")
        pair_series[i, j] = ([], [])

    for n in range(order - 1):
        acceleration = [sp.zeros(2, 1) for _ in masses]
        for (i, j), (squared_radius, inverse_cube) in pair_series.items():
            separation = [coefficients[i][k] - coefficients[j][k] for k in range(n + 1)]
            squared_radius.append(sp.expand(sum(
                separation[k].dot(separation[n - k]) for k in range(n + 1)
            )))
            if n == 0:
                inverse_cube.append(squared_radius[0]**(-sp.Rational(3, 2)))
            else:
                inverse_cube.append(sp.expand(sum(
                    (-sp.Rational(1, 2) * k - n) * squared_radius[k] * inverse_cube[n - k]
                    for k in range(1, n + 1)
                ) / (n * squared_radius[0])))
            force = sum((separation[k] * inverse_cube[n - k] for k in range(n + 1)),
                        sp.zeros(2, 1))
            acceleration[i] -= masses[j] * force
            acceleration[j] += masses[i] * force
        for i in range(len(masses)):
            coefficients[i].append(acceleration[i].applyfunc(sp.expand) / ((n + 1) * (n + 2)))
    return coefficients


def collinear_potential_forms(polynomial_ring, positions, velocities, gravity, order):
    """Return homogeneous potential jets for ordered unit-mass collinear positions.

    The positive initial distance for i < j is positions[j] - positions[i].
    Coefficients can therefore lie in a rational function field in shape parameters.
    """
    reciprocals = tuple((positions[j]-positions[i])**-1
                        for i, j in combinations(range(len(positions)), 2))
    planar = tuple((polynomial_ring(point), polynomial_ring.zero) for point in positions)
    return {n: value for n, value in enumerate(potential_jet_series(
        planar, velocities, reciprocals, gravity, order, polynomial_ring)) if n >= 2}


def potential_jet_series(positions, velocities, reciprocals, gravity, order, reduce):
    """Yield ordinary potential coefficients over a polynomial ring or a quotient.

    The caller provides the initial inverse distances, including branch signs,
    and a reduction map for intermediate polynomials.
    """
    pairs = tuple(combinations(range(len(positions)), 2))
    series = [[point, velocity] for point, velocity in zip(positions, velocities, strict=True)]
    squared = {pair: [] for pair in pairs}
    inverse_cubes = {pair: [] for pair in pairs}
    for n in range(order+1):
        forces = [[reduce(0), reduce(0)] for _ in positions]
        potential = reduce(0)
        for (i, j), reciprocal in zip(pairs, reciprocals, strict=True):
            difference = [tuple(a-b for a, b in zip(left, right, strict=True))
                          for left, right in zip(series[i], series[j], strict=True)]
            squares, inverses = squared[i, j], inverse_cubes[i, j]
            squares.append(reduce(sum(difference[k][axis]*difference[n-k][axis]
                                      for k in range(n+1) for axis in (0, 1))))
            inverses.append(reduce(reciprocal**3) if n == 0 else reduce(
                -reciprocal**2*sum((2*n+k)*squares[k]*inverses[n-k] for k in range(1, n+1))/(2*n)))
            potential += sum(squares[k]*inverses[n-k] for k in range(n+1))
            if n+2 <= order:
                for axis in (0, 1):
                    force = reduce(sum(difference[k][axis]*inverses[n-k] for k in range(n+1)))
                    forces[i][axis] -= force
                    forces[j][axis] += force
        yield reduce(potential)
        if n+2 <= order:
            for body, force in zip(series, forces, strict=True):
                body.append(tuple(reduce(value*gravity/((n+1)*(n+2))) for value in force))


def inertia_derivatives_from_taylor(masses, coefficients):
    """Return I'(0) through I^(order)(0), by multiplying position series."""
    order = len(coefficients[0]) - 1
    return tuple(sp.expand(sp.factorial(n) * sum(
        mass * sum(body[k].dot(body[n - k]) for k in range(n + 1))
        for mass, body in zip(masses, coefficients)
    )) for n in range(1, order + 1))


def potential_coefficients(masses, coefficients, order):
    """Return the ordinary coefficients of the positive potential U(t)."""
    if order >= len(coefficients[0]):
        raise ValueError("Insufficient position coefficients")
    result = [sp.S.Zero] * (order + 1)
    for i, j in combinations(range(len(masses)), 2):
        separation = [coefficients[i][k] - coefficients[j][k] for k in range(order + 1)]
        squared_radius = [sp.expand(sum(
            separation[k].dot(separation[n - k]) for k in range(n + 1)
        )) for n in range(order + 1)]
        inverse_radius = inverse_power_coefficients(squared_radius, -sp.Rational(1, 2))
        for n, value in enumerate(inverse_radius):
            result[n] += masses[i] * masses[j] * value
    return tuple(sp.expand(value) for value in result)
