"""Verify an order-four weighted rate exclusion on an equal-mass shape box.

For every reference pair, a rational combination of the fourth inertia
condition and weighted stationarity is positive definite. The same box
contains a negative fourth-order test direction. Run with requirements-audit.txt.
"""

from flint import arb, ctx, fmpq

from diameter_velocity import force_geometry, gravity_ratio
from pair_rate_velocity import (PAIRS, STRIDE, normalize, rate_coordinates,
                                relative_velocities, velocity_forms, weighted_acceleration)


CENTER = ("0.7509457", "1.0459463", "-0.5234703", "0.6048503")
RADIUS = "1e-6"
MULTIPLIERS = ("-58/177", "26/159", "131/174", "-203/171", "16/89", "-35/146")
NEGATIVE_DIRECTION = ("-7/45", "1", "-41/49", "12/35")


def quadratic_matrix(form):
    """Restore the rate homogenizer and use coordinate order (a,b,spin,sigma)."""
    matrix = [[arb(0) for _ in range(4)] for _ in range(4)]
    for index, coefficient in enumerate(form.coeffs()):
        spin, remainder = divmod(index, STRIDE**2)
        second, first = divmod(remainder, STRIDE)
        powers = (first, second, spin, 2-first-second-spin)
        if powers[-1] < 0:
            if not coefficient.is_zero():
                raise ArithmeticError("The pencil must consist of quadratic forms")
            continue
        i, j = (axis for axis, count in enumerate(powers) for _ in range(count))
        if i == j:
            matrix[i][j] += coefficient
        else:
            matrix[i][j] += coefficient/2
            matrix[j][i] += coefficient/2
    return matrix


def quadratic_forms(points):
    """Build half the potential acceleration directly from its pair Hessian."""
    forces, _, geometry = force_geometry(points)
    rates = rate_coordinates(points, geometry)
    speeds = relative_velocities(points, rates)
    gravity = gravity_ratio(speeds, geometry)
    fourth = gravity*sum(value*value for force in forces for value in force)
    for i, j in PAIRS:
        inverse = geometry[i, j][1]
        squared_speed = sum((a-b)*(a-b) for a, b in zip(speeds[i], speeds[j], strict=True))
        fourth += 3*rates[i, j]*rates[i, j]*inverse**5-squared_speed*inverse**3
    fourth *= arb(1)/2
    acceleration = 1+speeds[2][1]**2+gravity*(forces[2][0]-forces[3][0])
    return fourth, weighted_acceleration(points, speeds, geometry, acceleration)


def positive_pivots(matrix):
    """Certify positive definiteness by interval symmetric elimination."""
    for k in range(4):
        pivot = matrix[k][k]
        if not pivot > 0:
            return False
        for i in range(k+1, 4):
            for j in range(i, 4):
                value = matrix[i][j]-matrix[i][k]*matrix[j][k]/pivot
                matrix[i][j] = matrix[j][i] = value
    return True


def shape_box(radius):
    a, b, c, d = (arb(value)+arb(0, radius) for value in CENTER)
    return ((a, b), (c, d), (arb(1), arb(0)), (arb(0), arb(0)))


def verify_box(radius=RADIUS):
    points = shape_box(radius)
    center = shape_box("0")
    for (i, j), scalar in zip(PAIRS, MULTIPLIERS, strict=True):
        base = normalize(center, (i, j))
        direct, _ = quadratic_forms(base)
        _, _, _, potential, _, _ = velocity_forms(base, weighted=True, order=4)
        if any(not value.contains(0) or not value.abs_upper() < arb("1e-35")
               for value in (direct-potential[4]).coeffs()):
            raise ArithmeticError("The direct fourth-order form did not match the Taylor recurrence")
        fourth, stationarity = quadratic_forms(normalize(points, (i, j)))
        matrix = quadratic_matrix(fourth+arb(fmpq(scalar))*stationarity)
        if not positive_pivots(matrix):
            raise ArithmeticError(f"The positive pencil did not verify for pair {i+1}{j+1}")
        if (i, j) == PAIRS[-1]:
            reference_fourth = fourth
        print(f"Reference pair {i+1}{j+1}: all four elimination pivots are positive", flush=True)

    matrix = quadratic_matrix(reference_fourth)
    direction = tuple(arb(fmpq(value)) for value in NEGATIVE_DIRECTION)
    value = sum(matrix[i][j]*direction[i]*direction[j] for i in range(4) for j in range(4))
    if not (direction[-1] > 0 and matrix[2][2] > 0 and value < 0):
        raise ArithmeticError("The fourth-order form must be indefinite with a nonzero test rate")
    print(f"Verified the box of radius {radius}. The fourth-order test value is below {value.upper().str(8)}")


if __name__ == "__main__":
    with ctx.workprec(256):
        verify_box()
