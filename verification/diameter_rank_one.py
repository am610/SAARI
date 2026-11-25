"""Certify an asymmetric real curve in the rank-one diameter geometry.

The diameter endpoints are (1,0) and (0,0). Enclose solutions of
F_i = lambda (q_i - center) for i=1,2 with q_1.x as a parameter.
Check velocity exclusions for both orbit selections on the enclosure.
Run with requirements-audit.txt.
"""

from itertools import combinations

from flint import arb, arb_mat, arb_poly, ctx, fmpq

from diameter_velocity import (affine_dependence, gravity_ratio, packed_potential_forms,
                               pair_distance_data, spin_roots)
from inertia_jet_witness import Differential, inertia_coefficients


PAIRS = tuple(combinations(range(4), 2))
X_CENTER = "0.31"
CENTER = ("0.40764081931744939", "0.7722660260693377", "0.51469152564091936", "-15.954541194121681")
ORDER = 7
STRIDE = ORDER+1


def force_equations(x, values):
    """Return enclosures of the four equations and their unknown-coordinate gradients."""
    zero = Differential(arb(0), (arb(0),)*5)
    one = Differential(arb(1), zero.gradient)
    y1, x2, y2, multiplier = (Differential(value, tuple(arb(i == j) for j in range(5)))
                               for i, value in enumerate(values))
    parameter = Differential(x, (arb(0),)*4+(arb(1),))
    positions = ((parameter, y1), (x2, y2), (one, zero), (zero, zero))
    center = tuple(sum((point[k] for point in positions), zero)/4 for k in range(2))
    forces = [[zero, zero] for _ in positions]
    for i, j in PAIRS:
        separation = tuple(a-b for a, b in zip(positions[i], positions[j], strict=True))
        square = sum((value*value for value in separation), zero)
        if not square.value > 0:
            raise ArithmeticError("The shape box is not collision-free")
        inverse_cube = 1/(square.value*square.value.sqrt())
        inverse_cube = square.compose(inverse_cube, -3*inverse_cube/(2*square.value))
        for k, value in enumerate(separation):
            force = value*inverse_cube
            forces[i][k] = forces[i][k]-force
            forces[j][k] = forces[j][k]+force
    return tuple(forces[i][k]-multiplier*(positions[i][k]-center[k]) for i in range(2) for k in range(2))


def certify_branch(x_radius, radius):
    """Prove a unique real analytic solution throughout a rational x interval."""
    x_center = arb(X_CENTER)
    center = tuple(map(arb, CENTER))
    dx = arb(0, arb(x_radius))
    x = x_center+dx
    radius = arb(radius)
    point_equations = force_equations(x_center, center)
    inverse = arb_mat([equation.gradient[:4] for equation in point_equations]).mid().inv().mid()
    slope_matrix = inverse*arb_mat([[-equation.gradient[4]] for equation in point_equations])
    slope = tuple(slope_matrix[i, 0].mid() for i in range(4))
    predictor = tuple(value+increment*dx for value, increment in zip(center, slope, strict=True))
    box = tuple(value+arb(0, radius) for value in predictor)
    parameter_derivative = arb_mat([[equation.gradient[4]+sum(a*b for a, b in
                                   zip(slope, equation.gradient[:4], strict=True))]
                                   for equation in force_equations(x, predictor)])
    point_residual = arb_mat([[equation.value] for equation in point_equations])
    derivative = arb_mat([equation.gradient[:4] for equation in force_equations(x, box)])
    product = inverse*derivative
    contraction = max(sum((product[i, j]-int(i == j)).abs_upper() for j in range(4)).upper() for i in range(4))
    offset, variation = inverse*point_residual, inverse*parameter_derivative
    shift = (max((offset[i, 0]+dx*variation[i, 0]).abs_upper() for i in range(4))/radius).upper()
    if not contraction+shift < 1:
        raise ArithmeticError(f"Could not certify the rank-one branch: {contraction=}, {shift=}")

    y1, x2, y2, _ = box
    positions = ((x, y1), (x2, y2), (arb(1), arb(0)), (arb(0), arb(0)))
    distances = tuple(sum((a-b)**2 for a, b in zip(positions[i], positions[j], strict=True)) for i, j in PAIRS)
    if not all(0 < square < 1 for square in distances[:-1]):
        raise ArithmeticError("The certified reference pair must be strictly longest")
    if any((first-second).contains(0) for first, second in combinations(distances, 2)):
        raise ArithmeticError("The certified shape must have six distinct distances")
    for i, j, k in combinations(range(4), 3):
        a, b = (p-q for p, q in zip(positions[j], positions[i], strict=True))
        c, d = (p-q for p, q in zip(positions[k], positions[i], strict=True))
        if (a*d-b*c).contains(0):
            raise ArithmeticError("The certified shape must have no collinear triple")
    return positions, contraction, shift


def potential_forms(positions):
    """Use only the first linear constraint, retaining every rank-one velocity."""
    center = tuple(sum(point[k] for point in positions)/4 for k in range(2))
    row = tuple(positions[i][k]-center[k] for i in range(2) for k in range(2))
    pivot = max(range(4), key=lambda i: row[i].abs_lower())
    if row[pivot].contains(0):
        raise ArithmeticError("No nonzero first-derivative pivot could be certified")
    # Pack a^i b^j gamma^k at index i+j*STRIDE+k*STRIDE^2, with c=1.
    shape = (arb_poly([0, 1]), arb_poly([0]*STRIDE+[1]), arb_poly(1))
    spin = arb_poly([0]*STRIDE**2+[1])
    eta = [arb_poly(0) for _ in row]
    for i, value in zip((i for i in range(4) if i != pivot), shape, strict=True):
        eta[i] = value
    eta[pivot] = -sum(value*coefficient for value, coefficient in zip(eta, row, strict=True))*(1/row[pivot])
    velocities = ((eta[0]-positions[0][1]*spin, eta[1]+positions[0][0]*spin),
                  (eta[2]-positions[1][1]*spin, eta[3]+positions[1][0]*spin),
                  (arb_poly(0), spin), (arb_poly(0), arb_poly(0)))
    distances = pair_distance_data(positions)
    gravity = gravity_ratio(velocities, distances)
    forms = packed_potential_forms(positions, velocities, distances, gravity, ORDER)
    for order, polynomial in forms.items():
        for index, coefficient in enumerate(polynomial.coeffs()):
            k, remainder = divmod(index, STRIDE**2)
            j, i = divmod(remainder, STRIDE)
            if i+j+k > order-2 and not coefficient.is_zero():
                raise ArithmeticError("A packed homogeneous coefficient exceeded its degree")
    return forms, velocities, gravity


def verify_taylor(positions):
    """Check one normalized velocity against the independent Cartesian recurrence."""
    points = tuple(tuple(value.mid() for value in point) for point in positions)
    forms, velocities, gravity = potential_forms(points)
    velocity_input = arb(1)/2
    time_scale = 1/gravity(velocity_input).sqrt()
    initial = tuple(value for point in points[:2] for value in point)
    initial += tuple(time_scale*component(velocity_input) for velocity in velocities[:3] for component in velocity)
    coefficients, _ = inertia_coefficients(initial, ORDER, False)
    for order, form in forms.items():
        expected = coefficients[order].value*order*(order-1)/8
        error = time_scale**(order-2)*form(velocity_input)-expected
        if not (error.contains(0) and error.abs_upper() < arb("1e-30")):
            raise ArithmeticError(f"The rank-one order-{order} potential form failed its independent check")


def verify_pair_rate_comparison(positions):
    """Exclude the reference pair by its rate relative to the other five pairs."""
    affine = affine_dependence(positions)
    weights = {pair: inverse**3 for pair, (_, inverse) in pair_distance_data(positions).items()}
    products = {(i, j): affine[i]*affine[j] for i, j in PAIRS}
    first, second = (0, 1), (0, 2)
    difference = products[first]-products[second]
    if difference.contains(0):
        raise ArithmeticError("The pair-rate comparison needs distinct affine products")
    nu = (weights[first]-weights[second])/difference
    mu = weights[first]-nu*products[first]
    residuals = [abs(weights[pair]-mu-nu*products[pair]) for pair in PAIRS]
    if not (residuals[-1] > 4 and sum(residuals[:-1]) < arb("0.001")):
        raise ArithmeticError("The pair-rate comparison did not exclude the reference pair")
    print("Pair-rate comparison excludes the reference pair throughout the rank-one shape enclosure")


def projective_chart(polynomial, degree, fixed):
    """Dehomogenize the chosen shape coordinate while retaining the spin coefficients."""
    axes = tuple(i for i in range(3) if i != fixed)
    spin_coefficients = []
    for k in range(degree+1):
        length = degree-k
        coefficients = [[arb(0) for _ in range(length-i+1)] for i in range(length+1)]
        for i in range(length+1):
            for j in range(length-i+1):
                indices = (i, j, length-i-j)
                coefficients[indices[axes[0]]][indices[axes[1]]] += polynomial[i+j*STRIDE+k*STRIDE**2]
        spin_coefficients.append(tuple(map(arb_poly, coefficients)))
    return tuple(spin_coefficients)


def exclude_directions(forms, fixed):
    """Subdivide the two free slopes and enclose both candidate spins in every box."""
    charts = {order: projective_chart(polynomial, order-2, fixed) for order, polynomial in forms.items()}
    constant, middle, leading = charts[4]
    leading = leading[0][0]
    if not leading > 0:
        raise ArithmeticError("The noncentral spin coefficient must be positive")

    def evaluate(coefficients, x, y):
        result = arb(0)
        for coefficient in reversed(coefficients):
            result = result*x+coefficient(y)
        return result

    pending = [((fmpq(0), fmpq(0)), (fmpq(1), fmpq(1)), 0)]
    processed = 0
    while pending:
        center, radius, depth = pending.pop()
        processed += 1
        x, y = (arb(arb(a), arb(b)) for a, b in zip(center, radius, strict=True))
        roots = spin_roots(evaluate(constant, x, y), evaluate(middle, x, y), leading)
        if not roots:
            continue
        polynomials = tuple(arb_poly([evaluate(coefficient, x, y) for coefficient in values])
                            for order, values in charts.items() if order > 4)
        if all(any(not polynomial(root).contains(0) for polynomial in polynomials) for root in roots):
            continue
        if depth >= 40:
            raise ArithmeticError(f"Unresolved projective direction box at {center} with radii {radius}")
        axis = 0 if radius[0] >= radius[1] else 1
        halves = tuple(value/2 if i == axis else value for i, value in enumerate(radius))
        for sign in (-1, 1):
            new_center = tuple(value+sign*halves[i] if i == axis else value for i, value in enumerate(center))
            pending.append((new_center, halves, depth+1))
    return processed


if __name__ == "__main__":
    with ctx.workprec(192):
        positions, contraction, shift = certify_branch("1e-7", "5e-8")
        print("Certified an asymmetric rank-one branch on 0.31 +/- 1e-7")
        print(f"Contraction bound {contraction}; relative displacement bound {shift}")
        verify_pair_rate_comparison(positions)
        verify_taylor(positions)
        forms, _, _ = potential_forms(positions)
        counts = tuple(exclude_directions(forms, i) for i in range(3))
        print(f"Order seven excludes every stationary-reference velocity in the enclosure. Projective boxes by chart {counts}")
