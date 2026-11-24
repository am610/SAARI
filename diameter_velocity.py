"""Certify local velocity exclusions for the two orbit extremum tests.

Use the existing reversing witness, build the homogeneous diameter
equations in a complete regular velocity chart, and enclose both spin
roots on the two real projective charts. Separately, verify a shape-only
exclusion for the squared-distance rate test. Run with requirements-audit.txt.
"""

from itertools import combinations

from flint import arb, arb_mat, arb_poly, ctx, fmpq
import sympy as sp

from inertia_jet_witness import REVERSING, certify, inertia_coefficients


PAIRS = tuple(combinations(range(4), 2))
ORDER = 12
STRIDE = ORDER+1
SHAPE_RADIUS = "1e-10"


def verify_collinear_rank_factor():
    """Verify the Descartes sign calculation for the positive collinear gaps."""
    a, c, h = sp.symbols("a c h")
    force_left = -1/a**2+1+1/(1+c)**2
    force_right = -1/(1+a)**2-1+1/c**2
    determinant = (a-c-2)*force_right-(a-c+2)*force_left
    factor = sp.cancel(-determinant*a**2*c**2*(a+1)**2*(c+1)**2/(a-c))
    coefficients = sp.Poly(factor.subs(a, c+h), c)
    if (coefficients.degree() != 8 or
            sp.expand(coefficients.nth(0)+h*(h-2)*(h+1)**2) != 0 or
            sp.expand(coefficients.nth(1)+2*(h-2)*(h+1)*(h*h+3*h+1)) != 0 or
            any(not all(value > 0 for value in sp.Poly(coefficients.nth(i), h).coeffs()) or
                coefficients.nth(i).subs(h, 0) <= 0 for i in range(2, 9))):
        raise ArithmeticError("The exact collinear rank factor did not verify")


def pair_distance_data(points):
    pair_geometry = {}
    for i, j in PAIRS:
        difference = tuple(a-b for a, b in zip(points[i], points[j], strict=True))
        square = sum(value*value for value in difference)
        if not square > 0:
            raise ArithmeticError("The shape box must be separated from collisions")
        pair_geometry[i, j] = (square, 1/square.sqrt())
    return pair_geometry


def affine_dependence(points):
    """Return the alternating signed triangle areas for four planar points."""
    affine = []
    for i in range(4):
        (ax, ay), (bx, by), (cx, cy) = (point for j, point in enumerate(points) if j != i)
        affine.append((-1)**i*((bx-ax)*(cy-ay)-(by-ay)*(cx-ax)))
    return tuple(affine)


def gravity_ratio(velocities, pair_geometry):
    potential = sum(inverse for _, inverse in pair_geometry.values())
    norm = sum((velocities[i][k]-velocities[j][k])**2 for i, j in PAIRS for k in range(2))*(arb(1)/4)
    return norm*(1/potential)


def force_geometry(points):
    """Enclose equal-mass forces, centered positions and distance data."""
    acceleration = [[arb(0), arb(0)] for _ in points]
    pair_geometry = pair_distance_data(points)
    for (i, j), (_, inverse) in pair_geometry.items():
        difference = tuple(a-b for a, b in zip(points[i], points[j], strict=True))
        for k, value in enumerate(difference):
            force = inverse**3*value
            acceleration[i][k] -= force
            acceleration[j][k] += force
    center = tuple(sum(point[k] for point in points)/4 for k in range(2))
    centered = tuple(tuple(value-mean for value, mean in zip(point, center, strict=True)) for point in points)
    return acceleration, centered, pair_geometry


def verify_shape_hessian_bound():
    """Certify the fourth-order shape test for every angular momentum in a rational box."""
    radius = arb("1e-5")
    coordinates = ((-14, -91), (-71, -19), (-52, -63), (-9, -28))
    points = tuple(tuple(arb(fmpq(value, 100))+arb(0, radius) for value in point) for point in coordinates)
    acceleration, centered, pair_geometry = force_geometry(points)
    squares = tuple(square for square, _ in pair_geometry.values())
    if any((left-right).contains(0) for left, right in combinations(squares, 2)):
        raise ArithmeticError("The Hessian box must have six distinct distances")

    potential = sum(inverse for _, inverse in pair_geometry.values())
    inertia = sum(value**2 for point in centered for value in point)
    horizontal_force = tuple(f+potential*q/inertia for force, point in zip(acceleration, centered, strict=True)
                             for f, q in zip(force, point, strict=True))
    gradient_squared = sum(value**2 for value in horizontal_force)
    if not gradient_squared > 0:
        raise ArithmeticError("The Hessian box must be noncentral")

    bound = arb_mat(8, 8)
    for (i, j), (_, inverse) in pair_geometry.items():
        difference = tuple(a-b for a, b in zip(points[i], points[j], strict=True))
        for axis in range(2):
            for other_axis in range(2):
                coefficient = 3*difference[axis]*difference[other_axis]*inverse**5
                if axis == other_axis:
                    coefficient -= inverse**3
                bound[2*i+axis, 2*i+other_axis] += coefficient
                bound[2*j+axis, 2*j+other_axis] += coefficient
                bound[2*i+axis, 2*j+other_axis] -= coefficient
                bound[2*j+axis, 2*i+other_axis] -= coefficient
    for index in range(8):
        bound[index, index] += gradient_squared/potential

    normals = ((1, 0)*4, (0, 1)*4, tuple(value for point in centered for value in point),
               tuple(value for x, y in centered for value in (-y, x)), horizontal_force)
    for normal in normals:
        # This augmentation vanishes on the horizontal potential-level tangent space.
        weight = arb(100)/sum(value**2 for value in normal)
        for row in range(8):
            for column in range(8):
                bound[row, column] += weight*normal[row]*normal[column]
    for size in range(1, 9):
        minor = arb_mat([[bound[row, column] for column in range(size)] for row in range(size)])
        if not minor.det() > 0:
            raise ArithmeticError(f"The Hessian positivity certificate failed at minor {size}")
    print(f"Excluded all real velocities through order four in a shape box of radius {radius.str(1, radius=False)}")


def verify_pair_rate_shape_bound():
    """Exclude the reference pair throughout a rational shape box using orders one to three."""
    radius = arb("1e-4")
    points = tuple(tuple(arb(value)+arb(0, radius) for value in point)
                   for point in (("0.2", "0.3"), ("0.8", "-0.2")))
    points += ((arb(1), arb(0)), (arb(0), arb(0)))
    acceleration, centered, pair_geometry = force_geometry(points)

    affine = affine_dependence(points)
    columns = tuple((arb(1), pair_geometry[i, j][1]**3, affine[i]*affine[j]) for i, j in PAIRS)
    retained, reference = columns[:-1], columns[-1]
    if arb_mat(retained[:3]).det().contains(0):
        raise ArithmeticError("The retained pair-rate columns must span three dimensions")
    for i, j in combinations(range(len(retained)), 2):
        first, second = retained[i], retained[j]
        right = sum(abs(arb_mat((first, second, other)).det()) for k, other in enumerate(retained)
                    if k not in (i, j))
        if not abs(arb_mat((first, second, reference)).det()) < right:
            raise ArithmeticError("The rate comparisons alone must allow the reference pair")

    potential = sum(inverse for _, inverse in pair_geometry.values())
    inertia = sum(value**2 for point in centered for value in point)
    force_perp = tuple(tuple(f+potential*x/inertia for f, x in zip(force, point, strict=True))
                       for force, point in zip(acceleration, centered, strict=True))
    perp_norm = sum(value**2 for force in force_perp for value in force)
    if not perp_norm > 0:
        raise ArithmeticError("The pair-rate box must be noncentral")

    critical_speed = (acceleration[3][0]-acceleration[2][0])/potential
    if not 0 < critical_speed < 2:
        raise ArithmeticError("The example must satisfy the unprojected relative speed bound")
    bx, by = (a-b for a, b in zip(force_perp[2], force_perp[3], strict=True))
    diagonal_x = critical_speed-2+1/inertia+bx**2/perp_norm
    diagonal_y = critical_speed-2+by**2/perp_norm
    off_diagonal = bx*by/perp_norm
    determinant = diagonal_x*diagonal_y-off_diagonal**2
    if not (diagonal_x > 0 and determinant > 0):
        raise ArithmeticError("The pair-rate speed bound did not exclude the reference pair")
    print(f"Excluded the reference pair by the projected speed bound in a shape box of radius {radius.str(1, radius=False)}")


def complete_velocity_chart(points):
    """Enclose a full kernel of the two linear velocity constraints on a regular box."""
    acceleration, centered, pair_geometry = force_geometry(points)

    # The first and third inertia derivatives annihilate common rotation.
    # In this gauge the two remaining rows use only velocities of bodies 1 and 2.
    def column(components):
        return tuple(sum(field[i][k]*components[2*i+k] for i in range(2) for k in range(2))
                     for field in (centered, acceleration))

    # Set the second shape coordinate to one. In this packed polynomial,
    # t^i (t^STRIDE)^j represents a^i omega^j. Total degrees stay below STRIDE.
    modes = ((1, 0, 1, 0), (0, 1, 0, -1), (1, 0, -1, 0), (0, 1, 0, 1))
    columns = tuple(map(column, modes))
    for i, j in combinations(range(4), 2):
        left, right = columns[i], columns[j]
        pivot = left[0]*right[1]-left[1]*right[0]
        if not pivot.contains(0):
            break
    else:
        raise ArithmeticError("The shape box has no certified rank-two velocity pivot")

    free, other = (k for k in range(4) if k not in (i, j))
    shape = arb_poly([0, 1])
    spin = arb_poly([0]*STRIDE+[1])
    coefficients = [arb_poly(0) for _ in modes]
    coefficients[free], coefficients[other] = shape, arb_poly(1)
    coefficients[i] = arb_poly([(right[0]*columns[k][1]-right[1]*columns[k][0])/pivot for k in (other, free)])
    coefficients[j] = arb_poly([(left[1]*columns[k][0]-left[0]*columns[k][1])/pivot for k in (other, free)])
    eta = tuple(sum(weight*mode[k] for weight, mode in zip(coefficients, modes, strict=True)) for k in range(4))
    velocity = ((eta[0]-points[0][1]*spin, eta[1]+points[0][0]*spin),
                (eta[2]-points[1][1]*spin, eta[3]+points[1][0]*spin),
                (arb_poly(0), spin), (arb_poly(0), arb_poly(0)))
    return velocity, pair_geometry, gravity_ratio(velocity, pair_geometry), pivot


def unpack(polynomial, degree):
    """Return the coefficients of omega as univariate polynomials in a."""
    if any(not coefficient.is_zero() for index, coefficient in enumerate(polynomial.coeffs())
           if sum(divmod(index, STRIDE)) > degree):
        raise ArithmeticError("An energy-homogeneous Taylor coefficient exceeded its degree")
    return tuple(arb_poly([polynomial[j*STRIDE+i] for i in range(degree-j+1)]) for j in range(degree+1))


def packed_potential_forms(points, velocities, pair_geometry, gravity, order):
    """Keep the caller's velocity monomial encoding through the pair Taylor recurrence."""
    series = [[tuple(arb_poly([x]) for x in point), velocity]
              for point, velocity in zip(points, velocities, strict=True)]
    squared = {pair: [] for pair in PAIRS}
    inverse_cube = {pair: [] for pair in PAIRS}
    forms = {}
    last = order-2
    for n in range(last+1):
        forces = [[arb_poly(0), arb_poly(0)] for _ in points]
        potential = arb_poly(0)
        for (i, j), (square, inverse) in pair_geometry.items():
            differences = [tuple(series[i][k][a]-series[j][k][a] for a in range(2)) for k in range(n+1)]
            s, c = squared[i, j], inverse_cube[i, j]
            s.append(sum(differences[k][a]*differences[n-k][a] for k in range(n+1) for a in range(2)))
            c.append(arb_poly([inverse**3]) if n == 0 else
                     sum((k+2*n)*s[k]*c[n-k] for k in range(1, n+1))*(-1/(2*n*square)))
            potential += sum(s[k]*c[n-k] for k in range(n+1))
            if n+2 <= last:
                for a in range(2):
                    force = sum(differences[k][a]*c[n-k] for k in range(n+1))
                    forces[i][a] -= force
                    forces[j][a] += force
        if n >= 2:
            forms[n+2] = potential
        if n+2 <= last:
            for coefficients, force in zip(series, forces, strict=True):
                coefficients.append(tuple(value*gravity*(arb(1)/((n+1)*(n+2))) for value in force))
    return forms


def potential_forms(points):
    velocities, pair_geometry, gravity, pivot = complete_velocity_chart(points)
    packed = packed_potential_forms(points, velocities, pair_geometry, gravity, ORDER)
    return {order: unpack(value, order-2) for order, value in packed.items()}, velocities, gravity, pivot


def cross_check(points):
    """Compare all homogeneous forms with the independent Cartesian inertia recurrence."""
    forms, velocities, gravity, _ = potential_forms(points)
    a, spin = arb(1)/3, -arb(2)/3

    def evaluate(coefficients):
        return sum(value(a)*spin**k for k, value in enumerate(coefficients))

    time_scale = 1/evaluate(unpack(gravity, 2)).sqrt()
    initial = tuple(value for point in points[:2] for value in point)
    initial += tuple(time_scale*evaluate(unpack(value, 1)) for velocity in velocities[:3] for value in velocity)
    jets, _ = inertia_coefficients(initial, ORDER, False)
    for order, coefficients in forms.items():
        expected = jets[order].value*order*(order-1)/8
        difference = time_scale**(order-2)*evaluate(coefficients)-expected
        if not (difference.contains(0) and difference.abs_upper() < arb("1e-40")):
            raise ArithmeticError(f"The homogeneous potential form of order {order} failed its independent check")


def spin_roots(constant, linear, leading):
    """Enclose both real quadratic roots, including an unresolved double root."""
    discriminant = linear**2-4*leading*constant
    if discriminant < 0:
        return ()
    # Evaluate endpoints before taking the union. A discriminant ball
    # crossing zero can still contain real roots with arbitrarily small separation.
    radical = discriminant.sqrt() if discriminant > 0 else arb(0).union(discriminant.upper().sqrt())
    return tuple((-linear+sign*radical)/(2*leading) for sign in (-1, 1))


def exclude_slopes(forms, swap_coordinates):
    """Exclude every slope in one of the charts b=1 and a=1."""
    if swap_coordinates:
        # Each omega^j coefficient is homogeneous of degree order-2-j in (a,b).
        forms = {order: tuple(arb_poly([value[k] for k in range(order-2-j, -1, -1)])
                              for j, value in enumerate(coefficients))
                 for order, coefficients in forms.items()}
    constant, middle, leading = forms[4]
    spin_coefficient = leading[0]
    if not spin_coefficient > 0:
        raise ArithmeticError("The fourth derivative must have a strictly positive spin coefficient")
    higher = tuple(forms[order] for order in (6, 8, 10, 12))
    pending = [(fmpq(0), fmpq(1), 0)]
    processed = 0
    while pending:
        center, radius, depth = pending.pop()
        processed += 1
        slope = arb(arb(center), arb(radius))
        roots = spin_roots(constant(slope), middle(slope), spin_coefficient)
        if not roots:
            continue
        polynomials = tuple(arb_poly([coefficient(slope) for coefficient in values]) for values in higher)
        if all(any(not polynomial(root).contains(0) for polynomial in polynomials) for root in roots):
            continue
        if depth >= 40:
            raise ArithmeticError(f"Unresolved real slope interval at {center} with radius {radius}")
        half = radius/2
        pending.extend(((center-half, half, depth+1), (center+half, half, depth+1)))
    return processed


def main():
    verify_collinear_rank_factor()
    with ctx.workprec(320):
        verify_shape_hessian_bound()
        verify_pair_rate_shape_bound()
        certify(REVERSING, reversing=True)
        a, b = map(arb, REVERSING[:2])
        points = ((a, b), (a, -b), (arb(1), arb(0)), (arb(0), arb(0)))
        cross_check(points)
        radius = arb(SHAPE_RADIUS)
        box = tuple(tuple(x+arb(0, radius) for x in point) for point in points[:2])+points[2:]
        forms, _, _, pivot = potential_forms(box)
        counts = tuple(exclude_slopes(forms, swap) for swap in (False, True))
        print(f"Excluded every stationary-reference velocity through order twelve in the shape box of radius {SHAPE_RADIUS}")
        print(f"Linear pivot {pivot}; processed {counts[0]} and {counts[1]} intervals in the two slope charts")


if __name__ == "__main__":
    main()
