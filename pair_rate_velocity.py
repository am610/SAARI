"""Exclude every velocity at a rate extremum in neighborhoods of two witness shapes.

Rotate and rescale the two recorded equal-mass shape boxes to each of the
six possible reference pairs. Use two pair rates in [-1,1] as coordinates
for the real velocity search, with both roots of the spin quadratic.
Run with requirements-audit.txt.
"""

from itertools import combinations

from flint import arb, arb_mat, arb_poly, ctx, fmpq

from diameter_velocity import (PAIRS, affine_dependence, force_geometry, gravity_ratio,
                               packed_potential_forms, spin_roots)
from inertia_jet_witness import ASYMMETRIC, REVERSING, inertia_coefficients


ORDER = 6
STRIDE = ORDER-1
RADIUS = "1e-8"


def normalize(points, pair):
    """Put the chosen labeled pair at (1,0) and (0,0), preserving orientation."""
    i, j = pair
    origin = points[j]
    x, y = (a-b for a, b in zip(points[i], origin, strict=True))
    length_squared = x*x+y*y
    if not length_squared > 0:
        raise ArithmeticError("The reference distance must be positive")
    result = []
    for k, point in enumerate(points):
        if k not in pair:
            a, b = (value-base for value, base in zip(point, origin, strict=True))
            result.append(((x*a+y*b)/length_squared, (x*b-y*a)/length_squared))
    return (*result, (arb(1), arb(0)), (arb(0), arb(0)))


def rate_coordinates(points, geometry):
    """Solve the affine identity and both linear inertia constraints for three rates."""
    affine = affine_dependence(points)
    columns = [(arb(1), geometry[i, j][1]**3, affine[i]*affine[j]) for i, j in PAIRS]
    choices = [(indices, arb_mat([columns[i] for i in indices]).transpose())
               for indices in combinations(range(5), 3)]
    pivot, matrix = max(choices, key=lambda choice: choice[1].det().abs_lower())
    if matrix.det().contains(0):
        raise ArithmeticError("No complete pair-rate chart in the box")
    free = tuple(i for i in range(5) if i not in pivot)
    right = arb_mat([[-entry for entry in columns[i]] for i in (5, *free)]).transpose()
    solved = matrix.solve(right)
    rates = [arb_poly() for _ in PAIRS]
    rates[5] = arb_poly(1)
    rates[free[0]] = arb_poly([0, 1])
    rates[free[1]] = arb_poly([0]*STRIDE+[1])
    for j, i in enumerate(pivot):
        rates[i] = arb_poly([solved[j, 0], solved[j, 1], *([0]*(STRIDE-2)), solved[j, 2]])
    return dict(zip(PAIRS, rates, strict=True))


def relative_velocities(points, rates):
    """Lift rates to the velocity chart with reference axial rate one and free spin."""
    spin = arb_poly([0]*STRIDE**2+[1])
    axials = [rates[i, 3]-rates[i, 2]+arb_poly(1-x) for i, (x, _) in enumerate(points[:2])]
    transverse = [None, None]
    for i, (x, y) in enumerate(points[:2]):
        if not y.contains(0):
            transverse[i] = (rates[i, 3]-axials[i]*x)*(1/y)
    if any(value is None for value in transverse):
        (x1, y1), (x2, y2) = points[:2]
        height_difference = y1-y2
        if all(value is None for value in transverse) or height_difference.contains(0):
            raise ArithmeticError("The box has no certified noncollinear velocity lift")
        relative = (rates[0, 1]-(axials[0]-axials[1])*(x1-x2))*(1/height_difference)
        if transverse[0] is None:
            transverse[0] = transverse[1]+relative
        else:
            transverse[1] = transverse[0]-relative
    velocities = [(axial-spin*y, vertical+spin*x)
                  for (x, y), axial, vertical in zip(points[:2], axials, transverse, strict=True)]
    return (*velocities, (arb_poly(1), spin), (arb_poly(0), arb_poly(0)))


def reference_jerk(points, velocities, geometry, acceleration):
    """Build the linear squared-distance jerk with the common gravity factor removed."""
    reference = arb_poly(0)
    other = arb_poly(0)
    for (i, j), (_, inverse) in geometry.items():
        x, y = (a-b for a, b in zip(points[i], points[j], strict=True))
        u, v = (a-b for a, b in zip(velocities[i], velocities[j], strict=True))
        jerk = u*inverse**3-(u*x+v*y)*(3*x*inverse**5)
        if i == 2:
            reference -= jerk
        if j == 2:
            reference += jerk
        if i == 3:
            other -= jerk
        if j == 3:
            other += jerk
    ax, ay = (a-b for a, b in zip(acceleration[2], acceleration[3], strict=True))
    return reference-other+3*(velocities[2][0]*ax+velocities[2][1]*ay)


def unpack(polynomial, degree):
    """Group the packed polynomial by spin and the second rate, with first-rate coefficients."""
    for index, value in enumerate(polynomial.coeffs()):
        spin, rest = divmod(index, STRIDE**2)
        second, first = divmod(rest, STRIDE)
        if first+second+spin > degree and not value.is_zero():
            raise ArithmeticError("Unexpected degree in a packed rate polynomial")
    return tuple(tuple(arb_poly([polynomial[i+j*STRIDE+k*STRIDE**2] for i in range(degree-j-k+1)])
                       for j in range(degree-k+1)) for k in range(degree+1))


def at_rates(form, rates):
    """Evaluate the first two coordinates and retain the spin coefficients."""
    a, b = rates
    result = []
    for coefficients in form:
        value = arb(0)
        for polynomial in reversed(coefficients):
            value = value*b+polynomial(a)
        result.append(value)
    return arb_poly(result)


def velocity_forms(points):
    acceleration, _, geometry = force_geometry(points)
    rates = rate_coordinates(points, geometry)
    velocities = relative_velocities(points, rates)
    gravity = gravity_ratio(velocities, geometry)
    potential = packed_potential_forms(points, velocities, geometry, gravity, ORDER)
    radial_force = acceleration[2][0]-acceleration[3][0]
    square_acceleration = 1+velocities[2][1]**2+gravity*radial_force
    jerk = reference_jerk(points, velocities, geometry, acceleration)
    return rates, velocities, gravity, potential, square_acceleration, jerk


def check_taylor(points):
    """Verify the homogeneous forms against the Cartesian recurrence at a point."""
    projected_rates, velocities, gravity, potential, acceleration, jerk = velocity_forms(points)
    rates, spin = (arb(1)/3, arb(2)/5), -arb(3)/7

    def evaluate(poly, degree):
        return at_rates(unpack(poly, degree), rates)(spin)

    time_scale = 1/evaluate(gravity, 2).sqrt()
    initial = tuple(value for point in points[:2] for value in point)
    initial += tuple(time_scale*evaluate(value, 1) for velocity in velocities[:3] for value in velocity)
    inertia, distances = inertia_coefficients(initial, ORDER, False)
    comparisons = [inertia[n].value for n in (1, 2, 3)]
    comparisons.extend(time_scale*evaluate(rate, 1)-distance[1].value/2
                       for rate, distance in zip(projected_rates.values(), distances, strict=True))
    comparisons.extend(time_scale**(n-2)*evaluate(form, n-2)-inertia[n].value*n*(n-1)/8
                       for n, form in potential.items())
    comparisons.extend((time_scale**2*evaluate(acceleration, 2)-distances[-1][2].value,
                        time_scale*evaluate(jerk, 1)-3*distances[-1][3].value))
    if any(not value.contains(0) or not value.abs_upper() < arb("1e-35") for value in comparisons):
        raise ArithmeticError("The rate-extremum chart did not match the Cartesian Taylor data")


def exclude_velocities(points):
    rates, _, _, potential, acceleration, jerk = velocity_forms(points)
    comparisons = [unpack(rate, 1) for rate in rates.values()]
    fourth = unpack(potential[4], 2)
    leading = fourth[2][0][0]
    if not leading > 0:
        raise ArithmeticError("The spin quadratic needs a positive leading coefficient")
    higher = [unpack(potential[n], n-2) for n in range(5, ORDER+1)]
    acceleration = unpack(acceleration, 2)
    jerk = unpack(jerk, 1)
    pending = [((fmpq(0), fmpq(0)), (fmpq(1), fmpq(1)), 0)]
    processed = 0
    while pending:
        center, radius, depth = pending.pop()
        processed += 1
        box = tuple(arb(arb(value), arb(width)) for value, width in zip(center, radius, strict=True))
        predicted_rates = (at_rates(form, box)[0] for form in comparisons)
        if any(rate > 1 or rate < -1 for rate in predicted_rates):
            continue
        quadratic = at_rates(fourth, box)
        roots = spin_roots(quadratic[0], quadratic[1], leading)
        radial_test = at_rates(acceleration, box)
        factor = radial_test[2]/leading
        radial_remainder = arb_poly([radial_test[k]-factor*quadratic[k] for k in (0, 1)])
        jerk_test = at_rates(jerk, box)
        inertia_tests = [at_rates(form, box) for form in higher]
        if all(not radial_test(root).contains(0) or not radial_remainder(root).contains(0) or jerk_test(root) > 0
               or any(not test(root).contains(0) for test in inertia_tests) for root in roots):
            continue
        if depth >= 40:
            raise ArithmeticError(f"Unresolved pair-rate box at {center} with radius {radius}")
        axis = 0 if radius[0] >= radius[1] else 1
        halves = tuple(width/2 if i == axis else width for i, width in enumerate(radius))
        for sign in (-1, 1):
            child = tuple(value+sign*halves[i] if i == axis else value for i, value in enumerate(center))
            pending.append((child, halves, depth+1))
    return processed


def main():
    with ctx.workprec(256):
        triple = ((arb(0), arb(4)/3), (arb(16)/9, arb(0)), (arb(1), arb(0)), (arb(0), arb(0)))
        check_taylor(triple)
        a, b = map(arb, REVERSING[:2])
        centers = (("asymmetric", tuple(map(arb, ASYMMETRIC[:4]))),
                   ("reversing", (a, b, a, -b)))
        for name, center in centers:
            points = ((center[0], center[1]), (center[2], center[3]), (arb(1), arb(0)), (arb(0), arb(0)))
            box = tuple(tuple(value+arb(0, RADIUS) for value in point) for point in points[:2])+points[2:]
            for pair in PAIRS:
                check_taylor(normalize(points, pair))
                processed = exclude_velocities(normalize(box, pair))
                print(f"{name}, reference {pair[0]+1}{pair[1]+1}: excluded through order {ORDER} "
                      f"in {processed} rate boxes", flush=True)


if __name__ == "__main__":
    main()
