"""Verify neighborhood rigidity at the three nonsquare equal-mass central shapes.

Check homogeneous quadratic rank witnesses at the kite and the collinear
configuration. At the equilateral triangle with a central body, verify the
nonresonance and the cubic coefficients for the remaining linear modes.
Check the third harmonics against the full quadratic spectrum needed
when the equal masses are perturbed.
Also certify the Morse indices of the three nonsquare shape Hessians.
Run with requirements.txt and requirements-audit.txt.
"""

from itertools import combinations, combinations_with_replacement

from flint import arb, arb_mat, nmod_mat
import sympy as sp

from central_equal_mass import (
    COLLINEAR_PRIME, COLLINEAR_RESIDUE, ISOSCELES_PRIME, ISOSCELES_RESIDUE,
    collinear_geometry_certificate, collinear_residue, isosceles_geometry_certificate, isosceles_residue,
)
from macaulay_certificate import macaulay_matrix
from rectangle_pilot import require


def shape_hessian_pivots(positions, modes):
    """Enclose the leading principal minors on the given shape basis."""
    basis = (*modes, *(tuple((-y, x) for x, y in mode) for mode in modes))
    directions = arb_mat(list(zip(*(tuple(value for point in mode for value in point)
                                   for mode in basis), strict=True)))
    metric = directions.transpose() * directions
    require(metric.det() > 0, "The four shape modes must be independent")
    inertia = sum(x*x+y*y for x, y in positions)
    potential = arb(0)
    pair_sum = arb_mat(4, 4)
    for i, j in combinations(range(4), 2):
        x = positions[i][0]-positions[j][0]
        y = positions[i][1]-positions[j][1]
        square = arb(x*x+y*y)
        radius = square.sqrt()
        require(radius > 0, "The geometry box must be collision-free")
        potential += 1/radius
        pair_hessian = arb_mat([[3*x*x/square-1, 3*x*y/square],
                                [3*x*y/square, 3*y*y/square-1]]) / radius**3
        relative_basis = arb_mat([[mode[i][k]-mode[j][k] for mode in basis] for k in range(2)])
        pair_sum += relative_basis.transpose() * pair_hessian * relative_basis
    hessian = pair_sum + metric * (potential/inertia)
    signs = [1]
    for size in range(1, 5):
        minor = arb_mat([[hessian[i, j] for j in range(size)] for i in range(size)]).det()
        require(not minor.contains(0), "A leading principal minor has unresolved sign")
        signs.append(1 if minor > 0 else -1)
    return tuple(left*right for left, right in zip(signs[:-1], signs[1:], strict=True))


def verify_morse_indices(collinear, kite):
    """Use the isolated physical parameter boxes for real Hessian signs."""
    def interval(bounds):
        lower, upper = map(arb, bounds)
        return lower.union(upper)

    s = interval(collinear["inner_radius_interval"])
    collinear_positions = tuple((x, 0) for x in (-1, -s, s, 1))
    collinear_modes = tuple(tuple((x, 0) for x in values)
                            for values in ((s, -1, 1, -s), (1, -1, -1, 1)))
    collinear_pivots = shape_hessian_pivots(collinear_positions, collinear_modes)
    require(collinear_pivots == (1, 1, -1, -1), "Incorrect collinear Morse index")

    z = interval(kite["base_root_interval"])
    t = interval(kite["positive_axis_parameter_interval"])
    half = arb(1)/2
    kite_positions = (((t-2)/4, 0), ((t+2)/4, 0), (-t/4, z/2), (-t/4, -z/2))
    g, h = (t-1)/(2*z), (t+1)/(2*z)
    kite_modes = (((1, 0), (0, 0), (-half, -g), (-half, g)),
                  ((0, 0), (1, 0), (-half, -h), (-half, h)))
    kite_pivots = shape_hessian_pivots(kite_positions, kite_modes)
    require(kite_pivots.count(-1) == 1, "Incorrect concave kite Morse index")
    return collinear_pivots, kite_pivots


def quadratic_generators(prime, geometry, count):
    """Reduce the shape Hessian and its derivative forms in the given residue field."""
    positions, modes, inverse_cubes, lam = geometry

    def matrix(rows):
        return nmod_mat(rows, prime)

    basis = (*modes, *(tuple((-y, x) for x, y in mode) for mode in modes))
    basis_columns = [tuple(component for point in vector for component in point) for vector in basis]
    directions = matrix([list(row) for row in zip(*basis_columns, strict=True)])
    scale = matrix([[x] for point in positions for x in point])
    spin = matrix([[a] for x, y in positions for a in (-y, x)])
    require(all(sum(vector[k] for vector in positions) % prime == 0 for k in range(2))
            and all(sum(point[k] for point in vector) % prime == 0 for vector in basis for k in range(2))
            and not any((directions.transpose()*scale).entries())
            and not any((directions.transpose()*spin).entries()), "Invalid shape basis at the residue point")
    metric = directions.transpose()*directions
    hessian = metric*lam
    forces = [[0, 0] for _ in positions]
    for (i, j), inverse_cube in zip(combinations(range(4), 2), inverse_cubes, strict=True):
        dx, dy = (a-b for a, b in zip(positions[i], positions[j], strict=True))
        pair_square = (dx*dx+dy*dy) % prime
        require(pair_square**3*inverse_cube**2 % prime == 1, "Invalid force magnitude at the residue point")
        delta = matrix([[dx], [dy]])
        relative_basis = matrix([[vector[i][k]-vector[j][k] for vector in basis] for k in range(2)])
        pair_hessian = (delta*delta.transpose())*(3*inverse_cube*pow(pair_square, -1, prime))
        pair_hessian -= matrix([[inverse_cube, 0], [0, inverse_cube]])
        hessian += relative_basis.transpose()*pair_hessian*relative_basis
        for k, component in enumerate((dx, dy)):
            forces[i][k] -= inverse_cube*component
            forces[j][k] += inverse_cube*component
    require(all((a+lam*q) % prime == 0 for force, point in zip(forces, positions, strict=True)
                for a, q in zip(force, point, strict=True)), "The residue point is not central")

    acceleration = metric.inv()*hessian*pow(lam, -1, prime)
    coriolis = matrix([[2*int(i+2 == j)-2*int(j+2 == i) for j in range(4)] for i in range(4)])
    dynamics = matrix([[0]*4 + [int(i == j) for j in range(4)] for i in range(4)] +
                      [[int(acceleration[i, j]) for j in range(4)] +
                       [int(coriolis[i, j]) for j in range(4)] for i in range(4)])
    shape_form = matrix([[int(hessian[i, j]) if i < 4 and j < 4 else 0 for j in range(8)] for i in range(8)])
    variables = sp.symbols("z0:8")
    generators = []
    for _ in range(count):
        shape_form = dynamics.transpose()*shape_form+shape_form*dynamics
        homogeneous = sum(int(shape_form[i, j])*(1 if i == j else 2)*variables[i]*variables[j]
                          for i in range(8) for j in range(i, 8))
        generators.append((sp.Poly(homogeneous.subs(variables[-1], 1), *variables[:-1], domain=sp.ZZ), 2))
    return generators, variables[:-1]


def verify_rank(prime, geometry, count):
    generators, variables = quadratic_generators(prime, geometry, count)
    coefficients = macaulay_matrix(generators, variables, 5, prime)
    rows, columns = coefficients.shape
    echelon, rank = nmod_mat(rows, columns, coefficients.ravel().tolist(), prime).rref()
    require(rank == rows, "The degree-five derivative matrix must have full row rank")
    pivots = []
    for i in range(rows):
        pivots.append(next(j for j in range(pivots[-1]+1 if pivots else 0, columns) if echelon[i, j]))
    determinant = int(nmod_mat(rows, rows, coefficients[:, pivots].ravel().tolist(), prime).det())
    require(determinant != 0, "The selected degree-five minor must be nonzero")
    return rows, columns, determinant


def verify_triangle():
    """Verify all root and coefficient conditions by reduction at a split prime."""
    h = sp.sqrt(3)
    e, a, p = sp.symbols("e a p")
    lam = 1+1/h
    hessian = sp.Matrix([[(9+3*h)/2, 18], [18, 36+4*h]])
    require(sp.simplify(hessian.det()).is_negative, "The triangle block must have one negative mode")
    metric = sp.diag(3, 12)
    acceleration = (metric.inv()*hessian/lam).applyfunc(sp.simplify)

    def mode_matrix(frequency):
        return sp.diag(-frequency**2+2*frequency, -frequency**2-2*frequency)-acceleration

    characteristic = sp.expand(mode_matrix(e).det())
    expected = e**4+(sp.Rational(3, 2)-h)*e**2+(-5+2*h)*e-21+12*h
    require(sp.expand(characteristic-expected) == 0,
            "Unexpected characteristic polynomial on one cyclic eigenspace")
    mode = sp.Matrix([acceleration[0, 1], mode_matrix(e)[0, 0]])

    points = tuple(map(sp.Matrix, ((1, 0), (-sp.S.Half, h/2), (-sp.S.Half, -h/2), (0, 0))))
    stretch = sp.Matrix([[1, sp.I], [sp.I, -1]])
    mean = p*sp.Matrix([1, -sp.I])
    directions = tuple(a*stretch*point+mean for point in points[:3]) + (-3*mean,)
    cubic = sp.S.Zero
    quadratic_forces = [sp.zeros(2, 1) for _ in points]
    for i, j in combinations(range(4), 2):
        displacement, direction = points[i]-points[j], directions[i]-directions[j]
        radius = displacement.norm()
        radial = displacement.dot(direction)
        cubic += (3*radial*direction.dot(direction)/radius**5-5*radial**3/radius**7)/2
        inverse_cube_first = -3*radial/radius**5
        inverse_cube_second = (15*radial**2/radius**7-3*direction.dot(direction)/radius**5)/2
        quadratic_force = inverse_cube_second*displacement+inverse_cube_first*direction
        quadratic_forces[i] -= quadratic_force
        quadratic_forces[j] += quadratic_force
    cubic = sp.expand(cubic)
    expected = (-15+5*h)*a**3/2-18*a*a*p-72*a*p*p-480*p**3
    require(sp.expand(cubic-expected) == 0, "The cyclic cubic did not agree with the pair potential")

    force = (metric.inv()*sp.Matrix([cubic.diff(a), cubic.diff(p)])/(2*lam))
    for direction, acceleration_term in zip(directions, quadratic_forces, strict=True):
        opposite_basis = direction.jacobian((a, p)).conjugate()
        require(all(sp.simplify(value) == 0 for value in opposite_basis*force-acceleration_term/lam),
                "The cyclic second-order force did not agree with the Cartesian force")

    substitution = {a: mode[0], p: mode[1]}
    force = force.subs(substitution, simultaneous=True)
    response = mode_matrix(-2*e)
    numerator = response.det()*cubic.subs(substitution, simultaneous=True)
    numerator += (2*mode.T*hessian*response.adjugate()*force)[0]
    numerator = sp.rem(sp.expand(sp.cancel(numerator, extension=h)), characteristic, e, extension=h)

    prime, residue_h = 337, 292
    roots = (19, 132, 257, 266)

    def reduce(value):
        rational = sp.Rational(sp.expand(value).subs(h, residue_h))
        return int(rational.p)*pow(int(rational.q), -1, prime) % prime

    require(residue_h**2 % prime == 3 and sp.isprime(prime), "Invalid residue field for the cyclic calculation")
    require(all(reduce(characteristic.subs(e, root)) == 0 for root in roots), "The cyclic quartic must split")
    differences = {(x-y) % prime for x, y in combinations(roots, 2)}
    differences |= {(-value) % prime for value in differences}
    require(len(differences) == 12 and 0 not in differences
            and all(3*root % prime not in differences | {0} and -2*root % prime not in roots for root in roots),
            "A quadratic frequency or second harmonic is resonant")
    signed_roots = (*roots, *((-root) % prime for root in roots))
    quadratic_sums = {(first+second) % prime
                      for first, second in combinations_with_replacement(signed_roots, 2)}
    require(len(set(signed_roots)) == 8 and all(3*root % prime not in quadratic_sums for root in roots),
            "A third harmonic is resonant with the full quadratic spectrum")
    cross_terms = tuple(reduce((mode.subs(e, first).T*hessian*mode.subs(e, second))[0])
                        for first, second in combinations(roots, 2))
    cubic_terms = tuple(reduce(numerator.subs(e, root)) for root in roots)
    require(all(cross_terms) and all(cubic_terms), "A mixed quadratic or second-order corrected cubic vanished")
    return roots, cross_terms, cubic_terms


def main():
    collinear = collinear_geometry_certificate()
    kite = isosceles_geometry_certificate()
    collinear_pivots, kite_pivots = verify_morse_indices(collinear, kite)
    print(f"Shape Hessian pivot signs, collinear {collinear_pivots}, kite {kite_pivots}")
    for name, prime, geometry, count in (
            ("collinear", COLLINEAR_PRIME, collinear_residue(COLLINEAR_PRIME, COLLINEAR_RESIDUE), 9),
            ("concave kite", ISOSCELES_PRIME, isosceles_residue(ISOSCELES_PRIME, *ISOSCELES_RESIDUE), 10)):
        rows, columns, determinant = verify_rank(prime, geometry, count)
        print(f"{name}: order {count+2}, rank {rows} of {rows} by {columns}, minor {determinant} modulo {prime}")
    roots, cross_terms, cubic_terms = verify_triangle()
    print(f"equilateral with center: roots {roots}, mixed terms {cross_terms}, cubic numerators {cubic_terms} modulo 337")
    print("The third harmonics avoid the full quadratic spectrum modulo 337")


if __name__ == "__main__":
    main()
