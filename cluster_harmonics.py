"""Verify the leading tidal harmonics for the collision-limit exclusions.

The exterior body is on the horizontal axis at unit distance. Other
distances and the exterior mass multiply the coefficients by nonzero
constants. The equilateral inner triangle has unit inertia.
"""

from itertools import combinations

import sympy as sp

from rectangle_pilot import require


def verify_equilateral():
    h = sp.sqrt(3)
    points = tuple(sp.Matrix(point)/h for point in ((1, 0), (-sp.S.Half, h/2), (-sp.S.Half, -h/2)))
    stretch, shear = sp.diag(1, -1), sp.Matrix([[0, 1], [1, 0]])
    basis = tuple(tuple(matrix*point for point in points) for matrix in (stretch, shear))
    shape_hessian = 3*sp.eye(2)
    for i, j in combinations(range(3), 2):
        delta = points[i]-points[j]
        directions = sp.Matrix.hstack(*(mode[i]-mode[j] for mode in basis))
        require(sp.simplify(delta.dot(delta)) == 1, "The normalized triangle side is not one")
        shape_hessian += directions.T*(3*delta*delta.T-sp.eye(2))*directions
    require(shape_hessian.applyfunc(sp.simplify) == 9*sp.eye(2)/2,
            "The inner equilateral Hessian did not verify")

    c, s = sp.symbols("c s", real=True)
    rotation = sp.Matrix([[c, -s], [s, c]])
    displacements = tuple(rotation*point for point in points)
    quadratic = sum((3*point[0]**2-point.dot(point))/2 for point in displacements)
    cubic = sum((3*point[0]*point.dot(point)-5*point[0]**3)/2 for point in displacements)
    require(sp.expand(quadratic-(c*c+s*s)/4) == 0,
            "The equilateral quadrupole is not isotropic")
    require(sp.expand(cubic+5*(c**3-3*c*s*s)/(8*h)) == 0,
            "The equilateral cubic does not have the required third harmonic")


def verify_weighted_equilateral_spectrum():
    """Compute the shape characteristic polynomial at arbitrary positive masses."""
    masses = sp.symbols("m1:4", positive=True)
    total = sum(masses)
    points = tuple(sp.Matrix(point) for point in ((0, 0), (1, 0), (sp.S.Half, sp.sqrt(3)/2)))
    hessian = total*sp.eye(6)
    for i, j in combinations(range(3), 2):
        direction = points[i]-points[j]
        block = 3*direction*direction.T-sp.eye(2)
        left, right = slice(2*i, 2*i+2), slice(2*j, 2*j+2)
        hessian[left, left] += masses[j]*block
        hessian[left, right] -= masses[j]*block
        hessian[right, right] += masses[i]*block
        hessian[right, left] -= masses[i]*block

    center = sum((mass*point for mass, point in zip(masses, points, strict=True)), sp.zeros(2, 1))/total
    rotation = sp.Matrix([[0, -1], [1, 0]])
    radial = sp.Matrix.vstack(*(point-center for point in points))
    spin = sp.Matrix.vstack(*(rotation*(point-center) for point in points))
    for direction, eigenvalue in ((radial, 3*total), (spin, 0)):
        require((hessian*direction-eigenvalue*direction).applyfunc(sp.simplify) == sp.zeros(6, 1),
                "Radial and spin eigenvalues at the weighted equilateral triangle")
    for direction in (sp.Matrix([1, 0]*3), sp.Matrix([0, 1]*3)):
        require((hessian*direction-total*direction).applyfunc(sp.expand) == sp.zeros(6, 1),
                "Translation eigenvalues at the weighted equilateral triangle")

    trace = sp.expand(sp.trace(hessian)-5*total)
    squared_trace = sp.expand(sp.trace(hessian*hessian)-11*total**2)
    determinant = (trace**2-squared_trace)/2
    pair_weights = sum(masses[i]*masses[j] for i, j in combinations(range(3), 2))
    require(sp.expand(trace-3*total) == 0, "Trace of the weighted equilateral shape Hessian")
    require(sp.expand(determinant-sp.Rational(27, 4)*pair_weights) == 0,
            "Determinant of the weighted equilateral shape Hessian")
    beta = sp.Symbol("beta")
    quarter_frequency = sp.Rational(1, 256)-sp.Rational(1, 16)+sp.Rational(27, 4)*beta
    require(sp.solve(quarter_frequency, beta) == [sp.Rational(5, 576)],
            "Mass ratio for the quarter-frequency star resonance")


def verify_radial_coefficients():
    t = sp.Symbol("t", real=True)
    frequency_squared = sp.Symbol("a", positive=True)
    for degree, expected in ((2, -14), (3, -26)):
        harmonic = sp.cos(degree*sp.sqrt(frequency_squared)*t)
        coefficient = -2*(degree+1)*harmonic+2/frequency_squared*sp.diff(harmonic, t, 2)
        require(sp.expand(coefficient-expected*harmonic) == 0, "The radial harmonic coefficient changed")


def verify_equilateral_cubic_formula():
    """Check the rotating block, adjoint coefficients, and cubic force weights."""
    b, c, omega = sp.symbols("b c omega")
    masses = (1-b-c, b, c)
    vertices = (1, omega, -1-omega)

    def reduce_phases(value):
        return sp.rem(sp.expand(value), omega**2+omega+1, omega)

    columns = []
    for differences in ((0, 1, 0), (0, 0, 1)):
        force = [-sum(masses[j]*(vertices[j]-vertices[i])**2*(differences[j]-differences[i])/2
                      for j in range(3)) for i in range(3)]
        columns.append(sp.Matrix([force[1]-force[0], force[2]-force[0]]).applyfunc(reduce_phases))
    block = sp.Matrix.hstack(*columns)
    formula = sp.Rational(3, 2)*sp.Matrix([
        [-c+(c-1)*omega, c*(omega+2)],
        [b*(1-omega), 1-2*b+(1-b)*omega],
    ])
    require((block-formula).applyfunc(sp.expand) == sp.zeros(2), "Off-diagonal circular Hessian block")

    product = (block*block.subs(omega, -1-omega)).applyfunc(reduce_phases)
    beta = b+c-b*b-b*c-c*c
    eigenvalue = sp.Rational(9, 4)-sp.Rational(27, 4)*beta
    require(sp.expand(product[1, 0]-sp.Rational(27, 4)*b*((1-b)*(omega+1)-c)) == 0
            and sp.expand(eigenvalue-product[1, 1]-sp.Rational(27, 4)*c*(c-1+b*(omega+1))) == 0,
            "Factored equation for the resonant mode")
    adjoint_matrix = sp.Matrix([[-44, 17], [33, -12]])
    require(adjoint_matrix*sp.Matrix([-sp.Rational(23, 11), -5]) == sp.Matrix([7, -9]),
            "Adjoint response on the two circular components")
    require(sp.Rational(23, 22)-sp.Rational(17, 18) == sp.Rational(10, 99),
            "Cubic coefficient from the adjoint response and exterior potential")


def verify_collinear():
    points = tuple(sp.Matrix([x/sp.sqrt(2), 0]) for x in (-1, 0, 1))
    mode = tuple(x/sp.sqrt(6) for x in (1, -2, 1))
    kappa = 5/sp.sqrt(2)
    hessian = kappa*sp.eye(2)
    for i, j in combinations(range(3), 2):
        delta = points[i]-points[j]
        distance = delta.norm()
        hessian += (mode[i]-mode[j])**2*(3*delta*delta.T/distance**5-sp.eye(2)/distance**3)
    first, second = sp.Rational(29, 5), -sp.Rational(7, 5)
    require((hessian/kappa).applyfunc(sp.simplify) == sp.diag(first, second), "Invalid collinear shape Hessian")

    s, u = sp.symbols("s u")
    gyroscopic = sp.Matrix([[s*s-first, -2*s], [2*s, s*s-second]])
    characteristic = u*u-2*u/5-sp.Rational(203, 25)
    require(sp.expand(gyroscopic.det()-characteristic.subs(u, s*s)) == 0,
            "Unexpected collinear characteristic polynomial")
    pairing = 4*first*u+second*(u-first)**2
    require(sp.rem(pairing, characteristic, u) == 972*u/25-sp.Rational(7308, 125)
            and sp.resultant(pairing, characteristic, u) != 0 and characteristic.subs(u, -1) != 0,
            "The collinear shape frequencies or pairings do not verify")


def verify_collinear_star_resonance():
    """Check the gap Laplacian and arbitrary-mass collinear shape resonance."""
    m1, m2, m3, p, q, r, a, b = sp.symbols("m1 m2 m3 P Q R a b")
    x = sp.Matrix([0, a, a+b])
    masses = (m1, m2, m3)
    pairs = {(0, 1): p, (1, 2): q, (0, 2): r}
    laplacian = [sum(masses[j]*pairs[tuple(sorted((i, j)))]*(x[i]-x[j])
                     for j in range(3) if j != i) for i in range(3)]
    gaps = sp.Matrix([[ (m1+m2)*p+m3*r, m3*(r-q)],
                      [m1*(r-p), (m2+m3)*q+m1*r]])
    difference = sp.Matrix([laplacian[1]-laplacian[0], laplacian[2]-laplacian[1]])
    require((difference-gaps*sp.Matrix([a, b])).applyfunc(sp.expand) == sp.zeros(2, 1),
            "Weighted gap matrix for the signed collinear triple")

    k, s, u = sp.symbols("k s u")
    characteristic = u*u+(2-k)*u+1+k-2*k*k
    gyro = sp.Matrix([[s*s-1-2*k, -2*s], [2*s, s*s-1+k]])
    require(sp.expand(gyro.det()-characteristic.subs(u, s*s)) == 0,
            "Collinear shape characteristic polynomial at arbitrary mass")
    resonance = -256*characteristic.subs(u, -sp.Rational(1, 16))
    require(sp.expand(resonance-512*k*k+272*k+225) == 0
            and resonance.subs(k, -1) > 0 and resonance.subs(k, 0) < 0 and resonance.subs(k, 1) > 0,
            "Both collinear star resonances lie strictly between -1 and 1")


def verify_weaker_star_response():
    """Check the shape response to a pure circular force at the weaker pole."""
    k, t = sp.symbols("k t", real=True)
    hessian = sp.diag(1+2*k, 1-k)
    rotation = sp.Matrix([[0, -1], [1, 0]])
    operator = -t*t*sp.eye(2)-2*sp.I*t*rotation-hessian
    determinant = t**4-(2-k)*t*t+1+k-2*k*k
    response = operator.adjugate()*sp.Matrix([1, sp.I])
    v = (1-t)**2
    target = sp.Matrix([k-v, sp.I*(-v-2*k)])
    require(sp.expand(operator.det()-determinant) == 0
            and (response-target).applyfunc(sp.expand) == sp.zeros(2, 1),
            "Circular forcing at the weaker star pole")
    potential = (response.T*hessian*response)[0]
    require(sp.expand(response[0]+sp.I*response[1]-3*k) == 0
            and sp.expand(potential-3*k*(2*k*k-k+v*v-2*v)) == 0,
            "Plus displacement and shape potential pairing")


def verify_weaker_path_response():
    """Check the two-component Kepler response at a maximal pole path."""
    t = sp.Symbol("t")
    matrix = sp.Matrix([[t*(t-2)+sp.Rational(3, 2), sp.Rational(3, 2)],
                        [sp.Rational(3, 2), t*(t+2)+sp.Rational(3, 2)]])
    response = -matrix.adjugate()*sp.Matrix([0, 1])
    require(sp.expand(matrix.det()-t*t*(t*t-1)) == 0
            and response[0] == sp.Rational(3, 2)
            and sp.expand(sum(response)-(2*t-t*t)) == 0,
            "Kepler response of the two bounded pairs")


def verify_two_adjacent_pole_coefficients():
    """Check the two weak orders and the first potential correction."""
    n, m, p = sp.symbols("n m p", positive=True)
    orders = sp.solve((2*(n-p)-3*m, 3*p-2*n+2*m), (m, p))
    require(orders == {m: 2*n/5, p: 2*n/5}, "The two weak pole orders coincide")
    t = orders[m]/(2*n)
    determinant = t*t*(t*t-1)
    relative_correction = (2*t-t*t)/(2*determinant)
    force_ratio = sp.Rational(2, 3)**2
    require(relative_correction == -sp.Rational(75, 16)
            and 1+force_ratio*(1+relative_correction) == -sp.Rational(23, 36),
            "First potential correction for two adjacent maximal poles")


def verify_force_free_mixed_response():
    kappa, force = sp.symbols("kappa force", nonzero=True)
    derivative = sp.diag(2*kappa, -kappa)
    response = derivative.inv()*sp.Matrix([force/2, sp.I*force/2])
    pairing = (response.T*derivative*response)[0]
    require(response[0]+sp.I*response[1] == 3*force/(4*kappa)
            and pairing == 3*force**2/(8*kappa),
            "The first force-free shape response has nonzero plus component and potential")


def verify_adjacent_mixed_finite_edge():
    chi, h, f = sp.symbols("chi h f", positive=True)
    potential = f*(chi+2-chi*h)/2
    angular_energy = f*(chi+2+chi*h)/(2*(chi+1))
    inner_energy_factor = chi*(chi+2)
    require(sp.cancel(potential-(1+inner_energy_factor)*angular_energy
                      +inner_energy_factor*f*(1+h)/2) == 0,
            "Inertia and kinetic energy at the finite fourth edge")
    strict_gap = f*chi*(chi+2)*(1-h)/(2*(chi+1))
    require(sp.cancel(potential-angular_energy-strict_gap) == 0,
            "The strict kinetic gap forces the center ratio below one")


def verify_two_binary_multipoles():
    a, b, z = sp.symbols("a b z")

    def opposite_spin_term(degree):
        legendre = sp.Poly(sp.legendre(degree, z), z)
        expanded = sp.expand(sum(coefficient*(a+b)**power*(4*a*b)**((degree-power)//2)
                                 for (power,), coefficient in legendre.terms()))
        return (expanded+expanded.subs(a, -a))/2

    same_spin_fourth = ((a+b)**4+(a-b)**4)/2
    require(sp.expand(same_spin_fourth-(a**4+6*a*a*b*b+b**4)) == 0,
            "Unexpected fourth harmonic for the same spin signs")
    fourth = 35*a**4+18*a*a*b*b+35*b**4
    sixth = (a*a+b*b)*(11*a**4-6*a*a*b*b+11*b**4)
    require(sp.expand(8*opposite_spin_term(4)-fourth) == 0
            and sp.expand(sp.Rational(16, 21)*opposite_spin_term(6)-sixth) == 0,
            "The two opposite-spin harmonic polynomials did not verify")
    first = sp.Poly(35*z*z+18*z+35, z)
    second = sp.Poly((z+1)*(11*z*z-6*z+11), z)
    require(sp.gcd(first, second).degree() == 0, "The fourth and sixth harmonics could vanish together")


def verify_weighted_binary_potential():
    """Check the critical ratio and its curvature for positive weights."""
    a, b, h = sp.symbols("a b h", positive=True)
    potential = a**3/sp.sqrt(h) + b**3/sp.sqrt(1-h)
    ratio = a**2/(a**2+b**2)
    require(sp.simplify(sp.diff(potential, h).subs(h, ratio)) == 0, "Weighted binary critical ratio")
    curvature = 3*(a**2+b**2)**sp.Rational(7, 2)/(4*a**2*b**2)
    require(sp.simplify(sp.diff(potential, h, 2).subs(h, ratio)-curvature) == 0 and curvature.is_positive,
            "Positive weighted binary curvature")


if __name__ == "__main__":
    verify_equilateral()
    verify_weighted_equilateral_spectrum()
    verify_equilateral_cubic_formula()
    verify_collinear()
    verify_collinear_star_resonance()
    verify_weaker_star_response()
    verify_weaker_path_response()
    verify_two_adjacent_pole_coefficients()
    verify_force_free_mixed_response()
    verify_adjacent_mixed_finite_edge()
    verify_radial_coefficients()
    verify_two_binary_multipoles()
    verify_weighted_binary_potential()
    print("Verified the inner triple spectra and the binary and triple tidal harmonics")
