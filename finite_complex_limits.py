"""Verify the exact balances at finite complex zeros of pair distances.

The checks use rational Puiseux exponents, symbolic masses and edge-force
coefficients, and the cubic relation at an equal-mass true triple coincidence.
"""

from sympy import I, Function, Matrix, Poly, Rational, cancel, diff, expand, factor, prod, rem, solve, sqrt, symbols, symmetrize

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


def verify_adjacent_boundary():
    """Check the rescaled balances with a possibly nonzero tangential velocity."""
    a, b, c, d, inertia = symbols("A B C D I0", nonzero=True)
    m1, m2, m3, m4 = masses = symbols("m1:5", positive=True)
    total_mass = sum(masses)
    plus, minus = (0, 0, b, c), (0, a, 0, d)
    plus_moment = sum(m*p for m, p in zip(masses, plus, strict=True))
    minus_moment = sum(m*q for m, q in zip(masses, minus, strict=True))
    centered = sum(m*p*q for m, p, q in zip(masses, plus, minus, strict=True))-plus_moment*minus_moment/total_mass
    require(cancel(total_mass*centered-total_mass*m4*c*d+(m3*b+m4*c)*(m2*a+m4*d)) == 0,
            "adjacent boundary inertia")
    at_spectator = solve(centered.subs(c, 0)-inertia, b)
    require(len(at_spectator) == 1 and cancel(at_spectator[0]+total_mass*inertia/(m3*(m2*a+m4*d))) == 0,
            "spectator pole position")
    exterior = tuple((plus[j]-plus[i])*(minus[j]-minus[i]) for i, j in ((1, 2), (0, 3), (1, 3), (2, 3)))
    require(exterior == (-a*b, c*d, c*(-a+d), d*(-b+c)), "spectator squared distances")

    rho = m3/m2
    require(cancel(m3/rho**3-m2/rho**2) == 0, "matched adjacent acceleration coefficients")
    radius, parameter = symbols("r c")
    reciprocal_sum = m1*m2/radius+m1*m3/(-rho*radius+parameter*radius**2)
    require(cancel(reciprocal_sum).subs(radius, 0) == -m1*m2*parameter/rho, "potential residue")

    y, log_b, log_y, rate = symbols("Y beta eta rate", nonzero=True)
    differentiated = -log_b/2-3*log_y/2
    require(solve(differentiated+log_b, log_y) == [log_b/3], "threshold logarithmic velocity")
    require(cancel((log_b/3+log_y-log_b).subs(log_y, log_b/3)) == -log_b/3,
            "threshold acceleration contradiction")

    time = symbols("tau")
    moving_b = b+rate*time
    cube_inverse = (moving_b*y)**Rational(-3, 2)
    total = moving_b*diff(-a*cube_inverse, time)-3*rate*a*cube_inverse-a*diff(moving_b*cube_inverse, time)
    require(expand(total+a*rate*cube_inverse) == 0, "moving boundary third derivative")
    require(expand(diff(moving_b**Rational(3, 2), time, 3)
                   +3*rate**3*moving_b**Rational(-3, 2)/8) == 0, "third primitive of the moving force")
    squared_radius = b+rate*time
    require(expand(-2*a*b*diff(squared_radius**Rational(-3, 2), time)
                   -3*a*b*rate*squared_radius**Rational(-5, 2)) == 0,
            "stationary boundary third derivative")


def verify_potential_level_connections():
    """Check the local connections from the disjoint line and the scale line."""
    epsilon, scale, u, v, a, b = symbols("epsilon scale u v a b", nonzero=True)
    disjoint = scale*(v-u)*(b-a)
    adjacent = scale*u*a
    third = scale*v*b
    require(cancel(third-b*disjoint/(b-a)-b*adjacent/a) == 0, "scaled triangle relation")

    w, eta, f, k, w0, w1, w2, w3, regular, target = symbols("w eta F K w0 w1 w2 w3 h U", nonzero=True)
    potential = w0/(epsilon*a)+w1/(epsilon*f)+w2/w+w3/(w*k)+regular
    collar = cancel((epsilon*(potential-target)).subs(epsilon, w*eta))
    require(expand(collar-w0/a-w1/f-eta*(w2+w3/k)-w*eta*(regular-target)) == 0,
            "disjoint-line junction")
    at_node = {w: 0, eta: 0, f: -w1*a/w0}
    require(collar.subs(at_node) == 0 and diff(collar, f).subs(at_node) == -w0**2/(w1*a**2),
            "disjoint-line implicit derivative")

    sigma, nu, amplitude, n = symbols("sigma nu A N", nonzero=True)
    potential = sigma*(a/epsilon+b/nu+regular)
    from_scale = cancel((potential-target).subs({sigma: w*eta*amplitude, nu: w, epsilon: w*eta}, simultaneous=True))
    from_adjacent = cancel((eta*(potential-target)).subs({sigma: w, nu: w*eta*n, epsilon: w*eta}, simultaneous=True))
    require(expand(from_scale-amplitude*(a+eta*b+w*eta*regular)+target) == 0, "scale-line junction")
    require(expand(from_adjacent-a-b/n-w*eta*regular+eta*target) == 0, "adjacent-line junction")
    connecting_curve = target-amplitude*(a+b/n)
    require(cancel(connecting_curve.subs(amplitude, 1/eta)+from_adjacent.subs(w, 0)/eta) == 0 and
            cancel(connecting_curve.subs(n, 1/eta)+from_scale.subs(w, 0)) == 0,
            "common rational connecting curve")


def verify_fixed_distance_connections():
    """Check the fixed-pair pencil and the conic junction at its scale boundary."""
    x, y, z, s, kappa = symbols("x y z s kappa")
    m1, m2, m3, m4 = symbols("m1:5", positive=True)
    total_mass = m1+m2+m3+m4
    pencil = (m2*(total_mass-m2-m4*s)-total_mass*kappa)*x-m3*(m2+m4*s)*y+m4*((total_mass-m4)*s-m2)*z
    pairing = m2*x+m4*z*s-(m2*x+m3*y+m4*z)*(m2+m4*s)/total_mass
    require(cancel(pencil-total_mass*(pairing-kappa*x)) == 0, "fixed-pair distance line")
    base_z = 1-kappa/m2
    base_y = ((total_mass-m4)*base_z-m2)/m3
    require(cancel(pencil.subs({x: 1, y: base_y, z: base_z})) == 0, "fixed-pair pencil base point")
    triple = pencil.subs({x: 1, y: 1, z: 1})/total_mass
    spectator = pencil.subs({x: 0, y: 1, z: 0})/total_mass
    triple_s = (total_mass*kappa/m1-m2)/m4
    require(cancel(triple.subs(s, triple_s)) == 0 and cancel(diff(triple, s)-m1*m4/total_mass) == 0,
            "disjoint junction parameter")
    require(cancel(spectator.subs(s, -m2/m4)) == 0 and cancel(diff(spectator, s)+m3*m4/total_mass) == 0,
            "scale junction parameter")
    require(expand(pencil.subs({s: -m2/m4, kappa: m2})+total_mass*m2*z) == 0, "exceptional outgoing pencil line")

    a0, b0, c0, d0, inertia, radius = symbols("A0 B0 C0 D0 I R", nonzero=True)
    boundary = m4*c0*((total_mass-m4)*d0-m2*a0)-m3*b0*(m2*a0+m4*d0)-total_mass*inertia
    fixed_third_edge = boundary.subs({a0: 1, b0: -radius**2})
    at_pole = (m2*(m3+m4)-total_mass*inertia/radius**2)/(m4*(m1+m2))
    require(cancel(fixed_third_edge.subs({c0: -radius**2, d0: at_pole})) == 0, "fixed third edge exterior pole")
    fixed_spectator = boundary.subs({c0: radius**2, d0: 1})
    at_shared_pole = m4*(m1+m2)*radius**2/total_mass
    moving_b, = solve(fixed_spectator.subs(inertia, at_shared_pole), b0)
    square_ratio = cancel(-a0*moving_b/(radius**2-moving_b)).subs(a0, 0)
    require(cancel(square_ratio+m3*m4/(m2*(m3+m4))) == 0, "opposite square phases at a shared pole")

    w, eta, a, b, c, regular, target = symbols("w eta a b c h U", nonzero=True)
    sigma, epsilon, nu, root, amplitude, n, k = symbols("sigma epsilon nu lambda A N K", nonzero=True)
    relation = root**2-nu**2+sigma**2/kappa
    potential = sigma*(a/epsilon+b/nu+c/root+regular)-target
    scale_chart = {sigma: w*eta*amplitude, epsilon: w*eta, nu: w, root: w*k}
    adjacent_chart = {sigma: w, epsilon: w*eta, nu: w*eta*n, root: w*k}
    require(cancel(relation.subs(scale_chart, simultaneous=True)/w**2-k**2+1-(eta*amplitude)**2/kappa) == 0,
            "fixed-pair scale conic")
    require(cancel(relation.subs(adjacent_chart, simultaneous=True)/w**2-k**2+eta**2*n**2-1/kappa) == 0,
            "fixed-pair adjacent conic")
    require(cancel(potential.subs(scale_chart, simultaneous=True)-amplitude*(a+eta*(b+c/k)+w*eta*regular)+target) == 0,
            "fixed-pair scale potential")
    require(cancel(eta*potential.subs(adjacent_chart, simultaneous=True)-a-b/n-eta*c/k-w*eta*regular+eta*target) == 0,
            "fixed-pair adjacent potential")


def verify_disjoint_transverse():
    """Check the binary correction elimination and the transverse slope."""
    time, frequency, gravity, offset, slope, exterior = symbols("tau omega gamma S d W", nonzero=True)
    p, q, force = (Function(name)(time) for name in ("p", "q", "f"))
    p_acceleration = -2*frequency*diff(p, time)-Rational(3, 2)*frequency**2*(p+q)
    q_acceleration = 2*frequency*diff(q, time)-Rational(3, 2)*frequency**2*(p+q)+force
    accelerations = {diff(p, time, 2): p_acceleration, diff(q, time, 2): q_acceleration}
    sum_jerk = diff(p_acceleration+q_acceleration, time).subs(accelerations)
    require(expand(sum_jerk-frequency**2*diff(p+q, time)-diff(force, time)-2*frequency*force) == 0,
            "linearized binary radius equation")
    square = offset+slope*time
    balance = 2*exterior*diff(square**Rational(3, 2), time, 3)-4*gravity*diff(sqrt(square), time)/square
    require((4*square**Rational(3, 2)*balance+slope*(3*exterior*slope**2+8*gravity)).simplify() == 0,
            "transverse disjoint-pair slope")

    radius = symbols("r", nonzero=True)
    component, speed, radial_rate = (Function(name)(radius) for name in ("A", "P", "d"))
    small_velocity = radial_rate/component-radius*speed/component**2
    derivatives = {diff(component, radius): 2*speed/radial_rate,
                   diff(speed, radius): (speed-2*gravity*component/radial_rate)/radius}
    force_balance = diff(small_velocity, radius).subs(derivatives)+2*gravity/(radial_rate*component)
    expected = (4*speed/component-4*gravity/radial_rate-4*radius*speed**2/(radial_rate*component**2))
    require(cancel(component*force_balance-diff(radial_rate, radius)+expected) == 0,
            "regularized disjoint-pair radial equation")


def verify_single_bounded_infinity():
    """Check the centered cluster pairing and the first radius correction."""
    p3, p4, q3, q4, radius, exterior, parameter, weight = symbols("P3 P4 Q3 Q4 R H eps w", nonzero=True)
    binary_mass, m3, m4 = symbols("M12 m3 m4", positive=True)
    total_mass = binary_mass+m3+m4
    pairing = m3*p3*q3+m4*p4*q4-(m3*p3+m4*p4)*(m3*q3+m4*q4)/total_mass
    coefficient_3 = (total_mass-m3)*q3-m4*q4
    coefficient_4 = (total_mass-m4)*q4-m3*q3
    require(cancel(total_mass*pairing-m3*p3*coefficient_3-m4*p4*coefficient_4) == 0,
            "three-cluster null inertia")
    require(expand((total_mass-m3)*(total_mass-m4)-m3*m4-total_mass*binary_mass) == 0,
            "three-cluster ratio determinant")
    corrected = radius+parameter*radius**2*exterior/weight
    require(cancel((weight/corrected+parameter*exterior-weight/radius)/parameter**2)
            .subs(parameter, 0) == radius*exterior**2/weight, "first bounded length correction")


def verify_complementary_infinity():
    """Check the two-radius substitution and the half-frequency mismatch."""
    radius, potential, first_weight, second_weight, frequency, parameter = symbols("R U wa wb omega x", nonzero=True)
    second_radius = second_weight*radius/(potential*radius-first_weight)
    require(cancel(diff(second_radius, radius)+first_weight*second_weight/(potential*radius-first_weight)**2) == 0,
            "two-binary radius substitution")
    diagonal = parameter**2+Rational(3, 2)*frequency**2
    product = (diagonal+2*frequency*parameter)*(diagonal-2*frequency*parameter)-Rational(9, 4)*frequency**4
    require(expand(product-parameter**2*(parameter**2-frequency**2)) == 0, "binary correction spectrum")
    mode = -frequency/2
    conservation = 2*radius*(mode**3-frequency**2*mode)/first_weight
    force = (mode+2*frequency)*frequency**2*radius/first_weight
    require(expand(force-2*conservation) == 0 and conservation != 0, "weaker-pole half-frequency mismatch")


def verify_same_edge_infinity():
    """Check the displacement weights and the quadrupole frequency mismatch."""
    m1, m2, m3, m4 = symbols("m1:5", positive=True)
    binary_mass = m1+m2
    total_mass = binary_mass+m3+m4
    weight = m1*m2
    reduced_mass = weight/binary_mass
    first, second = -m2/binary_mass, m1/binary_mass
    require(cancel(m1*first+m2*second) == 0 and cancel(m1*first**2+m2*second**2-reduced_mass) == 0,
            "centered internal displacement weights")
    ratio = symbols("s")
    p3 = -m4*((total_mass-m4)-m3*ratio)
    p4 = m3*((total_mass-m3)*ratio-m4)
    require(expand(p4-p3-binary_mass*(m3*ratio+m4)) == 0, "unique outer pole on the circular line")
    displacement = symbols("x")
    potential_coefficient = sum(m*diff((1-offset*displacement)**Rational(-1, 2), displacement, 2).subs(displacement, 0)/2
                                for m, offset in ((m1, first), (m2, second)))
    force_coefficient = diff((1-second*displacement)**Rational(-3, 2)
                             -(1-first*displacement)**Rational(-3, 2), displacement).subs(displacement, 0)
    require(cancel(potential_coefficient-3*reduced_mass/8) == 0 and cancel(force_coefficient-Rational(3, 2)) == 0,
            "first nonzero tidal coefficients")
    radius, frequency = symbols("R omega", nonzero=True)
    mode = 2*frequency
    conservation = 2*radius*(mode**3-frequency**2*mode)/weight
    force = (mode+2*frequency)*(-4*frequency**2*radius/weight)
    require(expand(conservation-force-28*radius*frequency**3/weight) == 0 and conservation != force,
            "quadrupole frequency mismatch")


def verify_surface_orthogonality():
    """Check the three orthogonality equations for the double-pair types."""
    m1, m2, m3, m4 = masses = symbols("m1:5", positive=True)
    total_mass = sum(masses)
    pairings = ((0, 1), (0, 2), (0, 3))
    products = (m1*m4-m2*m3, m1*m3-m2*m4, m1*m2-m3*m4)
    for (first, second), expected in zip(((0, 1), (0, 2), (1, 2)), products, strict=True):
        left, right = pairings[first], pairings[second]
        inner = total_mass*sum(masses[i] for i in set(left).intersection(right))
        inner -= sum(masses[i] for i in left)*sum(masses[i] for i in right)
        require(expand(inner-expected) == 0, "double-pair mass pairing")


def verify_equal_double_pair_infinity():
    """Check the force moment and the synchronous half-frequency comparison."""
    first, second, center, frequency = symbols("A B Z omega", nonzero=True)
    inverse_cubes = symbols("k0:4")
    offsets = (-Rational(1, 2), Rational(1, 2))
    crossings = [(i, j, center*(j*second-i*first)) for i in offsets for j in offsets]
    potential = sum(square*cube for (_, _, square), cube in zip(crossings, inverse_cubes, strict=True))
    first_force = sum(2*i*center*cube for (i, _, _), cube in zip(crossings, inverse_cubes, strict=True))
    second_force = sum(-2*j*center*cube for (_, j, _), cube in zip(crossings, inverse_cubes, strict=True))
    require(expand(first*first_force+second*second_force+2*potential) == 0, "synchronous crossing force moment")
    mode = -frequency/2
    conservation = mode**3-frequency**2*mode
    force = (mode+2*frequency)*frequency**2/2
    require(expand(force-2*conservation) == 0 and conservation != 0, "synchronous half-frequency mismatch")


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


def verify_equilateral_star_masses():
    """Check the positive coefficient certificate for the leading reciprocal sum."""
    omega = symbols("omega")
    a, b, c = masses = symbols("a b c", positive=True)
    vertices = (1, omega, -1-omega)
    center = sum(mass*vertex for mass, vertex in zip(masses, vertices, strict=True))
    p = tuple(sum(masses)*vertex-center for vertex in vertices)
    diagonal = sum(masses[i]**4*p[(i+1)%3]**2*p[(i+2)%3]**2 for i in range(3))
    mixed = sum(masses[i]**2*masses[j]**2*p[i]*p[j]*p[3-i-j]**2
                for i in range(3) for j in range(i+1, 3))
    polynomial = rem(expand(diagonal-2*mixed), omega**2+omega+1, omega)
    quotient = cancel(polynomial.coeff(omega)/(9*(b-c)*sum(masses)))
    h, k = symbols("h k", nonnegative=True)
    sorted_polynomial = Poly(quotient.subs({a: c+k+h, b: c+k}), h, k, c)
    require(len(sorted_polynomial.terms()) == 28 and all(value > 0 for value in sorted_polynomial.coeffs())
            and sorted_polynomial.coeff_monomial(c**6) == 36, "Positive expansion for sorted triple masses")
    remaining = 9*(a-c)*(a+2*c)*(a**6+a**5*c+4*a**4*c**2+6*a**3*c**3+9*a**2*c**4+9*a*c**5+6*c**6)
    require(expand(polynomial.subs(b, c)-remaining) == 0, "Equilateral star with two equal masses")


def verify_mixed_infinity_mass_conditions():
    """Check the centered spectrum and properness of the mixed mass restrictions."""
    m1, m2, m3 = masses = symbols("m1:4", positive=True)
    k12, k13, k23 = symbols("k12 k13 k23")
    weights = {(0, 1): k12, (0, 2): k13, (1, 2): k23}
    laplacian = Matrix(3, 3, lambda i, j: -masses[j]*weights[tuple(sorted((i, j)))] if i != j else 0)
    for i in range(3):
        laplacian[i, i] = -sum(laplacian[i, j] for j in range(3))
    determinant = sum(laplacian.extract([i, j], [i, j]).det() for i in range(3) for j in range(i+1, 3))
    expected = sum(masses)*(m1*k12*k13+m2*k12*k23+m3*k13*k23)
    require(expand(determinant-expected) == 0, "Determinant in the centered triangle at a mixed pole")

    x, y, q = symbols("x y q")
    reciprocals = (x, y, -x-y)
    inertia = sum(reciprocals[i]**2*reciprocals[(i+1)%3]**2 for i in range(3))
    trace = 2*sum(value**3 for value in reciprocals)
    determinant = 3*sum((reciprocals[i]*reciprocals[(i+1)%3])**3 for i in range(3))
    require(expand(inertia-(x*x+x*y+y*y)**2) == 0, "Equal-mass null inertia condition")
    spectral_remainder = rem(expand((determinant-q*trace**2).subs(x, 1)), y*y+y+1, y)
    require(expand(spectral_remainder-9*(1-4*q)) == 0,
            "Equal masses do not satisfy the distinct mixed-star spectrum")

    omega = symbols("omega")
    cubic_phase = omega**2+omega+1
    square_difference = rem(omega**2-2-2*omega, cubic_phase, omega)
    require(rem(omega*(1+omega)+1, cubic_phase, omega) == 0
            and rem(omega**3-1, cubic_phase, omega) == 0 and square_difference != 0,
            "Mixed adjacent pole coefficient in the nonreal phase case")
    require(Rational(-1, 2)**3 != -2 and Rational(1, 4) != 4,
            "Mixed adjacent pole coefficient in the real phase case")
    a, b = symbols("a b", positive=True)
    cube = rem(expand((a+omega*b)**3), cubic_phase, omega)
    require(expand(cube.coeff(omega)-3*a*b*(a-b)) == 0 and cube.subs(b, a) == -a**3,
            "The nonreal adjacent phase cannot yield a positive real cube")
    auxiliary_mass = (a*b)**Rational(3, 2)/(a+b)**2
    real_ratio = -a*b/(auxiliary_mass*(a+b))
    require(cancel(real_ratio**2-(a+b)**2/(a*b)) == 0
            and cancel(real_ratio**3+(a+b)/auxiliary_mass) == 0,
            "The real adjacent phase requires the zero-force mass relation")


def verify_path_balances():
    m1, m2, m3, m4, beta1, beta2, beta3, b_minus = symbols("m1 m2 m3 m4 r1 r2 r3 B", nonzero=True)

    def acceleration_factor(exponent):
        return exponent*(exponent-1)

    leading_factor = acceleration_factor(Rational(4, 5))
    A = leading_factor*beta1**2*beta2**3/(m3*b_minus)
    C = leading_factor*beta3**2*beta2**3/(m2*b_minus)
    forces = (m1*A/beta1**3 + m4*C/beta3**3)*m2*m3*b_minus/(leading_factor*beta2**3)
    require(cancel(forces-m1*m2/beta1-m3*m4/beta3) == 0, "equal-order path force sum")
    require(acceleration_factor(Rational(1, 2))/acceleration_factor(Rational(5, 4)) == Rational(-4, 5),
            "linear outer component correction")

    p, q = symbols("p q", positive=True)
    h, e = 2-3*p/2, (p-q)/2
    denominator_sum = acceleration_factor(h)+acceleration_factor(p+h)
    require(expand(denominator_sum-(5*(p-Rational(6, 5))**2+Rational(4, 5))/2) == 0,
            "nonzero correction for outer order above one")
    require(solve((p-2+3*q/2, h-e), (p, q)) == {p: Rational(8, 7), q: Rational(4, 7)},
            "outer order above one")
    require(solve((p-2+3*q/2, 1-p-e), (p, q)) == {p: Rational(10, 11), q: Rational(8, 11)},
            "outer order below one")
    at_eight_sevenths = h.subs(p, Rational(8, 7))
    first = 1/acceleration_factor(at_eight_sevenths)
    second = 1/acceleration_factor(Rational(8, 7)+at_eight_sevenths)
    require(first/(first+second) == Rational(3, 2), "middle force cancellation at p = 8/7")
    require(acceleration_factor(Rational(8, 11))+3*acceleration_factor(Rational(10, 11)) < 0,
            "incompatible middle and outer acceleration signs")

    x1, x2, y1, y2 = symbols("x1 x2 y1 y2")
    diagonals = (x2-x1)*(y2-y1) + (x1-x2)*(y2-y1)
    require(expand(diagonals) == 0, "equal-mass cycle has zero inertia")


def verify_nontrue_zeros():
    h, mass, root = symbols("h m beta", nonzero=True)
    require(factor(h*(h-2)/4).subs(h, 2) == 0, "linear physical-time resonance")
    binary_correction = root*(4*mass/root**3-4*mass/(3*root**3))/2
    require(cancel(binary_correction+binary_correction.subs(root, -root)-8*mass/(3*root**2)) == 0,
            "quadratic zero for the sum of two opposite binary roots")

    z = symbols("z1:4", nonzero=True)
    cubes = tuple(value**3 for value in z)
    denominators = tuple(z[i]**5*(cubes[(i+1)%3]-cubes[(i+2)%3]) for i in range(3))
    numerator = sum(denominators[i]*denominators[(i+1)%3] for i in range(3))
    symmetric, remainder, basis = symmetrize(numerator, z, formal=True)
    s1, q, s = (term[0] for term in basis)
    require(remainder == 0 and expand(symmetric.subs(s1, 0)+q**2*(q**6+8*q**3*s**2+9*s**4)) == 0,
            "allowed reciprocal-root ratios for independent circular components")
    products = tuple(prod(z[j]**2 for j in range(3) if j != i) for i in range(3))
    discriminant = 2*sum(value**2 for value in products)-sum(products)**2
    symmetric, remainder, basis = symmetrize(discriminant, z, formal=True)
    s1, q, s = (term[0] for term in basis)
    require(remainder == 0 and expand(symmetric.subs(s1, 0)-q*(q**3+8*s**2)) == 0,
            "allowed reciprocal-root ratios for proportional circular components")
    require(11**2 > 16*7, "the independent values exceed the real cubic discriminant threshold")

    phi = (1+sqrt(5))/2
    beta = Matrix([1, -phi, -phi**2])
    x = Matrix([1, phi, -phi**2])
    cubes = tuple(value**-3 for value in beta)
    force = Matrix([-2*cubes[i]*x[i]+sum(cubes[j]*x[j] for j in range(3) if j != i) for i in range(3)])
    correction = Matrix([beta[i]*force[i]/x[i] for i in range(3)])
    cross = beta.cross(correction).applyfunc(lambda value: expand(value, power_base=True).simplify())
    require(cross == (-10+2*sqrt(5))*Matrix([1, -1, 1]), "the real linear relation requires a degenerate triangle")
    require(any(value.simplify() != 0 for value in x.cross(force)), "the first correction breaks collinearity")


if __name__ == "__main__":
    verify_local_exponents()
    verify_triangle_forces()
    verify_adjacent_boundary()
    verify_potential_level_connections()
    verify_fixed_distance_connections()
    verify_disjoint_transverse()
    verify_single_bounded_infinity()
    verify_complementary_infinity()
    verify_same_edge_infinity()
    verify_surface_orthogonality()
    verify_equal_double_pair_infinity()
    verify_equal_mass_triple()
    verify_equilateral_star_masses()
    verify_mixed_infinity_mass_conditions()
    verify_path_balances()
    verify_nontrue_zeros()
    print("Verified the finite complex balances, the rescaled collision boundaries, and the potential-level junctions.")
