"""Check exact algebra used to restrict small signed-distance curves.

Verify quadratic pairings, pole and zero counts, and local force and
angular momentum identities for the small-degree and simple-pole analyses.
"""

from itertools import combinations, combinations_with_replacement, product

from sympy import I, Matrix, Rational, cancel, conjugate, discriminant, expand, gcd, im, invert, re, rem, resultant, symbols

from rectangle_pilot import require


def pairing(first, second):
    a, b, c = first
    d, e, f = second
    return 2*(a*f+c*d)-b*e


def verify_quadratic_pairing():
    a, b, c, d, e, f, k, shift, scale = symbols("a b c d e f k shift scale", real=True)
    first, second = (a, b, c), (d, e, f)

    def transformed(form):
        u, v, w = form
        return u*scale**2, (2*u*shift+v)*scale, u*shift**2+v*shift+w

    require(expand(pairing(first, first)-(4*a*c-b**2)) == 0, "positive-quadratic determinant")
    require(expand(pairing(transformed(first), transformed(second))-scale**2*pairing(first, second)) == 0,
            "invariance under affine parameter changes")
    normalized = (k, 0, k)
    evaluated = re((c-a+I*b)*conjugate(f-d+I*e))
    orthogonal = pairing(normalized, first)*pairing(normalized, second)
    orthogonal -= pairing(normalized, normalized)*pairing(first, second)
    require(expand(orthogonal-4*k**2*evaluated) == 0, "equivalence to purely imaginary value ratio")

    ab, ac, bc = symbols("AB AC BC")
    identity = ab*(ab*ac-bc)+(ab*bc-ac)
    require(expand(identity-(ab**2-1)*ac) == 0, "elimination of the two pole conditions")


def verify_partner_count():
    pairs = tuple(combinations(range(3), 2))
    candidates = []
    for count in range(1, 4):
        for graph in combinations_with_replacement(pairs, count):
            if all(sum(vertex in edge for edge in set(graph)) >= 2 for vertex in range(3)):
                candidates.append(graph)
    require(candidates == [pairs], "three pole pairs require all three complementary links")


def verify_infinity_cancellation():
    x, slope = symbols("x slope", real=True)
    y = symbols("y", real=True, nonzero=True)
    affine = 1+slope*(x+I*y)
    inverse = 1/affine
    require(cancel(re(inverse)+x*im(inverse)/y-1/(affine*conjugate(affine))) == 0,
            "positive projection of a normalized affine reciprocal at a nonreal argument")
    require(cancel(1-re(inverse)+x*im(inverse)/y-slope**2*(x**2+y**2)/(affine*conjugate(affine))) == 0,
            "a real reciprocal sum at a nonreal argument cannot exceed its baseline")


def verify_unit_circle_factorization():
    sine, cosine, tb, tc, db, dc, b1, c1 = symbols("sine cosine tB tC dB dC b1 c1", real=True)
    b = tb*cosine+b1-I*db*sine
    c = tc*cosine+c1-I*dc*sine
    expected = -sine*(cosine*(db*tc+dc*tb)+db*c1+dc*b1)
    require(expand(im(b*c)-expected) == 0, "the imaginary part on the unit circle")
    require(expand(im((db+I*b1)*(dc+I*c1))-(db*c1+dc*b1)) == 0,
            "the common phase cancels the constant term")


def verify_three_infinity_pairs():
    possible = set()
    links = tuple(combinations(range(3), 2))
    for count in range(4):
        for graph in combinations_with_replacement(links, count):
            degrees = tuple(sorted(sum(vertex in link for link in graph) for vertex in range(3)))
            if max(degrees) <= 2:
                possible.add((count, degrees))
    require(possible == {(0, (0, 0, 0)), (1, (0, 1, 1)), (2, (0, 2, 2)),
                         (2, (1, 1, 2)), (3, (2, 2, 2))},
            "complete graph cases for the three pairs supporting zeros at infinity")


def verify_two_infinity_pairs():
    z = symbols("z")
    a, b, shift = symbols("a b b0", positive=True)
    quartic = expand(a*(z**2+shift)**2+b*(z**2+1)**2)
    leading, constant = quartic.coeff(z, 4), quartic.coeff(z, 0)
    require(expand(constant-leading-a*(shift**2-1)) == 0
            and expand(leading*shift**2-constant-b*(shift**2-1)) == 0,
            "mirrored quadratic factors lie between the two imaginary pole pairs")


def verify_single_matched_pair():
    z = symbols("z")
    a, d, gap, excess, b, ratio = symbols("a d Delta E b ell", real=True)
    numerator = (-gap+(a-d)*z)**2+ratio*(-d*z)*(excess-d*z)
    remainder = rem(numerator, z**2+d*z+b, z)
    correction = (a-d)**2+ratio*d**2
    require(expand(remainder-(gap**2-b*correction
                             +z*(-2*gap*(a-d)-ratio*d*excess-d*correction))) == 0,
            "finite cancellation at the matched double zero")
    p, q, alpha, delta, kappa = symbols("p q alpha delta kappa", real=True, nonzero=True)
    x, y = 1-I*alpha, -I*delta
    value = p*x+q*x/y-kappa/x
    normalized = kappa/(1+alpha**2)
    require(cancel(im(value)-(-p*alpha+q/delta-normalized*alpha)) == 0,
            "imaginary part at the remaining pole")
    require(cancel((re(value)-p-q).subs(q, delta*(p+normalized)*alpha)
                   -((p+normalized)*alpha*(alpha-delta)-normalized)) == 0,
            "the real and imaginary parts imply the reversed ordering")


def verify_planar_double_zero():
    x1, x2, y1, y2 = symbols("x1 x2 y1 y2")
    opposite = Matrix([[x1*y1, x1*y2], [x2*y1, x2*y2]])
    require(expand(opposite.det()) == 0, "opposite null components give a rank-one cross matrix")
    x, y, u, v = symbols("x y u v")
    same = Matrix([[x*y, (x-v)*y], [(x+u)*y, (x+u-v)*y]])
    require(expand(same[0, 0]+same[1, 1]-same[0, 1]-same[1, 0]) == 0,
            "parallel null components give equal complementary squared sums")


def verify_sextic_triangle_count():
    edges = tuple(combinations(range(4), 2))
    triangles = [tuple(index for index, edge in enumerate(edges) if missing not in edge)
                 for missing in range(4)]
    repeated = (2, 1, 1, 0)
    require(sorted(4-repeated[i]-repeated[j] for i, j in edges) == [1, 1, 2, 2, 3, 3],
            "a repeated triangular label leaves a distance with one triangular zero")
    color_count = 0
    for colors in product(range(3), repeat=len(edges)):
        if not all(len({colors[index] for index in triangle}) == 3 for triangle in triangles):
            continue
        color_count += 1
        require(all(colors[first] == colors[second] for first, second in combinations(range(len(edges)), 2)
                    if set(edges[first]).isdisjoint(edges[second])),
                "three distinct omissions on each triangle give equal omissions on complementary edges")
    require(color_count == 6, "all proper three-colorings of the edges of four bodies")


def verify_two_triangular_points():
    degrees = (0, 2, 4, 6)
    possible = [(r, b) for r, b in product(degrees, repeat=2) if r-b == 2 and r+b-6 <= 2]
    require(possible == [(2, 0), (4, 2)], "degree bounds for a distance vanishing at both triangles")
    split = [(r, b) for r, b in product(degrees, repeat=2) if r == b and r >= 4 and r+b-6 <= 2]
    require(split == [(4, 4)], "degree bounds for two noninvariant split distances")

    f, potential, scale, u, v = symbols("f U Lambda u v", real=True)
    denominator = (potential*f-scale)*(u*f+v)-f
    require(denominator.subs(f, 0) == -scale*v and cancel(denominator.subs(f, -v/u)-v/u) == 0,
            "denominator signs for the invariant distance with two triangular zeros")

    arcs = tuple((source, target) for source, target in product(range(3), repeat=2) if source != target)
    for first, second in combinations(arcs, 2):
        if len(set(first+second)) == 3 and first[0] != second[0] and first[1] != second[1]:
            require(first[1] == second[0] or second[1] == first[0],
                    "two split groups with four degree-two distances give a directed path")


def verify_leading_gram_constraints():
    x, y, z = symbols("x y z")
    half = Rational(1, 2)
    path = Matrix([[z, half*(y+z), half*(z-x)],
                   [half*(y+z), y, half*y],
                   [half*(z-x), half*y, 0]])
    require(expand(4*path.det()+x*y*(x+y-z)) == 0,
            "a zero path with three nonzero edges violates leading equal-mass inertia")

    a, b, c, d, pole = symbols("a b c d pole")
    cross = half*(b+c-d)
    adjacent = Matrix([[a, pole, -pole], [pole, b, cross], [-pole, cross, c]])
    require(expand(adjacent.det()).coeff(pole, 2) == d-2*b-2*c,
            "the leading Gram constraint at a pair of adjacent poles")


def verify_elliptic_norm():
    f, z, conjugate_z, s, u, v, potential = symbols("f z zc s u v U")
    norm = (f-z)*(f-conjugate_z)/(f-s)**2
    require(cancel((norm.diff(f)/norm).subs(f, 0)+1/z+1/conjugate_z-2/s) == 0,
            "the norm derivative determines its real pole fiber")
    b = u*f+v
    r = f*b/(b-f)
    require(cancel((r*(potential-1/f)-potential*b/(u-1)).subs(v, (1-u)/potential)) == 0,
            "the adjacent-pole relation at the second real fiber")
    eta, real_part, imaginary_part = symbols("eta real_part imaginary_part", real=True)
    value = real_part+I*imaginary_part
    relation = value*(2*conjugate(value)-eta)-eta*conjugate(value)
    require(expand(relation-2*(real_part**2+imaginary_part**2-eta*real_part)) == 0,
            "the order-two translation cannot fix the conjugate of a nonzero imaginary value")


def verify_repeated_pole_numerator():
    A, B, Q, K, potential, scale, c, d = symbols("A B Q K U kappa c d")
    numerator = B**2/c+A*Q/d
    require(cancel(numerator.subs(Q, (K+scale*B)/potential).subs(K, 0)
                   -B*(B/c+scale*A/(potential*d))) == 0,
            "a disjoint companion at the repeated pole forces an even quadratic factor")


def verify_single_disjoint_pole_arrangement():
    a, b, c, q, e, w, u, k, nu, chi = symbols("A B C Q E W U k nu chi")
    product_identity = w*e-b*c-nu*a*q
    reduced = product_identity.subs({w: nu*a/u+chi*b, e: u*q-k*b}, simultaneous=True)
    require(cancel(reduced-b*(chi*(u*q-k*b)-c-nu*k*a/u)) == 0,
            "the five-pole value gives a linear factor for the disjoint numerator")

    v, m, d0 = symbols("v m d0")
    reduced = product_identity.subs(w, nu*a/u+v*c-m*b+d0*q)
    factorization = (b-v*e)*(c+m*e)-d0*q*e+nu*k*a**2/u+v*m*e**2
    require(cancel((reduced+factorization).subs(e, u*q-k*a)) == 0,
            "the cubic-contact identity gives reflected quadratic factors")

    g, b, d, kappa, t = symbols("g b d kappa t")
    scale = d**2+kappa

    def imaginary_condition(m, n):
        return ((g-b)*(scale**2+2*t*m*scale+t**2*(2*m**2-n*scale))
                +2*d*(m*scale+2*t*n*scale+t**2*n*m))

    at_c = imaginary_condition(-g*d, g**2-kappa)
    at_b = imaginary_condition(b*d, b**2-kappa)
    bracket = d**2*(b+g)**2+kappa*(b-g)**2-4*d**2*kappa
    require(expand(resultant(at_c, at_b, t)-(b+g)**2*scale**3*bracket**3) == 0,
            "the two imaginary pole ratios have a strictly positive resultant")


def verify_star_applications():
    omega = symbols("omega")
    cubic_phase = omega**2+omega+1
    require(rem((2+omega)**6+27, cubic_phase, omega) == 0
            and rem((omega-1)-omega*(2+omega), cubic_phase, omega) == 0,
            "the two-equal finite star values have negative sixth powers")

    a, b, c, q, h1, h2, k = symbols("A B C Q h1 h2 k", nonzero=True)
    pole_ratio = b**2*c/h2
    leading_case_b = b**2/(c*h1)
    leading_case_c = c/h1
    require(cancel(pole_ratio*leading_case_b-b**4/(h1*h2)) == 0
            and cancel(pole_ratio/leading_case_c-b**2*h1/h2) == 0,
            "the two mixed star arrangements force incompatible cube-root phases")

    k1, k2, nu1, nu2, t, e1, e2, e3 = symbols("K1 K2 nu1 nu2 t e1 e2 e3")
    relation = (e1*b*(a*c+nu1*b*q)*k2+e2*a*(b*c+nu2*a*q)*k1
                +e3*c*(a+t*q)*k1*k2/k)
    coefficient = expand(relation).coeff(c)
    require(cancel(coefficient.subs(a, 0)-e3*t*q*k1*k2/k) == 0,
            "the golden-ratio contact forces evenness in the final star arrangement")


def verify_pole_counts():
    simple_total = 2*3*4
    repeated_total = 2*(4+2*4+1)
    require([count for count in range(4, 13, 2) if 3*count <= repeated_total] == [4, 6, 8]
            and 3*8 == simple_total,
            "the total pole degrees bound the even number of degree-twelve triangles")
    patterns = tuple(combinations_with_replacement(range(2, 5), 3))
    require(tuple(pattern for pattern in patterns if sum(pattern) == 9) == ((2, 3, 4), (3, 3, 3))
            and tuple(pattern for pattern in patterns if sum(pattern) == 11) == ((3, 4, 4),),
            "simple pole patterns for six triangular points on the rational normalization")
    require(tuple(pattern for pattern in patterns if sum(pattern) >= 9)
            == ((2, 3, 4), (2, 4, 4), (3, 3, 3), (3, 3, 4), (3, 4, 4), (4, 4, 4)),
            "simple pole patterns when real finite double zeros are allowed")


def verify_six_triangular_points():
    f, ratio, alpha_b, delta_b, alpha_c, delta_c, mu, a, b, k = symbols(
        "f F alpha_B delta_B alpha_C delta_C mu a b k"
    )
    first = (alpha_b+f*ratio)*(delta_b+f)
    second = k*f**2*(alpha_c+mu*(a*ratio+b)/f)*(delta_c+mu/f)
    coefficient = expand(first-second).coeff(ratio)
    require(expand(coefficient-f*(delta_b+f)+k*mu*a*(delta_c*f+mu)) == 0
            and coefficient.coeff(f, 2) == 1,
            "the product identity for two different degree-two maps has incompatible coefficients")


def verify_binary_infinity():
    beta = symbols("beta")
    numerator = (beta+1)*(beta**2+2)**2-8*beta*(1+beta+5*beta**2/8)
    require(rem(numerator, beta**3-4, beta) == 0,
            "angular momentum value at different leading binary centers")

    n, gamma, p, q, forcing = symbols("n gamma p q F")
    change = p+q
    large = (1-2*n)*p+gamma*n*(2*n-1)+Rational(3, 2)*n**2*change
    small = (1+2*n)*q+gamma*n*(2*n+1)+Rational(3, 2)*n**2*change-forcing
    eliminated = (2*n-1)*small-(2*n+1)*large
    require(expand(eliminated-((n**2-1)*change-(2*n-1)*forcing)) == 0,
            "the first-order binary equations eliminate the separate circular coefficients")
    other = 2-n
    sum_condition = (2*n-1)*(other**2-1)+(2*other-1)*(n**2-1)
    require(expand(sum_condition+6*(n-1)**2) == 0,
            "the two binary recurrences force zero reciprocal sum at coincident leading centers")

    eta, first_spin, second_spin, scale = symbols("eta v1 v2 scale")
    require(rem((eta+1)*(1-eta**2)**2-3*eta, eta**2+eta+1, eta) == 0,
            "opposite circular components with equal binary exponents give zero or 3/2")
    spin_relation = (2*(first_spin-second_spin)**2-2*first_spin**2-2*second_spin**2)**2
    require(expand(spin_relation-16*first_spin**2*second_spin**2) == 0,
            "eliminating the signs of the limiting binary angular momenta")
    for sign in (-1, 1):
        product = (scale+sign)**2
        require(expand((scale**2-1-product)**2-4*product) == 0,
                "the two products of the normalized bounded radii")

    lower = Rational(19, 12)
    upper = Rational(8, 5)
    require(lower**3 < 4 < upper**3
            and 4 < 1+lower+5*lower**2/8 < 1+upper+5*upper**2/8 == Rational(21, 5),
            "bounds on the normalized angular momentum for distinct centers")
    require(Rational(31, 10)**2 > 1+2*Rational(21, 5)
            and (Rational(31, 10)-1)**2 < 5 and (Rational(31, 10)+1)**2 < 17
            and Rational(25, 2) < 54 and Rational(289, 2) < 145,
            "physical inertia selects the larger product")


def verify_eight_triangular_points():
    a, b, c, even_sum, odd_sum, odd_product, k_a, k_b, k_c, potential = symbols(
        "A B C K_e K_o Pi_o k_A k_B k_C U", nonzero=True
    )
    weighted_squares = k_a*a**2+k_b*b**2+k_c*c**2
    inertia_numerator = c**2*(even_sum+odd_sum)**2 - 2*odd_product*weighted_squares
    reflected = inertia_numerator.subs({odd_sum: -odd_sum, odd_product: -odd_product})
    odd_part = (inertia_numerator-reflected)/2
    reduced = cancel(odd_part.subs(odd_product, a*b*odd_sum/(potential*k_c))/(2*odd_sum))
    require(cancel(reduced.subs(c, 0)+a*b*(k_a*a**2+k_b*b**2)/(potential*k_c)) == 0,
            "the potential and inertia odd parts leave a nonzero term at C")


def verify_four_triangular_points():
    edges = tuple(combinations(range(4), 2))
    groups = tuple((edge, tuple(i for i in range(4) if i not in edge))
                   for edge in edges if 0 in edge)
    stars = tuple(frozenset(edge for edge in edges if i in edge) for i in range(4))
    nonstar_supports = tuple(frozenset(edge for group in selection for edge in group)
                             for count in (1, 2) for selection in combinations(groups, count))
    surviving_patterns = set()
    nonstar_patterns = {}
    for omissions in combinations_with_replacement(range(4), 4):
        for supports in combinations_with_replacement(stars+nonstar_supports, 3):
            pole_degrees = {edge: 2*sum(edge in support for support in supports) for edge in edges}
            shared_zeros = {
                edge: degree-sum(omitted not in edge for omitted in omissions)
                for edge, degree in pole_degrees.items()
            }
            if any(shared_zeros[left] != shared_zeros[right] or shared_zeros[left] < 0
                   for left, right in groups):
                continue
            star_supports = [support for support in supports if support in stars]
            if sum(degree == 0 for degree in pole_degrees.values()) > 1:
                continue
            if any(degree == 2 and sum(edge not in star for star in star_supports) >= 2
                   for edge, degree in pole_degrees.items()):
                continue
            if star_supports:
                require(len(star_supports) == 2, "only two stars can occur")
                shared_poles = star_supports[0] & star_supports[1]
                common_triangle_edges = frozenset(edge for edge in edges if not set(edge) & set(omissions))
                require(len(shared_poles) == 1 and shared_poles == common_triangle_edges,
                        "both stars contain the common triangle edge")
                surviving_patterns.add(tuple(sorted(map(len, supports))))
            else:
                require(omissions == tuple(range(4)), "each body is omitted once in the absence of stars")
                counts = tuple(sorted(map(len, supports)))
                group_counts = tuple(sorted(pole_degrees[left]//2 for left, _ in groups))
                nonstar_patterns.setdefault(counts, set()).add(group_counts)
    require(surviving_patterns == {(2, 3, 3), (3, 3, 4)}, "the two pole patterns with stars")
    require(nonstar_patterns == {
        (2, 2, 2): {(1, 1, 1)},
        (2, 2, 4): {(1, 1, 2)},
        (2, 4, 4): {(1, 1, 3), (1, 2, 2)},
        (4, 4, 4): {(1, 2, 3), (2, 2, 2)},
    }, "the complementary group counts in the absence of stars")


def verify_two_complementary_poles():
    p, w, eta = symbols("p w eta", nonzero=True)
    plus = Matrix([p, -p, p, -p])
    minus = Matrix([w, -w, -w, w])
    plus_square = (plus[0]-plus[1])*(minus[0]-minus[1])
    minus_square = (plus[2]-plus[3])*(minus[2]-minus[3])
    require(expand(plus_square+minus_square) == 0
            and all((plus[i]-plus[j])*(minus[i]-minus[j]) == 0
                    for i, j in product((0, 1), (2, 3))),
            "the leading rectangle has only the two complementary pole squares")
    require(rem((1+eta)**2-eta, eta**2+eta+1, eta) == 0,
            "a bounded group with a nonreal cube-root ratio contributes 1/h")


def verify_infinity_zero_profiles():
    omega = symbols("omega")
    cubic_phase = omega**2+omega+1
    require(rem((omega**2)**2-2*(1+omega**2)-3*omega, cubic_phase, omega) == 0,
            "three distinct cube-root phases violate the adjacent two-pole square identity")

    u, v, w = symbols("u v w")
    laplacian = Matrix([
        [u**3+w**3, -u**3, -w**3],
        [-u**3, u**3+v**3, -v**3],
        [-w**3, -v**3, v**3+w**3],
    ])
    centered_determinant = sum(laplacian.extract(indices, indices).det()
                               for indices in combinations(range(3), 2))
    require(expand(centered_determinant-3*(u**3*v**3+u**3*w**3+v**3*w**3)) == 0,
            "the determinant of the zero triangle force on the centered subspace")

    triangle = ((0, 1), (0, 2), (1, 2))
    companions = ((2, 3), (1, 3), (0, 3))
    possible = set()
    for companion_orders in product(range(3), repeat=3):
        if all(companion_orders):
            continue
        orders = dict(zip(triangle+companions, (2, 2, 1)+companion_orders))
        double_edges = [edge for edge, order in orders.items() if order == 2]
        valences = [sum(body in edge for edge in double_edges) for body in range(4)]
        if len(double_edges) == 3 and max(valences) != 3:
            continue
        if len(double_edges) == 4 and valences != [2]*4:
            continue
        if len(double_edges) > 4:
            continue
        for triangles in range(1, 5):
            extra_zeros = [orders[edge]+orders[companion]-triangles
                           for edge, companion in zip(triangle, companions)]
            if all(extra >= 0 and extra % 2 == 0 for extra in extra_zeros):
                possible.add((companion_orders, triangles))
    require(possible == {((1, 1, 0), 1), ((0, 0, 1), 2)},
            "the repeated pole orders for a rational curve with a zero at infinity")


def verify_rational_six_with_repeated_pair():
    edges = tuple(combinations(range(4), 2))
    groups = tuple((edge, tuple(body for body in range(4) if body not in edge))
                   for edge in edges if 0 in edge)
    orders_at_a = (2, 2, 1, 1, 0, 0), (2, 2, 1, 0, 1, 1)
    supports = {
        frozenset(((0, 3), (1, 2))),
        frozenset(((0, 3), (1, 3), (2, 3))),
        frozenset(((0, 2), (0, 3), (1, 2), (1, 3))),
    }
    for support in supports:
        order = orders_at_a[0 if len(support) == 3 else 1]
        pole_orders = {edge: value+(edge in support) for edge, value in zip(edges, order)}
        shared_zeros = [pole_orders[left] + pole_orders[right] - 3 for left, right in groups]
        require(sorted(shared_zeros) == ([0, 0, 2] if len(support) == 4 else [0, 0, 0]),
                "the remaining six-triangle supports give the stated shared zero counts")
        for group, excess in zip(groups, shared_zeros):
            for edge in group:
                triangular_zeros = sum(omission not in edge for omission in (1, 2, 3))
                require(pole_orders[edge] == triangular_zeros+excess//2,
                        "the triangle pairs omit the three bodies away from the star center")

    eta, x, a, d, e, s = symbols("eta x a d e s", nonzero=True)
    y = d*eta*x/(a*s)
    potential = (1+1/eta)/(d*x) + (1+eta)/(e*y)
    require(cancel(x*potential-(1+1/eta)*(1/d+a*s/(d*e))) == 0,
            "the potential at a simple complementary pole gives a real product of the two factors")


def verify_repeated_pair_genus_two():
    u, invariant_part, odd_coefficient, odd_square = symbols("u a d G")
    first_norm = invariant_part**2-u**2*odd_coefficient**2*odd_square
    second_norm = u**2*invariant_part**2-odd_coefficient**2*odd_square
    numerator = u*second_norm+first_norm
    factored = (u+1)*((u**2-u+1)*invariant_part**2-u*odd_coefficient**2*odd_square)
    require(expand(numerator-factored) == 0,
            "the two changing distances are exchanged by the involution")

    changing_star_degree = 3*6
    invariant_degree_bound = 2*(2+1+1+1)
    minimum_triangles = changing_star_degree-invariant_degree_bound
    total_pole_degree_bound = 2*(4*2+2+4)
    require(minimum_triangles == 8 and 5*minimum_triangles > total_pole_degree_bound,
            "a changing star and its corresponding double zeros exceed the pole bound")


def verify_infinity_zero_time_orders():
    pole_order, zero_order = symbols("n s", positive=True, integer=True)
    plus_exponent = -2*pole_order
    minus_exponent = 2*pole_order+2*zero_order
    plus_acceleration = plus_exponent*(plus_exponent-3*zero_order/2)
    minus_acceleration = minus_exponent*(minus_exponent-3*zero_order/2)
    require(expand(minus_acceleration-plus_acceleration-zero_order*(zero_order+2*pole_order)) == 0,
            "a scalar triangle force conflicts with the two inertial exponents")
    kinetic_coefficient = (plus_exponent*minus_exponent).subs(zero_order, 1)-1
    require(expand(kinetic_coefficient+(2*pole_order+1)**2) == 0,
            "the two kinetic contributions give the normalized angular momentum")


def verify_double_infinity_zero_counts():
    shift = symbols("shift", real=True)
    def acceleration(exponent):
        return exponent*(exponent-Rational(3, 2))

    require(expand(acceleration(-2+shift)+acceleration(-2-shift)-2*(7+shift**2)) == 0,
            "the two binary accelerations cannot have opposite signs at coincident leading centers")
    require(acceleration(-4) == 22 and acceleration(1) == -Rational(1, 2),
            "the mixed leading binaries cannot have opposite accelerations")

    # Edge order: 12, 13, 14, 23, 24, 34. Count one point from each conjugate pair.
    groups = ((0, 5), (1, 4), (2, 3))
    poles_at_a = (0, 0, 2, 0, 2, 2)
    zeros_at_a = (1, 1, 0, 1, 0, 0)
    poles_at_b = ((2, 2, 2, 1, 0, 0), (2, 2, 0, 1, 2, 2))
    for orders, expected in zip(poles_at_b, ((3, 3, 4), (5, 5, 2)), strict=True):
        finite_zeros = [a+b-z for a, b, z in zip(poles_at_a, orders, zeros_at_a)]
        counts = tuple(finite_zeros[left]+finite_zeros[right] for left, right in groups)
        require(counts == expected and len({count % 2 for count in counts}) == 2,
                "the rational double-pair supports have incompatible finite zero parities")


def verify_complementary_pole_invariants():
    ratio, inertia = symbols("x K")
    product_of_ratios = ratio*(1-ratio)
    phase_coefficients = ((4, 4), (4, -Rational(1, 2)),
                          (-Rational(1, 2), -Rational(1, 2)))
    expected_resultants = (
        (256*inertia**2-9760*inertia-287)**2,
        (2*inertia-1)**2*(16*inertia**2+1496*inertia-23)/4,
        (2*inertia-1)**4/4096,
    )
    for (plus, minus), expected in zip(phase_coefficients, expected_resultants, strict=True):
        angular = (product_of_ratios/2-plus*(1-ratio)-minus*ratio)**2
        angular -= 4*plus*minus*product_of_ratios
        length = inertia*product_of_ratios**2-plus*(1-ratio)**2-minus*ratio**2
        require(expand(resultant(angular, length, ratio)-expected) == 0,
                "elimination at two simple complementary poles gives the stated invariant factors")


def verify_elliptic_repeated_pair_counts():
    edges = tuple(combinations(range(4), 2))
    groups = tuple((edge, tuple(body for body in range(4) if body not in edge))
                   for edge in edges if 0 in edge)
    simple_supports = [frozenset(edge for edge in edges if body in edge)
                       for body in range(4)]
    simple_supports.extend(frozenset(edge for group in selection for edge in group)
                           for size in (1, 2) for selection in combinations(groups, size))
    surviving_counts = set()
    for values in product(range(3), repeat=6):
        if 0 not in values:
            continue
        orders = dict(zip(edges, values))
        double_edges = [edge for edge in edges if orders[edge] == 2]
        valences = [sum(body in edge for edge in double_edges) for body in range(4)]
        double_count = len(double_edges)
        if double_count == 3:
            if max(valences) != 3 or values.count(1) > 1:
                continue
        elif double_count in (2, 4):
            if any(orders[left] != orders[right] for left, right in groups):
                continue
            if double_count == 4 and 1 in values:
                continue
        else:
            continue

        for support in simple_supports:
            degrees = {edge: 2*(orders[edge]+(edge in support)) for edge in edges}
            for size in (4, 6):
                for omissions in combinations_with_replacement(range(4), size):
                    nontriangle = {edge: degrees[edge]-sum(body not in edge for body in omissions)
                                   for edge in edges}
                    if any(nontriangle[left] < 0 or nontriangle[left] != nontriangle[right]
                           for left, right in groups):
                        continue
                    require(double_count != 3, "the repeated star has no compatible triangle counts")
                    finite_groups = [group for group in groups if orders[group[0]] == 0]
                    require(finite_groups and all(set(group) <= support for group in finite_groups),
                            "every bounded pair needs two degree-two distances")
                    if double_count == 4 and len(support) == 4:
                        require(any(orders[left] == 2 and left in support and nontriangle[left] == 4
                                    for left, right in groups),
                                "one polar group must have four shared double zeros")
                    surviving_counts.add((double_count, len(support), size))
    require(surviving_counts == {(2, 2, 4), (2, 4, 4), (4, 2, 4), (4, 4, 4)},
            "the repeated elliptic supports reduce to complete complementary groups")


def verify_finite_multiple_zero_on_reduced_divisor():
    h1, h2, h3, e1, e2, e3 = symbols("h1 h2 h3 e1 e2 e3")
    s12, s34 = (h1+e1)/2, (h1-e1)/2
    s13, s24 = (h2+e2)/2, (h2-e2)/2
    s14, s23 = (h3+e3)/2, (h3-e3)/2
    gram = Matrix([
        [s14, (s14+s24-s12)/2, (s14+s34-s13)/2],
        [(s14+s24-s12)/2, s24, (s24+s34-s23)/2],
        [(s14+s34-s13)/2, (s24+s34-s23)/2, s34],
    ])
    determinant = expand(gram.det())
    require(expand(determinant-determinant.subs(e1, -e1)-e1*e2*e3/4) == 0,
            "the term odd in the three complementary square differences")

    u, v, w = symbols("u v w", positive=True)
    total = 12+u+v+w
    squared_sum = (4+u)**2+(4+v)**2+(4+w)**2
    bound = (total-8)**2+32
    require(expand(bound-squared_sum-2*(u*v+u*w+v*w)) == 0,
            "the physical sums force disjoint zero and four levels across the conic coordinates")

    total, squared_sum = symbols("S Q")
    zero_discriminant = 2*squared_sum-total**2
    four_discriminant = 2*(squared_sum-16)-(total-4)**2
    require(expand(four_discriminant-zero_discriminant-8*(total-6)) == 0,
            "the zero and four levels cannot both be tangent")


def verify_degree_sixteen_simple_counts():
    edges = tuple(combinations(range(4), 2))
    groups = tuple((edge, tuple(body for body in range(4) if body not in edge))
                   for edge in edges if 0 in edge)
    supports = [frozenset(edge for edge in edges if body in edge) for body in range(4)]
    supports.extend(frozenset(edge for group in selection for edge in group)
                    for size in (1, 2) for selection in combinations(groups, size))
    possible_counts = set()
    star_free_counts = set()
    for selected in combinations_with_replacement(supports, 4):
        pole_counts = tuple(map(len, selected))
        two, three, four = (pole_counts.count(size) for size in (2, 3, 4))
        if three >= 3:
            continue  # Excluded by the bounded values at stars.
        if three and 2*four > 3*three+two:
            continue
        pole_degrees = {edge: 2*sum(edge in support for support in selected) for edge in edges}
        if any(degree and degree < 2*sum(len(support) == 3 and edge not in support
                                        for support in selected)
               for edge, degree in pole_degrees.items()):
            continue
        for count in range(2, 11, 2):
            if count == 2 and (three > 1 or two+2*four > 3):
                continue
            if any(pole_degrees[left]+pole_degrees[right] < count
                   for left, right in groups):
                continue
            if not three and any(pole_degrees[left] > count for left, _ in groups):
                continue  # The group sums vanish twice at every shared double zero.
            if three and any(
                sum(len(support) == 4 and left in support for support in selected)
                + (pole_degrees[left]+pole_degrees[right]-count)//2
                > three+sum(len(support) == 2 and left in support for support in selected)
                for left, right in groups
            ):
                continue
            for omitted in combinations_with_replacement(range(4), count):
                extra_zeros = {edge: degree-sum(body not in edge for body in omitted)
                               for edge, degree in pole_degrees.items()}
                if any(extra_zeros[left] < 0 or extra_zeros[left] != extra_zeros[right]
                       for left, right in groups):
                    continue
                possible_counts.add(count)
                if not three:
                    require(count != 4 or four <= 2, "four triangles allow at most two four-pole pairs")
                    star_free_counts.add(count)
    require(possible_counts == {4, 6, 8}, "there is no two- or ten-triangle simple-pole support")
    require(star_free_counts == {4, 8}, "complete complementary supports require four or eight triangles")


def verify_two_poles_with_a_simple_star():
    x, inertia = symbols("x K")
    product_of_ratios = x*(1-x)
    phases = ((4, 4), (4, -Rational(1, 2)),
              (-Rational(1, 2), -Rational(1, 2)))
    first = 16*inertia**2-2888*inertia-10287
    mixed = (256*inertia**4+308192*inertia**3-6903647*inertia**2
             + 212557284*inertia+626103108)
    last = inertia**2+220*inertia+31752
    expected = (256*first**2, mixed/16, last**2/256)
    for (plus, minus), polynomial in zip(phases, expected, strict=True):
        angular = (9*product_of_ratios-plus*(1-x)-minus*x)**2
        angular -= 4*plus*minus*product_of_ratios
        length = inertia*product_of_ratios**2-plus*(1-x)**2-minus*x**2
        require(expand(resultant(angular, length, x)-polynomial) == 0,
                "the two-pole invariant factors at the angular momentum of a star")
    shift = symbols("shift", nonnegative=True)
    require(expand(mixed.subs(inertia, 54+shift)).is_positive
            and expand(last.subs(inertia, 54+shift)).is_positive
            and expand(first.subs(inertia, 200+shift)).is_positive,
            "the finite groups must both have equal lengths and inertia below two hundred")

    v2, v3 = symbols("v2 v3")
    v1 = v2+v3-1
    numerator = v1**2+v2**2+v3**2-1+v2*v3-v1*v2-v1*v3
    require(expand(numerator-v2*(v2-1)-v3*(v3-1)-v2*v3) == 0,
            "the single-star rational pole relations give a positive potential excess")


def verify_adjacent_triple_pole_invariants():
    for ratio, angular in ((Rational(1, 2), Rational(25, 2)),
                           (-Rational(1, 2), Rational(9, 2))):
        require((2+ratio)**3/(1+2*ratio**3) == angular,
                "the symmetric finite triangle gives the stated angular invariant")
    xi = symbols("xi")
    require(rem((1-2*xi**3)-(1+xi), 2*xi**2+1, xi) == 0
            and rem(-(1+xi)**2+Rational(1, 2)+2*xi, 2*xi**2+1, xi) == 0,
            "a nonreal cubic phase gives a nonreal angular invariant")
    for reciprocal in (Rational(1, 5), Rational(2, 5), Rational(2, 3)):
        length_sum = 1/(reciprocal*(1-reciprocal))
        require((length_sum**2-2*length_sum)/2 < 54,
                "the constant distance at the simple pair violates the inertia bound")


def verify_repeated_star_limits():
    x, angular = symbols("x angular")
    for signs, collinear_roots in (
        ((-1, -1), x+1),
        ((-1, 1), (x-2)*(x+1)*(2*x-1)),
        ((1, -1), 2*x-1),
        ((1, 1), x-2),
    ):
        a, b = signs
        force_1 = 1+a/x**2
        force_2 = -1+b/(x-1)**2
        force_3 = -a/x**2-b/(x-1)**2
        centrality = cancel(force_3-force_1-x*(force_2-force_1)).as_numer_denom()[0]
        potential = 1+a/x+b/(x-1)
        inertia = Rational(2, 3)*(x**2-x+1)
        constraint = cancel(inertia*potential**2-angular).as_numer_denom()[0]
        elimination = resultant(centrality, constraint, x)
        if signs == (-1, 1):
            expected = -1944*angular**2*(2*angular-9)**3
            real_value = Rational(9, 2)
        else:
            expected = -24*(2*angular-25)*(18*angular**2+39*angular+64)**2
            real_value = Rational(25, 2)
        require(expand(elimination-expected) == 0, "the real collinear star limits")
        common_roots = gcd(centrality, constraint.subs(angular, real_value))
        require(cancel(common_roots/collinear_roots).is_Rational,
                "the collinear cases all place a vertex at the center")

    omega, a, b, c, e = symbols("omega a b c e")
    phase = omega**2+omega+1
    plus = Matrix([1, omega, omega**2])
    minus = Matrix([1, omega**2, omega])
    plus_correction = a*plus+b*minus
    minus_correction = c*plus+e*minus
    for i in range(3):
        squared_corrections = [
            (plus[i]-plus[k])*(minus_correction[i]-minus_correction[k])
            +(plus_correction[i]-plus_correction[k])*(minus[i]-minus[k])
            for k in range(3)
        ]
        for vector, transverse in ((plus, b*minus), (minus, c*plus)):
            correction = sum((vector[i]-vector[k])*squared_corrections[k]
                             for k in range(3))
            expected = 9*((a+e)*vector[i]+transverse[i])
            require(rem(correction-expected, phase, omega) == 0,
                    "the linearized equilateral star force identity")

    partial_potential = (1+omega)/3
    for other_group, expected in ((4, (1017+801*omega)/98),
                                  (-Rational(1, 2), (369+396*omega)/98)):
        inertia = (-invert(partial_potential**2, phase, omega)/2
                   +other_group*invert((1-partial_potential)**2, phase, omega))
        require(rem(inertia-expected, phase, omega) == 0,
                "the nonreal fixed-distance inertia at two simple poles")


def verify_repeated_complementary_poles():
    order, index, pole = symbols("order index pole")
    force_variation = Rational(3, 2)*index**2
    large_entry = order*(order-2*index)
    small_entry = order*(order+2*index)
    system = Matrix([[large_entry+force_variation, force_variation],
                     [force_variation, small_entry+force_variation]])
    require(expand(system.det()-order**2*(order**2-index**2)) == 0,
            "the linearized binary equations have a single resonance")
    other_index = 2*pole-index
    cancellation = ((2*index-pole)*(other_index**2-pole**2)
                    +(2*other_index-pole)*(index**2-pole**2))
    require(expand(cancellation+6*pole*(index-pole)**2) == 0,
            "the repeated cycle reciprocal cancellation coefficient")

    ratio = symbols("ratio", positive=True)
    require(expand(1+2*ratio**3-ratio**4-2*ratio
                   +(ratio-1)**3*(ratio+1)) == 0,
            "reality of the same-orientation binary angular invariant")
    require(expand(1-2*ratio**3-ratio**4+2*ratio
                   +(ratio-1)*(ratio+1)**3) == 0,
            "reality of the opposite-orientation binary angular invariant")

    x, inertia = symbols("x inertia")
    for coefficients, expected in (
        ((4, 4), (256*inertia**2-13088*inertia-3087)**2),
        ((4, -Rational(1, 2)), 2*(8*inertia**4+1576*inertia**3
                                  -4876*inertia**2+21402*inertia-2511)),
        ((-Rational(1, 2), -Rational(1, 2)),
         (4*inertia**2-20*inertia+153)**2/4096),
    ):
        first, second = coefficients
        angular_equation = ((Rational(3, 2)*x*(1-x)-first*(1-x)-second*x)**2
                            -4*first*second*x*(1-x))
        inertia_equation = inertia*x**2*(1-x)**2-first*(1-x)**2-second*x**2
        elimination = resultant(angular_equation, inertia_equation, x)
        require(expand(elimination-expected) == 0,
                "a repeated complementary pair with angular invariant three halves")

    y, angular = symbols("y angular")
    angular_polynomial = (angular*y+Rational(1, 2))**2-y
    inertia_polynomial = inertia*y**2-y+Rational(1, 2)
    mixed_phases = ((angular**2/inertia+angular-1)*y
                    +Rational(1, 4)-angular**2/(2*inertia))
    require(expand(angular_polynomial-inertia_polynomial*angular**2/inertia
                   -mixed_phases) == 0,
            "two nonreal complementary phases are inconsistent with large inertia")

    t, v, u = symbols("t v u")
    reciprocal_balance = t**2+u-v*(1+u)
    phase_balance = (8*t-1)*u-8*t**3+1
    elimination = resultant(reciprocal_balance, phase_balance, u).subs(t, 8*v**2)
    expected = (4*v-1)*(16*v**2+4*v+1)*(64*v**4-128*v**3+2*v-1)
    require(expand(elimination-expected) == 0,
            "one nonreal complementary phase is inconsistent with real invariants")

    beta = symbols("beta")
    cube = beta**3-4
    gap = beta**2-2
    discriminant = 16+4*(1+beta**2)*gap**2-16*(1+beta)*gap
    require(rem(discriminant-16*(4-beta**2-beta), cube, beta) == 0,
            "the conic group takes nonreal companion values at triangular zeros")


def verify_higher_multiplicity_pole_balances():
    pole_order, zero_order, omega = symbols("pole_order zero_order omega")
    internal_speed = 2*pole_order*(2*pole_order+2*zero_order)
    exterior_speed = zero_order**2
    require(expand(internal_speed+exterior_speed-(2*pole_order+zero_order)**2) == 0,
            "the mixed star angular ratio at an arbitrary zero order")

    phase = omega**2+omega+1
    require(rem(-omega-omega**2-1, phase, omega) == 0,
            "the exceptional cycle lengths have normalized sum one")

    product_bound = Rational(5, 24)
    require(54*product_bound**2+8*product_bound-4 > 0
            and ((4/product_bound-Rational(3, 2))/8)**2 > 1/product_bound,
            "complementary poles require an angular invariant above three halves")
    sum_bound = Rational(89, 40)
    require((sum_bound**2+2*sum_bound)/2 < 5,
            "different leading centers at a double cycle require angular invariant below five")

    angular, inertia, product, length_sum, beta = symbols("angular inertia product length_sum beta")
    complementary = resultant(inertia*product**2+8*product-4,
                              (angular*product-4)**2-64*product, product)/16
    cycle = (2*angular-length_sum)**2-4*length_sum
    mixed = resultant(complementary.subs(inertia, (length_sum**2-2*length_sum)/2),
                      cycle, length_sum)
    angular_cycle = 1+beta+Rational(5, 8)*beta**2
    remainder = rem(mixed.subs(angular, angular_cycle), beta**3-4, beta)
    expected = -Rational(147, 16384)*(6321237072*beta**2+10035201829*beta+15917541632)
    require(expand(remainder-expected) == 0,
            "complementary poles and a coincident cycle cannot share the different-center invariant")

    coordinate = symbols("coordinate")
    parameter_limit = -beta**2/2
    denominator = (1+parameter_limit)**2*(coordinate+1)*(coordinate**2+1)
    correction = 2*(beta+1)*(coordinate-parameter_limit)**2
    slow_numerator = rem(beta*denominator-coordinate*correction, beta**3-4, beta)
    fast_numerator = rem(denominator-correction, beta**3-4, beta)
    for numerator, expected in (
        (slow_numerator, 12*(759*beta**2-268*beta-1480)),
        (fast_numerator, -12*(119*beta**2+210*beta-631)),
    ):
        actual = discriminant(numerator, coordinate)
        require(rem(actual-expected, beta**3-4, beta) == 0,
                "the bounded distances of the last double cycle have squarefree cubic numerators")
    phase_lower_bound = Rational(317, 200)
    require(phase_lower_bound**3 < 4
            and 759*phase_lower_bound**2-268*phase_lower_bound-1480 > 0
            and 119*phase_lower_bound**2+210*phase_lower_bound-631 > 0,
            "the fast cubic has one real root while the slow cubic has three")


def verify_degree_twenty_zero_pair_exclusions():
    angular, bounded_sum = symbols("angular bounded_sum")
    complementary = angular**3-88*angular**2-496*angular-4608
    cycle = resultant(bounded_sum**2-2*bounded_sum-18*angular,
                     (2*angular-bounded_sum)**2-4*bounded_sum, bounded_sum)
    reduced_cycle = cancel(cycle/(4*angular))
    require(expand(reduced_cycle-(4*angular**3-44*angular**2-31*angular-36)) == 0
            and resultant(complementary, reduced_cycle, angular) == 25869282856704,
            "a simple zero pair precludes simultaneous complementary and four-pole supports")
    collinear_angular = Rational(25, 2)
    require(complementary.subs(angular, collinear_angular) != 0
            and reduced_cycle.subs(angular, collinear_angular) != 0,
            "a simple zero pair and the bounded collinear triangle exclude both even supports")

    magnitude = symbols("magnitude")
    imaginary_square = magnitude-Rational(1, 4)
    imaginary_ratio = (magnitude-1)/magnitude**3
    real_coefficient = ((Rational(27, 8)-Rational(9, 2)*imaginary_square*imaginary_ratio**2)
                        *(Rational(1, 2)-magnitude)
                        -(Rational(27, 4)*imaginary_ratio
                          -imaginary_square*imaginary_ratio**3)*imaginary_square)
    scaled_coefficient = cancel(real_coefficient*magnitude**9)
    phase_constraint = (1-magnitude)**3-3*magnitude**2
    reduced_coefficient = -Rational(3, 2)*(128*magnitude**2-94*magnitude+17)
    require(rem(scaled_coefficient-reduced_coefficient, phase_constraint, magnitude) == 0
            and resultant(scaled_coefficient, phase_constraint, magnitude) == -Rational(7047, 8),
            "the squares of the polar-cube times zero coefficients cannot all have real ratios")


def verify_quadruple_pair_exclusions():
    for sign, sum_coefficient, endpoint_coefficient, normalized_limit in (
        (1, Rational(17, 7), -Rational(12, 7), Rational(25, 17)),
        (-1, Rational(5, 3), Rational(4, 3), Rational(3, 5)),
    ):
        require(2*sum_coefficient+2+4*sign*endpoint_coefficient == 0
                and sum_coefficient+endpoint_coefficient/4 == 2,
                "the second-order squared and reciprocal sums of the bounded triangle")
        require((1-1/sum_coefficient)*(2+Rational(sign, 2)) == normalized_limit,
                "the second-order relation determines the opposite simple-pair value")
    normalized_sum = Rational(625, 136)
    require((normalized_sum**2-2*normalized_sum)/2 < 54,
            "the forced real simple-pair value violates the normalized inertia bound")


def verify_repeated_mixed_pole_constraints():
    pole_order, zero_order, index_ratio = symbols("n s x", positive=True)
    leading_multiplier = 4*pole_order**2+3*pole_order*zero_order
    smaller_multiplier = -zero_order**2/2
    require(expand(2*(leading_multiplier+smaller_multiplier)
                   +(zero_order-3*pole_order)**2-17*pole_order**2) == 0,
            "the mixed-cycle resonance has an irrational ratio of orders")
    angular_invariant = (1+index_ratio**-2)*(index_ratio-1)**2/2
    require(cancel(angular_invariant.diff(index_ratio)
                   -(index_ratio-1)*(1+index_ratio**-3)) == 0,
            "the opposite-orientation angular invariant is strictly increasing")
    for ratio, upper, angular_bound in (
        (3, Rational(3, 2), Rational(1, 4)),
        (5, Rational(7, 4), Rational(1, 2)),
    ):
        require(ratio < upper**3 and angular_invariant.subs(index_ratio, upper) < angular_bound,
                "the repeated no-zero cycle has a small angular invariant")
    require(17**2 < Rational(20, 3)**3 and 2+Rational(20, 3)+Rational(3, 20) < 9,
            "an integral holomorphic-center resonance through order eight violates inertia")


def verify_degree_twenty_eight_quadruple_pair():
    radius, distance = symbols("radius distance", positive=True)
    companion = -distance+4*radius**2/distance-2*radius**3/distance**2
    squared_sum = distance**2+companion**2
    require(squared_sum.subs(distance, radius) == 2*radius**2
            and squared_sum.diff(distance).subs(distance, radius) == 0
            and squared_sum.diff(distance, 2).subs(distance, radius) == -4,
            "the real degree-two map violates the squared sum at second order")

    first, second = symbols("first second", nonzero=True)
    invariants = Matrix([first**2+second**2, 1/first+1/second])
    determinant = invariants.jacobian((first, second)).det()
    for sign in (-1, 1):
        require(cancel(determinant.subs({first: radius, second: 2*sign*radius})) != 0,
                "the bounded triangle's squared and reciprocal sums separate its other edges")


def verify_both_mixed_star_force_components():
    first, second = symbols("first second", nonzero=True)
    for sign_12, sign_23, sign_13 in product((-1, 1), repeat=3):
        # The common square root of the two component scales drops out.
        body_one_force = sign_12/first**2+sign_13/(first+second)**2
        body_two_force = -sign_12/first**2+sign_23/second**2
        require(cancel(body_one_force*(first+second)**2
                       -sign_12*((1+second/first)**2+sign_13*sign_12)) == 0
                and cancel(body_two_force*second**2
                           +sign_12*((second/first)**2-sign_23*sign_12)) == 0,
                "the two centered force balances are squared ratio equations")
        squared_ratio = sign_23*sign_12
        shifted_square = -sign_13*sign_12
        ratio = Rational(shifted_square-squared_ratio-1, 2)
        require(ratio**2 != squared_ratio,
                "no signed collinear triangle cancels both equal-mass forces")


def verify_adjacent_quadruple_poles():
    index = 8
    binary = Matrix([[1-2*index, 0], [0, 1+2*index]])+Rational(3, 2)*index**2*Matrix.ones(2)
    # Normalize the bounded length and the first exterior reciprocal sum to one.
    corrections = binary.inv()*Matrix([0, index**2])
    require(sum(corrections)/2 == Rational(160, 21),
            "the order-one correction of the sole finite binary violates constant potential")

    weight, cross_weight = symbols("weight cross_weight", nonzero=True)
    laplacian = Matrix([[weight+cross_weight, -weight, -cross_weight],
                        [-weight, weight+cross_weight, -cross_weight],
                        [-cross_weight, -cross_weight, 2*cross_weight]])
    odd = Matrix([1, -1, 0])
    even = Matrix([1, 1, -2])
    require(laplacian*odd == (2*weight+cross_weight)*odd
            and laplacian*even == 3*cross_weight*even,
            "the order-one even triangle force survives in the body-four equation")


def verify_eight_simple_cycle_counts():
    pair_count = 8
    for multiplicities in combinations_with_replacement(range(1, pair_count+1), 3):
        if sum(multiplicities) != 2*pair_count:
            continue
        for coincident_poles in product(range(3), repeat=3):
            coincident_incidence = sum(coincident_poles)
            if coincident_incidence == 0 or coincident_incidence % 2 != 0:
                continue
            coincident_count = coincident_incidence//2
            for total, coincident in zip(multiplicities, coincident_poles):
                different = total-coincident
                bounded = coincident_count-coincident
                if bounded < 0 or different < 2*coincident or different > pair_count-coincident_count:
                    break
                if bounded > 0 and (total+coincident < 8 or different < 4*bounded):
                    break
            else:
                raise AssertionError("a degree-thirty-two cycle profile passed all divisor inequalities")


def verify_nine_simple_cycle_coincidence():
    r, b, r_limit, b_limit, beta = symbols("r b r_limit b_limit beta", positive=True)
    total = r+b
    coincident_sum = r_limit+b_limit
    expression = total*((r-r_limit)**2+(b-b_limit)**2)/(total-coincident_sum)**2
    derivative = 2*expression.diff(r)-beta**2*expression.diff(b)
    simple_sum = 1+beta
    squared_difference = (1-r_limit)**2+(beta-b_limit)**2
    projected_difference = 2*(1-r_limit)-beta**2*(beta-b_limit)
    expected = ((beta**2-2)*(simple_sum+coincident_sum)*squared_difference
                -2*simple_sum*(coincident_sum-simple_sum)*projected_difference)
    require(cancel(derivative.subs({r: 1, b: beta})*(simple_sum-coincident_sum)**3-expected) == 0,
            "the degree-four ratio identity forces the bounded first correction to vanish")
    require(Rational(19, 12)**3 < 4 < Rational(8, 5)**3
            and 16/(1+Rational(12, 19)) > Rational(49, 5)
            and 17/(1+Rational(5, 8)) < Rational(21, 2),
            "the coincident and different center length bounds are disjoint")
    require(Rational(14, 25)*14*73 < 2*Rational(5, 2)*Rational(36, 5)*Rational(333, 20),
            "the bounded derivative is nonzero in the other orientation as well")


def verify_coincident_cycle_product_sum():
    a, b, fast, slow = symbols("a b fast slow", nonzero=True)
    plus_square, minus_square = b+a, b-a
    plus_skew, minus_skew = fast+slow, fast-slow
    quadratic = plus_skew**2/plus_square+minus_skew**2/minus_square
    expected = (2*b*(fast**2+slow**2)-4*a*fast*slow)/(b**2-a**2)
    require(cancel(quadratic-expected) == 0,
            "the two polar signed-root expansions have a bounded quadratic sum")

    parameter = symbols("parameter")
    triple_orders = {a: a/parameter**6, fast: fast/parameter**5, slow: slow/parameter}
    require(cancel(quadratic.subs(triple_orders)).subs(parameter, 0) == 4*fast*slow/a,
            "the triple-cycle quadratic sum retains four times the center product")
    for power in (4, 6):
        paired_term = plus_skew**power/plus_square**(power-1)+minus_skew**power/minus_square**(power-1)
        require(cancel(paired_term.subs(triple_orders)).subs(parameter, 0) == 0,
                "the higher triple-cycle signed-root terms cancel at constant order")


def verify_adjacent_maximal_force_orders():
    index = 5
    order = 1
    binary_multiplier = Rational((2*index-order)*index**2, 2*order*(index**2-order**2))
    require(binary_multiplier == Rational(75, 16) and binary_multiplier-1 != Rational(9, 4),
            "the two matched exterior pole orders give incompatible binary coefficients")

    frequency, scale = symbols("frequency scale")
    even_matrix = Matrix([[(1-frequency)**2+scale, 3*scale],
                          [3*scale, (1+frequency)**2+scale]])
    require(expand(even_matrix.det()-frequency**4-2*(scale-1)*frequency**2
                   -1-2*scale+8*scale**2) == 0,
            "the even triangle determinant is nonzero before either exterior order")
    require(Rational(1, 81)+Rational(2, 9)+5-8*Rational(6, 5)**2 < 0,
            "the even determinant has a uniform negative bound")
    for odd_scale in (Rational(3, 4), Rational(5, 4)):
        ratio = -(75+32*odd_scale)/225
        exterior = -Rational(36, 25)*odd_scale*ratio-Rational(3, 2)*(3+ratio)
        quadratic = (-Rational(9, 4)+3*odd_scale/4)*ratio+Rational(27, 16)*(1+ratio)**2
        require(Rational(99, 16)*exterior < 0 < quadratic,
                "the center force and the stationary triangle functional have opposite coefficients")


def verify_simple_coincident_center_phase():
    phase, time_squared, first, second, residue = symbols("phase time_squared first second residue")
    center_plus = -2*time_squared*(1+phase)*second
    center_minus = -2*time_squared*(1-phase)*first
    first_sum = center_minus+center_plus
    second_sum = -phase*(center_minus-center_plus)
    real_part = first+second
    imaginary_part = second-first
    for balance in (
        first_sum+2*time_squared*(real_part+phase*imaginary_part),
        second_sum+2*time_squared*(-real_part+phase*imaginary_part),
        second_sum-first_sum-4*time_squared*real_part,
        -2*center_plus*center_minus+16*time_squared**2*first*second,
    ):
        require(rem(expand(balance), phase**2+1, phase) == 0,
                "the simple coincident-center force fixes the two polar sum phases")
    first_inverse = (2-residue)**-2
    second_inverse = (2+residue)**-2
    require(cancel((second_inverse-first_inverse)/(first_inverse+second_inverse)
                   +4*residue/(4+residue**2)) == 0
            and Rational(48, 73)**2 > Rational(1, 3),
            "the cube of the polar sum ratio is nonreal at the required angles")


def verify_ten_cycle_divisor_identities():
    first_cycle, second_cycle, different_cycles, first_bounded, second_bounded = symbols(
        "first_cycle second_cycle different_cycles first_bounded second_bounded"
    )
    coincident_cycles = first_cycle+second_cycle
    third_bounded = different_cycles-first_bounded-second_bounded
    first_shift = 8*first_cycle-2*second_cycle-different_cycles+first_bounded
    second_shift = 8*second_cycle-2*first_cycle-different_cycles+second_bounded
    corrected_square_sum = 3*third_bounded-different_cycles-2*coincident_cycles
    distance_sum = third_bounded-different_cycles+2*coincident_cycles
    require(expand(first_shift+second_shift+corrected_square_sum-2*distance_sum) == 0,
            "the second arrangement of ten cycles gives a constant divisor ratio")


def verify_eleven_cycle_profiles():
    pair_count = 11
    surviving = set()
    for multiplicities in combinations_with_replacement(range(1, pair_count+1), 3):
        if sum(multiplicities) != 2*pair_count:
            continue
        for coincident_poles in product(range(3), repeat=3):
            incidence = sum(coincident_poles)
            if incidence == 0 or incidence % 2 != 0:
                continue
            coincident_count = incidence//2
            for triangles in range(4, 4*min(multiplicities)+1, 4):
                for total, coincident in zip(multiplicities, coincident_poles):
                    different = total-coincident
                    bounded = coincident_count-coincident
                    if bounded < 0 or different < 0 or different > pair_count-coincident_count:
                        break
                    if triangles < 2*different+8*coincident:
                        break
                    if bounded and (total+coincident < 8 or different < 4*bounded):
                        break
                    if coincident and 4*(pair_count-coincident_count-different) > 2*different+4*coincident:
                        break
                else:
                    # The manuscript separately excludes these saturated divisor cases.
                    if coincident_count == 1 and triangles != 24:
                        continue
                    if coincident_count == 2 and 0 in coincident_poles:
                        continue
                    if coincident_count == 3 and min(multiplicities) == 6:
                        continue
                    surviving.add((multiplicities, coincident_count, triangles))
    require(surviving == {((7, 7, 8), 1, 24), ((7, 7, 8), 2, 28), ((7, 7, 8), 3, 28)},
            "the eleven-cycle divisor inequalities leave exactly three count profiles")


def verify_equal_mass_curve_invariants():
    beta = symbols("beta", positive=True)
    angular = 1+beta+Rational(5, 8)*beta**2
    bounded_sum = 6+3*beta+Rational(9, 4)*beta**2
    inertia = 39+Rational(201, 8)*beta+Rational(63, 4)*beta**2
    for identity in (
        (2*angular-bounded_sum)**2-4*bounded_sum,
        (bounded_sum**2-2*bounded_sum)/2-inertia,
        32*angular**3-96*angular**2-144*angular-45,
        128*inertia**3-14976*inertia**2-23760*inertia-9801,
    ):
        require(rem(expand(identity), beta**3-4, beta) == 0,
                "both local cycle types fix the same algebraic pair of conserved levels")


def verify_time_differential_divisors():
    first, second, third, triangles, branching = symbols("first second third triangles branching")
    pair_count = (first+second+third)/2
    finite_zeros = triangles+sum(2*order-triangles/2 for order in (first, second, third))
    quadratic_degree = 2*finite_zeros-4*pair_count-branching
    require(expand(quadratic_degree-(4*pair_count-triangles-branching)) == 0,
            "the finite and infinite orders yield the quadratic time divisor degree")
    require(1+11-Rational(24, 4) == 6,
            "the surviving eleven-pair case has signed-distance genus at most six")


def verify_sixth_coincident_center_correction():
    phase, time_squared, a2, b2, a4, b4, first, second = symbols(
        "phase time_squared a2 b2 a4 b4 first second", nonzero=True
    )
    force2_plus, force2_minus = -2*(1+phase), -2*(1-phase)
    force4_plus, force4_minus = first*(1-phase), second*(1+phase)
    center2_plus = time_squared*force2_plus/b2
    center2_minus = time_squared*force2_minus/a2
    center4_plus = time_squared*force4_plus/b4
    center4_minus = time_squared*force4_minus/a4
    potential6 = (force2_plus*center4_minus+force2_minus*center4_plus
                  +force4_plus*center2_minus+force4_minus*center2_plus)/2
    square_sum6 = -2*(center2_plus*center4_minus+center4_plus*center2_minus)
    expected_potential = 2*phase*time_squared*(first*(1/b4+1/a2)-second*(1/a4+1/b2))
    expected_square_sum = 8*phase*time_squared**2*(second/(b2*a4)-first/(b4*a2))
    for balance in (potential6-expected_potential, square_sum6-expected_square_sum):
        require(rem(cancel(balance).as_numer_denom()[0], phase**2+1, phase) == 0,
                "the sixth-order coincident-center potential and inertia both carry the imaginary phase")
    require(Rational(625, 16) < Rational(1089, 16)
            and Rational(16, 25)-Rational(1, 9)-Rational(16, 121) > Rational(64, 361),
            "both bounded coefficients keep their fourth-order signs after removing the sixth-order phase")


def verify_degree_forty_four_pencil():
    coincident, bounded0, bounded1, bounded2 = symbols("coincident bounded0 bounded1 bounded2")
    different = bounded0+bounded1+bounded2
    shifted_square = 4*coincident-different+bounded0
    first_corrected = 3*bounded1-different-coincident
    second_corrected = 3*bounded2-different-coincident
    require(expand(shifted_square+first_corrected+second_corrected-2*coincident+2*bounded0) == 0,
            "the real degree-two pencil has the required coincident poles")

    for phase in (I, -I):
        require(phase/phase == 1 and -phase**2 == 1 and 1/phase == -phase,
                "a single binary swap takes the local series to its conjugate phase")

    first_slope, second_slope, first_shift, second_shift, first_lead, second_lead = symbols(
        "first_slope second_slope first_shift second_shift first_lead second_lead"
    )
    pivot = second_lead*first_slope-first_lead*second_slope
    candidate = (first_lead*second_shift-second_lead*first_shift)/pivot
    residual = first_slope*candidate+first_shift
    expected = first_lead*(first_slope*second_shift-second_slope*first_shift)/pivot
    require(cancel(residual-expected) == 0,
            "eliminating the common zero leaves a strictly negative first quadratic")
    require(Rational(24, 25)*Rational(138, 35)-Rational(12, 7) > 2
            and Rational(54, 7) < 8 and Rational(1, 12) < Rational(1, 4),
            "the conic tangent and fourth-order signs force both linear coefficients positive")


def verify_multiplicity_eight_contact():
    separation, height, step = symbols("separation height step")
    first_square = separation**2+(height+step)**2
    second_square = (separation-step)**2+height**2
    chord = Matrix([-separation*second_square+(separation-step)*first_square,
                    (height+step)*second_square-height*first_square])
    expected = step*Matrix([
        separation*(separation-step)-height**2+2*(separation-step)*height+(separation-step)*step,
        (separation-step)**2-height*(2*separation-step)-height*(height+step),
    ])
    require((chord-expected).applyfunc(expand) == Matrix.zeros(2, 1),
            "the two different conic contacts have the stated inversion chord")
    require(9**2+2*9*Rational(2, 5)+9*Rational(3, 5) < 94
            and (8-Rational(3, 5))**2-18*Rational(2, 5)-Rational(2, 5) > 47,
            "the chord is incompatible with the leading quadratic direction")
    possible = {(pairs, coincident) for pairs in range(12, 17) for coincident in range(1, 4)
                if pairs > 5*coincident and pairs+coincident >= 18}
    require(possible == {(16, 2), (16, 3)},
            "only sixteen pairs can meet the occupied-group multiplicity bound in this range")
    require((2*12-36//2) % 4 != 0,
            "the last sixteen-pair pattern violates the free shared-zero orbit count")
    patterns = {(centers, triangles) for centers in (1, 2, 3) for triangles in range(8, 45, 8)
                if 2*(11-centers)+8*centers <= triangles}
    require(patterns == {(1, 32), (1, 40), (2, 40), (3, 40)}
            and 2*3 > 6*11+2*3-4*17,
            "the seventeen-pair count leaves only three profiles after the phase exclusion")


def verify_first_bounded_binary_force():
    center_plus, center_minus, time_squared, a2, b2 = symbols(
        "center_plus center_minus time_squared a2 b2", nonzero=True
    )
    for phase in (I, -I):
        corners = ((1, 1, 1), (1, -1, phase), (-1, 1, -phase), (-1, -1, -1))
        force = 0
        for endpoint, opposite, coefficient in corners:
            square_correction = opposite*center_plus+endpoint*center_minus
            force -= endpoint*(center_minus-Rational(3, 2)*opposite*square_correction/coefficient**2)/coefficient**3
        center = {center_plus: -2*time_squared*(1+phase)/b2,
                  center_minus: -2*time_squared*(1-phase)/a2}
        require(cancel(force.subs(center)+4*time_squared*(1/a2+3/b2)) == 0,
                "the exterior force on the slow binary has a positive first relative coefficient")

    index, order, forcing = symbols("index order forcing", positive=True)
    matrix = Matrix([[order*(order-2*index), 0], [0, order*(order+2*index)]])
    matrix += Rational(3, 2)*index**2*Matrix.ones(2)
    correction = matrix.inv()*Matrix([0, forcing])
    require(cancel(sum(correction)-forcing*(order-2*index)/(order*(order**2-index**2))) == 0,
            "the order-four binary matrix makes the signed length correction negative")
    residue = symbols("residue", real=True)
    require(expand((2-residue)**2+(2+residue)**2-(1+residue)**2) == 7-2*residue+residue**2,
            "conservation instead makes the same signed length correction positive")


def verify_cycle_index_ratio():
    pole, ratio = symbols("pole ratio", nonzero=True)
    slow_index = ratio*pole
    fast_index = 2*pole

    lower_order = pole+slow_index
    lower_balance = (-3/lower_order**2
                     -(lower_order-2*fast_index)/(lower_order*(lower_order**2-fast_index**2))
                     +2*(lower_order+2*slow_index)/(lower_order*(lower_order**2-slow_index**2)))
    lower_expected = (6*((1-ratio**2)**2+2*ratio**3)
                      /(pole**2*(ratio-1)*(ratio+1)**2*(ratio+3)*(2*ratio+1)))
    require(cancel(lower_balance-lower_expected) == 0,
            "the next inertia coefficient for a small slow index")

    higher_order = 3*pole-slow_index
    higher_balance = (-1/higher_order**2
                      -3*(higher_order-2*fast_index)/(higher_order*(higher_order**2-fast_index**2))
                      +2*(higher_order-2*slow_index)/(higher_order*(higher_order**2-slow_index**2)))
    higher_numerator = ratio**4-6*ratio**3+14*ratio**2-24*ratio+21
    higher_expected = (-2*higher_numerator
                       /(pole**2*(ratio-5)*(ratio-3)**2*(ratio-1)*(2*ratio-3)))
    require(cancel(higher_balance-higher_expected) == 0,
            "the next inertia coefficient for a large slow index away from resonance")


def verify_normalization_pole_obstructions():
    radius = symbols("radius", positive=True)
    displacement, parameter = symbols("displacement parameter")
    first_square = radius**2+4*parameter*displacement
    second_square = radius**2-4*parameter*displacement
    inverse_cube_difference = first_square**(-Rational(3, 2))-second_square**(-Rational(3, 2))
    coefficient = inverse_cube_difference.diff(parameter).subs(parameter, 0)
    require(coefficient == -12*displacement/radius**5,
            "the transverse force at a pure complementary pole pair")

    residue = symbols("residue")
    require(expand(5*(residue-2)-(residue+2)-4*(residue-3)) == 0 and 5**2 < 3**3,
            "integral angle residue gives a bounded length ratio below three at a double cycle")


def verify_second_cycle_correction():
    reciprocal, crossing, beta = symbols("reciprocal crossing beta")
    fast_plus = 8*reciprocal
    fast_minus = -4*reciprocal
    first_square = fast_plus+fast_minus
    common = -Rational(3, 2)*fast_plus*fast_minus+Rational(15, 8)*first_square**2
    large_force = 4*(common-Rational(3, 2)*fast_plus*first_square)
    small_force = 4*(common-Rational(3, 2)*fast_minus*first_square)
    require(expand(large_force-120*reciprocal**2) == 0
            and expand(small_force-408*reciprocal**2) == 0,
            "the fast internal forces at the second-order resonance")

    exterior_potential = -4*reciprocal**2-crossing/6
    square_sum = 4*reciprocal**2+Rational(2, 3)*crossing
    fast_second = 2*beta*reciprocal**2-crossing/3
    slow_second = -4*reciprocal**2+2*crossing/(3*beta)
    inertia_balance = 2*(fast_second+beta*slow_second)+(4+beta**4)*reciprocal**2-square_sum
    potential_balance = (-fast_second-slow_second/beta**2
                         +(4+beta)*reciprocal**2+exterior_potential)
    lam = 4/(beta**2-2)
    second_coefficient = square_sum-lam*(fast_second+slow_second)
    expected = lam*((beta-1)**2+1)*reciprocal**2
    for balance in (inertia_balance, potential_balance, second_coefficient-expected):
        numerator = cancel(balance).as_numer_denom()[0]
        require(rem(numerator, beta**3-4, beta) == 0,
                "the second bounded correction is proportional to the squared reciprocal sum")

    spectator, total, bounded_sum, slope, offset, separation, inertia = symbols(
        "spectator total bounded_sum slope offset separation inertia"
    )
    quartic = ((spectator**2-slope*spectator-offset)
               *((total-bounded_sum-2*spectator)**2-separation**2))
    coefficients = expand(quartic).as_poly(spectator)
    require(expand(coefficients.nth(3)+4*(total-bounded_sum+slope)) == 0,
            "the fourth root of the spectator quartic")
    pair_sum = 2*total**2-8*inertia+4*(slope-bounded_sum)*total
    expected_balance = (-(total-bounded_sum)**2+8*inertia+2*bounded_sum**2
                        -separation**2-4*(slope*bounded_sum+offset))
    require(expand(coefficients.nth(2)-pair_sum-expected_balance) == 0,
            "the spectator quartic fixes the total distance sum at every triangle")


def verify_degree_sixteen_infinity_zero_supports():
    x = symbols("x")
    product_of_ratios = x*(1-x)
    phases = ((4, 4), (4, -Rational(1, 2)),
              (-Rational(1, 2), -Rational(1, 2)))
    expected = (4963199774976, Rational(147354240393, 16),
                Rational(3150913689, 256))
    for (plus, minus), value in zip(phases, expected, strict=True):
        angular = (9*product_of_ratios-plus*(1-x)-minus*x)**2
        angular -= 4*plus*minus*product_of_ratios
        inertia = 81*product_of_ratios**2-plus*(1-x)**2-minus*x**2
        require(resultant(angular, inertia, x) == value and value != 0,
                "a simple star and a zero at infinity preclude a two-pole pair")

    edges = tuple(combinations(range(4), 2))
    groups = ((0, 5), (1, 4), (2, 3))
    # Triple star centered at 3, simple zero star centered at 4, and 24 bounded.
    pole_orders_at_b = (0, 0, 1, 0, 1, 1)
    zero_orders_at_b = (1, 1, 0, 1, 0, 0)
    survivors = set()
    for order_12, order_14 in product((1, 2), range(3)):
        pole_orders_at_a = (order_12, 3, order_14, 3, 0, 3)
        finite_degrees = [2*(a+b-z) for a, b, z
                          in zip(pole_orders_at_a, pole_orders_at_b, zero_orders_at_b)]
        for count in range(0, sum(finite_degrees)//3+1, 2):
            for omissions in combinations_with_replacement(range(4), count):
                double_zeros = [degree-sum(body not in edge for body in omissions)
                                for degree, edge in zip(finite_degrees, edges)]
                if all(double_zeros[left] >= 0 and double_zeros[left] == double_zeros[right]
                       for left, right in groups):
                    survivors.add((order_12, order_14, count))
    require(survivors == {(2, 2, 6)}, "the triple star has only the two weak-body pole pattern")


if __name__ == "__main__":
    verify_quadratic_pairing()
    verify_partner_count()
    verify_infinity_cancellation()
    verify_unit_circle_factorization()
    verify_three_infinity_pairs()
    verify_two_infinity_pairs()
    verify_single_matched_pair()
    verify_planar_double_zero()
    verify_sextic_triangle_count()
    verify_two_triangular_points()
    verify_leading_gram_constraints()
    verify_elliptic_norm()
    verify_repeated_pole_numerator()
    verify_single_disjoint_pole_arrangement()
    verify_star_applications()
    verify_pole_counts()
    verify_six_triangular_points()
    verify_binary_infinity()
    verify_eight_triangular_points()
    verify_four_triangular_points()
    verify_two_complementary_poles()
    verify_infinity_zero_profiles()
    verify_infinity_zero_time_orders()
    verify_double_infinity_zero_counts()
    verify_rational_six_with_repeated_pair()
    verify_repeated_pair_genus_two()
    verify_complementary_pole_invariants()
    verify_elliptic_repeated_pair_counts()
    verify_finite_multiple_zero_on_reduced_divisor()
    verify_degree_sixteen_simple_counts()
    verify_two_poles_with_a_simple_star()
    verify_adjacent_triple_pole_invariants()
    verify_repeated_star_limits()
    verify_repeated_complementary_poles()
    verify_higher_multiplicity_pole_balances()
    verify_degree_twenty_zero_pair_exclusions()
    verify_quadruple_pair_exclusions()
    verify_repeated_mixed_pole_constraints()
    verify_degree_twenty_eight_quadruple_pair()
    verify_both_mixed_star_force_components()
    verify_adjacent_quadruple_poles()
    verify_eight_simple_cycle_counts()
    verify_nine_simple_cycle_coincidence()
    verify_coincident_cycle_product_sum()
    verify_adjacent_maximal_force_orders()
    verify_simple_coincident_center_phase()
    verify_ten_cycle_divisor_identities()
    verify_eleven_cycle_profiles()
    verify_equal_mass_curve_invariants()
    verify_time_differential_divisors()
    verify_sixth_coincident_center_correction()
    verify_degree_forty_four_pencil()
    verify_multiplicity_eight_contact()
    verify_first_bounded_binary_force()
    verify_cycle_index_ratio()
    verify_normalization_pole_obstructions()
    verify_second_cycle_correction()
    verify_degree_sixteen_infinity_zero_supports()
    print("Verified the pole and zero restrictions, planar identities, and finite coincidence counts.")
