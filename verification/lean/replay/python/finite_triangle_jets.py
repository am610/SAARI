"""Generate exact Newtonian jets at the finite triangular distance zeros.

The input selects a leading profile and a truncation order in the square
root of physical time. The exterior leading position, velocity, and signed
reciprocals, and the free second plus coefficient are polynomial variables.
The program reports term counts or prints the coefficients with --show.

The exterior distance equations are k_i^2 (wx - x_i) wy = 1, where x_i are
the leading centered plus coordinates. The output uses these equations
when expanding the signed inverse-square-root branches.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from sympy import CRootOf, I, Poly, QQ, sqrt, symbols
from sympy.polys.rings import ring

from rectangle_pilot import require


EDGES = ((0, 1), (1, 2), (2, 0))


@dataclass(frozen=True)
class TriangleProfile:
    signed_lengths: tuple
    plus: tuple
    minus: tuple
    polynomials: object

    @property
    def exterior_reciprocals(self):
        return self.polynomials.gens[6:]


def centered_column(differences):
    first, second, third = differences
    require(first+second+third == 0, "the cyclic differences sum to zero")
    origin = -(2*first+second)/3
    return origin, origin+first, origin+first+second


def build_profile(name):
    if name == "cubic":
        algebraic_number = (-1+I*sqrt(3))/2
        coefficient_field = QQ.algebraic_field(algebraic_number)
        omega = coefficient_field.from_sympy(algebraic_number)
        lengths = (coefficient_field.one, omega, omega**2)
        plus_edges = minus_edges = lengths
    elif name == "golden":
        algebraic_number = (1+sqrt(5))/2
        coefficient_field = QQ.algebraic_field(algebraic_number)
        phi = coefficient_field.from_sympy(algebraic_number)
        lengths = (coefficient_field.one, -phi, -phi**2)
        plus_edges = minus_edges = (coefficient_field.one, phi, -phi**2)
    else:
        z = symbols("z")
        denominator = z**2*(1+z)**2
        modulus = Poly(((1+z+z**2)**3-4*denominator)**2-7*denominator**2, z, domain=QQ)
        require(modulus.is_irreducible, "the field covers both independent profiles and their label orders")
        algebraic_number = CRootOf(modulus.as_expr(), 0)
        coefficient_field = QQ.algebraic_field(algebraic_number)
        root = coefficient_field.from_sympy(algebraic_number)
        one = coefficient_field.one
        roots = one, root, -one-root
        lengths = tuple(one/value for value in roots)
        weights = tuple(value**3 for value in roots)
        numerator = tuple(weights[i]*(weights[(i+1)%3]-weights[(i+2)%3]) for i in range(3))
        minus_edges = tuple(value/numerator[0] for value in numerator)
        plus_edges = tuple(length**2/minus for length, minus in zip(lengths, minus_edges))

    polynomials, *_ = ring("wx,wy,vx,vy,cx,cy,k1,k2,k3", coefficient_field)
    embed = polynomials.ground_new
    return TriangleProfile(
        tuple(map(embed, lengths)),
        centered_column(tuple(map(embed, plus_edges))),
        centered_column(tuple(map(embed, minus_edges))),
        polynomials,
    )


def product(left, right, degree):
    return [
        sum(left[j]*right[idx-j] for j in range(idx+1))
        for idx in range(degree+1)
    ]


def difference(left, right, degree):
    return [left[idx]-right[idx] for idx in range(degree+1)]


def reciprocal_length_power(square, reciprocal, power, degree):
    zero = reciprocal.ring.zero
    one = reciprocal.ring.one
    exponent = QQ(-power, 2)
    positive_order = [zero] + [square[j]*reciprocal**2 for j in range(1, degree+1)]
    accumulator = [one] + [zero]*degree
    term = accumulator[:]
    binomial = QQ.one
    for order in range(1, degree+1):
        term = product(term, positive_order, degree)
        binomial *= (exponent-order+1)/order
        accumulator = [value+binomial*new for value, new in zip(accumulator, term)]
    return [value*reciprocal**power for value in accumulator]


def forces(profile, x, y, wx_jets, wy_jets, degree):
    zero = profile.polynomials.zero
    one = profile.polynomials.one
    internal_x = [[zero]*(degree+1) for _ in x]
    internal_y = [[zero]*(degree+1) for _ in y]
    for (i, j), length in zip(EDGES, profile.signed_lengths):
        dx = difference(x[j], x[i], degree)
        dy = difference(y[j], y[i], degree)
        square = product(dx, dy, degree)
        require(square[0] == length**2, "leading internal square")
        force = reciprocal_length_power(square, one/length, 3, degree)
        for acceleration, component in ((internal_x, dx), (internal_y, dy)):
            values = product(component, force, degree)
            for d, value in enumerate(values):
                acceleration[i][d] += value
                acceleration[j][d] -= value

    exterior_x = []
    exterior_y = []
    for x_body, y_body, reciprocal in zip(x, y, profile.exterior_reciprocals):
        dx = difference(wx_jets, x_body, degree)
        dy = difference(wy_jets, [zero, zero] + y_body, degree)
        inverse_cube = reciprocal_length_power(product(dx, dy, degree), reciprocal, 3, degree)
        exterior_x.append(product(dx, inverse_cube, degree))
        exterior_y.append(product(dy, inverse_cube, degree))
    return internal_x, internal_y, exterior_x, exterior_y


def build_jets(profile, order):
    # The actual inner circular coordinates are x and tau^2 y.
    zero = profile.polynomials.zero
    wx, wy, vx, vy, cx, cy, *_ = profile.polynomials.gens
    x = [[initial]+[zero]*order for initial in profile.plus]
    y = [[initial]+[zero]*order for initial in profile.minus]
    wx_jets = [wx, zero, vx]+[zero]*(order-2)
    wy_jets = [wy, zero, vy]+[zero]*(order-2)
    for j in range(1, order+1):
        ix, iy, ex, ey = forces(profile, x, y, wx_jets, wy_jets, j-1)
        for i in range(3):
            if j == 2:
                require(ix[i][1] == zero, "the second plus coefficient is free")
                x[i][2] = (cx, cy, -cx-cy)[i]
            else:
                addition = ex[i][j-4]-sum(ex_i[j-4] for ex_i in ex)/3 if j >= 4 else zero
                x[i][j] = 4*(ix[i][j-1]+addition)/(j*(j-2))
            addition = ey[i][j-2]-sum(ey_i[j-2] for ey_i in ey)/3 if j >= 2 else zero
            y[i][j] = 4*(iy[i][j-1]+addition)/(j*(j+2))
        if j >= 4:
            wx_jets[j] = -QQ(16, 3)*sum(ex_i[j-4] for ex_i in ex)/(j*(j-2))
            wy_jets[j] = -QQ(16, 3)*sum(ey_i[j-4] for ey_i in ey)/(j*(j-2))
    return x, y, wx_jets, wy_jets


def conservation_coefficients(profile, order):
    zero = profile.polynomials.zero
    one = profile.polynomials.one
    x, y, wx_jets, wy_jets = build_jets(profile, order)
    inertia = [QQ(3, 4)*value for value in product(wx_jets, wy_jets, order)]
    for x_body, y_body in zip(x, y):
        for idx, value in enumerate(product(x_body, y_body, order-2), start=2):
            inertia[idx] += value

    potential = [zero]*(order+1)
    for (i, j), length in zip(EDGES, profile.signed_lengths):
        square = product(difference(x[j], x[i], order), difference(y[j], y[i], order), order)
        for idx, value in enumerate(reciprocal_length_power(square, one/length, 1, order)):
            potential[idx] += value
    for x_body, y_body, reciprocal in zip(x, y, profile.exterior_reciprocals):
        square = product(difference(wx_jets, x_body, order-1),
                         difference(wy_jets, [zero, zero]+y_body, order-1), order-1)
        for idx, value in enumerate(reciprocal_length_power(square, reciprocal, 1, order-1), start=1):
            potential[idx] += value
    require(potential[0] == zero, "the leading potential pole cancels")
    return inertia, potential[1:]


def verify_leading_coefficients(profile, inertia, potential):
    wx, wy, vx, vy, *_ = profile.polynomials.gens
    x = profile.plus
    y = profile.minus
    leading_x, leading_y, *_ = forces(
        profile, [[value] for value in x], [[value] for value in y], [wx], [wy], 0,
    )
    interior_inertia = sum(left*right for left, right in zip(x, y))
    force_pairing = sum(left[0]*right[0] for left, right in zip(leading_x, leading_y))
    require(inertia[2] == QQ(3, 4)*(vx*wy+vy*wx)+interior_inertia,
            "the initial inertia condition fixes the radial velocity")
    require(inertia[3] == 0, "the first fractional inertia correction cancels")
    require(potential[0] == sum(profile.exterior_reciprocals)-QQ(4, 3)*force_pairing,
            "the limiting potential contains the leading internal force pairing")


def verify_free_coefficient(profile, inertia, potential):
    _, _, _, _, cx, cy, *_ = profile.polynomials.gens
    x = profile.plus
    y = profile.minus
    wx, wy = profile.polynomials.gens[:2]
    _, leading_y, *_ = forces(
        profile, [[value] for value in x], [[value] for value in y], [wx], [wy], 0,
    )
    acceleration = tuple(values[0] for values in leading_y)
    require(y[0]*acceleration[1] != y[1]*acceleration[0],
            "the two conservation equations determine the free second plus coefficient")
    for i, variable in enumerate((cx, cy)):
        require(inertia[4].diff(variable) == y[i]-y[2],
                "the fourth inertia coefficient pairs with the limiting minus column")
        require(potential[1].diff(variable) == (acceleration[i]-acceleration[2])/2,
                "the first potential coefficient pairs with its leading acceleration")


def verify_cubic_coefficients(profile, inertia, potential):
    wx, wy, vx, vy, cx, cy, *_ = profile.polynomials.gens
    x = profile.plus
    weighted_reciprocals = sum(value*reciprocal**3
                               for value, reciprocal in zip(x, profile.exterior_reciprocals))
    free_pairing = x[0]*cx+x[1]*cy-x[2]*(cx+cy)
    force_weights = sum(reciprocal**3 for reciprocal in profile.exterior_reciprocals)
    require(potential[0] == sum(profile.exterior_reciprocals), "the interior potential has zero constant term")
    require(potential[1] == -QQ(3, 2)*free_pairing+QQ(21, 4)*wy*weighted_reciprocals,
            "the first potential coefficient fixes the transverse pairing")
    require(inertia[2] == QQ(3, 4)*(vx*wy+vy*wx), "the exterior radial velocity is zero")
    require(inertia[4] == free_pairing-wx*wy*force_weights+wy*weighted_reciprocals+QQ(3, 4)*vx*vy,
            "the fourth inertia coefficient fixes the exterior angular energy")
    derivative = x[0]*potential[2].diff(cx)+x[1]*potential[2].diff(cy)
    require(derivative == wy*weighted_reciprocals/2, "the next potential coefficient fixes the free parallel term")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--profile", choices=("cubic", "golden", "independent"), default="cubic")
    parser.add_argument("--order", default=5, type=int)
    parser.add_argument("--show", action="store_true")
    args = parser.parse_args()
    if args.order < 4:
        parser.error("--order must be at least four")
    profile = build_profile(args.profile)
    inertia, potential = conservation_coefficients(profile, args.order)
    verify_leading_coefficients(profile, inertia, potential)
    if args.profile == "cubic":
        verify_cubic_coefficients(profile, inertia, potential)
    else:
        verify_free_coefficient(profile, inertia, potential)
        require(potential[0] != sum(profile.exterior_reciprocals),
                "the surviving profiles have nonzero finite internal potential")
    print(f"Verified the leading {args.profile} triangle balances.")
    for name, values in (("I", inertia), ("U", potential)):
        print(name, "term counts", [len(value) for value in values])
        if args.show:
            for order, value in enumerate(values):
                print(name, order, value.as_expr())
