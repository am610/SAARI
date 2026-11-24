"""Certify a fifth-order state at a strict local maximum of the weighted pair rate.

Use a box about a rational asymmetric geometry. Enclose the root of the weighted
stationarity and the fourth and fifth inertia equations in the two
affine rates and the spin. Check the local maximum, all pair comparisons
and the first failed inertia condition with independent Cartesian jets.
"""

from flint import arb, arb_mat, arb_poly, ctx

from gram_flow import asymmetric_weight_factors
from inertia_jet_witness import ASYMMETRIC, inertia_coefficients
from normalized_flow import RATE_WEIGHT_PARAMETER
from pair_rate_velocity import PAIRS, STRIDE, at_rates, normalize, unpack, velocity_forms


CENTER = ("0.21057070747687495", "-0.046925370259431373", "-0.32207930715206134")


def packed_gradient(polynomial):
    """Differentiate in each of the three independent packed variables."""
    coefficients = polynomial.coeffs()
    partials = [[arb(0) for _ in coefficients] for _ in range(3)]
    strides = (1, STRIDE, STRIDE**2)
    for index, coefficient in enumerate(coefficients):
        spin, remainder = divmod(index, STRIDE**2)
        second, first = divmod(remainder, STRIDE)
        for i, (stride, exponent) in enumerate(zip(strides, (first, second, spin), strict=True)):
            if exponent:
                partials[i][index-stride] = exponent*coefficient
    return tuple(map(arb_poly, partials))


def evaluate(polynomial, coordinates, degree):
    return at_rates(unpack(polynomial, degree), coordinates[:2])(coordinates[2])


def certify_root(stationarity, potential, radius):
    center = tuple(map(arb, CENTER))
    radius = arb(radius)
    box = tuple(value+arb(0, radius) for value in center)
    equations = ((stationarity, 2), (potential[4], 2), (potential[5], 3))
    partials = [(packed_gradient(polynomial), degree-1) for polynomial, degree in equations]

    def jacobian(coordinates):
        return arb_mat([[evaluate(derivative, coordinates, degree) for derivative in gradient]
                        for gradient, degree in partials])

    inverse = jacobian(center).mid().inv().mid()
    values = arb_mat([[evaluate(polynomial, center, degree)] for polynomial, degree in equations])
    displacement = inverse*values
    identity = arb_mat([[int(i == j) for j in range(3)] for i in range(3)])
    defect = identity-inverse*jacobian(box)
    contraction = max(sum(defect[i, j].abs_upper() for j in range(3)).upper() for i in range(3))
    shift = (max(displacement[i, 0].abs_upper() for i in range(3))/radius).upper()
    if not (contraction < arb(1)/4 and shift < arb(1)/4):
        raise ArithmeticError("The weighted stationarity root was not certified")
    print(f"Contraction bound {contraction.str(9)} and relative displacement {shift.str(9)}")
    return box


def gram_coefficient(pair_jets, order):
    def square(i, j):
        return arb(0) if i == j else pair_jets[min(i, j), max(i, j)][order]

    return tuple(tuple((square(i, 3)+square(j, 3)-square(i, j))/2 for j in range(3))
                 for i in range(3))


def polarized_factors(gram, direction, values, direction_values):
    displaced = tuple(tuple(a+b for a, b in zip(left, right, strict=True))
                      for left, right in zip(gram, direction, strict=True))
    return tuple(a-b-c for a, b, c in zip(asymmetric_weight_factors(displaced),
                                        values, direction_values, strict=True))


def weight_jet(pair_jets):
    """Compute the physical Taylor coefficients of d=1/W through second order."""
    gram, first, second = (gram_coefficient(pair_jets, order) for order in range(3))
    factors = asymmetric_weight_factors(gram)
    first_squares = asymmetric_weight_factors(first)
    second_squares = asymmetric_weight_factors(second)
    linear = polarized_factors(gram, first, factors, first_squares)
    quadratic = polarized_factors(gram, second, factors, second_squares)
    j0, j1, j2 = (sum(jet[n] for jet in pair_jets.values()) for n in range(3))
    epsilon = arb(int(RATE_WEIGHT_PARAMETER.p))/int(RATE_WEIGHT_PARAMETER.q)
    d0, d1, d2 = arb(1), arb(0), arb(0)
    for h0, h1, h2, correction in zip(factors, linear, quadratic, first_squares, strict=True):
        if not h0 > 0:
            raise ArithmeticError("The weighted witness requires positive shape factors")
        r0 = 1/h0
        r1 = -h1*r0*r0
        r2 = -((h2+correction)*r0+h1*r1)*r0
        d0 += epsilon*j0*j0*r0
        d1 += epsilon*(2*j0*j1*r0+j0*j0*r1)
        d2 += epsilon*((2*j0*j2+j1*j1)*r0+2*j0*j1*r1+j0*j0*r2)
    return d0, d1, d2


def check_physical_state(points, speeds, gravity, box):
    kinetic_ratio = evaluate(gravity, box, 2)
    if not kinetic_ratio > 0:
        raise ArithmeticError("The physical velocity scaling must be positive")
    scale = 1/kinetic_ratio.sqrt()
    initial = tuple(value for point in points[:2] for value in point)
    initial += tuple(scale*evaluate(value, box, 1) for speed in speeds[:3] for value in speed)
    inertia, distances = inertia_coefficients(initial, 6, False)
    pair_jets = {pair: tuple(jet[n].value for n in range(4))
                 for pair, jet in zip(PAIRS, distances, strict=True)}
    reference = pair_jets[2, 3]
    if not (reference[1] > 0 and all(abs(value[1]) < reference[1]
                                    for pair, value in pair_jets.items() if pair != (2, 3))):
        raise ArithmeticError("The reference must be the unique fastest pair")
    d0, d1, d2 = weight_jet(pair_jets)
    stationary = d0*reference[2]-d1*reference[1]/2
    if not stationary.contains(0) or not all(inertia[n].value.contains(0) for n in range(1, 6)):
        raise ArithmeticError("The Cartesian jets must agree with the certified constraints")
    curvature_numerator = 3*d0*reference[3]-d2*reference[1]
    sixth = 180*inertia[6].value
    if not (curvature_numerator < 0 and sixth > 0):
        raise ArithmeticError("The weighted rate must have a strict local maximum and fail order six")
    print(f"Weighted curvature numerator {curvature_numerator.str(12)}")
    print(f"Sixth physical inertia derivative {sixth.str(12)}")


def main():
    with ctx.workprec(256):
        for shape_radius, velocity_radius in (("0", "1e-11"), ("1e-10", "1e-5")):
            coordinates = tuple(arb(value)+arb(0, shape_radius) for value in ASYMMETRIC[:4])
            original = (coordinates[:2], coordinates[2:], (arb(1), arb(0)), (arb(0), arb(0)))
            points = normalize(original, (0, 3))
            _, speeds, gravity, potential, stationarity, _ = velocity_forms(points, weighted=True)
            print(f"Shape radius {shape_radius} and velocity radius {velocity_radius}")
            box = certify_root(stationarity, potential, velocity_radius)
            check_physical_state(points, speeds, gravity, box)


if __name__ == "__main__":
    main()
