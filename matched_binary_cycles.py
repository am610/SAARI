"""Construct the exact matched 2:1 cycle inertia coefficients.

Both bounded binaries have masses (1, lambda**2). Construct their Newton
series and the center series through degree five with lambda symbolic.
Running this file evaluates the four sign certificates at lambda=2.
The full positive-ratio elimination is in doubled_mass_elimination.py.
"""

from itertools import product

import sympy as sp
from sympy.polys.rings import ring

from rectangle_pilot import require


BETA = sp.root(4, 3)
FIELD = sp.QQ.algebraic_field(sp.I, BETA)
RING, CENTER, Q, Q_INVERSE, MASS_ROOT, INVERSE_ROOT, INVERSE_SUM = ring(
    "C q qi lambda_root inverse_root inverse_sum", FIELD, order="grevlex")
ZERO, ONE = RING.zero, RING.one
RADIUS = RING.ground_new(FIELD.from_sympy(BETA))
IMAGINARY = RING.ground_new(FIELD.from_sympy(sp.I))
VARIABLES = (CENTER, Q, Q_INVERSE, MASS_ROOT, INVERSE_ROOT, INVERSE_SUM)
RELATIONS = (Q*Q_INVERSE-1, MASS_ROOT*INVERSE_ROOT-1,
             (1+MASS_ROOT**2)*INVERSE_SUM-1)
REDUCTION = tuple(RING.from_expr(value) for value in
                  sp.groebner([value.as_expr() for value in RELATIONS],
                              *(value.as_expr() for value in VARIABLES), domain=FIELD, order="grevlex"))
MASSES = (ONE, MASS_ROOT**2)
TOTAL = sum(MASSES)
REDUCED = MASSES[1]*INVERSE_SUM
INVERSE_REDUCED = 1+INVERSE_ROOT**2
CENTER_REDUCED = TOTAL/2
GRAVITY = 4*INVERSE_SUM
OFFSETS = (REDUCED, -INVERSE_SUM)


def reduce_laurent(value):
    return RING(value).rem(REDUCTION)


def product_coefficient(left, right, order):
    return reduce_laurent(sum(left[k]*right[order-k] for k in range(order+1)))


def inverse_cube(square):
    require(square[0] == ONE, "The squared distance has been normalized to one")
    coefficients = [ONE]
    for j in range(1, len(square)):
        derivative = sum((2*j+k)*square[k]*coefficients[j-k] for k in range(1, j+1))
        coefficients.append(reduce_laurent(-derivative/(2*j)))
    return coefficients


def forces_at_order(fast, slow, center, order, signs):
    binary = []
    for components, square0, frequency in ((fast, ONE, 4), (slow, RADIUS**2, 1)):
        square = [reduce_laurent(product_coefficient(*components, k)/square0) for k in range(order+1)]
        cube = inverse_cube(square)
        binary.append([-frequency*product_coefficient(axis, cube, order) for axis in components])

    outer = [ZERO, ZERO]
    for i, j in product(range(2), repeat=2):
        alpha, offset = OFFSETS[i], OFFSETS[j]
        sign = 1 if j == 0 else signs[i]
        inverse_square = ONE if i == 0 else -MASS_ROOT**2
        inverse_cube0 = (ONE if i == 0 else IMAGINARY*MASS_ROOT**3)*sign
        plus = [reduce_laurent(alpha*fast[0][k]-(offset*slow[0][k-1] if k else ZERO)
                               -(center[0][k-2] if k >= 2 else ZERO))
                for k in range(order)]
        minus = [reduce_laurent(-center[1][k]+(alpha*fast[1][k-2] if k >= 2 else ZERO)
                                -(offset*slow[1][k-1] if k else ZERO))
                 for k in range(order)]
        square = [reduce_laurent(product_coefficient(plus, minus, k)*inverse_square) for k in range(order)]
        cube = inverse_cube(square)
        weight = GRAVITY*inverse_cube0
        for axis, component in enumerate((plus, minus)):
            fast_shift, center_shift = (3, 1) if axis == 0 else (1, 3)
            if order >= fast_shift:
                fast_weight = weight*MASSES[j]*(1 if i == 0 else -1)
                binary[0][axis] -= reduce_laurent(
                    fast_weight*product_coefficient(component, cube, order-fast_shift))
            if order >= 2:
                slow_weight = weight*MASSES[i]*(1 if j == 0 else -1)
                binary[1][axis] += reduce_laurent(
                    slow_weight*product_coefficient(component, cube, order-2))
            if order >= center_shift:
                center_weight = 2*INVERSE_SUM*weight*MASSES[i]*MASSES[j]
                outer[axis] += reduce_laurent(
                    center_weight*product_coefficient(component, cube, order-center_shift))
    return [[reduce_laurent(value) for value in force] for force in binary], outer


def inertia_at_order(fast, slow, center, order):
    binary = product_coefficient(*fast, order)+product_coefficient(*slow, order)
    return reduce_laurent(REDUCED*binary+CENTER_REDUCED*product_coefficient(*center, order))


def inertia_constraints(signs, maximum_order=5):
    p, inverse_p = -INVERSE_REDUCED, -REDUCED
    fast = [[p], [inverse_p]]
    slow = [[Q], [RADIUS**2*Q_INVERSE]]
    center = [[CENTER], [ONE]]
    results = {}
    for order in range(1, maximum_order+1):
        for component in fast+slow+center:
            component.append(ZERO)
        forces, outer = forces_at_order(fast, slow, center, order, signs)
        for component, force in zip(center, outer, strict=True):
            component[order] = reduce_laurent(-force/order**2)

        # At order two the fast binary is resonant, so solve the slow one first.
        for pair in ((1, 0) if order == 2 else (0, 1)):
            index = (2, 1)[pair]
            series = (fast, slow)[pair]
            inverse_constants = ((inverse_p, p), (Q_INVERSE, Q/RADIUS**2))[pair]
            f, g = (reduce_laurent(force*inverse) for force, inverse
                    in zip(forces[pair], inverse_constants, strict=True))
            off_diagonal = -sp.Rational(3, 2)*index**2
            a = -order*(order-2*index)+off_diagonal
            d = -order*(order+2*index)+off_diagonal
            if order == index:
                square0 = (ONE, RADIUS**2)[pair]
                amplitude_sum = reduce_laurent(
                    -inertia_at_order(fast, slow, center, order)*INVERSE_REDUCED/square0)
                large = reduce_laurent((f-off_diagonal*amplitude_sum)/(a-off_diagonal))
                small = reduce_laurent(amplitude_sum-large)
                results[f"resonance {order}"] = reduce_laurent(off_diagonal*large+d*small-g)
            else:
                determinant = a*d-off_diagonal**2
                large = reduce_laurent((d*f-off_diagonal*g)/determinant)
                small = reduce_laurent((a*g-off_diagonal*f)/determinant)
            for component, coefficient in zip(series, (large, small), strict=True):
                component[order] = reduce_laurent(component[0]*coefficient)
        results[f"inertia {order}"] = inertia_at_order(fast, slow, center, order)
    return results


def to_polynomial(value, variable):
    require(bool(value), "Elimination uses a nonzero Laurent polynomial")
    lowest = min(j-k for _, j, k in value)
    highest = max(j-k for _, j, k in value)
    coefficients = {(j-k-lowest,): coefficient for (_, j, k), coefficient in value.items()}
    return sp.Poly.from_dict(coefficients, variable, domain=FIELD), (lowest, highest)


def verify_matched_binary_cycles():
    sample_ring, center, amplitude, inverse_amplitude = ring("C q qi", FIELD)
    relation = amplitude*inverse_amplitude-1
    mass_root = FIELD.convert(2)
    inverse_root = FIELD.convert(sp.Rational(1, 2))
    inverse_sum = FIELD.convert(sp.Rational(1, 5))

    def specialize(value):
        result = sample_ring.zero
        for (i, j, k, mass, inverse, total), coefficient in value.items():
            term = coefficient*mass_root**mass*inverse_root**inverse*inverse_sum**total
            result += sample_ring.ground_new(term)*center**i*amplitude**j*inverse_amplitude**k
        return result.rem([relation])

    def substitute_center(value, center_value):
        result = sum(sample_ring.ground_new(coefficient)*center_value**i*amplitude**j*inverse_amplitude**k
                     for (i, j, k), coefficient in value.items())
        return result.rem([relation]) if result else sample_ring.zero

    variable = sp.Symbol("q")
    for signs in product((-1, 1), repeat=2):
        equations = {name: specialize(value) for name, value in inertia_constraints(signs).items()}
        require(not equations["resonance 1"], "The first-order slow correction is compatible")
        center_equation = equations["inertia 3"]
        linear = {powers: value for powers, value in center_equation.items() if powers[0]}
        require(set(linear) == {(1, 0, 0)}, "The third inertia equation determines the center")
        coefficient = sample_ring.ground_new(linear[1, 0, 0])
        value = -(center_equation-coefficient*center)/coefficient
        equations_at_center = [substitute_center(equations[name], value)
                               for name in ("resonance 2", "inertia 4", "inertia 5")]
        if signs == (1, 1):
            require(not equations_at_center[0], "Uniform signs preserve the second-order resonance")
            _, support = to_polynomial(equations_at_center[1], variable)
            require(support == (-3, 3), "The fourth inertia condition has both extreme Laurent terms")
        else:
            _, support = to_polynomial(equations_at_center[0], variable)
            require(support == (-1, 1), "The resonant condition has both extreme Laurent terms")
        common = None
        for equation in equations_at_center:
            if not equation:
                continue
            polynomial, _ = to_polynomial(equation, variable)
            common = polynomial if common is None else common.gcd(polynomial)
        require(common is not None and common.degree() == 0, f"No matched cycle for crossing signs {signs}")
    print("Verified the fifth-order obstruction for every mixed pairing of masses (1, 1, 4, 4).")


if __name__ == "__main__":
    verify_matched_binary_cycles()
