"""Replay the matched 2:1 cycle obstruction at masses (1, 1, 4, 4).

Both bounded binaries are assumed to have masses (1, 4). Construct their
Newton series and the center series through degree five. Exact univariate
gcds exclude the four crossing sign cases after the degree-three inertia
equation eliminates the center constant. The support of the first
remaining Laurent condition checks the compactness argument near this ratio.
"""

from itertools import product

import sympy as sp
from sympy.polys.rings import ring

from rectangle_pilot import require


BETA = sp.root(4, 3)
FIELD = sp.QQ.algebraic_field(sp.I, BETA)
RING, CENTER, Q, Q_INVERSE = ring("C q qi", FIELD)
ZERO, ONE = RING.zero, RING.one
RADIUS = RING.ground_new(FIELD.from_sympy(BETA))
ROW_TWO_ROOT = RING.ground_new(FIELD.from_sympy(sp.I/2))
RELATION = Q*Q_INVERSE-1
MASSES = (sp.Rational(1), sp.Rational(4))
TOTAL = sum(MASSES)
REDUCED = MASSES[0]*MASSES[1]/TOTAL
CENTER_REDUCED = TOTAL/2
GRAVITY = 4/TOTAL
OFFSETS = (MASSES[1]/TOTAL, -MASSES[0]/TOTAL)


def reduce_laurent(value):
    return RING(value).rem([RELATION])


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
        root = (ONE if i == 0 else ROW_TWO_ROOT)*(1 if j == 0 else signs[i])
        plus = [reduce_laurent(alpha*fast[0][k]-(offset*slow[0][k-1] if k else ZERO)
                               -(center[0][k-2] if k >= 2 else ZERO))
                for k in range(order)]
        minus = [reduce_laurent(-center[1][k]+(alpha*fast[1][k-2] if k >= 2 else ZERO)
                                -(offset*slow[1][k-1] if k else ZERO))
                 for k in range(order)]
        square = [reduce_laurent(product_coefficient(plus, minus, k)/root**2) for k in range(order)]
        cube = inverse_cube(square)
        weight = GRAVITY*MASSES[i]*MASSES[j]/root**3
        for axis, component in enumerate((plus, minus)):
            fast_shift, center_shift = (3, 1) if axis == 0 else (1, 3)
            if order >= fast_shift:
                binary[0][axis] -= weight*alpha*product_coefficient(component, cube, order-fast_shift)/REDUCED
            if order >= 2:
                binary[1][axis] += weight*offset*product_coefficient(component, cube, order-2)/REDUCED
            if order >= center_shift:
                outer[axis] += weight*product_coefficient(component, cube, order-center_shift)/CENTER_REDUCED
    return [[reduce_laurent(value) for value in force] for force in binary], outer


def inertia_at_order(fast, slow, center, order):
    binary = product_coefficient(*fast, order)+product_coefficient(*slow, order)
    return reduce_laurent(REDUCED*binary+CENTER_REDUCED*product_coefficient(*center, order))


def inertia_constraints(signs):
    p = -ONE*TOTAL/MASSES[1]
    fast = [[p], [ONE/p]]
    slow = [[Q], [RADIUS**2*Q_INVERSE]]
    center = [[CENTER], [ONE]]
    results = {}
    for order in range(1, 6):
        for component in fast+slow+center:
            component.append(ZERO)
        forces, outer = forces_at_order(fast, slow, center, order, signs)
        for component, force in zip(center, outer, strict=True):
            component[order] = reduce_laurent(-force/order**2)

        # At order two the fast binary is resonant, so solve the slow one first.
        for pair in ((1, 0) if order == 2 else (0, 1)):
            index = (2, 1)[pair]
            series = (fast, slow)[pair]
            inverse_constants = ((ONE/p, p), (Q_INVERSE, Q/RADIUS**2))[pair]
            f, g = (reduce_laurent(force*inverse) for force, inverse
                    in zip(forces[pair], inverse_constants, strict=True))
            off_diagonal = -sp.Rational(3, 2)*index**2
            a = -order*(order-2*index)+off_diagonal
            d = -order*(order+2*index)+off_diagonal
            if order == index:
                square0 = (ONE, RADIUS**2)[pair]
                amplitude_sum = -inertia_at_order(fast, slow, center, order)/(REDUCED*square0)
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


def substitute_center(value, center_value):
    return reduce_laurent(sum(RING.ground_new(coefficient)*center_value**i*Q**j*Q_INVERSE**k
                              for (i, j, k), coefficient in value.items()))


def to_polynomial(value, variable):
    require(bool(value), "Elimination uses a nonzero Laurent polynomial")
    lowest = min(j-k for _, j, k in value)
    highest = max(j-k for _, j, k in value)
    coefficients = {(j-k-lowest,): coefficient for (_, j, k), coefficient in value.items()}
    return sp.Poly.from_dict(coefficients, variable, domain=FIELD), (lowest, highest)


def verify_matched_binary_cycles():
    variable = sp.Symbol("q")
    for signs in product((-1, 1), repeat=2):
        equations = inertia_constraints(signs)
        require(not equations["resonance 1"], "The first-order slow correction is compatible")
        center_equation = equations["inertia 3"]
        linear = {powers: value for powers, value in center_equation.items() if powers[0]}
        require(set(linear) == {(1, 0, 0)}, "The third inertia equation determines the center")
        coefficient = RING.ground_new(linear[1, 0, 0])
        value = -(center_equation-coefficient*CENTER)/coefficient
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
