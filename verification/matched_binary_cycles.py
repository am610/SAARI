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


class BinaryCycleSeries:
    """Newton recurrences in a ring with inverse relations reduced at each step."""

    def __init__(self, ring, reduction, masses, inverse_totals, inverse_reduced,
                 center_reduced, radius, inverse_radius, imaginary, mass_root):
        self.ring = ring
        self.reduction = reduction
        self.masses = masses
        self.offsets = tuple((j*inverse, -i*inverse)
                             for (i, j), inverse in zip(masses, inverse_totals, strict=True))
        self.reduced = tuple(i*j*inverse
                             for (i, j), inverse in zip(masses, inverse_totals, strict=True))
        self.inverse_reduced = inverse_reduced
        self.center_reduced = center_reduced
        self.center_weight = sum(inverse_totals)
        self.gravity = 4*inverse_totals[0]
        self.radius = radius
        self.inverse_radius = inverse_radius
        self.imaginary = imaginary
        self.mass_root = mass_root

    def reduce_laurent(self, value):
        return self.ring(value).rem(self.reduction)

    def product_coefficient(self, left, right, order):
        return self.reduce_laurent(sum(left[k]*right[order-k] for k in range(order+1)))

    def normalized_square(self, value):
        return value == self.ring.one

    def off_diagonal(self, index):
        return -sp.Rational(3, 2)*index**2

    def inverse_cube(self, square):
        require(self.normalized_square(square[0]), "The squared distance has been normalized to one")
        coefficients = [self.ring.one]
        for j in range(1, len(square)):
            derivative = sum((2*j+k)*square[k]*coefficients[j-k] for k in range(1, j+1))
            coefficients.append(self.reduce_laurent(-derivative/(2*j)))
        return coefficients


    def forces_at_order(self, fast, slow, center, order, signs):
        zero = self.ring.zero
        newton_terms = ((fast, self.ring.one, 4), (slow, self.inverse_radius**2, 1))
        binary = []
        for components, inverse_square, frequency in newton_terms:
            square = [self.reduce_laurent(self.product_coefficient(*components, k)*inverse_square)
                      for k in range(order+1)]
            cube = self.inverse_cube(square)
            binary.append([-frequency*self.product_coefficient(axis, cube, order) for axis in components])

        outer = [zero, zero]
        for i, j in product(range(2), repeat=2):
            alpha, offset = self.offsets[0][i], self.offsets[1][j]
            sign = 1 if j == 0 else signs[i]
            inverse_square = self.ring.one if i == 0 else -self.mass_root**2
            inverse_cube0 = (self.ring.one if i == 0 else self.imaginary*self.mass_root**3)*sign
            plus = [self.reduce_laurent(alpha*fast[0][k]-(offset*slow[0][k-1] if k else zero)
                                        -(center[0][k-2] if k >= 2 else zero))
                    for k in range(order)]
            minus = [self.reduce_laurent(-center[1][k]+(alpha*fast[1][k-2] if k >= 2 else zero)
                                         -(offset*slow[1][k-1] if k else zero))
                     for k in range(order)]
            square = [self.reduce_laurent(self.product_coefficient(plus, minus, k)*inverse_square)
                      for k in range(order)]
            cube = self.inverse_cube(square)
            weight = self.gravity*inverse_cube0
            for axis, component in enumerate((plus, minus)):
                fast_shift, center_shift = (3, 1) if axis == 0 else (1, 3)
                if order >= fast_shift:
                    fast_weight = weight*self.masses[1][j]*(1 if i == 0 else -1)
                    binary[0][axis] -= self.reduce_laurent(
                        fast_weight*self.product_coefficient(component, cube, order-fast_shift))
                if order >= 2:
                    slow_weight = weight*self.masses[0][i]*(1 if j == 0 else -1)
                    binary[1][axis] += self.reduce_laurent(
                        slow_weight*self.product_coefficient(component, cube, order-2))
                if order >= center_shift:
                    center_weight = self.center_weight*weight*self.masses[0][i]*self.masses[1][j]
                    outer[axis] += self.reduce_laurent(
                        center_weight*self.product_coefficient(component, cube, order-center_shift))
        return [[self.reduce_laurent(value) for value in force] for force in binary], outer


    def inertia_at_order(self, fast, slow, center, order):
        binary = (self.reduced[0]*self.product_coefficient(*fast, order)
                  + self.reduced[1]*self.product_coefficient(*slow, order))
        return self.reduce_laurent(binary+self.center_reduced*self.product_coefficient(*center, order))


    def constraints(self, signs, maximum_order=5):
        p, inverse_p = -self.inverse_reduced[0], -self.reduced[0]
        center_constant, q, q_inverse = self.ring.gens[:3]
        fast = [[p], [inverse_p]]
        slow = [[q], [self.radius**2*q_inverse]]
        center = [[center_constant], [self.ring.one]]
        results = {}
        for order in range(1, maximum_order+1):
            for component in fast+slow+center:
                component.append(self.ring.zero)
            forces, outer = self.forces_at_order(fast, slow, center, order, signs)
            for component, force in zip(center, outer, strict=True):
                component[order] = self.reduce_laurent(-force/order**2)

            # At order two the fast binary is resonant, so solve the slow one first.
            for pair in ((1, 0) if order == 2 else (0, 1)):
                index = (2, 1)[pair]
                series = (fast, slow)[pair]
                inverse_constants = ((inverse_p, p), (q_inverse, q*self.inverse_radius**2))[pair]
                f, g = (self.reduce_laurent(force*inverse) for force, inverse
                        in zip(forces[pair], inverse_constants, strict=True))
                off_diagonal = self.off_diagonal(index)
                a = -order*(order-2*index)+off_diagonal
                d = -order*(order+2*index)+off_diagonal
                if order == index:
                    inverse_square = (self.ring.one, self.inverse_radius**2)[pair]
                    lower_inertia = self.inertia_at_order(fast, slow, center, order)
                    amplitude_sum = self.reduce_laurent(-lower_inertia*self.inverse_reduced[pair]*inverse_square)
                    large = self.reduce_laurent((f-off_diagonal*amplitude_sum)/(a-off_diagonal))
                    small = self.reduce_laurent(amplitude_sum-large)
                    results[f"resonance {order}"] = self.reduce_laurent(off_diagonal*large+d*small-g)
                else:
                    determinant = a*d-off_diagonal**2
                    large = self.reduce_laurent((d*f-off_diagonal*g)/determinant)
                    small = self.reduce_laurent((a*g-off_diagonal*f)/determinant)
                for component, coefficient in zip(series, (large, small), strict=True):
                    component[order] = self.reduce_laurent(component[0]*coefficient)
            results[f"inertia {order}"] = self.inertia_at_order(fast, slow, center, order)
        return results


DOUBLED_MASSES = (ONE, MASS_ROOT**2)
DOUBLED_INVERSE_REDUCED = 1+INVERSE_ROOT**2
DOUBLED_SERIES = BinaryCycleSeries(
    RING, REDUCTION, (DOUBLED_MASSES, DOUBLED_MASSES), (INVERSE_SUM, INVERSE_SUM),
    (DOUBLED_INVERSE_REDUCED, DOUBLED_INVERSE_REDUCED), sum(DOUBLED_MASSES)/2,
    RADIUS, ONE/RADIUS, IMAGINARY, MASS_ROOT,
)


def inertia_constraints(signs, maximum_order=5):
    return DOUBLED_SERIES.constraints(signs, maximum_order)


def to_polynomial(value, variable):
    require(bool(value), "Elimination uses a nonzero Laurent polynomial")
    lowest = min(j-k for _, j, k in value)
    highest = max(j-k for _, j, k in value)
    coefficients = {(j-k-lowest,): coefficient for (_, j, k), coefficient in value.items()}
    return sp.Poly.from_dict(coefficients, variable, domain=value.ring.domain), (lowest, highest)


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
