"""Rotation-invariant polynomial Newtonian flow for four planar bodies.

Store Gram products of three relative positions and three relative velocities,
and lift each pair distance by its reciprocal. Run the module to check the
formal identities and replay fixed-geometry inertia equations exactly.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
import json
from math import factorial
from pathlib import Path

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from central_triangle import A, H, P, Q, T, VARIABLES, W, triangle_derivatives
from rectangle_pilot import require


PAIRS = tuple(combinations(range(4), 2))
SYMMETRIC = tuple(combinations_with_replacement(range(3), 2))
ORDERED = tuple((i, j) for i in range(3) for j in range(3))
GRAM_DIMENSION = 2*len(SYMMETRIC) + len(ORDERED)
STATE_DIMENSION = GRAM_DIMENSION + len(PAIRS)
RECIPROCALS = slice(GRAM_DIMENSION, STATE_DIMENSION)


def transpose(matrix):
    return tuple(zip(*matrix, strict=True))


def multiply(first, second):
    return tuple(tuple(sum(x*y for x, y in zip(row, column, strict=True))
                       for column in transpose(second)) for row in first)


def symmetric(entries):
    return tuple(tuple(entries[min(i, j), max(i, j)] for j in range(3)) for i in range(3))


def trace_product(first, second):
    return sum(first[i][j]*second[j][i] for i, j in ORDERED)


def asymmetric_shape_conditions(gram):
    """Return polynomials that are positive at asymmetric noncollinear shapes."""
    noncollinear = sum(gram[i][i]*gram[j][j] - gram[i][j]*gram[i][j]
                       for i, j in combinations(range(3), 2))
    squared = {(i, j): gram[i][i] if j == 3 else gram[i][i] + gram[j][j] - 2*gram[i][j]
               for i, j in PAIRS}
    identity = tuple(range(4))
    conditions = []
    # A nontrivial permutation group contains an element of prime order.
    # For four bodies those orders are two and three. Inverse pairs give
    # identical sums of squared distance differences.
    for permutation in permutations(identity):
        inverse = tuple(permutation.index(i) for i in identity)
        if permutation == identity or permutation > inverse:
            continue
        square = tuple(permutation[i] for i in permutation)
        if square in (identity, inverse):
            differences = (squared[i, j]-squared[tuple(sorted((permutation[i], permutation[j])))]
                           for i, j in PAIRS)
            conditions.append(sum(value*value for value in differences))
    return noncollinear, tuple(conditions)


def asymmetric_weight_factors(gram):
    """Return permutation-invariant area and the distance-symmetry factors."""
    area, asymmetries = asymmetric_shape_conditions(gram)
    # Add the triangle opposite body 4 to the three triangles through body 4.
    u = gram[0][0]+gram[2][2]-2*gram[0][2]
    v = gram[1][1]+gram[2][2]-2*gram[1][2]
    uv = gram[0][1]+gram[2][2]-gram[0][2]-gram[1][2]
    return (area+u*v-uv*uv, *asymmetries)


@dataclass(frozen=True)
class GramFlow:
    ring: object
    rates: tuple
    masses: tuple
    gram: tuple
    reciprocals: tuple
    acceleration_matrix: tuple
    reciprocal_constraints: tuple
    inertia: object
    kinetic_norm: object
    potential: object
    angular_momentum_squared: object
    frame_metric: tuple = ()

    def derivative(self, polynomial):
        return sum((polynomial.diff(index)*rate for index, rate in enumerate(self.rates) if rate),
                   self.ring.zero)

    def inertia_conditions(self, order):
        """Return derivatives of M*I, reduced using the distance constraints."""
        if not isinstance(order, int) or order < 1:
            raise ValueError("Use a positive integer derivative order")
        yield self.derivative(self.inertia)
        if order == 1:
            return
        total_mass = sum(self.masses)
        yield 2*(self.kinetic_norm - total_mass*self.potential)
        derivative = 2*total_mass*self.potential
        for _ in range(3, order + 1):
            derivative = self.derivative(derivative)
            yield derivative

    def verify_identities(self):
        total_mass = sum(self.masses)
        for reciprocal, relation in zip(self.reciprocals, self.reciprocal_constraints, strict=True):
            rate = self.derivative(reciprocal)
            require(reciprocal*self.derivative(relation) == 2*rate*relation,
                    "A reciprocal constraint is not invariant")
        correction = sum(self.masses[i]*self.masses[j]*reciprocal*relation
                         for (i, j), reciprocal, relation in zip(PAIRS, self.reciprocals,
                                                                self.reciprocal_constraints, strict=True))
        require(self.derivative(self.derivative(self.inertia)) ==
                2*(self.kinetic_norm - total_mass*(self.potential + correction)),
                "The scaled Lagrange--Jacobi identity failed")
        require(not self.derivative(self.kinetic_norm - 2*total_mass*self.potential),
                "The scaled energy is not conserved")
        require(not self.derivative(self.angular_momentum_squared),
                "The squared angular momentum is not conserved")

    def singular_input(self, order):
        """Export equations and describe the real inequalities required in a proof."""
        # A symmetric rank-at-most-two matrix is positive semidefinite
        # whenever its diagonal entries and principal 2x2 minors are nonnegative.
        positive = (*self.reciprocals, *self.masses)
        minors, nonnegative = [], []
        if self.frame_metric:
            (g11, g12), (_, g22) = self.frame_metric
            positive += (g11, g11*g22 - g12**2)
        else:
            triples = tuple(combinations(range(6), 3))
            for rows, columns in combinations_with_replacement(triples, 2):
                a, b, c, d, e, f, g, h, i = (self.gram[row][column] for row in rows for column in columns)
                minors.append(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))
            nonnegative = [self.gram[i][i] for i in range(6)]
            nonnegative += [self.gram[i][i]*self.gram[j][j]-self.gram[i][j]**2
                            for i, j in combinations(range(6), 2)]
        conditions = tuple(self.inertia_conditions(order))

        def expression(polynomial):
            return str(polynomial).replace("**", "^")

        def expressions(polynomials):
            return ",\n".join(map(expression, polynomials))

        variables = ",".join(map(str, self.ring.gens))
        total_mass = sum(self.masses)
        noncollinear, asymmetric = asymmetric_shape_conditions(self.gram)
        planar_constraints = (f"list nonnegativeValues={expressions(nonnegative)};\n"
                              f"ideal rankEquations={expressions(minors)};\n") if minors else ""
        return (f"ring phase=0,({variables}),dp;\n"
                "// Impose positiveValues > 0 and nonnegativeValues >= 0 entrywise.\n"
                f"list positiveValues={expressions(positive)};\n"
                f"ideal distanceEquations={expressions(self.reciprocal_constraints)};\n"
                f"{planar_constraints}"
                f"ideal inertiaConditions={expressions(conditions)};\n"
                f"poly scaledInertia={expression(self.inertia)};\n"
                f"poly unitInertia=scaledInertia-({expression(total_mass)});\n"
                "// Search for nonrigid normalized states with unitInertia=0 and shapeDefect>0.\n"
                f"poly shapeDefect={expression(self.inertia*self.kinetic_norm-self.angular_momentum_squared)};\n"
                "// The equal-mass orbit problem suffices with these additional strict inequalities.\n"
                f"poly noncollinearValue={expression(noncollinear)};\n"
                f"list asymmetryValues={expressions(asymmetric)};\n"
                f"list flowRates={expressions(self.rates)};\n")


def build_flow(masses=(1, 1, 1, 1)):
    """Build the equal-mass flow by default or a polynomial in positive masses."""
    names = [f"{prefix}{i+1}{j+1}" for prefix, indices in
             (("g", SYMMETRIC), ("h", ORDERED), ("k", SYMMETRIC), ("r", PAIRS)) for i, j in indices]
    if masses is None:
        names.extend(f"m{i+1}" for i in range(4))
    phase, *variables = ring(names, QQ)
    if masses is None:
        masses = tuple(variables[STATE_DIMENSION:])
    else:
        masses = tuple(map(sp.Rational, masses))
        if len(masses) != 4 or any(mass <= 0 for mass in masses):
            raise ValueError("Supply four positive rational masses")
        masses = tuple(phase.ground_new(QQ.from_sympy(mass)) for mass in masses)
    positions = symmetric(dict(zip(SYMMETRIC, variables[:6], strict=True)))
    mixed = tuple(tuple(variables[6+3*i+j] for j in range(3)) for i in range(3))
    kinetic = symmetric(dict(zip(SYMMETRIC, variables[15:21], strict=True)))
    reciprocals = variables[RECIPROCALS]
    total_mass = sum(masses)
    mass_matrix = tuple(tuple((total_mass*masses[i] if i == j else 0) - masses[i]*masses[j]
                              for j in range(3)) for i in range(3))
    acceleration = [[phase.zero for _ in range(3)] for _ in range(3)]
    potential = phase.zero
    reciprocal_rates, reciprocal_constraints = [], []
    for (i, j), reciprocal in zip(PAIRS, reciprocals, strict=True):
        direction = tuple(int(i == a) - int(j == a) for a in range(3))
        squared = sum(positions[a][b]*direction[a]*direction[b] for a, b in ORDERED)
        radial_product = sum(mixed[a][b]*direction[a]*direction[b] for a, b in ORDERED)
        reciprocal_constraints.append(reciprocal**2*squared - 1)
        reciprocal_rates.append(-reciprocal**3*radial_product)
        potential += masses[i]*masses[j]*reciprocal
        for a, b in ORDERED:
            # Columns are the coefficients of the relative accelerations a_b-a_4.
            force_weight = (masses[i]*(int(b == j) - int(j == 3)) - masses[j]*int(b == i))
            acceleration[a][b] += reciprocal**3*direction[a]*force_weight

    position_acceleration = multiply(positions, acceleration)
    velocity_acceleration = multiply(transpose(mixed), acceleration)
    rates = tuple(mixed[i][j] + mixed[j][i] for i, j in SYMMETRIC)
    rates += tuple(kinetic[i][j] + position_acceleration[i][j] for i, j in ORDERED)
    rates += tuple(velocity_acceleration[i][j] + velocity_acceleration[j][i] for i, j in SYMMETRIC)
    rates += tuple(reciprocal_rates) + (phase.zero,)*(len(variables)-STATE_DIMENSION)
    gram = tuple(left+right for left, right in zip(positions, mixed, strict=True))
    gram += tuple(left+right for left, right in zip(transpose(mixed), kinetic, strict=True))
    angular_squared = (trace_product(multiply(positions, mass_matrix), multiply(kinetic, mass_matrix))
                       - trace_product(multiply(mixed, mass_matrix), multiply(mixed, mass_matrix)))
    return GramFlow(phase, rates, masses, gram, tuple(reciprocals), tuple(map(tuple, acceleration)),
                    tuple(reciprocal_constraints),
                    trace_product(mass_matrix, positions), trace_product(mass_matrix, kinetic),
                    potential, angular_squared)


def build_rank_two_chart(source):
    """Use the first two relative positions as a moving planar basis.

    The chart requires their Gram determinant to be positive. Permuting the
    first three bodies supplies the other noncollinear charts.
    """
    names = ["g11", "g12", "g22", "x3", "y3", "v11", "v12", "v13", "v21", "v22", "v23"]
    names += list(map(str, source.reciprocals))
    names += list(map(str, source.ring.gens[STATE_DIMENSION:]))
    chart, *variables = ring(names, QQ)
    g11, g12, g22, x3, y3 = variables[:5]
    metric = ((g11, g12), (g12, g22))
    position_columns = ((chart.one, chart.zero, x3), (chart.zero, chart.one, y3))
    velocity_columns = (tuple(variables[5:8]), tuple(variables[8:11]))
    reciprocals = tuple(variables[11:11+len(PAIRS)])
    mass_variables = tuple(variables[11+len(PAIRS):])
    frame_drift = tuple(row[:2] for row in velocity_columns)
    columns = tuple(left+right for left, right in zip(position_columns, velocity_columns, strict=True))
    gram = multiply(multiply(transpose(columns), metric), columns)
    pullback_values = tuple(gram[i][j] for i, j in SYMMETRIC)
    pullback_values += tuple(gram[i][3+j] for i, j in ORDERED)
    pullback_values += tuple(gram[3+i][3+j] for i, j in SYMMETRIC)
    pullback_values += reciprocals + mass_variables

    def pullback(polynomial):
        return sum((scalar*sp.prod(value**exponent for value, exponent in
                                   zip(pullback_values, powers, strict=True) if exponent)
                    for powers, scalar in polynomial.terms()), chart.zero)

    acceleration = tuple(tuple(map(pullback, row)) for row in source.acceleration_matrix)
    metric_drift = multiply(metric, frame_drift)
    rates = tuple(metric_drift[i][j] + metric_drift[j][i] for i, j in ((0, 0), (0, 1), (1, 1)))
    position_drift = multiply(frame_drift, ((x3,), (y3,)))
    rates += tuple(velocity_columns[i][2] - position_drift[i][0] for i in range(2))
    velocity_drift = multiply(frame_drift, velocity_columns)
    local_acceleration = multiply(position_columns, acceleration)
    rates += tuple(local_acceleration[i][j] - velocity_drift[i][j] for i in range(2) for j in range(3))
    rates += tuple(map(pullback, source.rates[RECIPROCALS])) + (chart.zero,)*len(mass_variables)
    flow = GramFlow(chart, rates, tuple(map(pullback, source.masses)), gram, reciprocals, acceleration,
                    tuple(map(pullback, source.reciprocal_constraints)), pullback(source.inertia),
                    pullback(source.kinetic_norm), pullback(source.potential),
                    pullback(source.angular_momentum_squared), metric)
    require(all(flow.derivative(value) == pullback(rate)
                for value, rate in zip(pullback_values, source.rates, strict=True)),
            "The moving basis does not reproduce the Gram vector field")
    return flow


def specialized_inertia(flow, positions, velocities, order, coefficient_ring):
    """Evaluate high-order jets by the polynomial ODE without expanding them globally."""
    if len(flow.rates) != STATE_DIMENSION:
        raise ValueError("This specialization requires fixed masses")
    relative_positions = tuple(point - positions[3] for point in positions[:3])
    relative_velocities = tuple(speed - velocities[3] for speed in velocities[:3])
    initial = [relative_positions[i].dot(relative_positions[j]) for i, j in SYMMETRIC]
    initial += [relative_positions[i].dot(relative_velocities[j]) for i, j in ORDERED]
    initial += [relative_velocities[i].dot(relative_velocities[j]) for i, j in SYMMETRIC]
    initial += [1/(positions[i] - positions[j]).norm() for i, j in PAIRS]
    series = [[coefficient_ring.from_expr(sp.expand(value))] for value in initial]

    @lru_cache(maxsize=None)
    def product_coefficient(powers, degree):
        for index, power in enumerate(powers):
            if power:
                reduced = powers[:index] + (power-1,) + powers[index+1:]
                return sum((series[index][j]*product_coefficient(reduced, degree-j)
                            for j in range(degree+1)), coefficient_ring.zero)
        return coefficient_ring.one if degree == 0 else coefficient_ring.zero

    def coefficient(polynomial, degree):
        return sum((scalar*product_coefficient(powers, degree) for powers, scalar in polynomial.terms()),
                   coefficient_ring.zero)

    for degree in range(order):
        next_values = [coefficient(rate, degree)/(degree+1) for rate in flow.rates]
        for values, result in zip(series, next_values, strict=True):
            values.append(result)
    total_mass = sum(flow.masses).as_expr()
    return tuple(factorial(n)*coefficient(flow.inertia, n)/QQ.from_sympy(total_mass) for n in range(1, order+1))


def reproduce_witness(path):
    source = json.loads(path.read_text())
    masses = tuple(map(sp.Rational, source["masses"]))
    positions = tuple(sp.Matrix(list(map(sp.Rational, point))) for point in source["centered_positions"])
    reduced = source["velocity_reduction"]
    variables = sp.symbols(" ".join(reduced["free_velocity_variables"]))
    velocity_ring, *_ = ring(variables, QQ)
    kernel = sp.Matrix([[sp.Rational(value) for value in row] for row in reduced["kernel_matrix"]])
    values = kernel*sp.Matrix(variables)
    speeds = [values[2*i:2*i+2, 0] for i in range(3)]
    speeds.append(-sum((mass*speed for mass, speed in zip(masses[:3], speeds, strict=True)),
                       sp.zeros(2, 1))/masses[3])
    order = source["derivatives_checked_through"]
    actual = specialized_inertia(build_flow(masses), positions, speeds, order, velocity_ring)
    expected = {1: velocity_ring.zero, 3: velocity_ring.zero}
    for scale, record in zip(source["fixed_derivative_multipliers"], source["algebraic_certificate"]["generators"],
                             strict=True):
        expected[record["inertia_derivative_order"]] = velocity_ring.from_dict(
            {tuple(term["powers"]): QQ(int(term["coefficient"]))/QQ.from_sympy(sp.Rational(scale))
             for term in record["terms"]})
    require(all(value == expected[n] for n, value in enumerate(actual, 1)),
            f"The Gram flow did not reproduce {path.name}")
    return {"source": path.name, "last_derivative": order, "free_velocities": len(variables)}


def audit_shape_conditions():
    examples = (
        ("asymmetric", ((0, 0), (1, 0), (0, 2), (3, 4)), True, True),
        ("collinear", ((0, 0), (1, 0), (3, 0), (11, 0)), False, True),
        ("square", ((1, 1), (-1, 1), (-1, -1), (1, -1)), True, False),
        ("reflection", ((0, 0), (3, 0), (-1, 2), (-1, -2)), True, False),
        ("equilateral_center", ((0, 0), (1, 0), (-sp.Rational(1, 2), H/2),
                                (-sp.Rational(1, 2), -H/2)), True, False),
    )
    records = []
    for label, raw, noncollinear, asymmetric in examples:
        points = tuple(map(sp.Matrix, raw))
        relative = tuple(point - points[3] for point in points[:3])
        gram = tuple(tuple(left.dot(right) for right in relative) for left in relative)
        area, values = asymmetric_shape_conditions(gram)
        require(len(values) == 13 and (sp.simplify(area) > 0) == noncollinear
                and all(sp.simplify(value) > 0 for value in values) == asymmetric,
                f"The exact shape conditions failed on the {label} example")
        records.append({"configuration": label, "noncollinear": noncollinear,
                        "all_prime_order_permutations_broken": asymmetric})
    return records


def audit():
    symbolic = build_flow(None)
    symbolic.verify_identities()
    build_rank_two_chart(symbolic).verify_identities()
    root = Path(__file__).resolve().parent
    cases = [reproduce_witness(root / file) for file in ("configuration_pilot_certificate.json",
                                                        "configuration_unequal_certificate.json")]
    positions = tuple(sp.Matrix(q) for q in ((1, 0), (-sp.Rational(1, 2), H/2),
                                              (-sp.Rational(1, 2), -H/2), (0, 0)))
    transform = sp.Matrix([[A, T-W], [T+W, -A]])
    mean = sp.Matrix([P, Q])
    velocities = [transform*point + mean for point in positions[:3]] + [-3*mean]
    expected = triangle_derivatives(1, 8)
    actual = specialized_inertia(build_flow(), positions, velocities, 8, expected[0].ring)
    require(list(actual) == expected, "The Gram flow did not reproduce the equal-mass central triangle")
    cases.append({"source": "central_triangle.py", "last_derivative": 8, "free_velocities": len(VARIABLES)})
    return {"schema": 1, "formal_identities_with_symbolic_masses": True,
            "gram_state_variables": STATE_DIMENSION, "noncollinear_chart_variables": 11+len(PAIRS),
            "noncollinear_pullback_verified_with_symbolic_masses": True, "reproduced_jet_cases": cases,
            "shape_condition_examples": audit_shape_conditions()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("gram_flow_certificate.json"))
    parser.add_argument("--singular", type=Path, help="Write a Singular input for equal masses")
    parser.add_argument("--order", type=int, default=7, help="Number of inertia conditions to export")
    parser.add_argument("--noncollinear-chart", action="store_true",
                        help="Export the chart where the first two relative positions are independent")
    args = parser.parse_args()
    report = audit()
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Verified the exact Gram system and saved {args.output}", flush=True)
    if args.singular:
        flow = build_flow()
        if args.noncollinear_chart:
            flow = build_rank_two_chart(flow)
        args.singular.write_text(flow.singular_input(args.order))
        print(f"Saved {args.singular}")


if __name__ == "__main__":
    main()
