"""Export low-degree equations for the equal-mass diameter derivative test.

The reference pair is at unit distance with zero radial speed. Auxiliary
variables store ordinary Taylor coefficients so the export does not expand
the high derivatives as polynomials in the initial data.
"""

import argparse
from dataclasses import dataclass
from math import factorial
from pathlib import Path

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from configuration_pilot import BASE_POINTS
from gram_flow import PAIRS
from rectangle_pilot import require
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


REFERENCE = PAIRS[-1]
PHASE_NAMES = "x1 y1 x2 y2 u1 v1 u2 v2 v3".split()


def pair_name(prefix, pair, order):
    i, j = pair
    return f"{prefix}{i+1}{j+1}_{order}"


@dataclass(frozen=True)
class DiameterSystem:
    ring: object
    reciprocal_inputs: tuple
    definitions: tuple
    distance_equations: tuple
    inertia_conditions: tuple
    positive: tuple
    nonnegative: tuple

    def singular_input(self):
        def expressions(values):
            return ",\n".join(str(value).replace("**", "^") for value in values)

        names = ",".join(map(str, self.ring.gens))
        definitions = (target-expression for target, expression in self.definitions)
        return (f"ring phase = 0,({names}),dp;\n"
                f"ideal distanceEquations = {expressions(self.distance_equations)};\n"
                f"ideal taylorEquations = {expressions(definitions)};\n"
                f"ideal inertiaConditions = {expressions(self.inertia_conditions)};\n"
                "// Impose the real signs entrywise, including a moving shape.\n"
                f"list positiveValues = {expressions(self.positive)};\n"
                f"list nonnegativeValues = {expressions(self.nonnegative)};\n")


def build_system(order):
    if order < 4:
        raise ValueError("Use inertia derivative order four or higher")
    last = order-2
    reciprocal_inputs = tuple(pair_name("r", pair, 0) for pair in PAIRS if pair != REFERENCE)
    names = PHASE_NAMES+list(reciprocal_inputs)
    for n in range(last+1):
        for pair in PAIRS:
            if n or pair != REFERENCE:
                names.append(pair_name("s", pair, n))
            if n:
                names.append(pair_name("r", pair, n))
            if n < last:
                names.extend(pair_name(prefix, pair, n) for prefix in ("b", "c"))
        if n >= 2:
            names.extend(f"q{i}_{axis}_{n}" for i in range(1, 4) for axis in (1, 2))
    phase, *variables = ring(names, QQ)
    symbols = dict(zip(names, variables, strict=True))
    x1, y1, x2, y2, u1, v1, u2, v2, v3 = variables[:len(PHASE_NAMES)]
    zero, one = phase.zero, phase.one
    positions = [[(x1, y1), (u1, v1)], [(x2, y2), (u2, v2)],
                 [(one, zero), (zero, v3)], [(zero, zero), (zero, zero)]]
    squared = {pair: [] for pair in PAIRS}
    inverse = {pair: [symbols[pair_name("r", pair, 0)] if pair != REFERENCE else one] for pair in PAIRS}
    inverse_squared = {pair: [] for pair in PAIRS}
    inverse_cube = {pair: [] for pair in PAIRS}
    definitions = []

    def define(name, expression):
        target = symbols[name]
        definitions.append((target, expression))
        return target

    for n in range(last+1):
        acceleration = [[zero, zero] for _ in positions]
        for pair in PAIRS:
            i, j = pair
            delta = [tuple(a-b for a, b in zip(left, right, strict=True))
                     for left, right in zip(positions[i], positions[j], strict=True)]
            s_n = sum(delta[k][axis]*delta[n-k][axis] for k in range(n+1) for axis in (0, 1))
            squared[pair].append(one if pair == REFERENCE and n == 0 else define(pair_name("s", pair, n), s_n))
            s, r, b, c = squared[pair], inverse[pair], inverse_squared[pair], inverse_cube[pair]
            if n:
                # r'(t) = -r(t)^3 (|q_i-q_j|^2)'(t)/2 for the positive reciprocal.
                r.append(define(pair_name("r", pair, n), -sum(k*s[k]*c[n-k] for k in range(1, n+1))/(2*n)))
            if n == last:
                continue
            b.append(define(pair_name("b", pair, n), sum(r[k]*r[n-k] for k in range(n+1))))
            c.append(define(pair_name("c", pair, n), sum(r[k]*b[n-k] for k in range(n+1))))
            if n+2 <= last:
                for axis in (0, 1):
                    force = sum(delta[k][axis]*c[n-k] for k in range(n+1))
                    acceleration[i][axis] -= force
                    acceleration[j][axis] += force
        if n+2 <= last:
            for i in range(3):
                positions[i].append(tuple(define(f"q{i+1}_{axis+1}_{n+2}",
                                            (acceleration[i][axis]-acceleration[3][axis])/((n+1)*(n+2)))
                                          for axis in (0, 1)))
            positions[3].append((zero, zero))

    distance_equations = tuple(squared[pair][0]*inverse[pair][0]**2-1 for pair in PAIRS if pair != REFERENCE)
    inertia = sum(squared[pair][0] for pair in PAIRS)
    kinetic = angular = zero
    for i, j in PAIRS:
        dx, dy = (a-b for a, b in zip(positions[i][0], positions[j][0], strict=True))
        du, dv = (a-b for a, b in zip(positions[i][1], positions[j][1], strict=True))
        kinetic += du*du+dv*dv
        angular += dx*dv-dy*du
    conditions = (sum(squared[pair][1] for pair in PAIRS), kinetic-4*sum(inverse[pair][0] for pair in PAIRS))
    conditions += tuple(sum(inverse[pair][n] for pair in PAIRS) for n in range(1, last+1))
    positive = tuple(inverse[pair][0] for pair in PAIRS if pair != REFERENCE)+(inertia*kinetic-angular**2,)
    nonnegative = tuple(1-squared[pair][0] for pair in PAIRS if pair != REFERENCE)+(-squared[REFERENCE][2],)
    return DiameterSystem(phase, reciprocal_inputs, tuple(definitions), distance_equations, conditions,
                          positive, nonnegative)


def verify(system):
    """Compare the generated equations with independent Cartesian Taylor data."""
    order = len(system.inertia_conditions)
    positions = tuple(map(sp.Matrix, BASE_POINTS))
    velocities = tuple(map(sp.Matrix, ((1, -1), (2, 0), (0, 1), (0, 0))))
    initial = tuple(value for body in positions[:2]+velocities[:2] for value in body)+(velocities[2][1],)
    initial += tuple(1/(positions[i]-positions[j]).norm() for i, j in PAIRS if (i, j) != REFERENCE)
    values = dict(zip(system.ring.gens[:len(initial)], map(QQ.from_sympy, initial), strict=True))

    def evaluate(polynomial):
        return sum(coefficient*sp.prod(values[variable]**exponent for variable, exponent in
                                      zip(system.ring.gens, powers, strict=True) if exponent)
                   for powers, coefficient in polynomial.terms())

    def degree(polynomial):
        return max(map(sum, polynomial.monoms()), default=0)

    for variable, expression in system.definitions:
        values[variable] = evaluate(expression)
    require(all(evaluate(value) == 0 and degree(value) <= 3 for value in system.distance_equations),
            "The rational point did not verify the physical distance forms")
    center = sum(positions, sp.zeros(2, 1))/4
    drift = sum(velocities, sp.zeros(2, 1))/4
    series = position_taylor_coefficients([1]*4, [q-center for q in positions], [v-drift for v in velocities], order)
    expected = inertia_derivatives_from_taylor([1]*4, series)
    actual = tuple(evaluate(value) for value in system.inertia_conditions)
    scales = (sp.Rational(1, 4), sp.Rational(1, 2))+tuple(2*factorial(n-2) for n in range(3, order+1))
    require(tuple(scale*value for scale, value in zip(scales, actual, strict=True)) == expected,
            "The lifted derivatives do not agree with the independent Taylor series")
    pair_slack = tuple(1-(positions[i]-positions[j]).dot(positions[i]-positions[j])
                       for i, j in PAIRS if (i, j) != REFERENCE)
    i, j = REFERENCE
    reference = [series[i][k]-series[j][k] for k in range(3)]
    curvature = 2*reference[0].dot(reference[2])+reference[1].dot(reference[1])
    require(tuple(evaluate(value) for value in system.nonnegative) == (*pair_slack, -curvature),
            "The diameter inequalities did not agree with the independent Taylor series")
    centered_positions = [q-center for q in positions]
    centered_velocities = [v-drift for v in velocities]
    inertia = sum(q.dot(q) for q in centered_positions)
    kinetic = sum(v.dot(v) for v in centered_velocities)
    angular = sum(q[0]*v[1]-q[1]*v[0] for q, v in zip(centered_positions, centered_velocities, strict=True))
    require(evaluate(system.positive[-1]) == 16*(inertia*kinetic-angular**2),
            "The shape-motion inequality did not verify")
    require(all(degree(expression) <= 2 for _, expression in system.definitions),
            "The auxiliary equations must be quadratic")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, default=12, help="Last inertia derivative in the system")
    parser.add_argument("--singular", type=Path, help="Write the Singular declarations")
    args = parser.parse_args()
    system = build_system(args.order)
    verify(system)
    print(f"Verified order {args.order} at an exact rational state with {len(system.ring.gens)} variables "
          f"and {len(system.definitions)} quadratic definitions")
    if args.singular:
        args.singular.write_text(system.singular_input())


if __name__ == "__main__":
    main()
