"""Export the planar Newtonian flow with the reference pair at unit distance.

The optional Singular file builds inertia conditions at a requested order.
Its diameter constraints select a state at the largest separation on a
compact invariant orbit closure.
"""

import argparse
from dataclasses import dataclass
from pathlib import Path

from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from gram_flow import PAIRS, asymmetric_shape_conditions
from rectangle_pilot import require


@dataclass(frozen=True)
class NormalizedFlow:
    ring: object
    rates: tuple
    masses: tuple
    reciprocal_constraints: tuple
    pair_squares: tuple
    inertia: object
    first: object
    second: object
    potential: object
    shape_defect: object
    radial_speed: object
    diameter_curvature: object
    noncollinear_value: object
    asymmetry_values: tuple

    def derivative(self, value):
        return sum((value.diff(i)*rate for i, rate in enumerate(self.rates) if rate), self.ring.zero)

    def verify(self):
        radial = self.radial_speed
        require(self.derivative(self.inertia) + 2*radial*self.inertia == self.first,
                "The first normalized inertia derivative is incorrect")
        correction = sum(self.masses[i]*self.masses[j]*r*relation
                         for (i, j), r, relation in zip(PAIRS[:-1], self.ring.gens[10:15],
                                                        self.reciprocal_constraints, strict=True))
        require(self.derivative(self.first) + radial*self.first/2 == self.second - 2*sum(self.masses)*correction,
                "The normalized Lagrange--Jacobi identity is incorrect")
        for relation in self.reciprocal_constraints:
            require(not self.derivative(relation).rem([relation]), "A reciprocal constraint is not invariant")
        require(self.derivative(radial) - radial**2/2 == self.diameter_curvature,
                "The reference-pair radial acceleration is incorrect")

    def singular_input(self, order):
        def expr(value):
            return str(value).replace("**", "^")

        def expressions(values):
            return ",\n".join(map(expr, values))

        names = ",".join(map(str, self.ring.gens))
        reciprocals = self.ring.gens[10:15]
        return (f"ring phase = 0,({names}),dp;\n"
                f"ideal distanceEquations = {expressions(self.reciprocal_constraints)};\n"
                f"list positiveValues = {expressions(reciprocals)};\n"
                f"poly noncollinearValue = {expr(self.noncollinear_value)};\n"
                f"list asymmetryValues = {expressions(self.asymmetry_values)};\n"
                f"list flowRates = {expressions(self.rates)};\n"
                f"poly shapeDefect = {expr(self.shape_defect)};\n"
                f"poly scaledInertia = {expr(self.inertia)};\n"
                f"poly radialSpeed = {expr(self.radial_speed)};\n"
                f"poly diameterCurvature = {expr(self.diameter_curvature)};\n"
                f"list diameterSlack = {expressions(1-value for value in self.pair_squares[:-1])};\n"
                "// At the global diameter on an orbit closure impose radialSpeed=0,\n"
                "// diameterSlack >= 0 entrywise, and diameterCurvature <= 0.\n"
                "proc alongFlow(poly value) {\n"
                "    poly rate=0;\n"
                "    for (int i=1; i<=nvars(basering); i++) { rate=rate+diff(value,var(i))*flowRates[i]; }\n"
                "    return(rate);\n"
                "}\n"
                f"ideal inertiaConditions = {expr(self.first)},\n{expr(self.second)};\n"
                f"poly potentialJet = {expr(self.potential)};\n"
                f"for (int n=3; n<={order}; n++) {{\n"
                "    potentialJet=alongFlow(potentialJet)-(number(3*n-7)/2)*radialSpeed*potentialJet;\n"
                f"    inertiaConditions[n]={expr(2*sum(self.masses))}*potentialJet;\n"
                "}\n")


def build_flow(symbolic_masses=False):
    names = "x1 y1 x2 y2 u1 v1 u2 v2 u3 v3 r12 r13 r14 r23 r24"
    if symbolic_masses:
        names += " m1 m2 m3 m4"
    phase, *variables = ring(names, QQ)
    zero, one = phase.zero, phase.one
    masses = tuple(variables[15:]) if symbolic_masses else (one,) * 4
    positions = (tuple(variables[:2]), tuple(variables[2:4]), (one, zero), (zero, zero))
    velocities = tuple(tuple(variables[i:i+2]) for i in range(4, 10, 2)) + ((zero, zero),)
    radial, spin = velocities[2]
    reciprocals = (*variables[10:15], one)
    forces = [[zero, zero] for _ in positions]
    constraints, squares, reciprocal_rates = [], [], []
    inertia = first = kinetic = potential = angular = zero
    for (i, j), r in zip(PAIRS, reciprocals, strict=True):
        x, y = (a-b for a, b in zip(positions[i], positions[j], strict=True))
        u, v = (a-b for a, b in zip(velocities[i], velocities[j], strict=True))
        for axis, coordinate in enumerate((x, y)):
            force = r**3*coordinate
            forces[i][axis] = forces[i][axis] - masses[j]*force
            forces[j][axis] = forces[j][axis] + masses[i]*force
        weight = masses[i]*masses[j]
        square = x*x+y*y
        radial_product = x*u+y*v
        inertia = inertia + weight*square
        first = first + 2*weight*radial_product
        kinetic = kinetic + weight*(u*u+v*v)
        potential = potential + weight*r
        angular = angular + weight*(x*v-y*u)
        squares.append(square)
        constraints.append(r*r*square-1)
        reciprocal_rates.append(radial*r-r**3*radial_product)

    position_rates = tuple(value for (x, y), (u, v) in zip(positions[:2], velocities[:2], strict=True)
                           for value in (u-radial*x+spin*y, v-radial*y-spin*x))
    velocity_rates = tuple(value for (ax, ay), (u, v) in zip(forces[:3], velocities[:3], strict=True)
                           for value in (ax-forces[3][0]+radial*u/2+spin*v,
                                         ay-forces[3][1]+radial*v/2-spin*u))
    rates = position_rates + velocity_rates + tuple(reciprocal_rates[:-1]) + (zero,)*(len(variables)-15)
    gram = tuple(tuple(x*a+y*b for a, b in positions[:3]) for x, y in positions[:3])
    noncollinear, asymmetries = asymmetric_shape_conditions(gram)
    curvature = forces[2][0]-forces[3][0]+spin**2
    return NormalizedFlow(phase, rates, masses, tuple(constraints[:-1]), tuple(squares), inertia, first,
                          2*(kinetic-sum(masses)*potential), potential, inertia*kinetic-angular**2,
                          radial, curvature, noncollinear, asymmetries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", type=Path, help="Write equal-mass equations in the unit-distance chart")
    parser.add_argument("--order", type=int, default=7, help="Last inertia derivative in the export")
    args = parser.parse_args()
    if args.order < 2:
        parser.error("The inertia derivative order must be at least two")
    build_flow(symbolic_masses=True).verify()
    print("Verified the normalized flow identities with symbolic masses")
    if args.singular:
        args.singular.write_text(build_flow().singular_input(args.order))
        print(f"Saved {args.singular}")


if __name__ == "__main__":
    main()
