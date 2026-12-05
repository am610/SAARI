"""Export the planar Newtonian flow with the reference pair at unit distance.

The optional Singular file builds inertia conditions at a requested order.
It includes conditions for largest separation and largest absolute
squared-distance rate on a compact invariant orbit closure. The
weighted option selects a noncollinear, asymmetric state.
"""

import argparse
from dataclasses import dataclass
from pathlib import Path

from sympy import Matrix, Rational
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from configuration_pilot import BASE_POINTS
from gram_flow import PAIRS, asymmetric_shape_conditions, asymmetric_weight_factors
from rectangle_pilot import require
from taylor_dynamics import position_taylor_coefficients


RATE_WEIGHT_PARAMETER = Rational(103, 2**20)


@dataclass(frozen=True)
class NormalizedFlow:
    ring: object
    rates: tuple
    masses: tuple
    reciprocal_constraints: tuple
    pair_squares: tuple
    pair_radial_products: tuple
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

    @property
    def pair_rate_acceleration(self):
        """Half the second derivative of the reference squared distance, scaled by its length."""
        return self.diameter_curvature + self.radial_speed**2

    @property
    def pair_rate_jerk(self):
        """Half the third derivative of the reference squared distance, scaled by length to 5/2."""
        acceleration = self.pair_rate_acceleration
        return self.derivative(acceleration) - self.radial_speed*acceleration

    def pair_rate_derivatives(self):
        """Return the normalized square accelerations and jerks for all pairs."""
        accelerations = tuple(self.derivative(rate) + self.radial_speed*rate/2
                              for rate in self.pair_radial_products)
        jerks = tuple(self.derivative(value) - self.radial_speed*value for value in accelerations)
        return accelerations, jerks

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
        for square, product in zip(self.pair_squares, self.pair_radial_products, strict=True):
            require(self.derivative(square) + 2*radial*square == 2*product,
                    "A normalized squared-distance rate is incorrect")
        accelerations, _ = self.pair_rate_derivatives()
        weights = tuple(self.masses[i]*self.masses[j] for i, j in PAIRS)
        require(self.derivative(self.first) + radial*self.first/2
                == 2*sum(weight*acceleration for weight, acceleration in zip(weights, accelerations, strict=True)),
                "The acceleration sum for the tied-pair inertia test is incorrect")
        reciprocals = (*self.ring.gens[10:15], self.ring.one)
        potential_rate = self.derivative(self.potential) - radial*self.potential
        potential_acceleration = self.derivative(potential_rate) - 5*radial*potential_rate/2
        require(potential_acceleration == sum(
            weight*(3*r**5*rate**2-r**3*acceleration) for weight, r, rate, acceleration
            in zip(weights, reciprocals, self.pair_radial_products, accelerations, strict=True)),
            "The acceleration sum for the tied-pair potential test is incorrect")

    def singular_input(self, order, weighted=False):
        def expr(value):
            return str(value).replace("**", "^")

        def expressions(values):
            return ",\n".join(map(expr, values))

        names = ",".join(map(str, self.ring.gens))
        if weighted:
            x, y, a, b = self.ring.gens[:4]
            gram = ((x*x+y*y, x*a+y*b, x),
                    (x*a+y*b, a*a+b*b, a),
                    (x, a, self.ring.one))
            factors = asymmetric_weight_factors(gram)
            inverse_factors = ",".join(f"iw{i+1}" for i in range(len(factors)))
            names += ","+inverse_factors
        reciprocals = self.ring.gens[10:15]
        rate_slack = (self.radial_speed + sign*rate
                      for rate in self.pair_radial_products[:-1] for sign in (-1, 1))
        pair_accelerations, pair_jerks = self.pair_rate_derivatives()
        script = (f"ring phase = 0,({names}),dp;\n"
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
                f"poly pairRateAcceleration = {expr(self.pair_rate_acceleration)};\n"
                f"poly pairRateJerk = {expr(self.pair_rate_jerk)};\n"
                f"list pairRateSlack = {expressions(rate_slack)};\n"
                f"list pairRates = {expressions(self.pair_radial_products)};\n"
                f"list pairSquareAccelerations = {expressions(pair_accelerations)};\n"
                f"list pairSquareJerks = {expressions(pair_jerks)};\n"
                "// At the largest absolute squared-distance rate, choose its positive sign.\n"
                "// Impose radialSpeed > 0, pairRateAcceleration = 0,\n"
                "// pairRateSlack >= 0 entrywise, and pairRateJerk <= 0.\n"
                "// For each tied pair P = +/- radialSpeed, impose zero square acceleration\n"
                "// and P times its square jerk <= 0. At most four pairs can tie.\n"
                "proc alongFlow(poly value) {\n"
                "    poly rate=0;\n"
                "    for (int i=1; i<=size(flowRates); i++) { rate=rate+diff(value,var(i))*flowRates[i]; }\n"
                "    return(rate);\n"
                "}\n"
                f"ideal inertiaConditions = {expr(self.first)},\n{expr(self.second)};\n"
                f"poly potentialJet = {expr(self.potential)};\n"
                f"for (int n=3; n<={order}; n++) {{\n"
                "    potentialJet=alongFlow(potentialJet)-(number(3*n-7)/2)*radialSpeed*potentialJet;\n"
                f"    inertiaConditions[n]={expr(2*sum(self.masses))}*potentialJet;\n"
                "}\n")
        if weighted:
            epsilon = f"number({RATE_WEIGHT_PARAMETER.p})/{RATE_WEIGHT_PARAMETER.q}"
            script += (
                f"list weightFactors = {expressions(factors)};\n"
                f"list inverseWeightFactors = {inverse_factors};\n"
                "ideal weightEquations;\n"
                "poly inverseSum=0;\n"
                "int k;\n"
                "for (k=1; k<=size(weightFactors); k++) {\n"
                "    weightEquations[k]=inverseWeightFactors[k]*weightFactors[k]-1;\n"
                "    flowRates[size(flowRates)+1]=-inverseWeightFactors[k]^2*alongFlow(weightFactors[k]);\n"
                "    inverseSum=inverseSum+inverseWeightFactors[k];\n"
                "}\n"
                f"poly weightDenominator=1+({epsilon})*scaledInertia^2*inverseSum;\n"
                "poly weightDenominatorRate=alongFlow(weightDenominator);\n"
                "list weightedRateStationarity;\n"
                "for (k=1; k<=size(pairRates); k++) {\n"
                "    weightedRateStationarity[k]=weightDenominator*pairSquareAccelerations[k]"
                "-pairRates[k]*weightDenominatorRate;\n"
                "}\n"
                "// Impose weightEquations=0, radialSpeed>0 and pairRateSlack>=0 entrywise.\n"
                "// For every pair tied in absolute rate, including the reference pair,\n"
                "// impose weightedRateStationarity[k]=0 and\n"
                "// pairRates[k]*alongFlow(weightedRateStationarity[k])<=0.\n"
            )
        return script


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
    constraints, squares, radial_products, reciprocal_rates = [], [], [], []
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
        radial_products.append(radial_product)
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
    return NormalizedFlow(phase, rates, masses, tuple(constraints[:-1]), tuple(squares),
                          tuple(radial_products), inertia, first, 2*(kinetic-sum(masses)*potential),
                          potential, inertia*kinetic-angular**2, radial, curvature,
                          noncollinear, asymmetries)


def verify_pair_rates_with_taylor(flow):
    """Compare the rate conditions to exact Cartesian data at physical length four."""
    positions = tuple(map(Matrix, BASE_POINTS))
    velocities = tuple(map(Matrix, ((1, -1), (2, 0), (3, 1), (0, 0))))
    masses = (2, 3, 5, 7)
    reciprocals = tuple(1/(positions[i]-positions[j]).norm() for i, j in PAIRS[:-1])
    coordinates = tuple(value for body in positions[:2]+velocities[:3] for value in body)
    values = (*coordinates, *reciprocals, *masses)
    root_length = 2
    length = root_length**2
    quarter_turn = Matrix(((0, -1), (1, 0)))
    physical_positions = [length*quarter_turn*q for q in positions]
    physical_velocities = [quarter_turn*v/root_length for v in velocities]
    series = position_taylor_coefficients(masses, physical_positions, physical_velocities, 3)
    accelerations, jerks = flow.pair_rate_derivatives()
    require((accelerations[-1], jerks[-1]) == (flow.pair_rate_acceleration, flow.pair_rate_jerk),
            "The reference and all-pair derivative recurrences disagree")
    for (i, j), product, acceleration, jerk in zip(
            PAIRS, flow.pair_radial_products, accelerations, jerks, strict=True):
        offset, speed, quadratic, cubic = (series[i][n]-series[j][n] for n in range(4))
        require(product(*values) == offset.dot(speed)/root_length,
                "A pair rate does not match the independent Cartesian Taylor series")
        require(acceleration(*values) == length*(speed.dot(speed)+2*offset.dot(quadratic)),
                "A squared-distance acceleration does not match the Cartesian Taylor series")
        require(jerk(*values) == 6*root_length**5*(offset.dot(cubic)+speed.dot(quadratic)),
                "A squared-distance jerk does not match the Cartesian Taylor series")


def verify_surface_degree_bound(flow):
    """Check the phase degrees and explicit Bézout arithmetic for the order-59 bounds.

    This check verifies the exact polynomial degrees `(4, 4, 4, 4, 4, 4, 5, 2, 2, 5)`
    of the ten initial normalized equations, degree `5` of the polynomial vector field,
    degree `4` of the physical squared-distance map `U^2 s_{ij}`, and the resulting
    closed-form Bézout degree ceilings (`16 * 4^6 * 5^2 * 2^2 * 229^3 = 78702110310400`
    and `4 * D * (D + 4) = 96781596364303233115750400`) used in the manuscript's
    orbit-surface and unequal-mass curve degree bounds (no external Gröbner elimination is invoked here).
    """
    def phase_degree(value):
        return max((sum(powers[:15]) for powers in value.monoms()), default=0)

    require(max(map(phase_degree, flow.rates)) == 5, "Normalized vector field degree")
    kinetic = flow.second/2+sum(flow.masses)*flow.potential
    angular_squared = flow.inertia*kinetic-flow.shape_defect
    invariants = (flow.inertia*flow.potential**2, flow.potential*angular_squared)
    first_potential_jet = flow.derivative(flow.potential)-flow.radial_speed*flow.potential
    initial_equations = (*flow.reciprocal_constraints, *invariants, flow.first, flow.second, first_potential_jet)
    require(tuple(map(phase_degree, initial_equations)) == (4, 4, 4, 4, 4, 4, 5, 2, 2, 5),
            "Normalized low-order equation degrees")
    require(max(map(phase_degree, (flow.potential**2*square for square in flow.pair_squares))) == 4,
            "Physical squared-distance map degree")
    potential_jet_degree = phase_degree(flow.potential)+57*(max(map(phase_degree, flow.rates))-1)
    phase_surface_degree = 4**6*5**2*2**2*potential_jet_degree**3
    require(potential_jet_degree == 229 and 16*phase_surface_degree == 78702110310400,
            "Explicit surface degree ceiling")
    curve_degree = 4*phase_surface_degree*(phase_surface_degree+4)
    require(curve_degree == 96781596364303233115750400 and curve_degree > 4*phase_surface_degree*potential_jet_degree,
            "Explicit unequal-mass curve degree ceiling")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", type=Path, help="Write equal-mass equations in the unit-distance chart")
    parser.add_argument("--order", type=int, default=7, help="Last inertia derivative in the export")
    parser.add_argument("--weighted-rate", action="store_true", help="Include the asymmetric weighted-rate selection")
    args = parser.parse_args()
    if args.order < 2:
        parser.error("The inertia derivative order must be at least two")
    if args.weighted_rate and not args.singular:
        parser.error("--weighted-rate requires --singular")
    symbolic_flow = build_flow(symbolic_masses=True)
    symbolic_flow.verify()
    verify_pair_rates_with_taylor(symbolic_flow)
    verify_surface_degree_bound(symbolic_flow)
    print("Verified the normalized flow identities with symbolic masses")
    print("Verified the squared-distance rate conditions against exact Cartesian Taylor data")
    print("Verified the phase degrees used for the order-59 surface and curve bounds")
    if args.singular:
        args.singular.write_text(build_flow().singular_input(args.order, weighted=args.weighted_rate))
        print(f"Saved {args.singular}")


if __name__ == "__main__":
    main()
