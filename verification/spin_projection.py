"""Project the order-seven inertia conditions to three shape velocity variables.

Rebuild exact polynomial witnesses at three noncentral geometries. The
mathematical proof of the positive spin coefficient applies at every
noncentral shape. The executable rank certificates concern the fixed inputs.
"""

import argparse
from itertools import combinations
import json
from pathlib import Path

import sympy as sp

from configuration_pilot import VARIABLES, geometry, velocity_reduction
from gram_flow import reproduce_witness
from macaulay_certificate import certify_with_primes, verify_saved
from rectangle_pilot import require
from square_pilot import inertia_derivatives


SHAPE = sp.symbols("a b c", real=True)
OMEGA = sp.Symbol("omega", real=True)
PLANAR_ROTATION = sp.Matrix([[0, -1], [1, 0]])
CASES = ("configuration_pilot_certificate.json", "configuration_circle_certificate.json",
         "configuration_unequal_certificate.json")


def spin_basis(masses, positions, velocities):
    """Give three mass-orthogonal shape directions and the rigid spin direction."""
    kernel = sp.linear_eq_to_matrix([value for velocity in velocities for value in velocity], VARIABLES)[0]
    rotation = sp.Matrix([value for point in positions for value in PLANAR_ROTATION*point])
    mass_matrix = sp.diag(*(mass for mass in masses for _ in range(2)))
    rotation_row = rotation.T * mass_matrix * kernel
    shape = rotation_row.nullspace()
    spin = kernel.gauss_jordan_solve(rotation)[0]
    require(len(shape) == 3 and kernel*spin == rotation and rotation_row*spin != sp.zeros(1, 1),
            "The rotation and shape velocities must span the complete kernel")
    transform = sp.Matrix.hstack(*shape, spin)
    velocities = kernel * transform * sp.Matrix((*SHAPE, OMEGA))
    return transform, tuple(velocities[2*i:2*i+2, 0] for i in range(4))


def fixed_geometry_forms(source, transform):
    polynomials = {}
    for scale, record in zip(source["fixed_derivative_multipliers"], source["algebraic_certificate"]["generators"],
                             strict=True):
        polynomials[record["inertia_derivative_order"]] = sp.Poly.from_dict(
            {tuple(term["powers"]): sp.Rational(term["coefficient"])/sp.Rational(scale)
             for term in record["terms"]}, VARIABLES, domain=sp.QQ)
    second = polynomials[2]
    energy_ratio = 1 - second.as_expr()/second.coeff_monomial(1)
    substitution = dict(zip(VARIABLES, transform*sp.Matrix((*SHAPE, OMEGA)), strict=True))
    forms = {}
    for order in range(4, 8):
        terms = []
        for powers, scalar in polynomials[order].terms():
            difference = order - 2 - sum(powers)
            require(difference >= 0 and difference % 2 == 0, "Unexpected parity or inertia degree")
            monomial = sp.prod(value**power for value, power in zip(VARIABLES, powers, strict=True))
            terms.append(scalar*monomial*energy_ratio**(difference//2)/2)
        homogeneous = sp.Poly(sum(terms), *VARIABLES, domain=sp.QQ)
        forms[order] = sp.Poly(homogeneous.as_expr().subs(substitution, simultaneous=True), OMEGA,
                               domain=sp.QQ.poly_ring(*SHAPE))
    return forms


def projected_generators(quadratic, constraints):
    """Eliminate spin from a quadratic and homogeneous forms (form, degree, label)."""
    leading, middle, constant = quadratic.all_coeffs()
    require(sp.sympify(leading).is_positive is True, "The noncentral spin coefficient must be positive")
    linear = []
    for form, degree, label in constraints:
        remainder = form.rem(quadratic)
        linear.append((degree, label, remainder.coeff_monomial(OMEGA), remainder.coeff_monomial(1)))
    equations = [(max(left, right), i+j-1, p_i*q_j - p_j*q_i)
                 for (i, left, p_i, q_i), (j, right, p_j, q_j) in combinations(linear, 2)]
    equations += [(label, 2*degree, leading*q*q - middle*p*q + constant*p*p)
                  for degree, label, p, q in linear]
    generators = []
    for order, degree, expression in equations:
        polynomial = sp.Poly(expression, *SHAPE, domain=sp.QQ)
        require(all(sum(powers) == degree for powers, _ in polynomial.terms()),
                "A spin-eliminated equation is not homogeneous")
        # The matrix restores the last shape coordinate as the homogenizer.
        chart = sp.Poly(polynomial.as_expr().subs(SHAPE[-1], 1), *SHAPE[:-1], domain=sp.QQ)
        generators.append((chart.clear_denoms()[1].primitive()[1], degree, order))
    return generators


def projected_equations(forms):
    """Eliminate spin from inertia orders five through seven."""
    return projected_generators(forms[4], [(forms[order], order-2, order) for order in range(5, 8)])


def certify(path):
    reproduce_witness(path)
    source = json.loads(path.read_text())
    masses, _, positions, radii = geometry(source["masses"], source["input_positions"])
    saved = source["velocity_reduction"]
    velocities, _, basis = velocity_reduction(masses, positions, saved["pivot_columns"])
    require(basis["kernel_matrix"] == saved["kernel_matrix"], "The exact base kernel did not replay")
    transform, reduced_velocities = spin_basis(masses, positions, velocities)
    forms = fixed_geometry_forms(source, transform)

    zero_velocities = [sp.zeros(2, 1)] * 4
    _, acceleration = inertia_derivatives(masses, positions, zero_velocities)
    inertia = sum(mass*point.dot(point) for mass, point in zip(masses, positions, strict=True))
    potential = sum(masses[i]*masses[j]/radius for (i, j), radius in
                    zip(combinations(range(4), 2), radii, strict=True))
    tangent_acceleration = [a + (potential/inertia)*q for a, q in zip(acceleration, positions, strict=True)]
    expected_leading = (inertia/potential)*sum(mass*a.dot(a) for mass, a in
                                                zip(masses, tangent_acceleration, strict=True))
    expected_middle = 2*sum(mass*velocity.subs(OMEGA, 0).dot(PLANAR_ROTATION*a)
                            for mass, velocity, a in zip(masses, reduced_velocities, acceleration, strict=True))
    require(forms[4].coeff_monomial(OMEGA**2) == expected_leading > 0
            and sp.expand(forms[4].coeff_monomial(OMEGA) - expected_middle) == 0,
            "The invariant spin coefficients failed exact specialization")

    generators = projected_equations(forms)
    witness, trials = certify_with_primes(generators, SHAPE[:-1], degree=12)
    require(witness["status"] == "excluded", f"The projected rank witness failed on {path.name}")
    verify_saved(witness)
    witness["homogenizing_variable"] = str(SHAPE[-1])
    return {"source": path.name, "masses": source["masses"], "positions": source["input_positions"],
            "spin_coefficient": str(expected_leading),
            "basis_change": [[str(value) for value in row] for row in transform.tolist()],
            "orders_in_projection_equations": [[5, 6], [5, 7], [6, 7], [4, 5], [4, 6], [4, 7]],
            "algebraic_certificate": witness, "modular_trials": trials}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("spin_projection_certificate.json"))
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    records = []
    for name in CASES:
        records.append(certify(root / name))
        print(f"Verified the order-seven spin projection at {name}", flush=True)
    args.output.write_text(json.dumps({"schema": 1, "fixed_geometry_cases": records}, indent=2) + "\n")
    print(f"Saved {args.output}")


if __name__ == "__main__":
    main()
