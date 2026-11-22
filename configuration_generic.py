"""Continue a fixed exact witness to general four body shapes and masses.

The determinant is specified by fixed columns of a homogeneous matrix.
Its exceptional analytic zero set is retained, rather than discarded.
"""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp

from configuration_pilot import VARIABLES, geometry
from macaulay_certificate import verify_saved
from rectangle_pilot import require
from square_pilot import inertia_derivatives
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


def build_certificate(input_path):
    data = json.loads(input_path.read_text())
    require(data["status"] == "excluded", "A complete exact base exclusion is required")
    verify_saved(data["algebraic_certificate"])
    masses, points, positions, _ = geometry(data["masses"], data["input_positions"])
    # This chart fixes translation, rotation and scale. Its fourth point is
    # free, so the continuation is not restricted to parallelograms.
    require(points[3] == sp.zeros(2, 1) and points[2] == sp.Matrix([1, 0]) and points[1][1] > 0,
            "The base must belong to the specified normalized shape chart")
    full_variables = sp.symbols("v0:6", real=True)
    full = [sp.Matrix(full_variables[2*i:2*i+2]) for i in range(3)]
    full.append(-sum((mass * value for mass, value in zip(masses[:3], full)), sp.zeros(2, 1)) / masses[3])
    direct, _ = inertia_derivatives(masses, positions, full)
    linear = sp.linear_eq_to_matrix([direct[0], direct[2]], full_variables)[0]
    saved = data["velocity_reduction"]
    require(linear == sp.Matrix([[sp.Rational(value) for value in row]
                                 for row in saved["linear_constraint_matrix"]]),
            "The analytic constraints do not specialize to the saved base")
    pivots, free = saved["pivot_columns"], saved["free_columns"]
    block = linear[:, pivots]
    determinant = block.det()
    require(determinant == sp.Rational(saved["pivot_determinant"]) != 0,
            "The analytic velocity pivot does not reproduce the base")
    raw = sp.zeros(6, 4)
    pivot_rows = -block.adjugate() * linear[:, free]
    for column in range(4):
        raw[free[column], column] = determinant
        for row, index in enumerate(pivots):
            raw[index, column] = pivot_rows[row, column]
    kernel = raw * sp.diag(*map(sp.Rational, saved["fixed_kernel_column_multipliers"]))
    require(kernel == sp.Matrix([[sp.Rational(value) for value in row] for row in saved["kernel_matrix"]]),
            "The analytic kernel does not reproduce the certified base")
    substitutions = dict(zip(full_variables, kernel * sp.Matrix(VARIABLES)))
    velocities = [value.subs(substitutions) for value in full]
    derivatives = inertia_derivatives_from_taylor(
        masses, position_taylor_coefficients(masses, positions, velocities, data["derivatives_checked_through"]))
    for multiplier, record in zip(data["fixed_derivative_multipliers"], data["algebraic_certificate"]["generators"]):
        actual = sp.Poly(sp.Rational(multiplier) * derivatives[record["inertia_derivative_order"] - 1], *VARIABLES)
        expected = sp.Poly.from_dict({tuple(term["powers"]): sp.Integer(term["coefficient"])
                                     for term in record["terms"]}, VARIABLES)
        require(actual == expected, "The continued generator does not match the exact base matrix")
    a, b, c, d = sp.symbols("a b c d")
    formal = sp.Matrix([[a, b], [c, d]])
    require(formal * formal.adjugate() == formal.det() * sp.eye(2),
            "The division free analytic kernel identity failed")
    proof = data["algebraic_certificate"]
    equal_base = len(set(masses)) == 1
    return {
        "schema": 1,
        "scope": "An open dense subset of the joint positive mass and collision free planar shape chart",
        "shape_chart": "P4=(0,0), P3=(1,0), P2=(s,t), P1=(r,v), with t>0 and all points distinct",
        "mass_chart": "All four masses positive",
        "centered_velocity_dimension": 6, "reduced_velocity_dimension": 4,
        "derivatives_checked_through": data["derivatives_checked_through"],
        "generic_joint_shape_mass_exclusion_proved": True,
        "generic_equal_mass_shape_exclusion_proved": equal_base,
        "all_configurations_proved": False,
        "every_fixed_unequal_mass_vector_proved": False,
        "criterion": "Phi=M*Delta is nonzero, with M the fixed velocity pivot and Delta the fixed homogeneous matrix minor",
        "exceptional_set": "Phi=0; its full classification remains uncomputed",
        "base_certificate": {"path": input_path.name, "sha256": hashlib.sha256(input_path.read_bytes()).hexdigest()},
        "base_masses": data["masses"], "base_positions": data["input_positions"],
        "velocity_basis_definition": {
            "first_row": "L[0,2*i+axis]=2*m_i*(P_i-P4)[axis] for i=1,2,3",
            "third_row": "L[1,2*i+axis]=2*m_i*(acceleration_i-acceleration4)[axis] for i=1,2,3",
            "pivot_columns": pivots, "free_columns": free,
            "pivot_determinant": "M=det(A), where A consists of the fixed two pivot columns of L",
            "pivot_block": "-adj(A)*B", "free_block": "M*identity(4)",
            "fixed_column_multipliers": saved["fixed_kernel_column_multipliers"],
        },
        "fixed_derivative_multipliers": data["fixed_derivative_multipliers"],
        "minor_definition": {"matrix_degree": proof["homogeneous_matrix_degree"],
                             "rows": proof["matrix_shape"][0], "columns": proof["pivot_columns"],
                             "row_order": proof["row_order"], "column_order": proof["column_order"]},
        "base_nonzero_witness": {"velocity_pivot": str(determinant), "prime": proof["modular_prime"],
                                 "integer_minor_determinant_mod_prime": proof["minor_determinant_mod_prime"]},
        "analytic_argument": [
            "The chart is connected: the shape domain removes only the collision subsets of real codimension two from t>0",
            "Centering, positive distance inverse powers, the cleared velocity kernel, and fixed homogeneous coefficients are real analytic",
            "No division by the parameter dependent velocity pivot is used to define the continued matrix",
            "The fixed pivot and the fixed selected matrix minor are nonzero at the exact base point",
            "Their product is not identically zero, so its nonzero set is open and dense",
            "At every nonzero point the kernel spans all velocities satisfying the first and third inertia constraints",
            "Full homogeneous row rank excludes every common projective zero, hence every centered real velocity",
        ] + (["The same nonzero base belongs to the equal mass slice, proving the open dense conclusion separately on that connected slice"]
             if equal_base else []),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, default=Path("configuration_pilot_certificate.json"))
    parser.add_argument("--output", type=Path, default=Path("configuration_generic_certificate.json"))
    args = parser.parse_args()
    certificate = build_certificate(args.base)
    args.output.write_text(json.dumps(certificate, indent=2) + "\n")
    print(f"PASS  General shape analytic continuation through derivative {certificate['derivatives_checked_through']}")
    print(f"Saved {args.output}")


if __name__ == "__main__":
    main()
