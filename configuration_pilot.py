"""Exact four body exclusions with arbitrary positive rational masses.

All six centered planar velocity components are retained before imposing
the first and third inertia derivatives. This pilot uses rational distances.
"""

import argparse
from itertools import combinations
import json
from pathlib import Path
from time import perf_counter

import sympy as sp

from macaulay_certificate import certify_with_primes, verify_saved
from rectangle_pilot import require, verify_potential_identity
from square_pilot import check_zero, inertia_derivatives
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


VARIABLES = sp.symbols("z0:4", real=True)
BASE_POINTS = ((sp.Rational(9, 7), sp.Rational(15, 28)),
               (sp.Rational(2, 7), sp.Rational(15, 28)), (1, 0), (0, 0))
CIRCLE_POINTS = ((1, 0), (sp.Rational(-7, 25), sp.Rational(24, 25)),
                 (sp.Rational(-119, 169), sp.Rational(120, 169)),
                 (sp.Rational(-161, 289), sp.Rational(240, 289)))


def geometry(masses, points):
    masses = tuple(map(sp.Rational, masses))
    points = tuple(sp.Matrix([sp.Rational(value) for value in point]) for point in points)
    if len(masses) != 4 or len(points) != 4 or any(mass <= 0 for mass in masses):
        raise ValueError("Four positive rational masses and four planar points are required")
    if any(point.shape != (2, 1) for point in points):
        raise ValueError("Positions must be planar")
    radii = [(points[i] - points[j]).norm() for i, j in combinations(range(4), 2)]
    if any(radius == 0 for radius in radii):
        raise ValueError("Initial collisions are excluded")
    if not all(radius.is_Rational for radius in radii):
        raise ValueError("This pilot requires rational pair distances")
    center = sum((mass * point for mass, point in zip(masses, points)), sp.zeros(2, 1)) / sum(masses)
    return masses, points, tuple(point - center for point in points), radii


def cleared_kernel(linear, pivot_columns=None):
    """Construct a division free kernel, then use fixed rational column scales."""
    if pivot_columns is None:
        pivot_columns = next((columns for columns in combinations(range(6), 2)
                              if linear[:, columns].det() != 0), None)
    if pivot_columns is None:
        raise ValueError("Dependent linear constraints require a separate central configuration case")
    pivot_columns = tuple(pivot_columns)
    free_columns = tuple(column for column in range(6) if column not in pivot_columns)
    block = linear[:, pivot_columns]
    determinant = block.det()
    if determinant == 0:
        raise ValueError("The selected velocity pivot is singular")
    raw = sp.zeros(6, 4)
    pivot_rows = -block.adjugate() * linear[:, free_columns]
    for column in range(4):
        raw[free_columns[column], column] = determinant
        for row, index in enumerate(pivot_columns):
            raw[index, column] = pivot_rows[row, column]
    multipliers = []
    for column in range(4):
        values = list(raw[:, column])
        denominator = sp.ilcm(*[value.q for value in values])
        content = sp.igcd(*[int(value * denominator) for value in values])
        multiplier = sp.Rational(denominator, content)
        if next(value for value in values if value) < 0:
            multiplier = -multiplier
        multipliers.append(multiplier)
    kernel = raw * sp.diag(*multipliers)
    require(linear * kernel == sp.zeros(2, 4) and kernel.rank() == 4,
            "The complete four dimensional velocity kernel does not verify")
    return kernel, {
        "pivot_columns": list(pivot_columns), "free_columns": list(free_columns),
        "pivot_determinant": str(determinant),
        "fixed_kernel_column_multipliers": [str(value) for value in multipliers],
        "kernel_matrix": [[str(value) for value in row] for row in kernel.tolist()],
    }


def velocity_reduction(masses, positions, pivot_columns=None):
    full_variables = sp.symbols("v0:6", real=True)
    full = [sp.Matrix(full_variables[2*i:2*i+2]) for i in range(3)]
    full.append(-sum((mass * value for mass, value in zip(masses[:3], full)),
                     sp.zeros(2, 1)) / masses[3])
    direct, accelerations = inertia_derivatives(masses, positions, full)
    linear = sp.linear_eq_to_matrix([direct[0], direct[2]], full_variables)[0]
    expected = sp.Matrix([[2 * masses[i] * (positions[i][axis] - positions[3][axis])
                           for i in range(3) for axis in range(2)],
                          [2 * masses[i] * (accelerations[i][axis] - accelerations[3][axis])
                           for i in range(3) for axis in range(2)]])
    require(linear == expected, "The independent force formula for the linear constraints disagrees")
    kernel, record = cleared_kernel(linear, pivot_columns)
    substitution = dict(zip(full_variables, kernel * sp.Matrix(VARIABLES)))
    velocities = tuple(value.subs(substitution) for value in full)
    record.update({"linear_constraint_matrix": [[str(value) for value in row] for row in linear.tolist()],
                   "full_centered_velocity_dimension": 6, "linear_kernel_dimension": 4,
                   "free_velocity_variables": [str(value) for value in VARIABLES]})
    return velocities, tuple(value.subs(substitution) for value in direct), record


def calculate(masses=(1, 1, 1, 1), points=BASE_POINTS, order=7, matrix_degree=12, prime=101):
    if order < 6 or order > 10:
        raise ValueError("Use derivative orders six through ten")
    masses, points, positions, radii = geometry(masses, points)
    velocities, pair_derivatives, reduction = velocity_reduction(masses, positions)
    coefficients = position_taylor_coefficients(masses, positions, velocities, order)
    derivatives = inertia_derivatives_from_taylor(masses, coefficients)
    for first, second in zip(pair_derivatives, derivatives):
        check_zero(first - second, "Independent general configuration derivatives")
    verify_potential_identity(masses, coefficients, derivatives)
    check_zero(derivatives[0], "First derivative after the complete velocity reduction")
    check_zero(derivatives[2], "Third derivative after the complete velocity reduction")
    generators, multipliers = [], []
    for n in (2,) + tuple(range(4, order + 1)):
        polynomial = sp.Poly(derivatives[n - 1], *VARIABLES, domain=sp.QQ)
        denominator, integral = polynomial.clear_denoms()
        content, primitive = integral.primitive()
        multiplier = denominator / content if content else sp.S.One
        check_zero(primitive.as_expr() - multiplier * derivatives[n - 1], "Fixed polynomial normalization")
        generators.append((primitive, 2 if n == 2 else n - 2, n))
        multipliers.append(str(multiplier))
    algebraic, trials = certify_with_primes(generators, VARIABLES, matrix_degree, (prime, 103, 107))
    if algebraic["status"] == "excluded":
        verify_saved(algebraic)
    return {"schema": 1, "scope": "This fixed mass vector and geometry, every centered real planar velocity",
            "masses": [str(value) for value in masses],
            "input_positions": [[str(value) for value in point] for point in points],
            "centered_positions": [[str(value) for value in point] for point in positions],
            "pair_distances": [str(value) for value in radii], "velocity_reduction": reduction,
            "fixed_derivative_multipliers": multipliers, "derivatives_checked_through": order,
            "status": algebraic["status"], "algebraic_certificate": algebraic, "modular_trials": trials,
            "all_configurations_proved": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--geometry", choices=("skew", "circle"), default="skew")
    parser.add_argument("--masses", nargs=4, default=["1"] * 4)
    parser.add_argument("--order", type=int, default=7)
    parser.add_argument("--matrix-degree", type=int, default=12)
    parser.add_argument("--prime", type=int, default=101)
    parser.add_argument("--output", type=Path, default=Path("configuration_pilot_certificate.json"))
    args = parser.parse_args()
    started = perf_counter()
    certificate = calculate(args.masses, BASE_POINTS if args.geometry == "skew" else CIRCLE_POINTS,
                            args.order, args.matrix_degree, args.prime)
    args.output.write_text(json.dumps(certificate, indent=2) + "\n")
    matrix = certificate["algebraic_certificate"]
    print(f"{certificate['status']} through derivative {args.order}; rank {matrix['rank_mod_prime']} of {matrix['matrix_shape'][0]}")
    print(f"Saved {args.output}")
    print(f"Elapsed: {perf_counter() - started:.2f} seconds")
    if certificate["status"] != "excluded":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
