"""Exact centered parallelogram calculations with all six initial velocities.

Input half side vectors are (a,0) and (b,c), with a,c positive. The geometry
is normalized by a. This first exact pilot requires rational pair distances.
"""

import argparse
import json
from pathlib import Path
from time import perf_counter

import sympy as sp

from macaulay_certificate import certify, verify_saved
from rectangle_pilot import require, verify_potential_identity
from square_pilot import check_zero, inertia_derivatives
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


OMEGA, SIGMA, P, Q = sp.symbols("omega sigma p q", real=True)
VARIABLES = (OMEGA, SIGMA, P, Q)
SIGNS = ((1, 1), (-1, 1), (-1, -1), (1, -1))


def normalized_geometry(a, b, c):
    a, b, c = map(sp.Rational, (a, b, c))
    if a <= 0 or c <= 0:
        raise ValueError("The horizontal half side and height must be positive")
    U, V = sp.Matrix([1, 0]), sp.Matrix([b / a, c / a])
    if U.dot(V) == 0 and U.dot(U) == V.dot(V):
        raise ValueError("The square uses its separate rigid rotation benchmark")
    positions = [first * U + second * V for first, second in SIGNS]
    radii = [(positions[i] - positions[j]).norm() for i in range(4) for j in range(i + 1, 4)]
    if not all(radius.is_Rational for radius in radii):
        raise ValueError("This pilot requires rational pair distances")
    return U, V, positions, radii


def velocity_reduction(U, V, positions):
    a, b, c, d = sp.symbols("alpha_x alpha_y beta_x beta_y", real=True)
    full = [sp.Matrix([first * a + second * c + first * second * P,
                       first * b + second * d + first * second * Q]) for first, second in SIGNS]
    direct, _ = inertia_derivatives([1] * 4, positions, full)
    linear = sp.linear_eq_to_matrix([direct[0], direct[2]], (a, b, c, d))[0]
    require(linear.rank() == 2, "The initial linear constraints require a separate rank case")
    require(not any(value.has(P, Q) for value in (direct[0], direct[2])),
            "The alternating velocity modes must remain free")
    rotation = sp.Matrix([-U[1], U[0], -V[1], V[0]])
    cross_rows = linear.col_join(rotation.T)
    raw_tangent = sp.Matrix([(-1)**column * cross_rows[:, [j for j in range(4) if j != column]].det()
                             for column in range(4)])
    denominator = sp.ilcm(*[value.q for value in raw_tangent])
    integers = [int(value * denominator) for value in raw_tangent]
    content = sp.igcd(*integers)
    require(content != 0, "The canonical shape tangent vanished")
    multiplier = sp.Rational(denominator, content)
    tangent = raw_tangent * multiplier
    if next(value for value in tangent if value) < 0:
        tangent, multiplier = -tangent, -multiplier
    require(linear * rotation == linear * tangent == sp.zeros(2, 1), "The velocity basis violates the initial constraints")
    require(sp.Matrix.hstack(rotation, tangent).rank() == 2 and rotation.dot(tangent) == 0,
            "The two linear kernel vectors must be independent and orthogonal")
    substitution = dict(zip((a, b, c, d), OMEGA * rotation + SIGMA * tangent))
    velocities = [value.subs(substitution) for value in full]
    return velocities, tuple(value.subs(substitution) for value in direct), {
        "linear_constraint_matrix": [[str(value) for value in row] for row in linear.tolist()],
        "rotation_vector": [str(value) for value in rotation],
        "canonical_cofactor_tangent": [str(value) for value in raw_tangent],
        "fixed_tangent_multiplier": str(multiplier), "shape_tangent": [str(value) for value in tangent],
        "free_velocity_variables": [str(value) for value in VARIABLES],
        "full_centered_velocity_dimension": 6, "linear_kernel_dimension": 4,
    }


def calculate(a=28, b=8, c=15, order=8, matrix_degree=9, prime=101):
    if order < 6 or order > 10:
        raise ValueError("Use derivative orders six through ten")
    U, V, positions, radii = normalized_geometry(a, b, c)
    velocities, pair_derivatives, reduction = velocity_reduction(U, V, positions)
    coefficients = position_taylor_coefficients([1] * 4, positions, velocities, order)
    derivatives = inertia_derivatives_from_taylor([1] * 4, coefficients)
    for first, second in zip(pair_derivatives, derivatives):
        check_zero(first - second, "Independent parallelogram derivative calculations")
    verify_potential_identity([1] * 4, coefficients, derivatives)
    check_zero(derivatives[0], "First derivative after the complete linear reduction")
    check_zero(derivatives[2], "Third derivative after the complete linear reduction")
    generators, multipliers = [], []
    orders = (2,) + tuple(range(4, order + 1))
    for n in orders:
        polynomial = sp.Poly(derivatives[n - 1], *VARIABLES, domain=sp.QQ)
        denominator, integral = polynomial.clear_denoms()
        content, primitive = integral.primitive()
        multiplier = denominator / content if content else sp.S.One
        check_zero(primitive.as_expr() - multiplier * derivatives[n - 1], "Fixed polynomial normalization")
        generators.append((primitive, 2 if n == 2 else n - 2, n))
        multipliers.append(str(multiplier))
    algebraic = certify(generators, VARIABLES, matrix_degree, prime)
    if algebraic["status"] == "excluded":
        verify_saved(algebraic)
    side = sp.sqrt(V.dot(V))
    return {
        "schema": 1, "scope": "This fixed parallelogram geometry, arbitrary centered real planar velocities",
        "input_half_vectors": [[str(sp.Rational(a)), "0"], [str(sp.Rational(b)), str(sp.Rational(c))]],
        "normalizing_length": str(sp.Rational(a)),
        "normalized_half_vectors": [[str(value) for value in U], [str(value) for value in V]],
        "normalized_positions": [[str(value) for value in position] for position in positions],
        "normalized_pair_distances": [str(value) for value in radii],
        "short_to_long_side_ratio": str(min(1, side) / max(1, side)),
        "absolute_angle_cosine": str(abs(V[0]) / side),
        "velocity_reduction": reduction, "fixed_derivative_multipliers": multipliers,
        "derivatives_checked_through": order, "status": algebraic["status"],
        "algebraic_certificate": algebraic,
        "all_parallelograms_proved": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--half-vectors", nargs=3, default=["28", "8", "15"], metavar=("A", "B", "C"))
    parser.add_argument("--order", type=int, default=8)
    parser.add_argument("--matrix-degree", type=int, default=9)
    parser.add_argument("--prime", type=int, default=101)
    parser.add_argument("--output", type=Path, default=Path("parallelogram_pilot_certificate.json"))
    parser.add_argument("--verify", type=Path, help="Verify a saved homogeneous rank certificate")
    args = parser.parse_args()
    if args.verify:
        saved = json.loads(args.verify.read_text())
        verify_saved(saved["algebraic_certificate"])
        print("PASS  Saved full row rank integer minor verifies")
        return
    started = perf_counter()
    certificate = calculate(*args.half_vectors, args.order, args.matrix_degree, args.prime)
    args.output.write_text(json.dumps(certificate, indent=2) + "\n")
    matrix = certificate["algebraic_certificate"]
    print(f"{certificate['status']} through derivative {args.order}; rank {matrix['rank_mod_prime']} of {matrix['matrix_shape'][0]}")
    print(f"Saved {args.output}")
    print(f"Elapsed: {perf_counter() - started:.2f} seconds")
    if certificate["status"] != "excluded":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
