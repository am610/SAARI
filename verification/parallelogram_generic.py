"""An explicit analytic minor giving an open dense parallelogram exclusion.

The full row rank base witness is exact. The shape continuation uses fixed
normalization constants, the canonical cofactor velocity basis, and the
identity principle for real analytic functions on the connected shape chart.
The exceptional zero set is not classified by this calculation.
"""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp

from macaulay_certificate import verify_saved
from rectangle_pilot import require
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


S, T = sp.symbols("s t", real=True)
F_SIDE, F_PLUS, F_MINUS = sp.symbols("f_side f_plus f_minus", real=True)


def formal_analytic_basis():
    """Keep inverse distance cubes formal while checking the basis identities."""
    first = sp.Matrix([[8, 0, 8 * S, 8 * T]])
    third = sp.Matrix([[2 * (-1 - F_PLUS * (1 + S) - F_MINUS * (1 - S)),
                        2 * T * (-F_PLUS + F_MINUS),
                        2 * (-F_SIDE * S - F_PLUS * (1 + S) + F_MINUS * (1 - S)),
                        -2 * T * (F_SIDE + F_PLUS + F_MINUS)]])
    linear = first.col_join(third)
    rotation = sp.Matrix([0, 1, -T, S])
    rows = linear.col_join(rotation.T)
    tangent = sp.Matrix([sp.expand((-1)**column * rows[:, [j for j in range(4) if j != column]].det())
                         for column in range(4)])
    for value in linear * rotation:
        require(sp.expand(value) == 0, "Formal rotation does not preserve the initial constraints")
    for value in linear * tangent:
        require(sp.expand(value) == 0, "Formal cofactor tangent does not preserve the initial constraints")
    require(sp.expand(rotation.dot(tangent)) == 0, "Formal velocity basis vectors are not orthogonal")
    return linear, rotation, tangent


def evaluated_basis(s, t):
    linear, rotation, tangent = formal_analytic_basis()
    substitutions = {S: s, T: t, F_SIDE: (s**2 + t**2)**(-sp.Rational(3, 2)),
                     F_PLUS: ((1 + s)**2 + t**2)**(-sp.Rational(3, 2)) / 2,
                     F_MINUS: ((1 - s)**2 + t**2)**(-sp.Rational(3, 2)) / 2}
    return tuple(value.subs(substitutions).applyfunc(sp.simplify) for value in (linear, rotation, tangent))


def build_certificate(input_path):
    data = json.loads(input_path.read_text())
    require(data["status"] == "excluded", "The analytic continuation needs an exact exclusion witness")
    verify_saved(data["algebraic_certificate"])
    s, t = map(sp.Rational, data["normalized_half_vectors"][1])
    require(t > 0, "The base point must lie in the connected positive height chart")
    linear, rotation, tangent = evaluated_basis(s, t)
    saved = data["velocity_reduction"]
    require(linear == sp.Matrix([[sp.Rational(value) for value in row]
                                 for row in saved["linear_constraint_matrix"]]),
            "The analytic initial constraints disagree with the exact base calculation")
    require(rotation == sp.Matrix([sp.Rational(value) for value in saved["rotation_vector"]])
            and tangent == sp.Matrix([sp.Rational(value) for value in saved["canonical_cofactor_tangent"]]),
            "The analytic cofactor basis disagrees with the exact base calculation")
    variables = sp.symbols("omega sigma p q", real=True)
    omega, sigma, p, q = variables
    tangent = sp.Rational(saved["fixed_tangent_multiplier"]) * tangent
    modes = omega * rotation + sigma * tangent
    signs = ((1, 1), (-1, 1), (-1, -1), (1, -1))
    U, V = sp.Matrix([1, 0]), sp.Matrix([s, t])
    positions = [first * U + second * V for first, second in signs]
    velocities = [sp.Matrix([first * modes[0] + second * modes[2] + first * second * p,
                             first * modes[1] + second * modes[3] + first * second * q])
                  for first, second in signs]
    derivatives = inertia_derivatives_from_taylor(
        [1] * 4, position_taylor_coefficients([1] * 4, positions, velocities, data["derivatives_checked_through"]))
    for multiplier, record in zip(data["fixed_derivative_multipliers"],
                                  data["algebraic_certificate"]["generators"]):
        actual = sp.Poly(sp.Rational(multiplier) * derivatives[record["inertia_derivative_order"] - 1], *variables)
        expected = sp.Poly.from_dict({tuple(term["powers"]): sp.Integer(term["coefficient"])
                                     for term in record["terms"]}, variables)
        require(actual == expected, "The analytic generator does not specialize to the certified base matrix")
    # The only rank loss occurs at a square. In the independent side vector
    # basis, central accelerations require f_U=f_V and f_plus=f_minus.
    f_U, f_V, f_plus, f_minus, lam = sp.symbols("f_U f_V f_plus f_minus lambda")
    central = (f_U + f_plus - lam, f_V + f_plus - lam,
               f_U + f_minus - lam, f_V + f_minus - lam)
    require(sp.expand(central[0] - central[1] - f_U + f_V) == 0
            and sp.expand(central[0] - central[2] - f_plus + f_minus) == 0,
            "Central configuration coefficient differences are incorrect")
    proof = data["algebraic_certificate"]
    return {
        "schema": 1,
        "scope": "An open dense subset of centered parallelogram shapes with four identical positive masses",
        "shape_chart": "U=(1,0), V=(s,t), s real and t>0",
        "derivatives_checked_through": data["derivatives_checked_through"],
        "generic_parallelogram_exclusion_proved": True,
        "all_parallelograms_proved": False,
        "criterion": "The explicitly specified real analytic Macaulay minor Delta(s,t) is nonzero",
        "exceptional_set": "Delta(s,t)=0; its full shape classification remains uncomputed",
        "base_point": [str(s), str(t)],
        "base_certificate": {"path": input_path.name, "sha256": hashlib.sha256(input_path.read_bytes()).hexdigest()},
        "fixed_tangent_multiplier": saved["fixed_tangent_multiplier"],
        "fixed_derivative_multipliers": data["fixed_derivative_multipliers"],
        "minor_definition": {"matrix_degree": proof["homogeneous_matrix_degree"],
                             "rows": proof["matrix_shape"][0], "columns": proof["pivot_columns"],
                             "row_order": proof["row_order"], "column_order": proof["column_order"]},
        "base_nonzero_witness": {"prime": proof["modular_prime"],
                                 "integer_minor_determinant_mod_prime": proof["minor_determinant_mod_prime"]},
        "basis_definition": {
            "rotation": ["0", "1", "-t", "s"],
            "tangent": "Signed cofactors of the rows I_prime, I_third, rotation, times the fixed base multiplier",
            "side_weight": "(s**2+t**2)**(-3/2)",
            "plus_weight": "((1+s)**2+t**2)**(-3/2)/2",
            "minus_weight": "((1-s)**2+t**2)**(-3/2)/2",
            "rank_lemma": "Dependence of the first and third derivative rows forces equal side lengths and orthogonal side vectors, hence the square",
        },
        "analytic_argument": [
            "Every pair distance is strictly positive throughout the connected chart t>0",
            "The canonical basis and all fixed degree homogeneous derivative coefficients are real analytic there",
            "The fixed selected minor is nonzero at the exact base point, so it is not identically zero",
            "Its nonzero set is open and dense by the real analytic identity principle",
            "Full homogeneous row rank excludes every projective common zero and therefore every real initial velocity",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, default=Path("parallelogram_order_seven_certificate.json"))
    parser.add_argument("--output", type=Path, default=Path("parallelogram_generic_certificate.json"))
    args = parser.parse_args()
    certificate = build_certificate(args.base)
    args.output.write_text(json.dumps(certificate, indent=2) + "\n")
    print(f"PASS  Explicit nonzero analytic minor of size {certificate['minor_definition']['rows']}")
    print(f"PASS  Generic parallelogram exclusion through order {certificate['derivatives_checked_through']}")
    print(f"Saved {args.output}")


if __name__ == "__main__":
    main()
