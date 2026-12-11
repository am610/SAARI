"""Split the all-positive zero-first-mode position replay into edge checks.

Run generate_true_triple_replay.py for PositiveZeroP before this script.
The generated force values come from the earlier coefficient rows with
the current position set to zero. Lean verifies each force separately
before using the verified values to check the position update.
"""

import argparse
from pathlib import Path

from generate_true_triple_replay import literal
import true_triple_puiseux as triple


NAMESPACE = "SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP"


def module(imports, body):
    imports = "".join(f"import SaariVerification.{name}\n" for name in imports)
    return f"""{imports}
namespace {NAMESPACE}

noncomputable section

{body}
end

end {NAMESPACE}
"""


def force_values(cluster, degree):
    for i in range(3):
        j = (i + 1) % 3
        separation = [
            triple.difference(cluster[j][k], cluster[i][k])
            for k in range(2, degree + 2)
        ] + [triple.ZERO_VECTOR]
        square = triple.dot(separation[0], separation[0]).get((0,) * 5)
        plus, minus = triple.force_coefficient(separation, square, 1, degree)
        yield literal(plus, minus), literal(plus, -minus)


def square_values(cluster, degree, edge):
    neighbor = (edge + 1) % 3
    separation = [triple.difference(cluster[neighbor][k], cluster[edge][k]) for k in range(2, degree + 2)]
    return [
        literal(triple.reduce_unit(sum(triple.dot(separation[i], separation[n - i]) for i in range(n + 1))))
        for n in range(degree)
    ]


def write_square_modules(output, stem, degree, cluster):
    table = f"(ofRows prior{degree})"
    data = [
        f"def innerSquare{degree}_{e} (n : ℕ) : Ring := #[{', '.join(square_values(cluster, degree, e))}][n]?.getD 0"
        for e in range(3)
    ]
    imports = [stem + "Data", "TrueTriplePositionSquares"]
    (output / f"{stem}SquareData.lean").write_text(module(imports, "\n\n".join(data)))
    for e in range(3):
        check_names = []
        checks = []
        square = f"innerSquare{degree}_{e}"
        convolution = f"powerSeriesConvolutionCoeff (edgeWith {table}.x {e}) (edgeWith {table}.y {e})"
        for lower in range(0, degree, 3):
            upper = min(lower + 2, degree - 1)
            name = f"{stem}Square{e}Check{lower:02d}"
            check = f"{square}_checked{lower:02d}"
            check_names.append(name)
            checks.append((check, upper))
            body = f"""set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem {check} (n : ℕ) (hlo : {lower} ≤ n) (hhi : n ≤ {upper}) :
    {convolution} n = {square} n := by
  interval_cases n <;> decide +kernel
"""
            (output / f"{name}.lean").write_text(module([stem + "SquareData"], body))
        branches = []
        for check, upper in checks[:-1]:
            branches.append(f"  by_cases h{upper} : n ≤ {upper}\n  · exact {check} n (by omega) h{upper}")
        branches.append(f"  exact {checks[-1][0]} n (by omega) hn")
        branch_body = "\n".join(branches)
        body = f"""theorem {square}_checked (n : ℕ) (hn : n ≤ {degree - 1}) :
    {convolution} n = {square} n := by
{branch_body}
"""
        (output / f"{stem}Square{e}.lean").write_text(module(check_names, body))


def write_row(output, degree, forces, cluster=None):
    stem = f"TrueTriplePositiveZeroPRows{degree:02d}"
    if not (output / f"{stem}Data.lean").is_file():
        raise ValueError(f"Missing materialized position data for row {degree}")
    table = f"(ofRows prior{degree})"
    scalars = "(initial.scalars rational)"
    order = degree - 1
    axes = ("x", "y")
    force_defs = []
    for axis, values in zip(axes, zip(*forces), strict=True):
        force_defs.append(f"def innerForce{degree}{axis} : Fin 3 → Ring := ![{', '.join(values)}]\n")
    (output / f"{stem}ForceData.lean").write_text(module([stem + "Data"], "\n".join(force_defs)))
    if cluster is not None:
        write_square_modules(output, stem, degree, cluster)

    names = []
    for axis, other in (axes, tuple(reversed(axes))):
        for i in range(3):
            check = f"{stem}Force{axis}{i}"
            names.append(check)
            imports = [stem + "ForceData"]
            if cluster is None:
                proof = "  decide +kernel"
            else:
                imports.append(f"{stem}Square{i}")
                square = f"innerSquare{degree}_{i}"
                witness = f"{square}_checked" if axis == "x" else (
                    f"fun k hk => (positionEdgeSquare_comm _ _ k).trans ({square}_checked k hk)"
                )
                proof = f"""  rw [positionInnerEdgeWith_eq_of_squares {scalars} {table} {table}.{axis}
    {table}.{other} {square} {order} {i} ({witness})]
  decide +kernel"""
            body = f"""set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem innerForce{degree}{axis}{i}_checked :
    positionInnerEdgeWith {scalars} {table} {table}.{axis} {table}.{other} {order} {i} =
      innerForce{degree}{axis} {i} := by
{proof}
"""
            (output / f"{check}.lean").write_text(module(imports, body))

    checked = []
    for axis, other in (axes, tuple(reversed(axes))):
        checks = "\n".join(f"  · exact innerForce{degree}{axis}{i}_checked" for i in range(3))
        checked.append(f"""theorem innerForce{degree}{axis}_checked :
    (fun e => positionInnerEdgeWith {scalars} {table} {table}.{axis} {table}.{other} {order} e) =
      innerForce{degree}{axis} := by
  funext i
  fin_cases i
{checks}
""")
    (output / f"{stem}Forces.lean").write_text(module(names, "\n".join(checked)))

    for j, axis in enumerate(axes):
        projection_fn = "Prod.fst" if axis == "x" else "Prod.snd"
        for i, projection in enumerate(("1", "2.1", "2.2")):
            body = f"""set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem position{degree}{axis}{i} : position{degree}.{axis}.{projection} = row{degree}.{axis}.{projection} := by
  have h := stepPositionsWith_xy_of_innerEdges {scalars} (initial.resonance rational)
    {table} {order} (by decide) innerForce{degree}x innerForce{degree}y
    innerForce{degree}x_checked innerForce{degree}y_checked ({i} : Fin 3)
  change (stepPositionsWith {scalars} (initial.resonance rational) {table} {order}).{axis} {i} {degree} = _
  refine (congrArg {projection_fn} h).trans ?_
  decide +kernel
"""
            (output / f"{stem}Check{3 * j + i:02d}.lean").write_text(module([stem + "Forces"], body))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("--stage-squares", action="store_true", help="check squared-length coefficients separately")
    args = parser.parse_args()
    if not 8 <= args.first <= args.last:
        parser.error("The force split requires materialized singleton rows at degree eight or higher")
    q = (3 * triple.SPIN**2 / 4 - triple.RING(triple.QQ(2, 9))) / (3 + triple.IMAGINARY)
    cluster, _, _ = triple.centered_series((1, 1, 1), args.last + 2, (triple.RING.zero, q))
    for degree in range(args.first, args.last + 1):
        write_row(args.output, degree, tuple(force_values(cluster, degree)), cluster if args.stage_squares else None)


if __name__ == "__main__":
    main()
