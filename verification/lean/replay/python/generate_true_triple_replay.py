"""Generate materialized Lean witnesses for the normalized true-triple replay.

The external calculation writes coefficient rows. Lean checks each row against
the preceding checked rows, so the generator is outside the proof kernel.
"""

import argparse
from collections import defaultdict
from pathlib import Path

import true_triple_puiseux as triple


def inverse_cubes(separation, leading):
    squares = []
    cubes = [triple.RING(leading)]
    for degree in range(len(separation)):
        squares.append(triple.reduce_unit(sum(
            triple.dot(separation[j], separation[degree - j]) for j in range(degree + 1)
        )))
        if degree:
            load = sum((2 * degree + j) * squares[j] * cubes[degree - j] for j in range(1, degree + 1))
            lead = squares[0].get((0,) * 5)
            cubes.append(triple.reduce_unit(-load / (2 * degree * lead)))
    return cubes


def circular_rows(signs, order, modes):
    cluster, outside, _ = triple.centered_series(signs, order + 2, modes)
    inside_cube = [inverse_cubes([
        triple.difference(cluster[(i + 1) % 3][j], cluster[i][j]) for j in range(2, order + 3)
    ], 1) for i in range(3)]
    outside_cube = [inverse_cubes([
        triple.difference(outside[j], cluster[i][j]) for j in range(order + 1)
    ], signs[i]) for i in range(3)]
    for n in range(order + 1):
        plus = [literal(*cluster[i][n + 2]) for i in range(3)]
        minus = [literal(cluster[i][n + 2][0], -cluster[i][n + 2][1]) for i in range(3)]
        p = literal(outside[n][0] / 4, outside[n][1] / 4)
        q = literal(outside[n][0] / 4, -outside[n][1] / 4)
        inside = [literal(inside_cube[i][n]) for i in range(3)]
        exterior = [literal(outside_cube[i][n]) for i in range(3)]
        yield (plus, minus, p, q, inside, exterior)


def list_polynomial(terms, depth=0):
    if not terms:
        return "0"
    if depth == 4:
        coefficient = terms[()]
        return f"({coefficient.numerator} / {coefficient.denominator} : ℚ)"
    if depth == 0 and len(terms) == 1 and (0, 0, 0, 0) in terms:
        coefficient = terms[(0, 0, 0, 0)]
        return f"baseRat ({coefficient.numerator} / {coefficient.denominator})"
    slices = defaultdict(dict)
    for (degree, *rest), coefficient in terms.items():
        slices[degree][tuple(rest)] = coefficient
    values = [list_polynomial(slices.get(i, {}), depth + 1) for i in range(max(slices) + 1)]
    build = ("polySpin", "polyQ", "polyP", "polyX")[depth]
    return f"{build} [{', '.join(values)}]"


def literal(real, imaginary=None):
    """Write a value in the bases of the three quadratic extensions."""
    basis = defaultdict(dict)
    for imag_degree, poly in enumerate((real, imaginary)):
        if poly is None:
            continue
        for (y, x, p, q, spin), c in poly.items():
            assert y in (0, 1)
            entries = list(reversed(c.to_list()))
            a = entries[0] if entries else triple.QQ.zero
            b = entries[1] / 2 if len(entries) > 1 else triple.QQ.zero
            for r, coefficient in enumerate((a - b, b)):
                if coefficient:
                    basis[r, imag_degree, y][spin, q, p, x] = coefficient

    if not basis:
        return "0"
    coeffs = [paren(list_polynomial(basis[r, i, k])) for r in (0, 1) for i in (0, 1) for k in (0, 1)]
    return "(fromBasis " + " ".join(coeffs) + ")"


def paren(value):
    return value if value == "0" or value.startswith("(") else f"({value})"


def write_module(output, prefix, signs, order, mode, block_size, singleton_after, component_modules, positions_only):
    if mode == "full":
        modes = triple.P, triple.Q
        seed = "seed signs"
    elif mode == "zero-q":
        modes = triple.P, triple.RING.zero
        seed = "zeroSecondSeed signs"
    else:
        s = signs[0]
        q = (3 * triple.SPIN ** 2 / 4 - triple.RING(triple.QQ(2 * s, 9))) / (3 + triple.IMAGINARY)
        modes = triple.RING.zero, q
        seed = "zeroFirstSolvedSeed signs"

    signs_lean = "![" + ", ".join(map(str, signs)) + "]"
    head = f"""import SaariVerification.TrueTripleSymbolicArithmetic

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.{prefix}

open SaariVerification.NewtonianTrajectory.RectangleCertificate

noncomputable section

def signs : Fin 3 → ℤ := {signs_lean}
noncomputable def initial : CartesianSeed Ring := {seed}
noncomputable def calculation (n : ℕ) := replay (initial.scalars rational) (initial.resonance rational) (initial.row rational) n

def polyX : List ℚ → Offset := ComputablePolynomial.ofList
def polyP : List Offset → FirstMode := ComputablePolynomial.ofList
def polyQ : List FirstMode → SecondMode := ComputablePolynomial.ofList
def polySpin : List SecondMode → Base := ComputablePolynomial.ofList
def fromBasis (a b c d e f g h : Base) : Ring :=
  ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨e, f⟩, ⟨g, h⟩⟩⟩
"""
    end = f"\nend\n\nend SaariVerification.TrueTripleCoefficientTable.Symbolic.{prefix}\n"
    contents = []
    for n, (x, y, p, q, inner, outer) in enumerate(circular_rows(signs, order, modes)):
        tuple_literal = lambda column: "(" + ",\n    ".join(column) + ")"
        only_positions = positions_only and n == order
        if only_positions:
            inner, outer = ["0"] * 3, ["0"] * 3
        values = (tuple_literal(x), tuple_literal(y), p, q, tuple_literal(inner), tuple_literal(outer))
        contents.append(f"\nnoncomputable def row{n} : Row Ring :=\n  ⟨" + ",\n   ".join(values) + "⟩\n")
        witness = "#[" + ", ".join(f"row{j}" for j in range(n + 1)) + "]"
        if n < 6:
            split = f"  rw [calculation, replay, ← calculation, verifies{n-1}]\n" if n else ""
        else:
            previous = "#[" + ", ".join(f"row{j}" for j in range(n)) + "]"
            if n < 8:
                split = f"""  rw [calculation, replay, ← calculation, verifies{n-1}]
  let rows : Array (Row Ring) := {previous}
  have hPos : ((stepPositionsWith (initial.scalars rational) (initial.resonance rational)
      (ofRows rows) {n-1}).rowAt {n}).positions = row{n}.positions := by
    dsimp only [rows]
    decide +kernel
  rw [rowAt_stepWith_of_positions (r := row{n}) _ _ rows _ (by decide) hPos]
  dsimp only [rows]
"""
            else:
                contents[-1] += component_checks(n, previous, only_positions)
                h_pos = f"""    Prod.ext (Prod.ext position{n}x0 (Prod.ext position{n}x1 position{n}x2))
      (Prod.ext (Prod.ext position{n}y0 (Prod.ext position{n}y1 position{n}y2))
        (Prod.ext position{n}p position{n}q))
"""
                if only_positions:
                    contents.append(f"""
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifiesPositions{n} :
    ((stepPositionsWith (initial.scalars rational) (initial.resonance rational)
      (ofRows (calculation {n-1})) {n-1}).rowAt {n}).positions = row{n}.positions := by
  rw [verifies{n-1}]
  exact
{h_pos}
""")
                    continue
                split = f"""  rw [calculation, replay, ← calculation, verifies{n-1}]
  have hPos : (position{n}).positions = row{n}.positions :=
{h_pos.rstrip()}
  have hRow : completed{n} = row{n} := Row.eq_of_positions_and_cubes _ _ completed{n}positions
    (Prod.ext completed{n}innerCube0 (Prod.ext completed{n}innerCube1 completed{n}innerCube2))
    (Prod.ext completed{n}outerCube0 (Prod.ext completed{n}outerCube1 completed{n}outerCube2))
  change prior{n}.push ((stepWith (initial.scalars rational) (initial.resonance rational)
    (ofRows prior{n}) {n-1}).rowAt ({n-1} + 1)) = _
  rw [rowAt_stepWith_of_positions (r := row{n}) _ _ prior{n} _ (by decide) hPos]
  change (prior{n}).push completed{n} = _
  rw [hRow]
  rfl
"""
        finish = "" if n >= 8 else "  decide +kernel\n"
        contents.append(f"""
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies{n} : calculation {n} = {witness} := by
{split}{finish}
""")
    if not block_size:
        output.write_text(head + "".join(contents) + end)
        return
    last = ""
    start = 0
    while start <= order:
        if start >= singleton_after:
            stop = start + 1
        else:
            stop = min(start + block_size, singleton_after, order + 1)
        block_name = f"{output.stem}{start:02d}"
        block_head = head if not last else f"""import SaariVerification.{last}

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.{prefix}

noncomputable section
"""
        block_body = "".join(contents[2 * start:2 * stop])
        if component_modules and start >= 8:
            assert stop == start + 1
            marker = "\nset_option maxRecDepth 24000 in\nset_option maxHeartbeats 16000000 in\n"
            definitions, *checks = block_body.replace("private noncomputable def", "noncomputable def").replace("private theorem", "theorem").split(marker)
            data_name = block_name + "Data"
            output.with_name(data_name + ".lean").write_text(block_head + definitions + end)
            imports = []
            for i, check in enumerate(checks[:-1]):
                name = block_name + f"Check{i:02d}"
                check_head = block_head.replace(f"import SaariVerification.{last}", f"import SaariVerification.{data_name}")
                output.with_name(name + ".lean").write_text(check_head + marker + check + end)
                imports.append(f"import SaariVerification.{name}")
            block_head = block_head.replace(f"import SaariVerification.{last}", "\n".join(imports))
            block_body = marker + checks[-1]
        output.with_name(block_name + ".lean").write_text(block_head + block_body + end)
        last = block_name
        start = stop
    output.write_text(f"import SaariVerification.{last}\n")


def component_checks(n, previous, positions_only=False):
    result = [f"""
private noncomputable def prior{n} : Array (Row Ring) := {previous}
private noncomputable def position{n} : Row Ring :=
  (stepPositionsWith (initial.scalars rational) (initial.resonance rational) (ofRows prior{n}) {n-1}).rowAt {n}
"""]
    if not positions_only:
        result.append(f"""
private noncomputable def completed{n} : Row Ring :=
  (stepCubesWith (initial.scalars rational) (ofRows prior{n}) (ofRows (prior{n}.push row{n})) {n-1}).rowAt {n}
""")
    groups = [("position", ("x", "y"))]
    scalar = [("position", "p"), ("position", "q")]
    if not positions_only:
        groups.append(("completed", ("innerCube", "outerCube")))
        scalar.append(("completed", "positions"))
    for label, fields in groups:
        for field in fields:
            for i, projection in enumerate(("1", "2.1", "2.2")):
                result.append(f"""
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem {label}{n}{field}{i} : {label}{n}.{field}.{projection} = row{n}.{field}.{projection} := by
  decide +kernel
""")
    for prefix, field in scalar:
        result.append(f"""
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem {prefix}{n}{field} : {prefix}{n}.{field} = row{n}.{field} := by
  decide +kernel
""")
    return "".join(result)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--name", required=True)
    parser.add_argument("--signs", nargs=3, type=int, choices=(-1, 1), required=True)
    parser.add_argument("--order", type=int, required=True)
    parser.add_argument("--mode", choices=("full", "zero-q", "zero-p"), default="full")
    parser.add_argument("--block-size", type=int, default=0, help="split row checks into successive modules")
    parser.add_argument("--singleton-after", type=int, help="use one module per row starting at this degree")
    parser.add_argument("--component-modules", action="store_true", help="split higher row checks by component")
    parser.add_argument("--final-positions-only", action="store_true", help="omit unused inverse cubes at the final degree")
    args = parser.parse_args()
    if args.order < 3:
        parser.error("order must be at least three")
    if args.mode != "full" and len(set(args.signs)) != 1:
        parser.error("specialized modes require uniform signs")
    if args.block_size < 0:
        parser.error("block size cannot be negative")
    singleton_after = args.order + 1 if args.singleton_after is None else args.singleton_after
    if singleton_after < 0:
        parser.error("singleton threshold cannot be negative")
    if args.component_modules and (not args.block_size or singleton_after > 8):
        parser.error("component modules require singleton rows from degree eight")
    if args.final_positions_only and args.order < 8:
        parser.error("final positions-only replay requires degree eight or greater")
    write_module(args.output, args.name, args.signs, args.order, args.mode, args.block_size, singleton_after,
                 args.component_modules, args.final_positions_only)


if __name__ == "__main__":
    main()
