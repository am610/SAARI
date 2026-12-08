"""Generate separate checks for the last all-positive inertia replay."""

import argparse
from pathlib import Path

from generate_true_triple_force_replay import module
from generate_true_triple_replay import literal
import true_triple_puiseux as triple


STEM = "TrueTriplePositiveZeroPInertia18"
SCALARS = "(initial.scalars rational)"
RESONANCE = "(initial.resonance rational)"


def convolution(rows, order, start=0):
    return triple.reduce_unit(sum(
        triple.dot(rows[i + start], rows[order - i + start])
        for i in range(order + 1)
    ))


def write_data(output, cluster, exterior):
    inner = "\n".join(
        f"noncomputable def innerInertia18_{i} : Ring := {literal(convolution(row, 14, start=2))}"
        for i, row in enumerate(cluster)
    )
    outside = literal(triple.reduce_unit(convolution(exterior, 18) / 16))
    columns = []
    for column, sign in (("p", 1), ("q", -1)):
        values = [literal(x / 4, sign * y / 4) for x, y in exterior[15:19]]
        columns.append(f"""noncomputable def exterior18{column} (j : ℕ) : Ring :=
  if j ≤ 14 then inertiaFinalTable.{column} j else (#[{', '.join(values)}] : Array Ring)[j - 15]?.getD 0
""")
    column_body = "\n".join(columns)
    body = f"""noncomputable def inertiaPrefixTable : TrueTripleCoefficientTable Ring := ofRows prior14
noncomputable def inertiaFinalTable : TrueTripleCoefficientTable Ring := ofRows (prior14.push row14)

{column_body}
{inner}
noncomputable def exteriorInertia18 : Ring := {outside}
"""
    imports = ["TrueTripleInertiaParts", "TrueTriplePositiveZeroPRows14"]
    (output / f"{STEM}Data.lean").write_text(module(imports, body))


def write_checks(output):
    checks = []
    options = "set_option maxRecDepth 24000 in\nset_option maxHeartbeats 24000000 in\n"
    for column, coordinate in (("p", "x"), ("q", "y")):
        for degree in range(15, 19):
            name = f"{STEM}Exterior{column}{degree}"
            checks.append(name)
            body = f"""{options}theorem exterior18{column}{degree}_checked :
    outsidePositionWith {SCALARS} inertiaPrefixTable inertiaPrefixTable.{column}
      inertiaPrefixTable.{coordinate} {RESONANCE}.{column}₃ {degree - 1} = exterior18{column} {degree} := by
  decide +kernel
"""
            (output / f"{name}.lean").write_text(module([STEM + "Data"], body))
    for i in range(3):
        name = f"{STEM}Inner{i}"
        checks.append(name)
        body = f"""{options}theorem innerInertia18_{i}_checked :
    powerSeriesConvolutionCoeff (inertiaFinalTable.x {i}) (inertiaFinalTable.y {i}) 14 =
      innerInertia18_{i} := by
  decide +kernel
"""
        (output / f"{name}.lean").write_text(module([STEM + "Data"], body))
    name = f"{STEM}Exterior"
    checks.append(name)
    body = f"""{options}theorem exteriorInertia18_checked :
    powerSeriesConvolutionCoeff exterior18p exterior18q 18 = exteriorInertia18 := by
  decide +kernel
"""
    (output / f"{name}.lean").write_text(module([STEM + "Data"], body))
    return checks


def write_assembly(output, checks):
    columns = []
    for column, coordinate in (("p", "x"), ("q", "y")):
        cases = "\n".join(f"    · exact exterior18{column}{degree}_checked" for degree in range(15, 19))
        columns.append(f"""theorem exterior18{column}_checked (j : ℕ) (hj : j ≤ 18) :
    shortExteriorColumn {SCALARS} inertiaPrefixTable inertiaFinalTable
      TrueTripleCoefficientTable.{column} inertiaPrefixTable.{coordinate} {RESONANCE}.{column}₃ 13 j = exterior18{column} j := by
  by_cases h : j ≤ 14
  · simp only [shortExteriorColumn, exterior18{column}, if_pos h]
  · have hl : 15 ≤ j := by omega
    interval_cases j
{cases}
""")
    column_body = "\n".join(columns)
    body = f"""open scoped BigOperators

{column_body}
set_option maxRecDepth 24000 in
theorem shortInertia18_checked :
    shortInertia {SCALARS} {RESONANCE} prior14 row14 13 = positiveZeroP18 := by
  rw [shortInertia_eq_add_convolutions _ _ _ _ _ exterior18p exterior18q exterior18p_checked exterior18q_checked]
  change 12 * powerSeriesConvolutionCoeff exterior18p exterior18q 18 +
    (∑ i, powerSeriesConvolutionCoeff (inertiaFinalTable.x i) (inertiaFinalTable.y i) 14) = _
  rw [exteriorInertia18_checked, Fin.sum_univ_three, innerInertia18_0_checked,
    innerInertia18_1_checked, innerInertia18_2_checked]
  decide +kernel
"""
    (output / f"{STEM}.lean").write_text(module(checks + ["TrueTripleSymbolicRowsData"], body))
    body = f"""import SaariVerification.{STEM}

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open PositiveZeroP

theorem positiveZeroP18_checked :
    (zeroFirstSolvedSeed ![1, 1, 1]).replayInertia rational 18 = positiveZeroP18 := by
  change initial.replayInertia rational (13 + 5) = _
  rw [replayInertia_eq_short initial rational 13 row14 verifiesPositions14]
  change shortInertia {SCALARS} {RESONANCE} (calculation 13) row14 13 = _
  rw [verifies13]
  exact shortInertia18_checked

end SaariVerification.TrueTripleCoefficientTable.Symbolic
"""
    (output / "TrueTriplePositiveZeroPChecked18.lean").write_text(body)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    q = (3 * triple.SPIN**2 / 4 - triple.RING(triple.QQ(2, 9))) / (3 + triple.IMAGINARY)
    cluster, outer, _ = triple.centered_series((1, 1, 1), 18, (triple.RING.zero, q))
    write_data(args.output, cluster, outer)
    write_assembly(args.output, write_checks(args.output))


if __name__ == "__main__":
    main()
