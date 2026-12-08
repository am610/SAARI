"""Render the golden potential prefix as a flat sparse polynomial table."""
import argparse
from fractions import Fraction
import json
from math import lcm
from pathlib import Path



def blocks(values):
    parts = []
    for start in range(0, len(values), 32):
        digits = [2 * a if a >= 0 else -2 * a - 1 for a in values[start:start + 32]]
        radix = 1 << max(1, max(digits).bit_length())
        code = 0
        for digit in reversed(digits):
            code = radix * code + digit
        parts.append(f"decodeCoefficientBlock {radix} {len(digits)} {code}")
    return "(" + " ++ ".join(parts) + ")"


def coefficient_entries(terms):
    groups = {}
    for powers, coefficients in terms:
        a, b = map(Fraction, (coefficients + ["0", "0"])[:2])
        groups.setdefault(tuple(powers[1:]), {})[powers[0]] = a + b / 2, b / 2
    rows = []
    for exponent, by_slope in sorted(groups.items()):
        d = lcm(*(a.denominator for pair in by_slope.values() for a in pair))
        constant, radical = zip(*(by_slope.get(i, (0, 0)) for i in range(max(by_slope) + 1)))
        a, b = blocks([int(d * a) for a in constant]), blocks([int(d * b) for b in radical])
        rows.append(f"({exponent}, slopeOfPairs {d} {a} {b})")
    return rows


def expression(terms):
    rows = coefficient_entries(terms)
    if not rows:
        return "0"
    return "ComputableMonoidAlgebra.ofEntries [" + ",\n      ".join(rows) + "]"


def render_value(field, terms):
    if field in {"wPlus", "wMinus"}:
        return expression(terms)
    return "(" + ",\n    ".join(map(expression, terms)) + ")"


header = """import SaariVerification.FiniteTriangleGoldenPackedJetRing
import SaariVerification.PackedPolynomialIdentity

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open NewtonianTrajectory.RectangleCertificate
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

private def slopeOfPairs (denominator : ℕ) (constant sqrtFive : List ℤ) : PackedSlope :=
  ⟨ComputablePackedRationalPolynomial.ofList (constant.map fun a : ℤ => (a : ℚ) / denominator),
    ComputablePackedRationalPolynomial.ofList (sqrtFive.map fun a : ℤ => (a : ℚ) / denominator)⟩

"""


def generate(source, output):
    data = json.loads(source.read_text())
    parts = [header]
    for degree, row in enumerate(data["prefix"]):
        parts.append(f"def row{degree} : Row ReplayRing where\n")
        for field in ("x", "y", "wPlus", "wMinus", "r", "e"):
            parts.append(f"  {field} := {render_value(field, row[field])}\n")
        parts.append("\n")
    rows = ", ".join(f"row{i}" for i in range(len(data["prefix"])))
    parts.append(f"def table : Array (Row ReplayRing) := #[{rows}]\n\n")
    parts.append("def coefficients : TriangleJetCoefficients ReplayRing := ofReplayTable table\n\n")
    parts.append("end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix\n")
    output.write_text("".join(parts))


def generate_potential_values(source, output):
    data = json.loads(source.read_text())
    values = ",\n  ".join(map(expression, data["inner"]))
    entries = ",\n  ".join(coefficient_entries(data["potential"]))
    output.write_text(header + f"def nextInner (i : Fin 3) : ReplayRing := ![{values}] i\n\n" +
                      f"def recordedPotentialEntries : List (SparseJet.Degrees × PackedSlope) := [{entries}]\n\n" +
                      "def recordedPotential : ReplayRing := ComputableMonoidAlgebra.ofEntries recordedPotentialEntries\n\n" +
                      "end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix\n")


def generate_third_positions(source, output):
    row = json.loads(source.read_text())["prefix"][3]
    parts = [header.replace("FiniteTriangleGoldenPackedJetRing", "FiniteTriangleGoldenPackedPotentialPrefixChecks"),
             "def row3Positions : Row ReplayRing where\n"]
    for field in ("x", "y", "wPlus", "wMinus"):
        parts.append(f"  {field} := {render_value(field, row[field])}\n")
    parts.append("  r := (0, 0, 0)\n  e := (0, 0, 0)\n\n"
                 "def positions3 : TriangleJetCoefficients ReplayRing := ofReplayTable (table.push row3Positions)\n\n"
                 "end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix\n")
    output.write_text("".join(parts))


def golden_polynomial_codec():
    from sympy import QQ, Rational, sqrt
    from sympy.polys.rings import ring

    phi = (1 + sqrt(5)) / 2
    shape = QQ.algebraic_field(phi)
    polynomials, *_ = ring('q,h,ell,hi,di', shape)

    def polynomial(terms):
        values = {}
        for degrees, coefficients in terms:
            a, b = map(Rational, (coefficients + ["0", "0"])[:2])
            values[tuple(degrees)] = shape.convert(a) + shape.convert(b) * shape.unit
        return polynomials.from_dict(values)

    def lean_expression(p):
        return expression([(degrees, [str(a) for a in reversed(value.to_list())])
                           for degrees, value in p.terms()])

    return polynomials, polynomial, lean_expression


def generate_exterior_parts(source, output, edge):
    polynomials, polynomial, lean_expression = golden_polynomial_codec()
    data = json.loads(source.read_text())["prefix"]

    plus = [4 * polynomial(row['wPlus']) - polynomial(row['x'][edge]) for row in data[:3]]
    minus = [4 * polynomial(row['wMinus']) for row in data[:3]]
    minus[2] -= polynomial(data[0]['y'][edge])
    square = [sum((plus[k] * minus[j - k] for k in range(j + 1)), polynomials.zero) for j in range(3)]
    e0, e1 = [polynomial(row['e'][edge]) for row in data[:2]]
    terms = [-e0 * square[0] * e1**2 / 2, -e0**3 * square[2] / 2, -e0**2 * e1 * square[1]]
    assert sum(terms) == polynomial(data[2]['e'][edge])

    stem = f"FiniteTriangleGoldenPackedPotentialPrefixExterior{edge}"
    namespace = f"SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix.Edge{edge}"
    setup = "open TriangleJetCoefficients\nopen scoped SparseJet\n\nset_option maxRecDepth 55000\nset_option maxHeartbeats 46000000\n\n"

    def write(suffix, imports, body, local_namespace=namespace):
        path = output / f"{stem}{suffix}.lean"
        path.write_text("".join(f"import SaariVerification.{module}\n" for module in imports) +
                        f"\nnamespace {local_namespace}\n\n" + setup + body + f"\nend {local_namespace}\n")

    def_source = header.split("private def slopeOfPairs", 1)[1].strip()
    body = "private def slopeOfPairs" + def_source + "\n\n"
    for j, polynomial_value in enumerate(square):
        body += (f"def square{j} : ReplayRing := {lean_expression(polynomial_value)}\n\n"
                 f"theorem square{j}_checked : exteriorSquaredCoeff coefficients {edge} {j} = square{j} := by\n"
                 "  decide +kernel\n\n")
    for j, value in enumerate(terms):
        body += f"def term{j} : ReplayRing := {lean_expression(value)}\n\n"
    write("Parts", ["FiniteTriangleGoldenPackedPotentialPrefixData", "FiniteTriangleExteriorSecondReciprocal"], body)

    r, s = [f"coefficients.e {edge} {j}" for j in (0, 1)]
    left = f"(-scalars.half * {r})"
    products = [f"square0 * ({s} * {s})", f"square2 * ({r} * {r})", f"square1 * ({r} * {s} + {s} * {r})"]
    for j, product in enumerate(products):
        write(f"Term{j}", [stem + "Parts"],
              f"theorem term{j}_checked : {left} * ({product}) = term{j} := by\n  decide +kernel\n")
    force = minus[0] * (3 * e0**2 * e1) + minus[1] * e0**3
    write("ThirdForce", ["FiniteTriangleGoldenPackedPotentialPrefixData", "FiniteTriangleThirdPositionReplay"],
          "private def slopeOfPairs" + def_source + f"""

def force : ReplayRing := {lean_expression(force)}

theorem thirdForce_checked : thirdExteriorForce coefficients {edge} = force := by
  have hz : coefficients.wMinus 1 = 0 := rfl
  rw [thirdExteriorForce, hz, mul_zero, zero_mul, add_zero]
  decide +kernel
""")
    write("", [stem + f"Term{j}" for j in range(3)], f"""open Edge{edge}

theorem row2_exterior{edge}_checked :
    exteriorReciprocalStepWith scalars coefficients coefficients 1 {edge} = coefficients.e {edge} 2 := by
  rw [exteriorReciprocalStepWith_second, square0_checked, square1_checked, square2_checked,
    term0_checked, term1_checked, term2_checked]
  decide +kernel
""", local_namespace=namespace.rsplit('.', 1)[0])


def generate_third_inner_parts(source, output, edge):
    polynomials, polynomial, lean_expression = golden_polynomial_codec()
    data = json.loads(source.read_text())
    rows = data["prefix"]
    neighbor = (edge + 1) % 3
    dx = [polynomial(row['x'][neighbor]) - polynomial(row['x'][edge]) for row in rows[:4]]
    dy = [polynomial(row['y'][neighbor]) - polynomial(row['y'][edge]) for row in rows[:4]]
    square = [sum((dx[k] * dy[j - k] for k in range(j + 1)), polynomials.zero) for j in range(4)]
    r0, r1, r2 = [polynomial(row['r'][edge]) for row in rows[:3]]
    half_factor = -r0 / 2
    terms = [half_factor * square[0] * (r1 * r2 + r2 * r1), half_factor * square[3] * r0**2,
             half_factor * square[1] * (r0 * r2 + r1**2 + r2 * r0),
             half_factor * square[2] * (r0 * r1 + r1 * r0)]
    assert sum(terms) == polynomial(data['inner'][edge])

    stem = f"FiniteTriangleGoldenPackedPotentialInner3Edge{edge}"
    prefix = "SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix"
    namespace = prefix + f".InnerEdge{edge}"
    setup = "open TriangleJetCoefficients\nopen scoped SparseJet\n\nset_option maxRecDepth 55000\nset_option maxHeartbeats 46000000\n\n"

    def write(suffix, imports, body, local_namespace=namespace):
        path = output / f"{stem}{suffix}.lean"
        path.write_text("".join(f"import SaariVerification.{module}\n" for module in imports) +
                        f"\nnamespace {local_namespace}\n\n" + setup + body + f"\nend {local_namespace}\n")

    body = "private def slopeOfPairs" + header.split("private def slopeOfPairs", 1)[1].strip() + "\n\n"
    for j, value in enumerate(square):
        body += (f"def square{j} : ReplayRing := {lean_expression(value)}\n\n"
                 f"theorem square{j}_checked : innerSquaredCoeff positions3 {edge} {j} = square{j} := by\n"
                 "  decide +kernel\n\n")
    for j, value in enumerate(terms):
        body += f"def term{j} : ReplayRing := {lean_expression(value)}\n\n"
    write("Parts", ["FiniteTriangleGoldenPackedPotentialThirdPositionsChecked", "FiniteTriangleInnerThirdReciprocal"], body)

    a, b, c = [f"coefficients.r {edge} {j}" for j in (0, 1, 2)]
    left = f"(-scalars.half * {a})"
    products = [f"square0 * ({b} * {c} + {c} * {b})", f"square3 * ({a} * {a})",
                f"square1 * ({a} * {c} + {b} * {b} + {c} * {a})", f"square2 * ({a} * {b} + {b} * {a})"]
    for j, product in enumerate(products):
        write(f"Term{j}", [stem + "Parts"],
              f"theorem term{j}_checked : {left} * ({product}) = term{j} := by\n  decide +kernel\n")
    write("", [*(stem + f"Term{j}" for j in range(4)), "FiniteTriangleGoldenPackedPotentialValues"], f"""open InnerEdge{edge}

theorem inner3_{edge}_checked : (checkedStep 2).r {edge} 3 = nextInner {edge} := by
  rw [(third_reciprocals {edge}).1, innerReciprocalStepWith_third, square0_checked, square1_checked,
    square2_checked, square3_checked, term0_checked, term1_checked, term2_checked, term3_checked]
  decide +kernel
""", local_namespace=prefix)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--exterior-index", type=int, choices=(0, 1, 2),
                       help="write separate second reciprocal checks to the output directory")
    modes.add_argument("--potential-values", action="store_true",
                       help="write the next inner reciprocal and potential coefficients")
    modes.add_argument("--third-positions", action="store_true",
                       help="write the recorded third-order position row")
    modes.add_argument("--third-inner-index", type=int, choices=(0, 1, 2),
                       help="write separate third inner reciprocal checks to the output directory")
    args = parser.parse_args()
    if args.exterior_index is not None:
        generate_exterior_parts(args.source, args.output, args.exterior_index)
    elif args.potential_values:
        generate_potential_values(args.source, args.output)
    elif args.third_positions:
        generate_third_positions(args.source, args.output)
    elif args.third_inner_index is not None:
        generate_third_inner_parts(args.source, args.output, args.third_inner_index)
    else:
        generate(args.source, args.output)


if __name__ == "__main__":
    main()
