"""Emit Lean's independent-profile jet identities on the total-degree interpolation triangle.

The slope stays symbolic over the degree-twelve profile algebra. The assembly
theorem interpolates 10, 15, 21, or 28 equations, for jet orders 2 through 5.
"""
import argparse
from pathlib import Path


def write_if_changed(path, source):
    if not path.exists() or path.read_text() != source:
        path.write_text(source)


def generate(directory, order, arithmetic):
    engine = "Integer" if arithmetic == "integer" else "Scalar"
    namespace = f"SaariVerification.IndependentPhysicalShape.{engine}Grid"
    if arithmetic == "integer":
        check = """  apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · decide +kernel"""
    else:
        check = """  apply ScalarVectorPolynomialModel.injective
  apply DenseMonicQuotient.ext
  intro k
  fin_cases k <;> apply BoundedSlopePolynomial.eq_of_sample (base := BoundedGrid.radix) (by decide +kernel)
  all_goals decide +kernel"""
    index = order - 2
    imports = []
    proof = []
    for scale in range(1, 8):
        proof.append("  · fin_cases t")
        for angle in range(7):
            if scale - 1 + angle > order + 1:
                proof.append(f"    · exact ((by decide : ¬ (({scale-1} : ℕ) + {angle} ≤ {order+1})) hs).elim")
                continue
            name = f"FiniteTriangleIndependent{engine}Order{order}Scale{scale}Angle{angle}"
            theorem = f"order{order}_scale{scale}_angle{angle}"
            imports.append("import SaariVerification." + name)
            proof.append("    · exact " + theorem)
            source = f"""import SaariVerification.FiniteTriangleIndependent{engine}Grid

namespace {namespace}

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem {theorem} : lhs {index} {scale-1} {angle} = rhs {index} {scale-1} {angle} := by
  apply PowerDenominatorFraction.eq_of_aligned
{check}

end {namespace}
"""
            write_if_changed(directory / (name + ".lean"), source)
    assembly = "\n".join(imports) + f"""

namespace {namespace}

theorem order{order}_agreement : TerminalRecordedJetAgreementAt true {index} := by
  apply agreement
  intro s t hs
  fin_cases s
""" + "\n".join(proof) + f"""

end {namespace}
"""
    write_if_changed(directory / f"FiniteTriangleIndependent{engine}Order{order}.lean", assembly)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--order", type=int, choices=[2, 3, 4, 5], required=True)
    parser.add_argument("--arithmetic", choices=["integer", "coordinate"], default="integer")
    args = parser.parse_args()
    generate(args.directory, args.order, args.arithmetic)
