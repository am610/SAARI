"""Generate Lean certificates comparing physical golden jets to their archived numerators.

Each file proves one fixed scale and angle for every admissible slope. A separate
assembly file interpolates the 49 verified points to obtain the physical equality
throughout the chart. Run with --order 3, 4, or 5 and the Lean source directory.
"""

import argparse
from pathlib import Path


def module(order, scale, angle):
    return f"FiniteTriangleGoldenPhysicalOrder{order}Scale{scale}Angle{angle}"


def write_if_changed(path, source):
    if not path.exists() or path.read_text() != source:
        path.write_text(source)


def generate(directory, order):
    prefix = "SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid"
    index = order - 2
    imports = []
    scale_proofs = []
    for scale in range(1, 8):
        proofs = []
        for angle in range(7):
            name = module(order, scale, angle)
            theorem = f"order{order}_scale{scale}_angle{angle}"
            imports.append("import SaariVerification." + name)
            proofs.append(f"    · exact {theorem}")
            source = f"""import SaariVerification.FiniteTriangleGoldenBoundedSlope

namespace {prefix}

open NewtonianTrajectory.RectangleCertificate

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem {theorem} : PhysicalJetGrid.ExactCell false {index} {scale-1} {angle} := by
  apply transfer
  apply PowerDenominatorFraction.eq_of_aligned
  apply SquareExtension.ext
  all_goals
    apply BoundedSlopePolynomial.eq_of_sample (base := radix) (by decide +kernel)
    · decide +kernel
    · decide +kernel

end {prefix}
"""
            write_if_changed(directory / (name + ".lean"), source)
        scale_proofs.extend(["  · fin_cases t", *proofs])
    assembly = "\n".join(imports) + f"""

namespace {prefix}

theorem order{order}_cells (s t : Fin 7) : PhysicalJetGrid.ExactCell false {index} s t := by
  fin_cases s
""" + "\n".join(scale_proofs) + f"""

theorem order{order}_agreement : TerminalRecordedJetAgreementAt false {index} :=
  PhysicalJetGrid.agreement_of_checks false {index}
    (PhysicalJetGrid.checks_of_exact_cells false {index} order{order}_cells)

end {prefix}
"""
    write_if_changed(directory / f"FiniteTriangleGoldenPhysicalOrder{order}.lean", assembly)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--order", type=int, required=True, choices=[3, 4, 5])
    args = parser.parse_args()
    generate(args.directory, args.order)
