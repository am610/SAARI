import SaariVerification.FiniteTriangleGoldenConicPolynomials

namespace SaariVerification.GoldenConicPolynomials

open NewtonianTrajectory.RectangleCertificate

def invertShape (a : Shape) : Shape :=
  let d := a.constant ^ 2 - 5 * a.linear ^ 2
  ⟨a.constant / d, -a.linear / d⟩

def sampleDenominator : Shape := goldenConicDenominator (SparseSquareExtension.C (1 / 3)) phi 2

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem golden_second_potential_at_two :
    goldenConicPotentialReplay SparseSquareExtension.C phi 2 1 1 (invertShape sampleDenominator) 0 2 =
      ⟨-52069877619155621/97102698384, 70537934943395395/291308095152⟩ := by
  decide +kernel

end SaariVerification.GoldenConicPolynomials
