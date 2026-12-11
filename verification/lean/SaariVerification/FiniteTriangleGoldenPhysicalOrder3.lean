import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale1Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale1Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale1Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale1Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale1Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale1Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale1Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale2Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale2Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale2Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale2Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale2Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale2Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale2Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale3Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale3Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale3Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale3Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale3Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale3Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale3Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale4Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale4Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale4Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale4Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale4Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale4Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale4Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale5Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale5Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale5Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale5Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale5Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale5Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale5Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale6Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale6Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale6Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale6Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale6Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale6Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale6Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale7Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale7Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale7Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale7Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale7Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale7Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3Scale7Angle6

namespace SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid

theorem order3_cells (s t : Fin 7) : PhysicalJetGrid.ExactCell false 1 s t := by
  fin_cases s
  · fin_cases t
    · exact order3_scale1_angle0
    · exact order3_scale1_angle1
    · exact order3_scale1_angle2
    · exact order3_scale1_angle3
    · exact order3_scale1_angle4
    · exact order3_scale1_angle5
    · exact order3_scale1_angle6
  · fin_cases t
    · exact order3_scale2_angle0
    · exact order3_scale2_angle1
    · exact order3_scale2_angle2
    · exact order3_scale2_angle3
    · exact order3_scale2_angle4
    · exact order3_scale2_angle5
    · exact order3_scale2_angle6
  · fin_cases t
    · exact order3_scale3_angle0
    · exact order3_scale3_angle1
    · exact order3_scale3_angle2
    · exact order3_scale3_angle3
    · exact order3_scale3_angle4
    · exact order3_scale3_angle5
    · exact order3_scale3_angle6
  · fin_cases t
    · exact order3_scale4_angle0
    · exact order3_scale4_angle1
    · exact order3_scale4_angle2
    · exact order3_scale4_angle3
    · exact order3_scale4_angle4
    · exact order3_scale4_angle5
    · exact order3_scale4_angle6
  · fin_cases t
    · exact order3_scale5_angle0
    · exact order3_scale5_angle1
    · exact order3_scale5_angle2
    · exact order3_scale5_angle3
    · exact order3_scale5_angle4
    · exact order3_scale5_angle5
    · exact order3_scale5_angle6
  · fin_cases t
    · exact order3_scale6_angle0
    · exact order3_scale6_angle1
    · exact order3_scale6_angle2
    · exact order3_scale6_angle3
    · exact order3_scale6_angle4
    · exact order3_scale6_angle5
    · exact order3_scale6_angle6
  · fin_cases t
    · exact order3_scale7_angle0
    · exact order3_scale7_angle1
    · exact order3_scale7_angle2
    · exact order3_scale7_angle3
    · exact order3_scale7_angle4
    · exact order3_scale7_angle5
    · exact order3_scale7_angle6

theorem order3_agreement : TerminalRecordedJetAgreementAt false 1 :=
  PhysicalJetGrid.agreement_of_checks false 1
    (PhysicalJetGrid.checks_of_exact_cells false 1 order3_cells)

end SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid
