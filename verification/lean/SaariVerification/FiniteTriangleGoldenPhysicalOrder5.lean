import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale1Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale1Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale1Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale1Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale1Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale1Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale1Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale2Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale2Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale2Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale2Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale2Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale2Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale2Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale3Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale3Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale3Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale3Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale3Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale3Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale3Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale4Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale4Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale4Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale4Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale4Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale4Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale4Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale5Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale5Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale5Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale5Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale5Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale5Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale5Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale6Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale6Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale6Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale6Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale6Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale6Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale6Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale7Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale7Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale7Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale7Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale7Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale7Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5Scale7Angle6

namespace SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid

theorem order5_cells (s t : Fin 7) : PhysicalJetGrid.ExactCell false 3 s t := by
  fin_cases s
  · fin_cases t
    · exact order5_scale1_angle0
    · exact order5_scale1_angle1
    · exact order5_scale1_angle2
    · exact order5_scale1_angle3
    · exact order5_scale1_angle4
    · exact order5_scale1_angle5
    · exact order5_scale1_angle6
  · fin_cases t
    · exact order5_scale2_angle0
    · exact order5_scale2_angle1
    · exact order5_scale2_angle2
    · exact order5_scale2_angle3
    · exact order5_scale2_angle4
    · exact order5_scale2_angle5
    · exact order5_scale2_angle6
  · fin_cases t
    · exact order5_scale3_angle0
    · exact order5_scale3_angle1
    · exact order5_scale3_angle2
    · exact order5_scale3_angle3
    · exact order5_scale3_angle4
    · exact order5_scale3_angle5
    · exact order5_scale3_angle6
  · fin_cases t
    · exact order5_scale4_angle0
    · exact order5_scale4_angle1
    · exact order5_scale4_angle2
    · exact order5_scale4_angle3
    · exact order5_scale4_angle4
    · exact order5_scale4_angle5
    · exact order5_scale4_angle6
  · fin_cases t
    · exact order5_scale5_angle0
    · exact order5_scale5_angle1
    · exact order5_scale5_angle2
    · exact order5_scale5_angle3
    · exact order5_scale5_angle4
    · exact order5_scale5_angle5
    · exact order5_scale5_angle6
  · fin_cases t
    · exact order5_scale6_angle0
    · exact order5_scale6_angle1
    · exact order5_scale6_angle2
    · exact order5_scale6_angle3
    · exact order5_scale6_angle4
    · exact order5_scale6_angle5
    · exact order5_scale6_angle6
  · fin_cases t
    · exact order5_scale7_angle0
    · exact order5_scale7_angle1
    · exact order5_scale7_angle2
    · exact order5_scale7_angle3
    · exact order5_scale7_angle4
    · exact order5_scale7_angle5
    · exact order5_scale7_angle6

theorem order5_agreement : TerminalRecordedJetAgreementAt false 3 :=
  PhysicalJetGrid.agreement_of_checks false 3
    (PhysicalJetGrid.checks_of_exact_cells false 3 order5_cells)

end SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid
