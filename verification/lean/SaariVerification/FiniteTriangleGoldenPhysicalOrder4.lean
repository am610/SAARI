import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale1Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale1Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale1Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale1Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale1Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale1Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale1Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale2Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale2Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale2Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale2Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale2Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale2Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale2Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale3Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale3Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale3Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale3Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale3Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale3Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale3Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale4Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale4Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale4Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale4Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale4Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale4Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale4Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale5Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale5Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale5Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale5Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale5Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale5Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale5Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale6Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale6Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale6Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale6Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale6Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale6Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale6Angle6
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale7Angle0
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale7Angle1
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale7Angle2
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale7Angle3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale7Angle4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale7Angle5
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4Scale7Angle6

namespace SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid

theorem order4_cells (s t : Fin 7) : PhysicalJetGrid.ExactCell false 2 s t := by
  fin_cases s
  · fin_cases t
    · exact order4_scale1_angle0
    · exact order4_scale1_angle1
    · exact order4_scale1_angle2
    · exact order4_scale1_angle3
    · exact order4_scale1_angle4
    · exact order4_scale1_angle5
    · exact order4_scale1_angle6
  · fin_cases t
    · exact order4_scale2_angle0
    · exact order4_scale2_angle1
    · exact order4_scale2_angle2
    · exact order4_scale2_angle3
    · exact order4_scale2_angle4
    · exact order4_scale2_angle5
    · exact order4_scale2_angle6
  · fin_cases t
    · exact order4_scale3_angle0
    · exact order4_scale3_angle1
    · exact order4_scale3_angle2
    · exact order4_scale3_angle3
    · exact order4_scale3_angle4
    · exact order4_scale3_angle5
    · exact order4_scale3_angle6
  · fin_cases t
    · exact order4_scale4_angle0
    · exact order4_scale4_angle1
    · exact order4_scale4_angle2
    · exact order4_scale4_angle3
    · exact order4_scale4_angle4
    · exact order4_scale4_angle5
    · exact order4_scale4_angle6
  · fin_cases t
    · exact order4_scale5_angle0
    · exact order4_scale5_angle1
    · exact order4_scale5_angle2
    · exact order4_scale5_angle3
    · exact order4_scale5_angle4
    · exact order4_scale5_angle5
    · exact order4_scale5_angle6
  · fin_cases t
    · exact order4_scale6_angle0
    · exact order4_scale6_angle1
    · exact order4_scale6_angle2
    · exact order4_scale6_angle3
    · exact order4_scale6_angle4
    · exact order4_scale6_angle5
    · exact order4_scale6_angle6
  · fin_cases t
    · exact order4_scale7_angle0
    · exact order4_scale7_angle1
    · exact order4_scale7_angle2
    · exact order4_scale7_angle3
    · exact order4_scale7_angle4
    · exact order4_scale7_angle5
    · exact order4_scale7_angle6

theorem order4_agreement : TerminalRecordedJetAgreementAt false 2 :=
  PhysicalJetGrid.agreement_of_checks false 2
    (PhysicalJetGrid.checks_of_exact_cells false 2 order4_cells)

end SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid
