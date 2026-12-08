import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale1Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale1Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale1Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale1Angle3
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale1Angle4
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale1Angle5
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale1Angle6
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale2Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale2Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale2Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale2Angle3
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale2Angle4
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale2Angle5
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale3Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale3Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale3Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale3Angle3
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale3Angle4
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale4Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale4Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale4Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale4Angle3
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale5Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale5Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale5Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale6Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale6Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder5Scale7Angle0

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid

theorem order5_agreement : TerminalRecordedJetAgreementAt true 3 := by
  apply agreement
  intro s t hs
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
    · exact ((by decide : ¬ ((1 : ℕ) + 6 ≤ 6)) hs).elim
  · fin_cases t
    · exact order5_scale3_angle0
    · exact order5_scale3_angle1
    · exact order5_scale3_angle2
    · exact order5_scale3_angle3
    · exact order5_scale3_angle4
    · exact ((by decide : ¬ ((2 : ℕ) + 5 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((2 : ℕ) + 6 ≤ 6)) hs).elim
  · fin_cases t
    · exact order5_scale4_angle0
    · exact order5_scale4_angle1
    · exact order5_scale4_angle2
    · exact order5_scale4_angle3
    · exact ((by decide : ¬ ((3 : ℕ) + 4 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 5 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 6 ≤ 6)) hs).elim
  · fin_cases t
    · exact order5_scale5_angle0
    · exact order5_scale5_angle1
    · exact order5_scale5_angle2
    · exact ((by decide : ¬ ((4 : ℕ) + 3 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 4 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 5 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 6 ≤ 6)) hs).elim
  · fin_cases t
    · exact order5_scale6_angle0
    · exact order5_scale6_angle1
    · exact ((by decide : ¬ ((5 : ℕ) + 2 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 3 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 4 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 5 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 6 ≤ 6)) hs).elim
  · fin_cases t
    · exact order5_scale7_angle0
    · exact ((by decide : ¬ ((6 : ℕ) + 1 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 2 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 3 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 4 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 5 ≤ 6)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 6 ≤ 6)) hs).elim

end SaariVerification.IndependentPhysicalShape.IntegerGrid
