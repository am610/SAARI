import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale1Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale1Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale1Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale1Angle3
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale1Angle4
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale1Angle5
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale2Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale2Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale2Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale2Angle3
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale2Angle4
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale3Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale3Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale3Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale3Angle3
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale4Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale4Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale4Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale5Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale5Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder4Scale6Angle0

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid

theorem order4_agreement : TerminalRecordedJetAgreementAt true 2 := by
  apply agreement
  intro s t hs
  fin_cases s
  · fin_cases t
    · exact order4_scale1_angle0
    · exact order4_scale1_angle1
    · exact order4_scale1_angle2
    · exact order4_scale1_angle3
    · exact order4_scale1_angle4
    · exact order4_scale1_angle5
    · exact ((by decide : ¬ ((0 : ℕ) + 6 ≤ 5)) hs).elim
  · fin_cases t
    · exact order4_scale2_angle0
    · exact order4_scale2_angle1
    · exact order4_scale2_angle2
    · exact order4_scale2_angle3
    · exact order4_scale2_angle4
    · exact ((by decide : ¬ ((1 : ℕ) + 5 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((1 : ℕ) + 6 ≤ 5)) hs).elim
  · fin_cases t
    · exact order4_scale3_angle0
    · exact order4_scale3_angle1
    · exact order4_scale3_angle2
    · exact order4_scale3_angle3
    · exact ((by decide : ¬ ((2 : ℕ) + 4 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((2 : ℕ) + 5 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((2 : ℕ) + 6 ≤ 5)) hs).elim
  · fin_cases t
    · exact order4_scale4_angle0
    · exact order4_scale4_angle1
    · exact order4_scale4_angle2
    · exact ((by decide : ¬ ((3 : ℕ) + 3 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 4 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 5 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 6 ≤ 5)) hs).elim
  · fin_cases t
    · exact order4_scale5_angle0
    · exact order4_scale5_angle1
    · exact ((by decide : ¬ ((4 : ℕ) + 2 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 3 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 4 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 5 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 6 ≤ 5)) hs).elim
  · fin_cases t
    · exact order4_scale6_angle0
    · exact ((by decide : ¬ ((5 : ℕ) + 1 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 2 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 3 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 4 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 5 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 6 ≤ 5)) hs).elim
  · fin_cases t
    · exact ((by decide : ¬ ((6 : ℕ) + 0 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 1 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 2 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 3 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 4 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 5 ≤ 5)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 6 ≤ 5)) hs).elim

end SaariVerification.IndependentPhysicalShape.IntegerGrid
