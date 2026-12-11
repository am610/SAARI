import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale1Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale1Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale1Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale1Angle3
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale1Angle4
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale2Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale2Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale2Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale2Angle3
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale3Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale3Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale3Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale4Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale4Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder3Scale5Angle0

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid

theorem order3_agreement : TerminalRecordedJetAgreementAt true 1 := by
  apply agreement
  intro s t hs
  fin_cases s
  · fin_cases t
    · exact order3_scale1_angle0
    · exact order3_scale1_angle1
    · exact order3_scale1_angle2
    · exact order3_scale1_angle3
    · exact order3_scale1_angle4
    · exact ((by decide : ¬ ((0 : ℕ) + 5 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((0 : ℕ) + 6 ≤ 4)) hs).elim
  · fin_cases t
    · exact order3_scale2_angle0
    · exact order3_scale2_angle1
    · exact order3_scale2_angle2
    · exact order3_scale2_angle3
    · exact ((by decide : ¬ ((1 : ℕ) + 4 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((1 : ℕ) + 5 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((1 : ℕ) + 6 ≤ 4)) hs).elim
  · fin_cases t
    · exact order3_scale3_angle0
    · exact order3_scale3_angle1
    · exact order3_scale3_angle2
    · exact ((by decide : ¬ ((2 : ℕ) + 3 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((2 : ℕ) + 4 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((2 : ℕ) + 5 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((2 : ℕ) + 6 ≤ 4)) hs).elim
  · fin_cases t
    · exact order3_scale4_angle0
    · exact order3_scale4_angle1
    · exact ((by decide : ¬ ((3 : ℕ) + 2 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 3 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 4 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 5 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 6 ≤ 4)) hs).elim
  · fin_cases t
    · exact order3_scale5_angle0
    · exact ((by decide : ¬ ((4 : ℕ) + 1 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 2 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 3 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 4 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 5 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 6 ≤ 4)) hs).elim
  · fin_cases t
    · exact ((by decide : ¬ ((5 : ℕ) + 0 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 1 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 2 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 3 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 4 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 5 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 6 ≤ 4)) hs).elim
  · fin_cases t
    · exact ((by decide : ¬ ((6 : ℕ) + 0 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 1 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 2 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 3 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 4 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 5 ≤ 4)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 6 ≤ 4)) hs).elim

end SaariVerification.IndependentPhysicalShape.IntegerGrid
