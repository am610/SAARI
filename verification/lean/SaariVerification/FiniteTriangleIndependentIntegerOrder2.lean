import SaariVerification.FiniteTriangleIndependentIntegerOrder2Scale1Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder2Scale1Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder2Scale1Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder2Scale1Angle3
import SaariVerification.FiniteTriangleIndependentIntegerOrder2Scale2Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder2Scale2Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder2Scale2Angle2
import SaariVerification.FiniteTriangleIndependentIntegerOrder2Scale3Angle0
import SaariVerification.FiniteTriangleIndependentIntegerOrder2Scale3Angle1
import SaariVerification.FiniteTriangleIndependentIntegerOrder2Scale4Angle0

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid

theorem order2_agreement : TerminalRecordedJetAgreementAt true 0 := by
  apply agreement
  intro s t hs
  fin_cases s
  · fin_cases t
    · exact order2_scale1_angle0
    · exact order2_scale1_angle1
    · exact order2_scale1_angle2
    · exact order2_scale1_angle3
    · exact ((by decide : ¬ ((0 : ℕ) + 4 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((0 : ℕ) + 5 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((0 : ℕ) + 6 ≤ 3)) hs).elim
  · fin_cases t
    · exact order2_scale2_angle0
    · exact order2_scale2_angle1
    · exact order2_scale2_angle2
    · exact ((by decide : ¬ ((1 : ℕ) + 3 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((1 : ℕ) + 4 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((1 : ℕ) + 5 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((1 : ℕ) + 6 ≤ 3)) hs).elim
  · fin_cases t
    · exact order2_scale3_angle0
    · exact order2_scale3_angle1
    · exact ((by decide : ¬ ((2 : ℕ) + 2 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((2 : ℕ) + 3 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((2 : ℕ) + 4 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((2 : ℕ) + 5 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((2 : ℕ) + 6 ≤ 3)) hs).elim
  · fin_cases t
    · exact order2_scale4_angle0
    · exact ((by decide : ¬ ((3 : ℕ) + 1 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 2 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 3 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 4 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 5 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((3 : ℕ) + 6 ≤ 3)) hs).elim
  · fin_cases t
    · exact ((by decide : ¬ ((4 : ℕ) + 0 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 1 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 2 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 3 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 4 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 5 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((4 : ℕ) + 6 ≤ 3)) hs).elim
  · fin_cases t
    · exact ((by decide : ¬ ((5 : ℕ) + 0 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 1 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 2 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 3 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 4 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 5 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((5 : ℕ) + 6 ≤ 3)) hs).elim
  · fin_cases t
    · exact ((by decide : ¬ ((6 : ℕ) + 0 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 1 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 2 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 3 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 4 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 5 ≤ 3)) hs).elim
    · exact ((by decide : ¬ ((6 : ℕ) + 6 ≤ 3)) hs).elim

end SaariVerification.IndependentPhysicalShape.IntegerGrid
