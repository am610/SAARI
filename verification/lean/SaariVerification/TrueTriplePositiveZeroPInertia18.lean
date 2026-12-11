import SaariVerification.TrueTriplePositiveZeroPInertia18Exteriorp15
import SaariVerification.TrueTriplePositiveZeroPInertia18Exteriorp16
import SaariVerification.TrueTriplePositiveZeroPInertia18Exteriorp17
import SaariVerification.TrueTriplePositiveZeroPInertia18Exteriorp18
import SaariVerification.TrueTriplePositiveZeroPInertia18Exteriorq15
import SaariVerification.TrueTriplePositiveZeroPInertia18Exteriorq16
import SaariVerification.TrueTriplePositiveZeroPInertia18Exteriorq17
import SaariVerification.TrueTriplePositiveZeroPInertia18Exteriorq18
import SaariVerification.TrueTriplePositiveZeroPInertia18Inner0
import SaariVerification.TrueTriplePositiveZeroPInertia18Inner1
import SaariVerification.TrueTriplePositiveZeroPInertia18Inner2
import SaariVerification.TrueTriplePositiveZeroPInertia18Exterior
import SaariVerification.TrueTripleSymbolicRowsData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

open scoped BigOperators

theorem exterior18p_checked (j : ℕ) (hj : j ≤ 18) :
    shortExteriorColumn (initial.scalars rational) inertiaPrefixTable inertiaFinalTable
      TrueTripleCoefficientTable.p inertiaPrefixTable.x (initial.resonance rational).p₃ 13 j = exterior18p j := by
  by_cases h : j ≤ 14
  · simp only [shortExteriorColumn, exterior18p, if_pos h]
  · have hl : 15 ≤ j := by omega
    interval_cases j
    · exact exterior18p15_checked
    · exact exterior18p16_checked
    · exact exterior18p17_checked
    · exact exterior18p18_checked

theorem exterior18q_checked (j : ℕ) (hj : j ≤ 18) :
    shortExteriorColumn (initial.scalars rational) inertiaPrefixTable inertiaFinalTable
      TrueTripleCoefficientTable.q inertiaPrefixTable.y (initial.resonance rational).q₃ 13 j = exterior18q j := by
  by_cases h : j ≤ 14
  · simp only [shortExteriorColumn, exterior18q, if_pos h]
  · have hl : 15 ≤ j := by omega
    interval_cases j
    · exact exterior18q15_checked
    · exact exterior18q16_checked
    · exact exterior18q17_checked
    · exact exterior18q18_checked

set_option maxRecDepth 24000 in
theorem shortInertia18_checked :
    shortInertia (initial.scalars rational) (initial.resonance rational) prior14 row14 13 = positiveZeroP18 := by
  rw [shortInertia_eq_add_convolutions _ _ _ _ _ exterior18p exterior18q exterior18p_checked exterior18q_checked]
  change 12 * powerSeriesConvolutionCoeff exterior18p exterior18q 18 +
    (∑ i, powerSeriesConvolutionCoeff (inertiaFinalTable.x i) (inertiaFinalTable.y i) 14) = _
  rw [exteriorInertia18_checked, Fin.sum_univ_three, innerInertia18_0_checked,
    innerInertia18_1_checked, innerInertia18_2_checked]
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
