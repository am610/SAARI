import SaariVerification.TrueTriplePositiveZeroPRows14Square0Check00
import SaariVerification.TrueTriplePositiveZeroPRows14Square0Check03
import SaariVerification.TrueTriplePositiveZeroPRows14Square0Check06
import SaariVerification.TrueTriplePositiveZeroPRows14Square0Check09
import SaariVerification.TrueTriplePositiveZeroPRows14Square0Check12

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

theorem innerSquare14_0_checked (n : ℕ) (hn : n ≤ 13) :
    powerSeriesConvolutionCoeff (edgeWith (ofRows prior14).x 0) (edgeWith (ofRows prior14).y 0) n = innerSquare14_0 n := by
  by_cases h2 : n ≤ 2
  · exact innerSquare14_0_checked00 n (by omega) h2
  by_cases h5 : n ≤ 5
  · exact innerSquare14_0_checked03 n (by omega) h5
  by_cases h8 : n ≤ 8
  · exact innerSquare14_0_checked06 n (by omega) h8
  by_cases h11 : n ≤ 11
  · exact innerSquare14_0_checked09 n (by omega) h11
  exact innerSquare14_0_checked12 n (by omega) hn

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
