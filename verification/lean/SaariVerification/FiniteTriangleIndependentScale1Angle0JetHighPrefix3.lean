import SaariVerification.FiniteTriangleIndependentScale1Angle0JetHighData
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetRow0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetRow1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal2Certified
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal3DensePositions
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal3Inner
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal3Exterior

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
theorem high_prefix3 : AgreeThrough 3 (ofReplayTable highTable) (calculateWith scalars (seedAt 0 0) 3) := by
  apply append_verified_prefix scalars (seedAt 0 0) table #[row4,row5,row6] 3 (by decide)
  apply replay_of_rows 0 0 table 3 row0_check
  intro m hm
  interval_cases m
  · exact row1_check
  · exact certified2_row
  · rw [stepWith_eq_of_localTerms _ _ _ _ staged3_x staged3_y staged3_wPlus staged3_wMinus local3_r local3_e]
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
