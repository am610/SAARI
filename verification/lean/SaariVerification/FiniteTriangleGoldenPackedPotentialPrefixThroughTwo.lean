import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixInner
import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior0
import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior1
import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior2

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem row2_exterior_checked (i : Fin 3) : (checkedStep 1).e i 2 = coefficients.e i 2 := by
  rw [(reciprocals2 i).2]
  fin_cases i
  · exact row2_exterior0_checked
  · exact row2_exterior1_checked
  · exact row2_exterior2_checked

theorem row2_checked : coefficients.rowAt 2 = (checkedStep 1).rowAt 2 := by
  simp only [rowAt, position2_x, position2_y, position2_wPlus, position2_wMinus,
    row2_inner_checked, row2_exterior_checked]

theorem agreesThroughTwo : AgreeThrough 2 coefficients (calculateWith scalars seed 2) := by
  refine replayWithTable_agrees_of_rows scalars seed table 2 row0_checked ?_
  intro m hm
  interval_cases m
  · exact row1_checked
  · exact row2_checked

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
