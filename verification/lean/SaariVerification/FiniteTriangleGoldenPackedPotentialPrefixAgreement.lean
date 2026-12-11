import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixChecks
import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior2

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

theorem agreesThroughOne : AgreeThrough 1 coefficients (calculateWith scalars seed 1) := by
  refine replayWithTable_agrees_of_rows scalars seed table 1 row0_checked ?_
  intro m hm
  interval_cases m
  exact row1_checked

theorem secondExteriorThird_eq_recorded :
    (calculateWith scalars seed 2).e 2 2 = coefficients.e 2 2 := by
  have hStep := stepWith_congr scalars seed agreesThroughOne
  exact (hStep.e 2 2 (by decide)).symm.trans
    ((reciprocals2 2).2.trans row2_exterior2_checked)

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
