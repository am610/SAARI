import SaariVerification.FiniteTriangleGoldenBoundedSlope

namespace SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid

open NewtonianTrajectory.RectangleCertificate TriangleJetCoefficients
noncomputable section

/-- Encode an explicitly supplied numerator polynomial using its Horner
value and a coefficient bound, with one positive common denominator. -/
def slopePolynomial (den : ℕ) (cs : List ℤ) : P :=
  let ds : BoundedSlopePolynomial.Digits radix :=
    ⟨polynomialOfCoefficients cs,hornerCoefficients radix cs,(cs.map Int.natAbs).sum,
      eval_polynomialOfCoefficients _ _,coefficientAbsSum_polynomialOfCoefficients_le _⟩
  if h : den ≠ 0 then BoundedSlopePolynomial.mk ⟨ds,den,h⟩ else 0

def seedAt (s t : Fin 7) :=
  let h : ℚ := s.val+1
  goldenConicSeedReplay ν (c shape) (c slope) (ν h) (ν h⁻¹)
    (PowerDenominatorFraction.inverse denominator) (ν (t.val : ℚ))
def scalars := (TriangleJetScalars.ofField ℚ).map ν

theorem row_eq {K : Type*} {x y : Row K}
    (h0 : x.x.1 = y.x.1) (h1 : x.x.2.1 = y.x.2.1) (h2 : x.x.2.2 = y.x.2.2)
    (h3 : x.y.1 = y.y.1) (h4 : x.y.2.1 = y.y.2.1) (h5 : x.y.2.2 = y.y.2.2)
    (h6 : x.wPlus = y.wPlus) (h7 : x.wMinus = y.wMinus)
    (h8 : x.r.1 = y.r.1) (h9 : x.r.2.1 = y.r.2.1) (h10 : x.r.2.2 = y.r.2.2)
    (h11 : x.e.1 = y.e.1) (h12 : x.e.2.1 = y.e.2.1) (h13 : x.e.2.2 = y.e.2.2) : x = y := by
  cases x
  cases y
  congr <;> first | assumption | (apply Prod.ext <;> first | assumption | (apply Prod.ext <;> assumption))

/-- Each checkpoint row can be verified independently, then reused in the
potential comparison without evaluating the previous rows again. -/
theorem cell_of_rows (i : Fin 4) (s t : Fin 7) (table : Array (Row F))
    (h0 : (ofReplayTable table).rowAt 0 = (ofSeed (seedAt s t)).rowAt 0)
    (hs : ∀ m < i.val+3, (ofReplayTable table).rowAt (m+1) =
      (stepWith scalars (seedAt s t) (ofReplayTable table) m).rowAt (m+1))
    (hv : let h : ℚ := s.val+1
      multiplierModel (ν (1/3)) (c shape) (c slope) i *
        ((ν h)^(i.val+3) * (ofReplayTable table).potentialCoeff (i.val+2)) = rhs i s t) :
    PhysicalJetGrid.ExactCell false i s t := by
  apply transfer
  have h := replayWithTable_agrees_of_rows scalars (seedAt s t) table (i.val+3) h0 hs
  have he : (ofReplayTable table).potentialCoeff (i.val+2) =
      (calculateWith scalars (seedAt s t) (i.val+3)).potentialCoeff (i.val+2) := by
    simp only [potentialCoeff, h.r _ _ (by omega : i.val+2+1 ≤ i.val+3),
      h.e _ _ (by omega : i.val+2 ≤ i.val+3)]
  change multiplierModel (ν (1/3)) (c shape) (c slope) i * ((ν ((s.val : ℚ)+1))^(i.val+3) *
    (ofReplayTable (calculateWithReplayTable scalars (seedAt s t) (i.val+2+1))).potentialCoeff (i.val+2)) = _
  rw [potentialCoeff_replayWith_ring_eq]
  change multiplierModel (ν (1/3)) (c shape) (c slope) i * ((ν ((s.val : ℚ)+1))^(i.val+3) *
    (calculateWith scalars (seedAt s t) (i.val+3)).potentialCoeff (i.val+2)) = _
  rw [← he]
  exact hv

end
end SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid
