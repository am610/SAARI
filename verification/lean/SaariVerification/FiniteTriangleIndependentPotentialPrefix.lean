import SaariVerification.FiniteTriangleIndependentCheckpointData

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
open TriangleJetCoefficients
noncomputable section

/-- Certify a physical sample from the recurrence through its own order,
the next inner positions and reciprocals, and the archived potential value. -/
theorem cell_of_inner_prefix (i : Fin 4) (s t : Fin 7) (table : Array (Row Frac))
    (h : AgreeThrough (i.val+2) (ofReplayTable table) (calculateWith scalars (seedAt s t) (i.val+2)))
    (hx : ∀ k, (localTerms scalars (seedAt s t) (ofReplayTable table) (i.val+2)).x k =
      (ofReplayTable table).x k (i.val+3))
    (hy : ∀ k, (localTerms scalars (seedAt s t) (ofReplayTable table) (i.val+2)).y k =
      (ofReplayTable table).y k (i.val+3))
    (hr : ∀ k, (localTerms scalars (seedAt s t) (ofReplayTable table) (i.val+2)).r k =
      (ofReplayTable table).r k (i.val+3))
    (hv : multiplierValue i * ((rational ((s.val : ℚ)+1))^(i.val+3) *
      (ofReplayTable table).potentialCoeff (i.val+2)) = rhs i s t) : lhs i s t = rhs i s t := by
  have he := (stepWith_potential_of_innerTerms scalars (seedAt s t) (ofReplayTable table) (i.val+2) hx hy hr).symm.trans
    (potentialCoeff_stepWith_eq_of_prefix scalars (seedAt s t) (ofReplayTable table) (i.val+2) h)
  change multiplierValue i * ((rational ((s.val : ℚ)+1))^(i.val+3) *
    (ofReplayTable (calculateWithReplayTable scalars (seedAt s t) (i.val+2+1))).potentialCoeff (i.val+2)) = _
  rw [potentialCoeff_replayWith_ring_eq]
  rw [he] at hv
  exact hv
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
