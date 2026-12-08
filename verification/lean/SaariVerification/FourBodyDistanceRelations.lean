import SaariVerification.SignedDistances
import SaariVerification.GramChart

/-!
The Gram, inertia and potential equations in the actual signed-distance
coordinate ring of a centered trajectory. The potential equation is
cleared only by the six nonzero physical edge lengths.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)

/-- One of the six distinct signed edge coordinates. -/
def signedEdge (i : Fin 6) : q.SignedDistanceCoordinateRing :=
  q.signedCoordinate (fourPairs i)

@[simp] theorem eval_signedEdge (t : ℝ) (ht : t ∈ times) (i : Fin 6) :
    q.evalSignedCoordinateRing t ht (q.signedEdge i) = q.fourDistance t i :=
  q.eval_signedCoordinate t ht (fourPairs i)

theorem signedEdge_ne_zero {t : ℝ} (ht : t ∈ times) (i : Fin 6) : q.signedEdge i ≠ 0 := by
  intro h
  have he := congrArg (q.evalSignedCoordinateRing t ht) h
  have hr : (q.fourDistance t i : ℂ) = 0 := by simpa using he
  exact (q.fourDistance_pos ht i).ne' (Complex.ofReal_eq_zero.mp hr)

theorem signedEdge_gram :
    doubledGram ((q.signedEdge 0) ^ 2) ((q.signedEdge 1) ^ 2) ((q.signedEdge 2) ^ 2)
      ((q.signedEdge 3) ^ 2) ((q.signedEdge 4) ^ 2) ((q.signedEdge 5) ^ 2) = 0 := by
  apply q.signedCoordinateRing_ext
  intro t ht
  have hreal : doubledGram ((q.fourDistance t 0) ^ 2) ((q.fourDistance t 1) ^ 2)
      ((q.fourDistance t 2) ^ 2) ((q.fourDistance t 3) ^ 2)
      ((q.fourDistance t 4) ^ 2) ((q.fourDistance t 5) ^ 2) = 0 := by
    simpa [fourDistance, fourPairs, newtonDistance_sq] using
      planarGram_zero (q.x t 0, q.y t 0) (q.x t 1, q.y t 1)
        (q.x t 2, q.y t 2) (q.x t 3, q.y t 3)
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hreal
  simpa [doubledGram, map_ofNat] using hc

theorem signedEdge_inertia (hcenter : q.IsCentered) {t₀ : ℝ}
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) :
    (∑ i, (q.signedEdge i) ^ 2) =
      algebraMap ℂ q.SignedDistanceCoordinateRing ((4 * q.moment t₀ : ℝ) : ℂ) := by
  apply q.signedCoordinateRing_ext
  intro t ht
  simp only [map_sum, map_pow, eval_signedEdge, AlgHom.commutes]
  change (∑ i, (q.fourDistance t i : ℂ) ^ 2) = ((4 * q.moment t₀ : ℝ) : ℂ)
  exact_mod_cast ((q.sum_fourDistance_sq hcenter ht).trans
    (congrArg (fun v : ℝ => 4 * v) (hI t ht)))

theorem reciprocal_sum_mul_prod {K E : Type*} [Field K] [Fintype E] [DecidableEq E] (r : E → K)
    (h : ∀ i, r i ≠ 0) :
    (∑ i, (r i)⁻¹) * (∏ i, r i) =
      ∑ i, ∏ j ∈ Finset.univ.erase i, r j := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hprod := Finset.prod_erase_mul (Finset.univ : Finset E) r (Finset.mem_univ i)
  calc
    (r i)⁻¹ * (∏ j, r j) = (r i)⁻¹ * ((∏ j ∈ Finset.univ.erase i, r j) * r i) := by
      rw [hprod]
    _ = (∏ j ∈ Finset.univ.erase i, r j) * ((r i)⁻¹ * r i) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (h i), mul_one]

theorem signedEdge_potential {t₀ : ℝ} (hU : ∀ t ∈ times, q.potential t = q.potential t₀) :
    algebraMap ℂ q.SignedDistanceCoordinateRing (q.potential t₀ : ℂ) *
      (∏ i, q.signedEdge i) =
        ∑ i, ∏ j ∈ Finset.univ.erase i, q.signedEdge j := by
  apply q.signedCoordinateRing_ext
  intro t ht
  simp only [map_mul, map_prod, map_sum, eval_signedEdge, AlgHom.commutes]
  change (q.potential t₀ : ℂ) * (∏ i, (q.fourDistance t i : ℂ)) = _
  have hreal := reciprocal_sum_mul_prod (q.fourDistance t) (fun i => (q.fourDistance_pos ht i).ne')
  rw [q.sum_fourDistance_inv t, hU t ht] at hreal
  exact_mod_cast hreal

end
end SaariVerification.NewtonianTrajectory
