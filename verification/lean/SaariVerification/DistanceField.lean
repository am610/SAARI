import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import SaariVerification.FourBodyDistanceRelations

/-!
The signed-distance function field when the closure is irreducible.
Its six reciprocal distances generate it, and it satisfies the
polynomial constraints supplied by the physical trajectory.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 150000

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)

/-- Signed edge length in the fraction field. -/
def signedLength (i : Fin 6) : q.SignedDistanceField :=
  algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField (q.signedEdge i)

variable [q.signedDistanceIdeal.IsPrime]

omit [q.signedDistanceIdeal.IsPrime] in
theorem signedLength_ne_zero {t : ℝ} (ht : t ∈ times) (i : Fin 6) : q.signedLength i ≠ 0 := by
  simpa only [signedLength, map_zero] using
    (IsFractionRing.injective q.SignedDistanceCoordinateRing q.SignedDistanceField).ne
      (q.signedEdge_ne_zero ht i)

theorem fourPairs_exhaustive (i j : Fin 4) :
    i = j ∨ ∃ e : Fin 6, fourPairs e = (i, j) ∨ fourPairs e = (j, i) := by
  have h : ∀ i j : Fin 4,
      i = j ∨ ∃ e : Fin 6, fourPairs e = (i, j) ∨ fourPairs e = (j, i) := by decide
  exact h i j

theorem signedLength_inverse_generates :
    IntermediateField.adjoin ℂ (Set.range (fun i => (q.signedLength i)⁻¹)) = ⊤ := by
  let F := IntermediateField.adjoin ℂ (Set.range (fun i => (q.signedLength i)⁻¹))
  have hlen (i : Fin 6) : q.signedLength i ∈ F := by
    have h : (q.signedLength i)⁻¹ ∈ F :=
      IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
    simpa only [inv_inv] using F.inv_mem h
  have hcoord (i j : Fin 4) :
      algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
        (q.signedCoordinate (i, j)) ∈ F := by
    rcases fourPairs_exhaustive i j with rfl | ⟨e, he | he⟩
    · simpa only [signedCoordinate_self, map_zero] using F.zero_mem
    · simpa only [signedLength, signedEdge, he] using hlen e
    · rw [q.signedCoordinate_comm i j]
      simpa only [signedLength, signedEdge, he] using hlen e
  have hring (z : q.SignedDistanceCoordinateRing) :
      algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField z ∈ F := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ q.signedDistanceIdeal z
    induction p using MvPolynomial.induction_on with
    | C c =>
      change algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
        (algebraMap ℂ q.SignedDistanceCoordinateRing c) ∈ F
      rw [← IsScalarTower.algebraMap_apply ℂ q.SignedDistanceCoordinateRing q.SignedDistanceField]
      exact F.algebraMap_mem c
    | add a b ha hb =>
      simpa only [map_add] using F.add_mem ha hb
    | mul_X a e ha =>
      simpa only [map_mul] using F.mul_mem ha (hcoord e.1 e.2)
  apply top_unique
  intro z _
  change z ∈ F
  obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective (A := q.SignedDistanceCoordinateRing) z
  rw [← he]
  exact F.div_mem (hring a) (hring b)

omit [q.signedDistanceIdeal.IsPrime] in
theorem signedLength_gram :
    doubledGram ((q.signedLength 0) ^ 2) ((q.signedLength 1) ^ 2) ((q.signedLength 2) ^ 2)
      ((q.signedLength 3) ^ 2) ((q.signedLength 4) ^ 2) ((q.signedLength 5) ^ 2) = 0 := by
  simpa [signedLength, doubledGram, map_ofNat] using
    congrArg (algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField) q.signedEdge_gram

omit [q.signedDistanceIdeal.IsPrime] in
theorem signedLength_inertia (hcenter : q.IsCentered) {t₀ : ℝ}
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) :
    (∑ i, (q.signedLength i) ^ 2) =
      algebraMap ℂ q.SignedDistanceField ((4 * q.moment t₀ : ℝ) : ℂ) := by
  simpa only [map_sum, map_pow, signedLength,
    ← IsScalarTower.algebraMap_apply ℂ q.SignedDistanceCoordinateRing q.SignedDistanceField] using
    congrArg (algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField)
      (q.signedEdge_inertia hcenter hI)

theorem signedLength_inverse_sum {t₀ : ℝ} (h₀ : t₀ ∈ times)
    (hU : ∀ t ∈ times, q.potential t = q.potential t₀) :
    (∑ i, (q.signedLength i)⁻¹) = algebraMap ℂ q.SignedDistanceField (q.potential t₀ : ℂ) := by
  have hp : (∏ i, q.signedLength i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => q.signedLength_ne_zero h₀ i)
  apply (mul_right_cancel₀ hp)
  rw [reciprocal_sum_mul_prod _ (q.signedLength_ne_zero h₀)]
  symm
  simpa only [map_mul, map_prod, map_sum, signedLength,
    ← IsScalarTower.algebraMap_apply ℂ q.SignedDistanceCoordinateRing q.SignedDistanceField] using
    congrArg (algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField)
      (q.signedEdge_potential hU)

end
end SaariVerification.NewtonianTrajectory
