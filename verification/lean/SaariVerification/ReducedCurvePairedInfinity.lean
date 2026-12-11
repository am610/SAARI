import SaariVerification.InfinityPairedPotentials
import SaariVerification.OrbitPartialPotentials

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open scoped BigOperators LaurentSeries

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.signedDistanceIdeal.IsPrime]

/-- Every edge belongs to exactly one complementary pair. -/
def complementaryPairIndex (e : Fin 6) : Fin 3 :=
  ⟨min e.val e.rev.val, by
    have he := e.isLt
    have hr := Fin.val_rev e
    omega⟩

set_option synthInstance.maxHeartbeats 265000 in
theorem complementaryPotential_pairIndex (e : Fin 6) :
    q.complementaryPotential (complementaryPairIndex e) =
      (q.signedLength e)⁻¹ + (q.signedLength e.rev)⁻¹ := by
  fin_cases e <;> first | rfl | exact add_comm _ _

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 3000000 in
/-- An embedding of the signed-distance field transports the
complementary identities and bounded reciprocal forces. -/
theorem paired_infinity_reciprocal_data
    {B : Type} [Field B] [Algebra ℂ B] {D : B⸨X⸩ → B⸨X⸩} {I J U : B}
    (S : LaurentCircularNewtonianSystem B D I J U)
    (P : Fin 3 → ℝ) (hP : ∀ e, q.complementaryPotential e =
      algebraMap ℂ q.SignedDistanceField (P e : ℂ))
    (g : q.SignedDistanceField →ₐ[ℂ] B⸨X⸩)
    (hEdge : ∀ e, S.edge e = g (q.signedLength e))
    (hRegular : ∀ e l, l < 0 → (g (q.signedLength e)⁻¹).coeff l = 0) :
    (∀ a b, LaurentTermAt (S.w a b) 0 ((S.w a b).coeff 0)) ∧
      ∀ e, S.reciprocal e + S.reciprocal e.rev =
        HahnSeries.C (algebraMap ℂ B (P (complementaryPairIndex e) : ℂ)) := by
  constructor
  · have hW (e : Fin 6) : LaurentTermAt (S.reciprocal e) 0 ((S.reciprocal e).coeff 0) := by
      apply LaurentTermAt.of_coeffs
      rw [S.reciprocal_eq_inv_edge, hEdge, ← map_inv₀]
      exact hRegular e
    intro a b
    rcases NewtonianTrajectory.fourPairs_exhaustive a b with h | ⟨e, h | h⟩
    · subst b
      rw [S.diagonal]
      exact LaurentTermAt.of_coeffs (fun _ _ => HahnSeries.coeff_zero)
    · simpa only [LaurentCircularNewtonianSystem.reciprocal, h] using hW e
    · simpa only [LaurentCircularNewtonianSystem.reciprocal, h, S.symmetric b a] using hW e
  · intro e
    simp only [S.reciprocal_eq_inv_edge, hEdge, ← map_inv₀, ← map_add,
      ← q.complementaryPotential_pairIndex, hP, g.commutes, HahnSeries.algebraMap_apply',
      PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

end

end SaariVerification.NewtonianTrajectory
