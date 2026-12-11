import SaariVerification.TrueTripleReplaySeed

namespace SaariVerification.TrueTripleCoefficientTable.CartesianSeed

open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

private theorem phase_cube (A : CartesianSeed K) (hω : A.omega ^ 2 + A.omega + 1 = 0) (i : Fin 3) :
    A.phase i ^ 3 = 1 := by
  have h₃ : A.omega ^ 3 = 1 := by linear_combination (A.omega - 1) * hω
  fin_cases i
  · exact one_pow 3
  · exact h₃
  · change (A.omega ^ 2) ^ 3 = 1
    rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, h₃, one_pow]

private theorem phase_edge (A : CartesianSeed K) (hω : A.omega ^ 2 + A.omega + 1 = 0) (i : Fin 3) :
    triangleCircularDifferences (fun j => -(A.omega + 2) / 3 * A.phase j) i = A.phase i := by
  let w := A.omega
  change w ^ 2 + w + 1 = 0 at hω
  fin_cases i
  · change -(w + 2) / 3 * w - -(w + 2) / 3 * 1 = 1
    linear_combination -hω / 3
  · change -(w + 2) / 3 * w ^ 2 - -(w + 2) / 3 * w = w
    linear_combination -w * hω / 3
  · change -(w + 2) / 3 * 1 - -(w + 2) / 3 * w ^ 2 = w ^ 2
    linear_combination (w - 2) * hω / 3

private theorem fieldScalars (A : CartesianSeed K) (T : TrueTripleCoefficientTable K)
    (hω : A.omega ^ 2 + A.omega + 1 = 0)
    (hx : ∀ i, T.x i 0 = -(A.omega + 2) / 3 * A.phase i)
    (hy : ∀ i, T.y i 0 = -(A.omega + 2) / 3 * A.phase i)
    (hExterior : (4 * T.p 0) * (4 * T.q 0) = 1) : A.scalars (Rat.castHom K) = Scalars.ofField T := by
  have hX (i : Fin 3) : edge T.x i 0 = A.phase i := by
    unfold edge
    simp only [hx, phase_edge A hω]
  have hY (i : Fin 3) : edge T.y i 0 = A.phase i := by
    unfold edge
    simp only [hy, phase_edge A hω]
  have hSquare (i : Fin 3) : (edge T.x i 0 * edge T.y i 0)⁻¹ = A.phase i := by
    rw [hX, hY, ← pow_two]
    have h₃ := phase_cube A hω i
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ, h₃])
  have hOuter (i : Fin 3) : (separation T.p T.x i 0 * separation T.q T.y i 0)⁻¹ = 1 := by
    simp only [separation, show ¬(2 : ℕ) ≤ 0 by decide, if_false, sub_zero, hExterior, inv_one]
  refine Scalars.ext ?_ ?_ (funext fun n => ?_) (funext fun n => ?_) (funext fun n => ?_)
    (funext fun n => ?_) (funext fun i => (hSquare i).symm) (funext fun i => (hOuter i).symm)
  all_goals simp only [scalars, Scalars.ofField, map_inv₀, map_mul, map_div₀, map_add, map_sub, map_natCast, map_ofNat, map_one]

set_option maxHeartbeats 13000000 in
/-- A table with the normalized starting rows has the same inertia
coefficients as the finite replay. -/
theorem inertiaCoeff_eq_replay (A : CartesianSeed K) (T : TrueTripleCoefficientTable K) (hT : T.SatisfiesRecurrence)
    (hω : A.omega ^ 2 + A.omega + 1 = 0)
    (hx : ∀ i, T.x i 0 = -(A.omega + 2) / 3 * A.phase i)
    (hy : ∀ i, T.y i 0 = -(A.omega + 2) / 3 * A.phase i)
    (hExterior : (4 * T.p 0) * (4 * T.q 0) = 1)
    (hRow : A.row (Rat.castHom K) = T.rowAt 0)
    (h₂ : ∀ i, (A.resonance (Rat.castHom K)).x₂ i = T.x i 2 ∧ (A.resonance (Rat.castHom K)).y₂ i = T.y i 2)
    (h₃ : (A.resonance (Rat.castHom K)).p₃ = T.p 3 ∧ (A.resonance (Rat.castHom K)).q₃ = T.q 3)
    (n : ℕ) : T.inertiaCoeff n = A.replayInertia (Rat.castHom K) n := by
  unfold replayInertia
  rw [fieldScalars A T hω hx hy hExterior, hRow]
  exact inertiaCoeff_agree (replay_agrees T hT _ h₂ h₃ n)

end SaariVerification.TrueTripleCoefficientTable.CartesianSeed
