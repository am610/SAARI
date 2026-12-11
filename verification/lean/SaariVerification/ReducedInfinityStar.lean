import SaariVerification.InfinityStarReindexedChart
import SaariVerification.ReducedCircularConservation
import SaariVerification.ReducedAdjacentReciprocals
import SaariVerification.ReducedCircularAcceleration
import SaariVerification.ReducedScaledCircularResidues

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open scoped BigOperators

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 15000000 in
/-- The reduced four-body equations give the exact equations of the
normalized star chart when its frame uses a maximal-pole reference edge. -/
theorem reducedField_infinite_star_false
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A B₀ : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    [CommRing B₀] [IsDomain B₀] [Algebra ℂ B₀] [Algebra.FiniteType ℂ B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower ℂ B₀ (IsLocalRing.ResidueField A)]
    (hDim : Algebra.trdeg ℂ (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (m : ℤ) (n : ℕ) (hn : 0 < n) (r : Fin 6 → A)
    (u₀ : Aˣ) (c : Fin 6 → IsLocalRing.ResidueField A) (pivot : Fin 6)
    (S : Finset (Fin 6)) (hSize : S.card = 3) (center : Fin 4)
    (hStar : ∀ e ∈ S, (fourPairs e).1 = center ∨ (fourPairs e).2 = center) :
    let F := q.ReducedPhaseFunctionField i j
    let f := algebraMap A F
    let g := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    (∀ a, f z ^ m * D (f a) ∈ f.range) →
    (∃ a, ∃ u : Aˣ, f z ^ m * D (f a) = f (u : A)) →
    ((∃ b : A, f z ^ m * D (f z) = f (z * b)) ∨ ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A)) →
    (∀ e, f (r e) = f z ^ n * g (q.signedLength e)) →
    (∃ v : Aˣ, f (v : A) = f z ^ n * g (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))) →
    (∀ e, c e = IsLocalRing.residue A (u₀ : A) * IsLocalRing.residue A (r e)) →
    (∀ e, e ∈ S ↔ c e ≠ 0) → c pivot = 1 →
    (∃ a, c a ∉ (algebraMap ℂ (IsLocalRing.ResidueField A)).range) →
    (∃ a b, a ≠ b ∧ a ∉ S ∧ b ∉ S ∧ z ^ (n + 1) ∣ r a ∧ z ^ (n + 1) ∣ r b) → False := by
  intro F f g D hReg hPrim hMode hr hRef hC hS hpiv hVar hZero
  let ℓ (e : Fin 6) := g (q.signedLength e)
  let v := q.reducedFieldCoordinate (i := i) (j := j)
  let ω := algebraMap ℂ F Complex.I * q.reducedFieldAngularRate (i := i) (j := j)
  let w (a b : Fin 4) := v (.inr (a, b))
  have hf := IsFractionRing.injective A F
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzρ : IsLocalRing.residue A z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr
    (hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z)
  obtain ⟨x, y, hx, hy, hSq, hX, hY, _⟩ :=
    q.reducedField_scaled_circular_residue_data hij ho hc ht₀ hcenter hI z hzρ n hn r hr hRef
  have hU : ∀ t ∈ times, q.potential t = q.potential t₀ :=
    fun t ht => (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  have hPot : (∑ e, (ℓ e)⁻¹) = algebraMap ℂ F (q.potential t₀ : ℂ) := by
    have he := congrArg g (q.signedLength_inverse_sum ht₀ hU)
    simpa only [ℓ, map_sum, map_inv₀, g.commutes] using he
  have hW (e : Fin 6) : w (fourPairs e).1 (fourPairs e).2 = (ℓ e)⁻¹ := by
    have hPairs : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
    have he : ℓ e = (w (fourPairs e).1 (fourPairs e).2)⁻¹ :=
      q.signedDistance_eq_inverse_reducedReciprocal hij (hPairs e)
    rw [he, inv_inv]
  have hSym (a b : Fin 4) : w a b = w b a := by
    by_cases h : a = b
    · rw [h]
    · exact q.reducedReciprocal_comm hij h
  have hInv : f z ^ (-(n : ℤ)) * f z ^ n = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hz₀)]
  have hPlus (a : Fin 4) :
      f z ^ (-(n : ℤ)) * f (x a) = v (.inl (0, a)) + algebraMap ℂ F Complex.I * v (.inl (1, a)) := by
    have he : f (x a) = f z ^ n * (v (.inl (0, a)) + Complex.I • v (.inl (1, a))) := hx a
    rw [he, ← mul_assoc, hInv, one_mul, Algebra.smul_def]
  have hMinus (a : Fin 4) :
      f z ^ (-(n : ℤ)) * f (y a) = v (.inl (0, a)) + algebraMap ℂ F (-Complex.I) * v (.inl (1, a)) := by
    have he : f (y a) = f z ^ n * (v (.inl (0, a)) - Complex.I • v (.inl (1, a))) := hy a
    rw [he, ← mul_assoc, hInv, one_mul, Algebra.smul_def, map_neg, neg_mul, sub_eq_add_neg]
  let X (a : Fin 4) := f z ^ (-(n : ℤ)) * f (x a)
  let Y (a : Fin 4) := f z ^ (-(n : ℤ)) * f (y a)
  let P (a : F) := D a + ω * a
  let M (a : F) := D a + (-ω) * a
  have hXPos (a : Fin 4) : X a = v (.inl (0, a)) + algebraMap ℂ F Complex.I * v (.inl (1, a)) := hPlus a
  have hYPos (a : Fin 4) : Y a = v (.inl (0, a)) - algebraMap ℂ F Complex.I * v (.inl (1, a)) := by
    dsimp only [Y]
    rw [hMinus, map_neg, neg_mul, sub_eq_add_neg]
  obtain ⟨hIF, hJ, hE⟩ := q.reducedField_circular_covariant_invariants hij ho hc ht₀ hI Complex.I Complex.I_sq
  have hIF' : (∑ a, X a * Y a) = algebraMap ℂ F (q.moment t₀ : ℂ) := by
    simpa only [hXPos, hYPos] using hIF
  have hJ' : (∑ a, (X a * M (Y a) - P (X a) * Y a)) =
      algebraMap ℂ F (-2 * Complex.I * (q.angular t₀ : ℂ)) := by
    simpa only [P, M, hXPos, hYPos] using hJ
  have hE' : (∑ a, P (X a) * M (Y a)) = algebraMap ℂ F (q.potential t₀ : ℂ) := by
    simpa only [P, M, hXPos, hYPos] using hE
  have hInertia : (∑ a, x a * y a) = z ^ (2 * n) * algebraMap ℂ A (q.moment t₀ : ℂ) := by
    have hScaleX (a : Fin 4) : f (x a) = f z ^ n * X a := by
      dsimp only [X]
      rw [← mul_assoc, mul_comm (f z ^ n), hInv, one_mul]
    have hScaleY (a : Fin 4) : f (y a) = f z ^ n * Y a := by
      dsimp only [Y]
      rw [← mul_assoc, mul_comm (f z ^ n), hInv, one_mul]
    apply hf
    change f (∑ a, x a * y a) = f (z ^ (2 * n) * algebraMap ℂ A (q.moment t₀ : ℂ))
    simp only [map_sum, map_mul, map_pow, hScaleX, hScaleY]
    calc
      (∑ a, (f z ^ n * X a) * (f z ^ n * Y a)) = (f z ^ n) ^ 2 * ∑ a, X a * Y a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        rw [hIF', ← pow_mul, mul_comm n 2]
        exact congrArg (f z ^ (2 * n) * ·) (IsScalarTower.algebraMap_apply ℂ A F (q.moment t₀ : ℂ))
  have hNZ (a : Fin 6) : r a ≠ 0 := by
    intro he
    have hh := hr a
    rw [he, map_zero] at hh
    exact mul_ne_zero (pow_ne_zero n hz₀) ((map_ne_zero_iff g g.injective).mpr
      (q.signedLength_ne_zero ht₀ a)) hh.symm
  have hI₀ : (q.moment t₀ : ℂ) ≠ 0 := by
    exact_mod_cast (q.moment_positive ht₀).ne'
  refine infinity_star_chart_false (B₀ := B₀) hDim D hz m n hn ω x y r ℓ w u₀ c pivot S hSize center hStar
    (q.moment t₀ : ℂ) (-2 * Complex.I * (q.angular t₀ : ℂ)) (q.potential t₀ : ℂ) (q.potential t₀ : ℂ) hI₀
    hReg hPrim hMode hX hY hInertia hNZ hr hSq hC hS hpiv hVar hZero hSym hW ?_ ?_ hIF' hJ' hE' hPot
  · intro a
    let X (b : Fin 4) := f z ^ (-(n : ℤ)) * f (x b)
    let T (b : F) := D b + ω * b
    change T (T (X a)) = ∑ b, (X b - X a) * w a b ^ 3
    simp only [X, hPlus]
    exact q.reducedField_circular_covariant_acceleration hij ho hc ⟨t₀, ht₀⟩ Complex.I Complex.I_sq a
  · intro a
    let Y (b : Fin 4) := f z ^ (-(n : ℤ)) * f (y b)
    let T (b : F) := D b + (-ω) * b
    change T (T (Y a)) = ∑ b, (Y b - Y a) * w a b ^ 3
    simp only [Y, hMinus, T]
    have hη : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    have hω : algebraMap ℂ F (-Complex.I) * q.reducedFieldAngularRate (i := i) (j := j) = -ω := by
      rw [map_neg, neg_mul]
    rw [← hω]
    exact q.reducedField_circular_covariant_acceleration hij ho hc ⟨t₀, ht₀⟩ (-Complex.I) hη a

end

end SaariVerification.NewtonianTrajectory
