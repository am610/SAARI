import SaariVerification.ReducedScaledReferenceFrame
import SaariVerification.DistanceField

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open scoped BigOperators

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 4600 in
set_option maxHeartbeats 14200000 in
/-- Scaling by a positive power of the local parameter gives centered
regular circular columns with zero leading inertia. -/
theorem reducedField_scaled_circular_residue_data
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    (z : A) (hzρ : IsLocalRing.residue A z = 0) (n : ℕ) (hn : 0 < n) (r : Fin 6 → A) :
    let L := q.ReducedPhaseFunctionField i j
    let g := IsScalarTower.toAlgHom ℂ A L
    let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let ℓ (a d : Fin 4) := b (algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, d)))
    let s := g z ^ n
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let ρ := IsLocalRing.residue A
    (∀ a : Fin 6, g (r a) = s * ℓ (fourPairs a).1 (fourPairs a).2) →
    (∃ u : Aˣ, g (u : A) = s * ℓ i j) →
    ∃ x y : Fin 4 → A,
      (∀ a, g (x a) = s * (v (.inl (0, a)) + Complex.I • v (.inl (1, a)))) ∧
      (∀ a, g (y a) = s * (v (.inl (0, a)) - Complex.I • v (.inl (1, a)))) ∧
      (∀ a, let i := (fourPairs a).1; let j := (fourPairs a).2
        r a ^ 2 = (x i - x j) * (y i - y j)) ∧
      (∑ a, x a) = 0 ∧ (∑ a, y a) = 0 ∧ (∑ a, ρ (x a) * ρ (y a)) = 0 := by
  intro L g b ℓ s v ρ hLength hRef
  change ρ z = 0 at hzρ
  have hgInj : Function.Injective g := IsFractionRing.injective A L
  have hAll (a d : Fin 4) : s * ℓ a d ∈ (algebraMap A L).range := by
    rcases fourPairs_exhaustive a d with h | ⟨edge, h | h⟩
    · subst d
      simp only [ℓ, q.signedCoordinate_self, map_zero, mul_zero]
      exact (algebraMap A L).range.zero_mem
    · have he := hLength edge
      rw [h] at he
      exact ⟨r edge, he⟩
    · have hSym : ℓ a d = ℓ d a := congrArg (fun h => b (algebraMap _ _ h)) (q.signedCoordinate_comm a d)
      rw [hSym]
      have he := hLength edge
      rw [h] at he
      exact ⟨r edge, he⟩
  have hPos := q.reducedField_scaled_positions_regular hij hcenter s hAll hRef
  have hPlus (a : Fin 4) : ∃ x : A, g x = s * (v (.inl (0, a)) + Complex.I • v (.inl (1, a))) := by
    obtain ⟨x, hx⟩ := (hPos a).1
    obtain ⟨y, hy⟩ := (hPos a).2
    refine ⟨x + Complex.I • y, ?_⟩
    change g x = s * v (.inl (0, a)) at hx
    change g y = s * v (.inl (1, a)) at hy
    simp only [Algebra.smul_def, map_add, map_mul, hx, hy, g.commutes]
    ring
  have hMinus (a : Fin 4) : ∃ y : A, g y = s * (v (.inl (0, a)) - Complex.I • v (.inl (1, a))) := by
    obtain ⟨x, hx⟩ := (hPos a).1
    obtain ⟨y, hy⟩ := (hPos a).2
    refine ⟨x - Complex.I • y, ?_⟩
    change g x = s * v (.inl (0, a)) at hx
    change g y = s * v (.inl (1, a)) at hy
    simp only [Algebra.smul_def, map_sub, map_mul, hx, hy, g.commutes]
    ring
  choose x hx using hPlus
  choose y hy using hMinus
  have hη : (algebraMap ℂ L Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  refine ⟨x, y, hx, hy, ?_, ?_, ?_, ?_⟩
  · intro a i j
    apply hgInj
    have hSq := q.reducedField_signedDistance_sq hij i j
    change _ = ℓ i j ^ 2 at hSq
    have hr' : g (r a) = s * ℓ i j := hLength a
    simp only [map_pow, map_mul, map_sub, hr', hx, hy, mul_pow, ← hSq, Algebra.smul_def]
    linear_combination (s ^ 2 * (v (.inl (1, i)) - v (.inl (1, j))) ^ 2) * hη
  · obtain ⟨hX, hY⟩ := q.reducedField_centered hij hcenter
    change (∑ a, v (.inl (0, a))) = 0 at hX
    change (∑ a, v (.inl (1, a))) = 0 at hY
    apply hgInj
    simp only [map_sum, map_zero, hx, ← Finset.mul_sum, Finset.sum_add_distrib, Algebra.smul_def, hX, hY,
      mul_zero, add_zero]
  · obtain ⟨hX, hY⟩ := q.reducedField_centered hij hcenter
    change (∑ a, v (.inl (0, a))) = 0 at hX
    change (∑ a, v (.inl (1, a))) = 0 at hY
    apply hgInj
    simp only [map_sum, map_zero, hy, ← Finset.mul_sum, Finset.sum_sub_distrib, Algebra.smul_def, hX, hY,
      mul_zero, sub_zero]
  · have hM := (q.reducedField_invariants hij ho hc ht₀ hI).1
    change (∑ a, (v (.inl (0, a)) ^ 2 + v (.inl (1, a)) ^ 2)) = algebraMap ℂ L (q.moment t₀ : ℂ) at hM
    have hMoment : (∑ a, x a * y a) = z ^ (2 * n) * algebraMap ℂ A (q.moment t₀ : ℂ) := by
      apply hgInj
      simp only [map_sum, map_mul, map_pow, hx, hy, g.commutes]
      have he (a : Fin 4) :
          (s * (v (.inl (0, a)) + Complex.I • v (.inl (1, a)))) *
            (s * (v (.inl (0, a)) - Complex.I • v (.inl (1, a)))) =
          s ^ 2 * (v (.inl (0, a)) ^ 2 + v (.inl (1, a)) ^ 2) := by
        simp only [Algebra.smul_def]
        linear_combination (-(s ^ 2 * v (.inl (1, a)) ^ 2)) * hη
      simp only [he, ← Finset.mul_sum, hM, s, ← pow_mul, mul_comm n 2]
    have he := congrArg ρ hMoment
    simpa only [map_sum, map_mul, map_pow, hzρ, zero_pow (show 2 * n ≠ 0 by omega), zero_mul] using he

end

end SaariVerification.NewtonianTrajectory
