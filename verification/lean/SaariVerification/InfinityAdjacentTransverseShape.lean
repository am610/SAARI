import SaariVerification.InfinityAdjacentCircularColumns
import SaariVerification.InfinityAdjacentForceBounds

namespace SaariVerification

open scoped BigOperators

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 11500000 in
/-- The two possible circular orientations of a centered four-pole
shape with adjacent zeros both contradict the transverse force orders. -/
theorem transverse_adjacent_four_poles_false_of_shape
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Algebra k F] [IsScalarTower k A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (d : Aˣ)
    (n s : ℕ) (hn : 0 < n) (hs : 0 < s) (u v : Aˣ)
    (ω : F) (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → F) :
    let f := algebraMap A F
    let ρ := IsLocalRing.residue A
    let a := ρ ∘ x
    let b := ρ ∘ y
    let X (i : Fin 4) := f z ^ (-(n : ℤ)) * f (x i)
    let Y (i : Fin 4) := f z ^ (-(n : ℤ)) * f (y i)
    let P (a : F) := D a + ω * a
    let M (a : F) := D a + (-ω) * a
    (∀ u, f z ^ m * D (f u) ∈ f.range) → f z ^ m * D (f z) = f (d : A) →
    (∑ i, a i) = 0 → (∑ i, b i) = 0 → (∑ i, a i * b i) = 0 →
    (a 1 - a 0) * (b 1 - b 0) = 0 → (a 2 - a 0) * (b 2 - b 0) = 0 →
    (a 1 - a 2) * (b 1 - b 2) ≠ 0 →
    w 0 1 = f z ^ (-(s : ℤ)) * f (u : A) → w 0 2 = f z ^ (-(s : ℤ)) * f (v : A) → w 1 0 = w 0 1 →
    w 1 2 ∈ f.range → w 1 3 ∈ f.range → w 0 3 ∈ f.range → (∀ i, w 3 i ∈ f.range) →
    (∀ i, P (P (X i)) = ∑ j, (X j - X i) * w i j ^ 3) →
    (∀ i, M (M (Y i)) = ∑ j, (Y j - Y i) * w i j ^ 3) → False := by
  intro f ρ a b X Y P M hReg hTrans hA hB hI hZero₁ hZero₂ hCross h01 h02 h10 h12 h13 h03 hW hPlus hMinus
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  rcases infinity_adjacent_circular_orientation a b hZero₁ hZero₂ hCross with h | h
  · obtain ⟨_, hx, hy⟩ := infinity_adjacent_relative_inertia a b hA hB hI h.1.2 h.2.2 h.1.1 h.2.1
    have hLarge : IsUnit (x 1 - x 0) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
      change ρ (x 1 - x 0) ≠ 0
      rw [map_sub]
      exact h.1.1)
    have hSmall : x 2 - x 0 ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.residue_eq_zero_iff _).mp (by
      change ρ (x 2 - x 0) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr h.2.2)
    exact transverse_adjacent_four_poles_false D hz m d n s hn hs u v ω x y w hReg hTrans hLarge hSmall
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hx) ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hy)
      h01 h02 h10 h12 h13 h03 hW hPlus hMinus
  · have hI' : (∑ i, b i * a i) = 0 := by simpa only [mul_comm] using hI
    obtain ⟨_, hy, hx⟩ := infinity_adjacent_relative_inertia b a hB hA hI' h.1.2 h.2.2 h.1.1 h.2.1
    have hLarge : IsUnit (y 1 - y 0) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
      change ρ (y 1 - y 0) ≠ 0
      rw [map_sub]
      exact h.1.1)
    have hSmall : y 2 - y 0 ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.residue_eq_zero_iff _).mp (by
      change ρ (y 2 - y 0) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr h.2.2)
    refine transverse_adjacent_four_poles_false D hz m d n s hn hs u v (-ω) y x w hReg hTrans hLarge hSmall
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hy) ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hx)
      h01 h02 h10 h12 h13 h03 hW hMinus ?_
    simpa only [neg_neg] using hPlus

end SaariVerification
