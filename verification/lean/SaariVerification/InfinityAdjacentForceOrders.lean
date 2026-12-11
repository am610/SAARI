import SaariVerification.DVRUniformizerOrder

namespace SaariVerification

open scoped BigOperators

/-- The singular part of the first edge's relative force has exact order
`-3s`. The second zero edge contributes only at higher order in this
circular direction, and the four polar lengths give a regular remainder. -/
theorem infinity_adjacent_strong_force_order
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [IsLocalRing A]
    [Field F] [Algebra k A]
    (f : A →+* F) {z : A} (hz₀ : f z ≠ 0) (hz : z ∈ IsLocalRing.maximalIdeal A)
    (s : ℕ) (hs : 0 < s) (a b : A) (ha : IsUnit a) (hb : b ∈ IsLocalRing.maximalIdeal A)
    (u v : Aˣ) (R : F) (hR : R ∈ f.range) :
    let w := f z ^ (-(s : ℤ)) * f (u : A)
    let w' := f z ^ (-(s : ℤ)) * f (v : A)
    HasUniformizerOrder f z (-2 * f a * w ^ 3 - f b * w' ^ 3 + R) (-(3 * (s : ℤ))) := by
  intro w w'
  have hTwo : IsUnit (-2 : A) := by
    simpa only [map_neg, map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (-2 : k) ≠ 0)).map (algebraMap k A)
  let c : A := -2 * a * (u : A) ^ 3
  let d : A := b * (v : A) ^ 3
  have hc : IsUnit c := (hTwo.mul ha).mul (u.isUnit.pow 3)
  have hd : d ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.maximalIdeal A).mul_mem_right _ hb
  have hcd : IsUnit (c - d) := by
    by_contra h
    have hSub : c - d ∈ IsLocalRing.maximalIdeal A := h
    have he := (IsLocalRing.maximalIdeal A).add_mem hSub hd
    rw [sub_add_cancel] at he
    exact he hc
  let e : ℤ := -(3 * (s : ℤ))
  have hp : (f z ^ (-(s : ℤ))) ^ 3 = f z ^ e := by
    rw [← zpow_natCast (f z ^ (-(s : ℤ))) 3, ← zpow_mul]
    congr 1
    omega
  have hExp : -2 * f a * w ^ 3 - f b * w' ^ 3 = f z ^ e * f (c - d) := by
    simp only [w, w', mul_pow, hp, map_sub, c, d, map_mul, map_pow, map_neg, map_ofNat]
    ring
  have hLead : HasUniformizerOrder f z (f z ^ e * f (c - d)) e := ⟨hcd.unit, by rw [hcd.unit_spec]⟩
  rw [hExp]
  exact hLead.add_regular hz₀ hz (by omega) hR

/-- A body joined only by polar lengths has scaled force divisible by
the cube of the reciprocal-length scale. -/
theorem infinity_polar_body_force_multiple
    {A F ι : Type*} [CommRing A] [Field F] [Fintype ι]
    (f : A →+* F) (z : A) (n : ℕ) (x : ι → A) (i : ι)
    (w : ι → F) (hW : ∀ j, ∃ u : A, w j = f z ^ n * f u) :
    ∃ r : A, (∑ j, (f (x j) - f (x i)) * w j ^ 3) = f z ^ (3 * n) * f r := by
  choose u hu using hW
  refine ⟨∑ j, (x j - x i) * u j ^ 3, ?_⟩
  simp only [hu, map_sum, map_mul, map_sub, map_pow, Finset.mul_sum, mul_pow, ← pow_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm 3 n]
  ring

end SaariVerification
