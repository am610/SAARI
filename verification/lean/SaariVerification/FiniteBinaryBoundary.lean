import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic

/-!
If precisely two signed distances vanish and the potential is regular,
their reciprocal poles cancel. The ratio of the two distances is a
unit with residue minus one, so their vanishing orders agree.
-/
namespace SaariVerification

private theorem binary_sum_eq_mul_of_reciprocals {A K : Type*} [CommRing A] [Field K]
    (f : A →+* K) (hf : Function.Injective f) {a b c : A} (ha : f a ≠ 0) (hb : f b ≠ 0)
    (hc : f c = (f a)⁻¹ + (f b)⁻¹) : a + b = c * a * b := by
  apply hf
  simp only [map_add, map_mul, hc]
  field_simp [ha, hb]
  ring

theorem binary_boundary_opposite_leading_lengths {A K : Type*} [CommRing A] [IsLocalRing A]
    [Field K] (f : A →+* K) (hf : Function.Injective f) {a b : A} (ha₀ : a ≠ 0) (hb₀ : b ≠ 0)
    (ha : a ∈ IsLocalRing.maximalIdeal A)
    (hPotential : (f a)⁻¹ + (f b)⁻¹ ∈ f.range) :
    ∃ u : Aˣ, a = b * (u : A) ∧ IsLocalRing.residue A (u : A) = -1 := by
  obtain ⟨c, hc⟩ := hPotential
  have haK : f a ≠ 0 := (map_ne_zero_iff f hf).mpr ha₀
  have hbK : f b ≠ 0 := (map_ne_zero_iff f hf).mpr hb₀
  have hab : a + b = c * a * b := binary_sum_eq_mul_of_reciprocals f hf haK hbK hc
  let d := c * a - 1
  have hResidue : IsLocalRing.residue A d = -1 := by
    simp [d, (IsLocalRing.residue_eq_zero_iff a).mpr ha]
  have hu : IsUnit d := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit d).mp
    rw [hResidue]
    exact neg_ne_zero.mpr one_ne_zero
  refine ⟨hu.unit, ?_, ?_⟩
  · rw [hu.unit_spec]
    dsimp only [d]
    linear_combination hab
  · rw [hu.unit_spec, hResidue]

/-- Two cancelling reciprocal poles have a common positive order with
    opposite leading signed-length coefficients. -/
theorem binary_boundary_common_order {A K : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] (f : A →+* K) (hf : Function.Injective f)
    {z a b : A} (hz : Irreducible z) (ha₀ : a ≠ 0) (hb₀ : b ≠ 0)
    (ha : a ∈ IsLocalRing.maximalIdeal A)
    (hPotential : (f a)⁻¹ + (f b)⁻¹ ∈ f.range) :
    ∃ (n : ℕ) (u v : Aˣ), n ≠ 0 ∧ a = z ^ n * (u : A) ∧ b = z ^ n * (v : A) ∧
      IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A) := by
  obtain ⟨d, hRatio, hd⟩ := binary_boundary_opposite_leading_lengths f hf ha₀ hb₀ ha hPotential
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha₀ hz
  have hn : n ≠ 0 := by
    intro h
    rw [h, pow_zero, mul_one] at hu
    exact ha (hu.symm ▸ u.isUnit)
  let v : Aˣ := u * d⁻¹
  have hFirst : a = z ^ n * (u : A) := hu.trans (mul_comm _ _)
  have hSecond : b = z ^ n * (v : A) := calc
    b = b * (d : A) * (↑d⁻¹ : A) := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = a * (↑d⁻¹ : A) := by rw [hRatio]
    _ = z ^ n * (v : A) := by simp only [hFirst, v, Units.val_mul, mul_assoc]
  have hRes : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A) := by
    simp only [v, Units.val_mul, map_mul, map_units_inv, hd, inv_neg, inv_one, mul_neg, mul_one]
  exact ⟨n, u, v, hn, hFirst, hSecond, hRes⟩

/-- Exact coefficient of the difference of the two unit squares
    after cancelling the common power of the uniformizer. -/
theorem binary_boundary_unit_square_difference_eq {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] (f : A →+* K) (hf : Function.Injective f) {z : A} (hz : z ≠ 0)
    (n : ℕ) (u v : Aˣ) (c : A)
    (hc : f c = (f (z ^ n * (u : A)))⁻¹ + (f (z ^ n * (v : A)))⁻¹) :
    (u : A) ^ 2 - (v : A) ^ 2 = z ^ n * (c * (u : A) * (v : A) * ((u : A) - (v : A))) := by
  have h₁ : f (z ^ n * (u : A)) ≠ 0 :=
    (map_ne_zero_iff f hf).mpr (mul_ne_zero (pow_ne_zero _ hz) u.ne_zero)
  have h₂ : f (z ^ n * (v : A)) ≠ 0 :=
    (map_ne_zero_iff f hf).mpr (mul_ne_zero (pow_ne_zero _ hz) v.ne_zero)
  have hEq := binary_sum_eq_mul_of_reciprocals f hf h₁ h₂ hc
  have hSum : (u : A) + (v : A) = z ^ n * (c * (u : A) * (v : A)) := by
    apply mul_left_cancel₀ (pow_ne_zero _ hz)
    linear_combination hEq
  linear_combination ((u : A) - (v : A)) * hSum

/-- When two signed lengths vanish to the same order, regularity of
    their reciprocal sum makes the difference of their unit squares
    divisible by that common power of the uniformizer. -/
theorem binary_boundary_unit_square_difference_dvd {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] (f : A →+* K) (hf : Function.Injective f) {z : A} (hz : z ≠ 0)
    (n : ℕ) (u v : Aˣ)
    (hPotential : (f (z ^ n * (u : A)))⁻¹ + (f (z ^ n * (v : A)))⁻¹ ∈ f.range) :
    z ^ n ∣ (u : A) ^ 2 - (v : A) ^ 2 := by
  obtain ⟨c, hc⟩ := hPotential
  exact ⟨_, binary_boundary_unit_square_difference_eq f hf hz n u v c hc⟩

end SaariVerification
