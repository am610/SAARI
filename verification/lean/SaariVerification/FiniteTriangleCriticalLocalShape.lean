import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-!
At a finite zero of the signed length ratio, the normalized triangle
has one unit circular ratio and one ratio divisible through the second
parameter power. Both shape derivatives have exactly the parameter order.
-/
namespace SaariVerification

private theorem triangle_shape_sum_derivative {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (t : F) (hOne : 1 + t ≠ 0) (hD : D t = 1) :
    D (1 + t ^ 2 - (t / (1 + t)) ^ 2) = t * (2 * (1 - ((1 + t) ^ 3)⁻¹)) := by
  have hDt : D (1 + t) = 1 := by rw [map_add, D.map_one_eq_zero, hD, zero_add]
  have hRatio : D (t / (1 + t)) = (1 + t)⁻¹ ^ 2 := by
    rw [D.leibniz_div, hD, hDt]
    simp only [smul_eq_mul, mul_one]
    rw [show 1 + t - t = 1 by ring, mul_one]
  simp only [map_sub, map_add, D.map_one_eq_zero, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, hD, hRatio, zero_add, mul_one]
  field_simp [hOne]
  ring

set_option maxHeartbeats 2500000 in
/-- The two branches at a zero signed length ratio are exchanged by
    swapping circular axes. On either branch both parameter derivatives
    are the parameter times a local unit. -/
theorem critical_triangle_local_shape_at_ratio_zero {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsLocalRing A] [Field F] [CharZero F] [Algebra k A] [Algebra k F]
    (f : A →+* F) (hf : Function.Injective f) (D : Derivation k F F) (t X Y : A)
    (ht : IsLocalRing.residue A t = 0) (hD : D (f t) = 1)
    (hProduct : f X * f Y = f t ^ 2)
    (hSum : f X + f Y = 1 + f t ^ 2 - (f t / (1 + f t)) ^ 2) :
    let ρ := IsLocalRing.residue A
    ((ρ X = 1 ∧ ρ Y = 0) ∨ (ρ X = 0 ∧ ρ Y = 1)) ∧
      IsUnit (1 + t) ∧ IsUnit (X - Y) ∧
      ∃ u v : Aˣ, D (f X) = f t * f (u : A) ∧ D (f Y) = f t * f (v : A) := by
  let ρ := IsLocalRing.residue A
  letI : CharZero (IsLocalRing.ResidueField A) := Algebra.charZero_of_charZero k _
  have ht₀ : ρ t = 0 := ht
  have hOne : IsUnit (1 + t) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
    rw [map_add ρ, map_one ρ, ht, add_zero]; exact one_ne_zero)
  let w := hOne.unit
  have hw : f (w : A) = 1 + f t := by rw [hOne.unit_spec, map_add, map_one]
  have hwR : ρ (w : A) = 1 := by rw [hOne.unit_spec, map_add, map_one, ht, add_zero]
  have hwF : 1 + f t ≠ 0 := hw ▸ (w.map f.toMonoidHom).ne_zero
  have hProductR : X * Y = t ^ 2 := by
    apply hf
    simpa only [map_mul, map_pow] using hProduct
  have hSumR : X + Y = 1 + t ^ 2 - (t * (↑w⁻¹ : A)) ^ 2 := by
    apply hf
    simpa only [map_add, map_one, map_sub, map_pow, map_mul, map_units_inv, hw, div_eq_mul_inv] using hSum
  have hProd₀ : ρ X * ρ Y = 0 := by
    have he := congrArg ρ hProductR
    simpa only [map_mul, map_pow, ht₀, zero_pow (by decide : 2 ≠ 0)] using he
  have hSum₀ : ρ X + ρ Y = 1 := by
    have he := congrArg ρ hSumR
    simpa only [map_add, map_sub, map_pow, map_one, map_mul, ht₀, zero_mul,
      zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero] using he
  have hCases : (ρ X = 1 ∧ ρ Y = 0) ∨ (ρ X = 0 ∧ ρ Y = 1) := by
    rcases mul_eq_zero.mp hProd₀ with hx | hy
    · rw [hx, zero_add] at hSum₀
      exact Or.inr ⟨hx, hSum₀⟩
    · rw [hy, add_zero] at hSum₀
      exact Or.inl ⟨hSum₀, hy⟩
  have hDiff : IsUnit (X - Y) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
    rw [map_sub ρ]
    rcases hCases with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy, sub_zero]
      exact one_ne_zero
    · rw [hx, hy, zero_sub]
      exact neg_ne_zero.mpr one_ne_zero)
  let d := hDiff.unit
  have hd : (d : A) = X - Y := hDiff.unit_spec
  have hdF : f (d : A) ≠ 0 := (d.map f.toMonoidHom).ne_zero
  let T := 2 * (1 - (↑(w ^ 3)⁻¹ : A))
  have hT : f T = 2 * (1 - ((1 + f t) ^ 3)⁻¹) := by
    simp only [T, map_mul, map_sub, map_one, map_ofNat, map_units_inv, Units.val_pow_eq_pow_val, map_pow, hw]
  have hTR : ρ T = 0 := by
    simp only [T, map_mul, map_sub, map_one, map_ofNat, map_units_inv, Units.val_pow_eq_pow_val, map_pow,
      hwR, one_pow, inv_one, sub_self, mul_zero]
  have hDXunit : IsUnit (X * T - 2) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
    change ρ (X * T - 2) ≠ 0
    simp only [map_sub ρ, map_mul ρ, hTR, mul_zero, map_ofNat, zero_sub, neg_ne_zero]
    norm_num)
  have hDYunit : IsUnit (2 - Y * T) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
    change ρ (2 - Y * T) ≠ 0
    simp only [map_sub ρ, map_mul ρ, hTR, mul_zero, map_ofNat, sub_zero]
    norm_num)
  have hProdD : f X * D (f Y) + f Y * D (f X) = 2 * f t := by
    have he := congrArg D hProduct
    simpa only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, hD, mul_one] using he
  have hSumD : D (f X) + D (f Y) = f t * f T := by
    have he := congrArg D hSum
    rw [map_add D, triangle_shape_sum_derivative D (f t) hwF hD, ← hT] at he
    exact he
  have hDX : f (X - Y) * D (f X) = f t * f (X * T - 2) := by
    simp only [map_sub, map_mul, map_ofNat]
    linear_combination f X * hSumD - hProdD
  have hDY : f (X - Y) * D (f Y) = f t * f (2 - Y * T) := by
    simp only [map_sub, map_mul, map_ofNat]
    linear_combination hProdD - f Y * hSumD
  have hCancel (a : A) (q : F) (he : f (X - Y) * q = f t * f a) : q = f t * f (a * (↑d⁻¹ : A)) := by
    rw [← hd] at he
    calc
      _ = (f (d : A))⁻¹ * (f (d : A) * q) := by rw [← mul_assoc, inv_mul_cancel₀ hdF, one_mul]
      _ = (f (d : A))⁻¹ * (f t * f a) := by rw [he]
      _ = _ := by rw [map_mul, map_units_inv]; ring
  refine ⟨hCases, hOne, hDiff, hDXunit.unit * d⁻¹, hDYunit.unit * d⁻¹, ?_, ?_⟩
  · rw [Units.val_mul, hDXunit.unit_spec]
    exact hCancel _ _ hDX
  · rw [Units.val_mul, hDYunit.unit_spec]
    exact hCancel _ _ hDY

end SaariVerification
