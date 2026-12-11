import SaariVerification.DifferentialPolynomials
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace SaariVerification

set_option maxHeartbeats 5300000 in
/-- Integrating the critical weak acceleration gives an affine
function plus a nonzero multiple of the maximal signed root. -/
theorem critical_opposite_attached_triangle_integrated_factor {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (d : Derivation k F F)
    (p q C β scale w : F) (hP : d (d p) = 0) (hp : d p ≠ 0)
    (hSum : d (p + q) = 0) (hScale : scale ≠ 0) (hDs : d scale = 0)
    (hw : w ≠ 0) (hW : d w = 0) (hβ : β ≠ 0)
    (hSq : β ^ 2 = scale * (q - p)) (hForce : d (d C) = w * β⁻¹ ^ 3) :
    d β ≠ 0 ∧ ∃ c₀ c₁ c₂ : F, d c₀ = 0 ∧ d c₁ = 0 ∧ d c₂ = 0 ∧
      c₂ ≠ 0 ∧ C = c₀ + c₁ * p + c₂ * β := by
  have hDq : d q = -d p := by
    have h := hSum
    rw [map_add] at h
    exact eq_neg_of_add_eq_zero_right h
  let u := -(scale * d p)
  have hu : u ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hScale hp)
  have hDu : d u = 0 := by
    simp only [u, map_neg, d.leibniz, hDs, hP, smul_zero, add_zero, neg_zero]
  have hDiff := congrArg d hSq
  change d (β ^ 2) = d (scale * (q - p)) at hDiff
  simp only [d.leibniz_pow, d.leibniz, map_sub, hDq, hDs, Nat.reduceSub, two_nsmul,
    smul_zero, add_zero, smul_eq_mul, pow_one] at hDiff
  have hDβ : d β = u * β⁻¹ := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : F) ≠ 0) hβ)
    have hSimpl : 2 * β * (u * β⁻¹) = 2 * u := by
      calc
        _ = (2 * u) * (β * β⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hβ, mul_one]
    rw [hSimpl]
    dsimp only [u]
    linear_combination hDiff
  have hDβ₂ : d (d β) = -(u ^ 2) * β⁻¹ ^ 3 := by
    rw [hDβ, d.leibniz, hDu, smul_zero, add_zero, d.leibniz_inv]
    simp only [smul_eq_mul, hDβ]
    ring
  let c₂ := -w / u ^ 2
  have hc₂ : c₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hw) (pow_ne_zero _ hu)
  have hDu₂ : d (u ^ 2) = 0 := by simp only [d.leibniz_pow, hDu, smul_zero]
  have hDc₂ : d c₂ = 0 := by
    dsimp only [c₂]
    rw [d.leibniz_div_const _ _ hDu₂, map_neg, hW, neg_zero, smul_zero]
  let A := C - c₂ * β
  have hConstantProduct (x y : F) (hx : d x = 0) : d (x * y) = x * d y := by
    simp only [d.leibniz, hx, smul_zero, add_zero, smul_eq_mul, mul_zero]
  have hDA₂ : d (d A) = 0 := by
    dsimp only [A]
    rw [map_sub, hConstantProduct c₂ β hDc₂, map_sub, hConstantProduct c₂ _ hDc₂, hForce, hDβ₂]
    have he : c₂ * -(u ^ 2) = w := by
      dsimp only [c₂]
      rw [div_mul_eq_mul_div, neg_mul_neg, mul_div_cancel_right₀ _ (pow_ne_zero _ hu)]
    rw [← mul_assoc, he, sub_self]
  let c₁ := d A / d p
  have hDc₁ : d c₁ = 0 := by
    dsimp only [c₁]
    rw [d.leibniz_div_const _ _ hP, hDA₂, smul_zero]
  let c₀ := A - c₁ * p
  have hDc₀ : d c₀ = 0 := by
    dsimp only [c₀]
    rw [map_sub, hConstantProduct c₁ p hDc₁, show c₁ * d p = d A from div_mul_cancel₀ _ hp, sub_self]
  refine ⟨hDβ.trans_ne (mul_ne_zero hu (inv_ne_zero hβ)), c₀, c₁, c₂, hDc₀, hDc₁, hDc₂, hc₂, ?_⟩
  dsimp only [c₀, A]
  ring

/-- Of two opposite nonzero roots, at least one leaves an affine
expression with nonzero slope nonzero. -/
theorem opposite_attached_triangle_select_branch {K : Type*}
    [Field K] [CharZero K] [IsAlgClosed K] (B c₀ c₂ : K) (hB : B ≠ 0) (hc₂ : c₂ ≠ 0) :
    ∃ α : K, α ^ 2 = B ∧ c₀ + c₂ * α ≠ 0 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq B zero_lt_two
  have ha₀ : a ≠ 0 := fun he => hB (by rw [← ha, he, zero_pow (by decide)])
  by_cases h : c₀ + c₂ * a = 0
  · refine ⟨-a, (neg_sq a).trans ha, ?_⟩
    intro he
    have h₂ : 2 * c₂ * a = 0 := by linear_combination h - he
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hc₂) ha₀) h₂
  · exact ⟨a, ha, h⟩

end SaariVerification
