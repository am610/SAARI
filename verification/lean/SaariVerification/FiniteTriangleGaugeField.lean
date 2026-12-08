import SaariVerification.DifferentialPolynomials
import Mathlib.RingTheory.Algebraic.Basic

/-!
The leading triangle equations constrain the field extension from the
unit that makes the local time uniformizer horizontal.
-/
namespace SaariVerification

open Polynomial

/-- An element is algebraic over a subfield containing a positive power. -/
theorem isAlgebraic_of_positive_pow_mem_subfield {F : Type*} [Field F]
    (E : Subfield F) (s : F) (i : ℕ) (hi : 0 < i) (h : s ^ i ∈ E) : IsAlgebraic E s := by
  let c : E := ⟨s ^ i, h⟩
  refine ⟨X ^ i - C c, ?_, ?_⟩
  · intro he
    have hn := congrArg (fun f : E[X] => f.coeff i) he
    simp only [coeff_sub, coeff_X_pow_self, coeff_C, if_neg hi.ne', sub_zero, coeff_zero] at hn
    exact one_ne_zero hn
  · simp only [map_sub, map_pow, aeval_X, aeval_C, sub_self]
    exact sub_self _

/-- In the affine branch, the nonzero constant rate of the large edge
    determines a positive power of the horizontal time unit. -/
theorem affine_triangle_time_unit_isAlgebraic {k F : Type*}
    [CommRing k] [Field F] [Algebra k F] (D : Derivation k F F)
    (E : Subfield F) (hConst : ∀ a, D a = 0 → a ∈ E)
    (s h v : F) (m : ℕ) (hm : 0 < m) (hv : v ∈ E)
    (hRate : D h = s ^ m * v) (hVar : D h ≠ 0) (hAffine : D (D h) = 0) :
    IsAlgebraic E s := by
  have hv₀ : v ≠ 0 := fun he => hVar (by rw [hRate, he, mul_zero])
  have he : s ^ m = D h / v := (eq_div_iff hv₀).mpr hRate.symm
  exact isAlgebraic_of_positive_pow_mem_subfield E s m hm
    (he ▸ E.div_mem (hConst _ hAffine) hv)

/-- The vanishing wedge of two circular scales whose product is a
    signed square makes the ratio of the signed scale to the first
    circular scale a differential constant. -/
theorem triangle_scale_ratio_derivative_zero_of_wedge_zero {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (h l u : F) (hu : u ≠ 0) (hSquare : u ^ 2 = h * l)
    (hW : h * D l - D h * l = 0) : D (u / h) = 0 := by
  have hSquareD := congrArg D hSquare
  rw [pow_two, D.leibniz, D.leibniz] at hSquareD
  simp only [smul_eq_mul] at hSquareD
  have hNumerator : h * D u - u * D h = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : F) ≠ 0) hu)
    rw [mul_zero]
    linear_combination h * hSquareD + h * hW - (2 * D h) * hSquare
  simp only [D.leibniz_div, smul_eq_mul, hNumerator, mul_zero]

/-- In the critical branch, a nonzero conserved wedge determines a
    positive power of the horizontal time unit. If the wedge vanishes,
    the constant ratio of the signed and circular scales supplies that
    power instead. -/
theorem critical_triangle_time_unit_isAlgebraic {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (E : Subfield F) (hConst : ∀ a, D a = 0 → a ∈ E)
    (s h l u l₀ u₀ H L : F) (hs : s ≠ 0) (hu : u ≠ 0)
    (m n : ℕ) (hn : 0 < n) (hm : m < 2 * n)
    (hh : h ∈ E) (hl₀ : l₀ ∈ E) (hu₀ : u₀ ∈ E) (hH : H ∈ E) (hL : L ∈ E)
    (hSmall : s ^ (2 * n) * l = l₀) (hScale : s ^ n * u = u₀)
    (hRate : D h = s ^ m * H) (lRate : s ^ (2 * n) * D l = s ^ m * L)
    (hSquare : u ^ 2 = h * l) (hWedge : D (h * D l - D h * l) = 0) : IsAlgebraic E s := by
  let ω := h * D l - D h * l
  by_cases hw : ω = 0
  · have hh₀ : h ≠ 0 := fun he => pow_ne_zero 2 hu (by rw [hSquare, he, zero_mul])
    have hRatio := triangle_scale_ratio_derivative_zero_of_wedge_zero D h l u hu hSquare hw
    have hU : u ∈ E := by
      rw [← div_mul_cancel₀ u hh₀]
      exact E.mul_mem (hConst _ hRatio) hh
    have hTime : s ^ n = u₀ / u := (eq_div_iff hu).mpr hScale
    apply isAlgebraic_of_positive_pow_mem_subfield E s n hn
    rw [hTime]
    exact E.div_mem hu₀ hU
  · have he : s ^ (2 * n - m) * ω = h * L - H * l₀ := by
      apply mul_left_cancel₀ (pow_ne_zero m hs)
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm.le]
      dsimp only [ω]
      linear_combination h * lRate - (s ^ (2 * n) * l) * hRate - (s ^ m * H) * hSmall
    have hTime : s ^ (2 * n - m) = (h * L - H * l₀) / ω := (eq_div_iff hw).mpr he
    apply isAlgebraic_of_positive_pow_mem_subfield E s (2 * n - m) (by omega)
    rw [hTime]
    exact E.div_mem (E.sub_mem (E.mul_mem hh hL) (E.mul_mem hH hl₀)) (hConst _ hWedge)

end SaariVerification
