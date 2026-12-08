import Mathlib.Data.Real.Sqrt
import SaariVerification.GramChart

/-!
A regular specialization of the fixed-inertia Gram chart with one close
pair. At fixed positive inertia, choose the short separation so that its
reciprocal dominates the other five and any prescribed potential.
-/
namespace SaariVerification

open scoped BigOperators

/-- At fixed total squared distance S, there is a real Gram-chart point
    with positive squared distances where every choice of signs for the
    reciprocal distances avoids U. -/
theorem close_pair_specialization (S U : ℝ) (hS : 0 < S) :
    ∃ α β B C : ℝ, ∃ w : Fin 6 → ℝ,
      (∀ i, (w i) ^ 2 * gramChartNumerators S α β B C i =
        inertiaDiagonalCoefficient α) ∧
      (∀ sign : Fin 6 → Bool, (∑ i, if sign i then w i else -w i) ≠ U) := by
  let e : ℝ := (|U| * Real.sqrt S + 11)⁻¹
  have he : 0 < e := by dsimp [e]; positivity
  have he₂ : e ≤ 1 / 2 := by
    dsimp only [e]
    have h : (2 : ℝ) ≤ |U| * Real.sqrt S + 11 := by
      have hn : 0 ≤ |U| * Real.sqrt S := by positivity
      linarith
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) h
  have he₁ : e < 1 := by linarith
  let den := 6 - 2 * e + 3 * e ^ 2
  have hden : 1 ≤ den := by
    dsimp [den]
    nlinarith only [he₂, sq_nonneg e]
  have hden₀ : 0 < den := by linarith
  let a := Real.sqrt (S / den)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hS hden₀)
  have hA : a ^ 2 = S / den := Real.sq_sqrt (by positivity)
  have ha_le : a ≤ Real.sqrt S := by
    apply Real.sqrt_le_sqrt
    exact (div_le_iff₀ hden₀).mpr (by nlinarith only [mul_nonneg hS.le (sub_nonneg.mpr hden)])
  have hIA : a ^ 2 * den = S := (eq_div_iff hden₀.ne').mp hA
  let ratios : Fin 6 → ℝ := ![Real.sqrt 2, 1 - e, 1, Real.sqrt (1 + e ^ 2), 1, e]
  have hratio (i : Fin 6) : 0 < ratios i := by
    fin_cases i <;> simp [ratios] <;> first | positivity | linarith only [he, he₁]
  have hfar (i : Fin 6) (hi : i ≠ 5) : (1 / 2 : ℝ) ≤ ratios i := by
    have hsqrt₂ : 1 ≤ Real.sqrt 2 := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrtₑ : 1 ≤ Real.sqrt (1 + e ^ 2) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg e))
    fin_cases i <;> simp [ratios] at hi ⊢ <;> linarith
  let w (i : Fin 6) : ℝ := (a * ratios i)⁻¹
  refine ⟨e, 0, a ^ 2, 0, w, ?_, ?_⟩
  · intro i
    have hI : 3 * (a ^ 2 + a ^ 2 + a ^ 2 * e ^ 2) - 2 * (0 + a ^ 2 * e + 0) = S := by
      dsimp [den] at hIA
      linear_combination hIA
    have hn := gramChartNumerators_eq S (a ^ 2) (a ^ 2) 0 (a ^ 2 * e) 0
      (a ^ 2 * e ^ 2) e 0 (by ring) (by ring) (by ring) hI i
    have hd : squaredDistancesOfGram (a ^ 2) (a ^ 2) 0 (a ^ 2 * e) 0 (a ^ 2 * e ^ 2) i =
        (a * ratios i) ^ 2 := by
      have hsqrt₂ : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrtₑ : Real.sqrt (1 + e ^ 2) ^ 2 = 1 + e ^ 2 := Real.sq_sqrt (by positivity)
      fin_cases i <;> simp [squaredDistancesOfGram, ratios, mul_pow, hsqrt₂, hsqrtₑ] <;> ring
    rw [hn, hd]
    dsimp only [w]
    field_simp [ha.ne', (hratio i).ne']
  · intro sign hs
    let term (i : Fin 6) := if sign i then w i else -w i
    let rest := (Finset.univ : Finset (Fin 6)).erase 5
    have habs (i : Fin 6) : |term i| = w i := by
      have hw : 0 < w i := inv_pos.mpr (mul_pos ha (hratio i))
      by_cases h : sign i <;> simp [term, h, hw.le]
    have hrest : |∑ i ∈ rest, term i| ≤ 5 * (2 / a) := by
      calc
        |∑ i ∈ rest, term i| ≤ ∑ i ∈ rest, |term i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ rest, (2 / a) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [habs]
          have hl := mul_le_mul_of_nonneg_left (hfar i (Finset.mem_erase.mp hi).1) ha.le
          have hh := inv_anti₀ (by positivity : 0 < a * (1 / 2)) hl
          have heq : (a * (1 / 2))⁻¹ = 2 / a := by field_simp [ha.ne']
          simpa only [w, heq] using hh
        _ = 5 * (2 / a) := by simp [rest]
    have hsum : (∑ i ∈ rest, term i) + term 5 = U :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ 5)).trans hs
    have hupper : w 5 ≤ |U| + 5 * (2 / a) := by
      have hh : term 5 = U - ∑ i ∈ rest, term i := by linarith only [hsum]
      rw [← habs 5, hh]
      exact (abs_sub _ _).trans (add_le_add_left hrest _)
    have hlast : w 5 = (|U| * Real.sqrt S + 11) / a := by
      dsimp [w, ratios]
      rw [mul_inv_rev, show e⁻¹ = |U| * Real.sqrt S + 11 by simp [e], div_eq_mul_inv]
    have hlow := mul_le_mul_of_nonneg_left ha_le (abs_nonneg U)
    rw [hlast] at hupper
    have hmul := mul_le_mul_of_nonneg_right hupper ha.le
    rw [div_mul_cancel₀ _ ha.ne'] at hmul
    have hh : (|U| + 5 * (2 / a)) * a = |U| * a + 10 := by
      field_simp [ha.ne']
      norm_num
    rw [hh] at hmul
    linarith only [hlow, hmul]

end SaariVerification
