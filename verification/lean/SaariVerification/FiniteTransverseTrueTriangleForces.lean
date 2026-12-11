import SaariVerification.FiniteTransverseTrueTriangle

namespace SaariVerification

noncomputable section

open HahnSeries
open scoped LaurentSeries

set_option maxHeartbeats 2800000 in
/-- With one true edge in a finite triangle, the relative Newton equations
have inconsistent Laurent coefficients once the two maximal reciprocal
terms cancel and the smaller order is fixed by the triangle products. -/
theorem finite_transverse_true_triangle_relative_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s t : ℤ) (hN : 0 < N) (ht : 0 < t) (hst : t < s)
    (c X H Y Z k₀ k₁ k₂ eX eY eZ : K⸨X⸩)
    (hc : ∀ i < -N, c.coeff i = 0) (hc₀ : c.coeff (-N) ≠ 0)
    (hk₀ : ∀ i < -3 * s, k₀.coeff i = 0) (hk₁ : ∀ i < -3 * s, k₁.coeff i = 0)
    (hk₂ : ∀ i < -3 * t, k₂.coeff i = 0)
    (hK : k₀.coeff (-3 * s) ≠ 0) (hOpp : k₁.coeff (-3 * s) = -k₀.coeff (-3 * s))
    (heX : ∀ i < 0, eX.coeff i = 0) (heY : ∀ i < 0, eY.coeff i = 0) (heZ : ∀ i < 0, eZ.coeff i = 0) :
    let p := 2 * (s - t)
    let q := 2 * t
    let r := 2 * s
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    (∀ i < 0, H.coeff i = 0) → H.coeff 0 ≠ 0 →
    (∀ i < p, X.coeff i = 0) → X.coeff p ≠ 0 →
    (∀ i < q, Y.coeff i = 0) → Y.coeff q ≠ 0 →
    (∀ i < r, Z.coeff i = 0) → Z.coeff r ≠ 0 →
    X.coeff p * Y.coeff q = H.coeff 0 * Z.coeff r →
    D (D X) = -(X * k₀ + X * k₀) - H * k₁ + (H - X) * k₂ + eX →
    D (D Y) = -(Y * k₀ + Y * k₀) - Z * k₁ + (Z - Y) * k₂ + eY →
    D (D Z) = -(Z * k₁ + Z * k₁) - Y * k₀ + (Y - Z) * k₂ + eZ → False := by
  intro p q r D hH hH₀ hX hX₀ hY hY₀ hZ hZ₀ hSq hFX hFY hFZ
  have hp : 0 < p := by dsimp only [p]; omega
  have hqr : q < r := by dsimp only [q, r]; omega
  have hst' : -3 * s < -3 * t := by omega
  have hs : -3 * s < 0 := by omega
  have hqS : q - 3 * s < 0 := by dsimp only [q]; omega
  have hDiffX (i : ℤ) (hi : i < 0) : (H - X).coeff i = 0 := by
    rw [coeff_sub, hH i hi, hX i (by omega), sub_zero]
  have hDiffY (i : ℤ) (hi : i < q) : (Z - Y).coeff i = 0 := by
    rw [coeff_sub, hZ i (hi.trans hqr), hY i hi, sub_zero]
  have hDiffZ (i : ℤ) (hi : i < q) : (Y - Z).coeff i = 0 := by
    rw [coeff_sub, hY i hi, hZ i (hi.trans hqr), sub_zero]
  obtain ⟨hX₁, _⟩ := laurent_mul_coeffs_at_lower_bounds hX hk₀
  obtain ⟨_, hX₂⟩ := laurent_mul_coeffs_at_lower_bounds hH hk₁
  obtain ⟨hX₃, _⟩ := laurent_mul_coeffs_at_lower_bounds hDiffX hk₂
  obtain ⟨hY₁, hY₁₀⟩ := laurent_mul_coeffs_at_lower_bounds hY hk₀
  obtain ⟨hY₂, _⟩ := laurent_mul_coeffs_at_lower_bounds hZ hk₁
  obtain ⟨hY₃, _⟩ := laurent_mul_coeffs_at_lower_bounds hDiffY hk₂
  obtain ⟨hZ₃, _⟩ := laurent_mul_coeffs_at_lower_bounds hDiffZ hk₂
  have hYCut (i : ℤ) (hi : i < q - 3 * s) : (D (D Y)).coeff i = 0 := by
    rw [hFY]
    simp only [coeff_add, coeff_sub, coeff_neg, hY₁ i (by omega), hY₂ i (by omega),
      hY₃ i (by omega), heY i (by omega), zero_add, sub_zero, neg_zero]
  have hZCut (i : ℤ) (hi : i < q - 3 * s) : (D (D Z)).coeff i = 0 := by
    rw [hFZ]
    simp only [coeff_add, coeff_sub, coeff_neg, hY₁ i (by omega), hY₂ i (by omega),
      hZ₃ i (by omega), heZ i (by omega), zero_add, sub_zero, neg_zero]
  have hy : q + -3 * s = q - 3 * s := by omega
  have hYLead : (D (D Y)).coeff (q - 3 * s) = -(2 * Y.coeff q * k₀.coeff (-3 * s)) := by
    rw [hFY, ← hy]
    simp only [coeff_add, coeff_sub, coeff_neg, hY₁₀, hY₂ (q + -3 * s) (by omega),
      hY₃ (q + -3 * s) (by omega), heY (q + -3 * s) (by omega), sub_zero, add_zero]
    ring
  have hZLead : (D (D Z)).coeff (q - 3 * s) = -(Y.coeff q * k₀.coeff (-3 * s)) := by
    rw [hFZ, ← hy]
    simp only [coeff_add, coeff_sub, coeff_neg, hY₁₀, hY₂ (q + -3 * s) (by omega),
      hZ₃ (q + -3 * s) (by omega), heZ (q + -3 * s) (by omega), zero_add, neg_zero, add_zero, zero_sub]
  have hXLead : (D (D X)).coeff (-3 * s) = H.coeff 0 * k₀.coeff (-3 * s) := by
    have h₂ : (H * k₁).coeff (-3 * s) = H.coeff 0 * k₁.coeff (-3 * s) := by
      simpa only [zero_add] using hX₂
    rw [hFX]
    simp only [coeff_add, coeff_sub, coeff_neg, hX₁ (-3 * s) (by omega), h₂, hOpp,
      hX₃ (-3 * s) (by omega), heX (-3 * s) hs, zero_add, neg_zero, add_zero, zero_sub, mul_neg, neg_neg]
  exact finite_transverse_true_triangle_leading_false (k := k) N s t hN ht hst c X Y Z
    (k₀.coeff (-3 * s)) (H.coeff 0) hK hH₀ hc hc₀ hX hX₀ hY hY₀ hZ hZ₀ hSq
    hYCut hYLead hZCut hZLead hXLead

end

end SaariVerification
