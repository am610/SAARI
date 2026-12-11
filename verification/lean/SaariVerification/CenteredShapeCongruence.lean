import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

namespace SaariVerification

open scoped BigOperators ComplexConjugate

variable {ι : Type*} [Fintype ι]

private theorem centered_of_normalized_coordinates_eq (p q : ι → ℂ)
    (hp : ∑ k, p k = 0) (hq : ∑ k, q k = 0) (i j : ι)
    (hpEdge : p j - p i ≠ 0) (hqEdge : q j - q i ≠ 0)
    (hNorm : Complex.normSq (q j - q i) = Complex.normSq (p j - p i))
    (hCoords : ∀ k, (q k - q i) / (q j - q i) = (p k - p i) / (p j - p i)) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ k, q k = c * p k := by
  let c := (q j - q i) / (p j - p i)
  have hc : Complex.normSq c = 1 := by
    dsimp only [c]
    rw [Complex.normSq_div, hNorm, div_self (fun h => hpEdge (Complex.normSq_eq_zero.mp h))]
  have hDiff (k : ι) : q k - c * p k = q i - c * p i := by
    have h := hCoords k
    dsimp only [c]
    field_simp [hpEdge, hqEdge] at h ⊢
    linear_combination h
  letI : Nonempty ι := ⟨i⟩
  have hSum : (Fintype.card ι : ℂ) * (q i - c * p i) = 0 := by
    calc
      _ = ∑ k : ι, (q i - c * p i) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ k, (q k - c * p k) := Finset.sum_congr rfl (fun k _ => (hDiff k).symm)
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hq, mul_zero, sub_zero]
  have hCard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hVal := (mul_eq_zero.mp hSum).resolve_left hCard
  exact ⟨c, hc, fun k => sub_eq_zero.mp ((hDiff k).trans hVal)⟩

/-- Two centered labelled planar configurations with the same distances
and a nonzero edge differ by a common rotation or a common reflection
followed by a rotation. -/
theorem centered_complex_shapes_of_equal_distances (p q : ι → ℂ)
    (hp : ∑ k, p k = 0) (hq : ∑ k, q k = 0) (i j : ι) (hpEdge : p j - p i ≠ 0)
    (hDist : ∀ k l, Complex.normSq (q k - q l) = Complex.normSq (p k - p l)) :
    (∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ k, q k = c * p k) ∨
      (∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ k, q k = c * conj (p k)) := by
  classical
  let e := p j - p i
  let f := q j - q i
  have hf : f ≠ 0 := by
    intro h
    have hNorm : Complex.normSq f = Complex.normSq e := hDist j i
    rw [h, map_zero] at hNorm
    exact hpEdge (Complex.normSq_eq_zero.mp hNorm.symm)
  let a (k : ι) := (p k - p i) / e
  let b (k : ι) := (q k - q i) / f
  have hNorm (k : ι) : Complex.normSq (b k) = Complex.normSq (a k) := by
    simp only [b, a, e, f, Complex.normSq_div, hDist]
  have hNorm1 (k : ι) : Complex.normSq (b k - 1) = Complex.normSq (a k - 1) := by
    have hqEdge : q j - q i ≠ 0 := hf
    have ha : a k - 1 = (p k - p j) / e := by dsimp only [a, e]; field_simp [hpEdge]
    have hb : b k - 1 = (q k - q j) / f := by dsimp only [b, f]; field_simp [hqEdge]
    simp only [ha, hb, e, f, Complex.normSq_div, hDist]
  have hRe (k : ι) : (b k).re = (a k).re := by
    have h := hNorm1 k
    simp only [Complex.normSq_sub, map_one, mul_one] at h
    linarith only [h, hNorm k]
  have hImSq (k : ι) : (b k).im ^ 2 = (a k).im ^ 2 := by
    have h := hNorm k
    simp only [Complex.normSq_apply, hRe k] at h
    linarith only [h]
  have hPair (k l : ι) : (b k).im * (b l).im = (a k).im * (a l).im := by
    have ha : a k - a l = (p k - p l) / e := by dsimp only [a]; rw [← sub_div]; congr 1; ring
    have hb : b k - b l = (q k - q l) / f := by dsimp only [b]; rw [← sub_div]; congr 1; ring
    have h : Complex.normSq (b k - b l) = Complex.normSq (a k - a l) := by
      simp only [ha, hb, e, f, Complex.normSq_div, hDist]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hRe] at h
    nlinarith only [h, hImSq k, hImSq l]
  have hNormalized : (∀ k, b k = a k) ∨ (∀ k, b k = conj (a k)) := by
    by_cases hZ : ∀ k, (a k).im = 0
    · left
      intro k
      have hSq := hImSq k
      rw [hZ k, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hSq
      exact Complex.ext (hRe k) ((pow_eq_zero hSq : (b k).im = 0).trans (hZ k).symm)
    · push_neg at hZ
      obtain ⟨k, hk⟩ := hZ
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hImSq k) with h | h
      · left
        intro l
        have he := hPair l k
        rw [h] at he
        exact Complex.ext (hRe l) (mul_right_cancel₀ hk he)
      · right
        intro l
        have he := hPair l k
        rw [h] at he
        apply Complex.ext
        · simpa only [Complex.conj_re] using hRe l
        · rw [Complex.conj_im]
          apply mul_right_cancel₀ hk
          linear_combination -he
  rcases hNormalized with h | h
  · left
    exact centered_of_normalized_coordinates_eq p q hp hq i j hpEdge hf (hDist j i) h
  · right
    let P (k : ι) := conj (p k)
    have hP : ∑ k, P k = 0 := by
      simp only [P, ← map_sum, hp, map_zero]
    have hEdge : P j - P i ≠ 0 := by
      rw [show P j - P i = conj (p j - p i) by simp [P]]
      intro he
      exact hpEdge (by simpa using congrArg (starRingEnd ℂ) he)
    have hNormP : Complex.normSq (q j - q i) = Complex.normSq (P j - P i) := by
      rw [show P j - P i = conj (p j - p i) by simp [P], Complex.normSq_conj]
      exact hDist j i
    apply centered_of_normalized_coordinates_eq P q hP hq i j hEdge hf hNormP
    intro k
    simpa only [b, a, P, e, f, map_div₀, map_sub] using h k

end SaariVerification
