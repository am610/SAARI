import SaariVerification.FiniteClosedPathNonresonantCorrections
import SaariVerification.FiniteClosedPathPotential

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxRecDepth 4100 in
set_option maxHeartbeats 13900000 in
/-- Matching the potential correction to the nonresonant end sums
leaves one possible order in each direction of the time inequality. -/
theorem closed_alternating_path_nonresonant_order_matching
    {K : Type*} [Field K] [CharZero K]
    (N s m : ℤ) (hm : 0 < m) (hms : m < s) (hTime : 3 * s < 2 * N)
    (hOrder : 2 * s + 3 * m = 2 * N) (hRes : N ≠ 2 * s)
    (a x y w β γ : K) (ha : a ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hSq : x * y = β ^ 2)
    (X₀ X₂ Y₀ Y₂ : K⸨X⸩)
    (hX₀ : LaurentTermAt X₀ (2 * s) x) (hX₂ : LaurentTermAt X₂ (2 * s) (-x))
    (hY₀ : LaurentTermAt Y₀ 0 y)
    (hGap : LaurentTermAt (X₀ * Y₀ - X₂ * Y₂) (3 * s - m) (2 * β ^ 3 * γ⁻¹)) :
    let b := 2 * N - 3 * s
    let L (j : ℤ) := a ^ 2 * (j : K) * ((j : K) - (N : K))
    let Xsum := X₀ + X₂
    let Ysum := Y₀ + Y₂
    let v := -4 * y * w / L b
    LaurentTermAt (Xsum - HahnSeries.single N (Xsum.coeff N)) (2 * s + b)
      (-4 * x * w / L (2 * s + b)) →
    LaurentTermAt Ysum b v →
    (s = 2 * m ∧ b = s - m ∧ v = 3 * β * γ⁻¹ * y) ∨ (N = 3 * s - m ∧ s - m < b) := by
  intro b L Xsum Ysum v hX hY
  let j := 2 * s + b
  let d := 3 * s - m
  let u := -4 * x * w / L j
  let C := 2 * β ^ 3 * γ⁻¹
  let R := (HahnSeries.single N (Xsum.coeff N) : K⸨X⸩)
  let P := (Xsum - R) * Y₀ - X₂ * Ysum
  have hb : 0 < b := by dsimp only [b]; omega
  have hbN : b < N := by dsimp only [b]; omega
  have hjN : N < j := by dsimp only [j, b]; omega
  have hN : 0 < N := by omega
  have hA (l : ℤ) (hl : l ≠ 0) (hlN : l ≠ N) : L l ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (Int.cast_ne_zero.mpr hl))
      (sub_ne_zero.mpr (Int.cast_injective.ne hlN))
  have hLb : L b ≠ 0 := hA b hb.ne' hbN.ne
  have hLj : L j ≠ 0 := hA j (by omega) hjN.ne'
  have hTerm : LaurentTermAt P j (y * u + x * v) := by
    have hA := hX.mul hY₀
    change LaurentTermAt ((Xsum - R) * Y₀) (j + 0) (u * y) at hA
    rw [add_zero] at hA
    have hB := hX₂.mul hY
    change LaurentTermAt (X₂ * Ysum) j (-x * v) at hB
    convert (hA.sub hB) using 1
    ring
  have hDecomp : P + R * Y₀ = X₀ * Y₀ - X₂ * Y₂ := by
    dsimp only [P, Xsum, Ysum]
    ring
  have hC : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hβ)) (inv_ne_zero hγ)
  rcases lt_or_gt_of_ne hRes with hLess | hGreater
  · left
    have hR₀ : R = 0 := by
      have he := ((hX₀.add hX₂).earlier hLess).coeff
      change Xsum.coeff N = 0 at he
      dsimp only [R]
      simp only [he, map_zero]
    have heq : P = X₀ * Y₀ - X₂ * Y₂ := by
      simpa only [hR₀, zero_mul, add_zero] using hDecomp
    have hCoeffNZ : y * u + x * v ≠ 0 := by
      have hSum : L b + L j = a ^ 2 * (((b ^ 2 + s ^ 2 : ℤ) : K)) := by
        dsimp only [L, j, b]
        push_cast
        ring
      have hNZ : L b + L j ≠ 0 := by
        rw [hSum]
        exact mul_ne_zero (pow_ne_zero 2 ha) (Int.cast_ne_zero.mpr (by
          have hb' : 0 < b ^ 2 := sq_pos_of_pos hb
          exact (add_pos_of_pos_of_nonneg hb' (sq_nonneg s)).ne'))
      have hProd : (y * u + x * v) * (L j * L b) = (-4 * x * y * w) * (L b + L j) := by
        dsimp only [u, v]
        field_simp [hLj, hLb]
        <;> ring
      intro hzero
      rw [hzero, zero_mul] at hProd
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy) hw) hNZ hProd.symm
    rw [heq] at hTerm
    have hMatch := hTerm.compare hGap hCoeffNZ hC
    change j = d ∧ y * u + x * v = C at hMatch
    have hs₂ : s = 2 * m := by have := hMatch.1; dsimp only [j, b, d] at *; omega
    have hb' : b = m := by dsimp only [b]; omega
    have hj' : j = 5 * m := by dsimp only [j]; omega
    have hN' : 2 * N = 7 * m := by omega
    have hCast : 2 * (N : K) = 7 * (m : K) := by exact_mod_cast hN'
    have hL : L j = -3 * L b := by
      rw [hj', hb']
      dsimp only [L]
      push_cast
      linear_combination -4 * a ^ 2 * (m : K) * hCast
    have hRatio : 3 * y * u = -(x * v) := by
      dsimp only [u, v]
      rw [hL]
      field_simp [hLb]
      <;> ring
    have hV : 2 * x * v = 3 * C := by linear_combination 3 * hMatch.2 - hRatio
    refine ⟨hs₂, by omega, ?_⟩
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hx)
    change 2 * x * v = _
    rw [hV]
    dsimp only [C]
    linear_combination -6 * β * γ⁻¹ * hSq
  · right
    have hdj : d < j := by dsimp only [d, j, b]; omega
    have hRY : LaurentTermAt (R * Y₀) d C := by
      have h := hGap.sub (hTerm.earlier hdj)
      rw [← hDecomp, add_sub_cancel_left, sub_zero] at h
      exact h
    have hRN : LaurentTermAt R N (Xsum.coeff N) :=
      ⟨HahnSeries.orderTop_single_le, HahnSeries.coeff_single_same _ _⟩
    have hRNZ : Xsum.coeff N ≠ 0 := by
      intro h
      have hz : R = 0 := by dsimp only [R]; simp only [h, map_zero]
      rw [hz, zero_mul] at hRY
      exact hC (by simpa only [HahnSeries.coeff_zero] using hRY.coeff.symm)
    have hCap : LaurentTermAt (R * Y₀) N (Xsum.coeff N * y) := by simpa only [add_zero] using hRN.mul hY₀
    have hN' : N = d := (hCap.compare hRY (mul_ne_zero hRNZ hy) hC).1
    exact ⟨hN', by dsimp only [b, d] at *; omega⟩

end

end SaariVerification
