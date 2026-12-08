import SaariVerification.FiniteTransverseTriangleExteriorConic

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 4700000 in
/-- A fixed centered triangle shape gives ground-field coefficients
for the exterior conic and the normalized third position. -/
theorem finite_transverse_triangle_centered_conic_ratios_ground {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F]
    (x : Fin 3 → F) (hX : Function.Injective x) (hCenter : (∑ i, x i) = 0)
    (hRatio : (x 2 - x 1) / (x 1 - x 0) ∈ (algebraMap k F).range) :
    (x 2 - x 0) / (x 2 - x 1) ∈ (algebraMap k F).range ∧
      x 2 / (x 2 - x 0) ∈ (algebraMap k F).range := by
  let f := algebraMap k F
  have h01 : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (hX.ne (by decide : (1 : Fin 3) ≠ 0))
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hX.ne (by decide : (2 : Fin 3) ≠ 1))
  have h20 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hX.ne (by decide : (2 : Fin 3) ≠ 0))
  obtain ⟨c, hc⟩ := hRatio
  have h₂ : x 2 - x 1 = f c * (x 1 - x 0) := (div_eq_iff h01).mp hc.symm
  have hSum : x 2 - x 0 = (1 + f c) * (x 1 - x 0) := by linear_combination h₂
  have hcF : f c ≠ 0 := left_ne_zero_of_mul (h₂.symm.trans_ne h21)
  have hCF : 1 + f c ≠ 0 := left_ne_zero_of_mul (hSum.symm.trans_ne h20)
  have hTriple : 3 * x 2 = (1 + 2 * f c) * (x 1 - x 0) := by
    rw [Fin.sum_univ_three] at hCenter
    linear_combination hCenter + 2 * h₂
  constructor
  · refine ⟨(1 + c) / c, ?_⟩
    change f ((1 + c) / c) = _
    rw [map_div₀ f, map_add f, map_one f, hSum, h₂]
    field_simp [hcF, h01]
    ring
  · refine ⟨(1 + 2 * c) / (3 * (1 + c)), ?_⟩
    change f ((1 + 2 * c) / (3 * (1 + c))) = _
    simp only [map_div₀, map_add, map_mul, map_one, map_ofNat]
    have h : x 2 = (1 + 2 * f c) * (x 1 - x 0) / 3 := by
      apply (eq_div_iff (by norm_num : (3 : F) ≠ 0)).mpr
      linear_combination hTriple
    rw [hSum, h]
    field_simp [hCF, h01]
    ring

set_option maxHeartbeats 7800000 in
/-- In a finite triangular exterior of nonzero moment, variation of
any signed length forces the conic slope to vary. -/
theorem finite_transverse_triangle_exterior_slope_not_ground {k F : Type*}
    [Field k] [IsAlgClosed k] [Field F] [CharZero F] [Algebra k F]
    (x r : Fin 3 → F) (hX : Function.Injective x) (hr : ∀ i, r i ≠ 0)
    (a b : F) (hb : b ≠ 0) (I : k) (hI : I ≠ 0) (hMoment : a * b = algebraMap k F I)
    (hSq : ∀ i, r i ^ 2 = (a - x i) * b)
    (hC : (x 2 - x 0) / (x 2 - x 1) ∈ (algebraMap k F).range)
    (hRel : x 2 / (x 2 - x 0) ∈ (algebraMap k F).range)
    (hVar : ∃ i, r i ∉ (algebraMap k F).range) :
    ((r 1 / r 2 - 1) / (r 0 / r 2 - 1)) ∉ (algebraMap k F).range := by
  let f := algebraMap k F
  let c := (x 2 - x 0) / (x 2 - x 1)
  let u := r 0 / r 2
  let v := r 1 / r 2
  let q := (v - 1) / (u - 1)
  obtain ⟨_, _, _, _, _, hU, hV, hB, _⟩ := finite_transverse_triangle_exterior_conic_chart x r hX hr a b hb hSq
  have hu : u = (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2) := hU
  have hv : v = (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2) := hV
  have h20 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hX.ne (by decide : (2 : Fin 3) ≠ 0))
  rintro ⟨s, hs⟩
  obtain ⟨d, hd⟩ := hC
  have hs' : f s = q := hs
  have hd' : f d = c := hd
  let U := (2 * d * s - d * s ^ 2 - 1) / (1 - d * s ^ 2)
  let V := (1 + d * s ^ 2 - 2 * s) / (1 - d * s ^ 2)
  have hUground : f U = u := by
    dsimp only [U]
    simp only [map_div₀ f, map_sub f, map_mul f, map_add f, map_pow f, map_one f, map_ofNat f, hd', hs']
    exact hu.symm
  have hVground : f V = v := by
    dsimp only [V]
    simp only [map_div₀ f, map_sub f, map_mul f, map_add f, map_pow f, map_one f, map_ofNat f, hd', hs']
    exact hv.symm
  obtain ⟨C, hC'⟩ := hRel
  have hX₂ : f C * (x 2 - x 0) = x 2 := ((div_eq_iff h20).mp hC'.symm).symm
  have hB' : (x 2 - x 0) * b = (u ^ 2 - 1) * r 2 ^ 2 := by
    have h : b = r 2 ^ 2 * (u ^ 2 - 1) / (x 2 - x 0) := hB
    exact (mul_comm _ _).trans (((eq_div_iff h20).mp h).trans (mul_comm _ _))
  have hProd : f (1 + C * (U ^ 2 - 1)) * r 2 ^ 2 = f I := by
    rw [map_add f, map_one f, map_mul f, map_sub f, map_pow f, hUground, map_one f]
    calc
      _ = r 2 ^ 2 + f C * ((u ^ 2 - 1) * r 2 ^ 2) := by ring
      _ = (a - x 2) * b + x 2 * b := by rw [← hB', ← mul_assoc, hX₂, hSq 2]
      _ = f I := by linear_combination hMoment
  have hDen : f (1 + C * (U ^ 2 - 1)) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hProd
    exact (map_ne_zero f).mpr hI hProd.symm
  have hR₂ : r 2 ∈ f.range := in_groundField_of_square_in_groundField
    ⟨I / (1 + C * (U ^ 2 - 1)), by
      rw [map_div₀ f]
      exact ((eq_div_iff hDen).mpr ((mul_comm _ _).trans hProd)).symm⟩
  obtain ⟨l, hl⟩ := hR₂
  have hAll (i : Fin 3) : r i ∈ f.range := by
    fin_cases i
    · exact ⟨U * l, by rw [map_mul, hUground, hl]; exact div_mul_cancel₀ _ (hr 2)⟩
    · exact ⟨V * l, by rw [map_mul, hVground, hl]; exact div_mul_cancel₀ _ (hr 2)⟩
    · exact ⟨l, hl⟩
  obtain ⟨i, hi⟩ := hVar
  exact hi (hAll i)

end SaariVerification
