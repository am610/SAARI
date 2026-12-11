import SaariVerification.FiniteAlternatingPathUnequalSquares
import SaariVerification.FiniteTrueTrianglePlaceModel
import SaariVerification.DifferentialPolynomials

/-!
When an end and the middle are maximal, the common square is a constant
multiple of the moving end separation. The complementary end has a
distinct affine zero. A polynomial identity at that zero rules out the
first correction required by the potential.
-/

namespace SaariVerification

open Polynomial

/-- The third derivative of the cube of the signed root of a scaled
affine parameter is a constant multiple of the inverse cube. -/
theorem affine_square_root_cube_third {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p β scale : F) (hp : D p = 1) (hβ : β ≠ 0) (hscale : D scale = 0)
    (hSq : β ^ 2 = scale * p) :
    D (D (D (β ^ 3))) = -(3 * scale ^ 3 / 8) * β⁻¹ ^ 3 := by
  have hd := congrArg D hSq
  simp only [D.leibniz_pow, D.leibniz, Nat.reduceSub, pow_one, two_nsmul,
    smul_eq_mul, hp, hscale, mul_zero, mul_one, add_zero] at hd
  have hDβ : D β = scale / (2 * β) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hβ)).mpr
    linear_combination hd
  have hFirst : D (β ^ 3) = (3 * scale / 2) * β := by
    rw [D.leibniz_pow, hDβ]
    simp only [Nat.reduceSub, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    field_simp
    ring
  have hThree : D (3 : F) = 0 := D.map_natCast 3
  have hConst : D (3 * scale / 2) = 0 := by
    rw [D.leibniz_div_const _ 2 (D.map_natCast 2), D.leibniz, hThree, hscale]
    simp only [smul_zero, add_zero]
  have hSecond : D (D (β ^ 3)) = (3 * scale ^ 2 / 4) * β⁻¹ := by
    rw [hFirst, D.leibniz, hConst, smul_zero, add_zero, smul_eq_mul, hDβ]
    field_simp
    ring
  have hConst₂ : D (3 * scale ^ 2 / 4) = 0 := by
    rw [D.leibniz_div_const _ 4 (D.map_natCast 4), D.leibniz, D.leibniz_pow, hscale]
    simp only [hThree, smul_zero, nsmul_zero, add_zero]
  rw [hSecond, D.leibniz, hConst₂, smul_zero, add_zero, D.leibniz_inv, hDβ]
  simp only [smul_eq_mul]
  field_simp
  ring

set_option maxHeartbeats 4200000 in
private theorem path_adjacent_correction_polynomial_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p q c β γ scale a : F) (hp : D p = 1)
    (hGap : q - p ≠ 0) (hShift : D (q - p) = 0)
    (hC : D (D c) = 0) (hγ : γ ≠ 0) (hs : scale ≠ 0)
    (hScale : D scale = 0) (ha : D a = 0)
    (hβSq : β ^ 2 = scale * p) (hγSq : γ ^ 2 = q * c)
    (hPolynomial : D (D (D (2 * β ^ 3 / γ - a * β ^ 3))) = 0) : False := by
  let K := derivationConstantSubfield D
  let shift : K := ⟨q - p, hShift⟩
  let σ : K := ⟨scale, hScale⟩
  let a₀ : K := ⟨a, ha⟩
  letI : CharZero K := inferInstanceAs (CharZero ↥(derivationConstantSubfield D))
  have hShift₀ : shift ≠ 0 := fun he => hGap (congrArg (fun u : K => (u : F)) he)
  have hScale₀ : σ ≠ 0 := fun he => hs (congrArg (fun u : K => (u : F)) he)
  obtain ⟨C, hEvalC⟩ := exists_polynomial_of_iterate_derivation_eq_zero D p hp 2
    (a := c) hC
  obtain ⟨P, hEvalP⟩ := exists_polynomial_of_iterate_derivation_eq_zero D p hp 3
    (a := 2 * β ^ 3 / γ - a * β ^ 3) hPolynomial
  let f : K[X] →ₐ[K] F := aeval p
  let E : K[X] := (Polynomial.C σ * X) ^ 3
  let B : K[X] := (X + Polynomial.C shift) * C
  let A : K[X] := Polynomial.C a₀
  have hE : f E = (β ^ 3) ^ 2 := by
    change f ((Polynomial.C σ * X) ^ 3) = _
    rw [map_pow, map_mul, aeval_C, aeval_X]
    change (scale * p) ^ 3 = _
    rw [← hβSq]
    ring
  have hB : f B = γ ^ 2 := by
    rw [hγSq]
    change f ((X + Polynomial.C shift) * C) = _
    rw [map_mul, map_add, aeval_X, aeval_C, hEvalC]
    change (p + (q - p)) * c = _
    ring
  have hA : f A = a := aeval_C p a₀
  have hP : f P = 2 * β ^ 3 / γ - a * β ^ 3 := hEvalP
  have hRelation : ((4 * E - B * (A ^ 2 * E + P ^ 2)) ^ 2 - B ^ 2 * (2 * A * P) ^ 2 * E) = 0 := by
    apply aeval_injective_over_derivation_constants D p hp
    change f ((4 * E - B * (A ^ 2 * E + P ^ 2)) ^ 2 - B ^ 2 * (2 * A * P) ^ 2 * E) = f 0
    simp only [map_sub, map_pow, map_mul, map_add, map_ofNat, hE, hB, hA, hP, map_zero]
    field_simp [hγ]
    ring
  have hZeroB : B.eval (-shift) = 0 := by simp [B]
  have hNonzeroE : E.eval (-shift) ≠ 0 := by
    simp only [E, eval_pow, eval_mul, eval_C, eval_X]
    exact pow_ne_zero 3 (mul_ne_zero hScale₀ (neg_ne_zero.mpr hShift₀))
  have he := congrArg (fun b : K[X] => b.eval (-shift)) hRelation
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_zero, hZeroB,
    zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at he
  exact pow_ne_zero 2 (mul_ne_zero (by norm_num) hNonzeroE) he

set_option maxHeartbeats 4200000 in
/-- The first potential correction at an adjacent maximal pair cannot
have a third derivative proportional to the shared inverse cube. -/
theorem alternating_path_adjacent_correction_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p q c β γ scale weight : F) (hMove : D p ≠ 0) (hp : D (D p) = 0)
    (hGap : q - p ≠ 0) (hShift : D (q - p) = 0)
    (hC : D (D c) = 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hs : scale ≠ 0) (hScale : D scale = 0) (hWeight : D weight = 0)
    (hβSq : β ^ 2 = scale * p) (hγSq : γ ^ 2 = q * c)
    (hForce : D (D (D (2 * β ^ 3 / γ))) = weight * β⁻¹ ^ 3) : False := by
  let δ : Derivation k F F := (D p)⁻¹ • D
  obtain ⟨hParam, hIter⟩ := affine_residue_derivation_normalization D p hMove hp
  change δ p = 1 at hParam
  have hConst (x : F) (he : D x = 0) : δ x = 0 := by
    change (D p)⁻¹ * D x = 0
    rw [he, mul_zero]
  have hCδ : δ (δ c) = 0 := by
    have he := hIter 2 c
    change δ (δ c) = (D p)⁻¹ ^ 2 * D (D c) at he
    rw [he, hC, mul_zero]
  let a := -(8 * ((D p)⁻¹ ^ 3 * weight) / (3 * scale ^ 3))
  have hDInv : D (D p)⁻¹ = 0 := by rw [D.leibniz_inv, hp, smul_zero]
  have hDConst : D a = 0 := by
    have hThree : D (3 : F) = 0 := D.map_natCast 3
    have hEight : D (8 : F) = 0 := D.map_natCast 8
    dsimp only [a]
    simp only [map_neg, D.leibniz_div, D.leibniz, D.leibniz_pow, hDInv, hScale, hWeight, hThree,
      hEight, smul_zero, nsmul_zero, add_zero, sub_self, zero_div, neg_zero]
  have hForceδ := hIter 3 (2 * β ^ 3 / γ)
  change δ (δ (δ (2 * β ^ 3 / γ))) =
    (D p)⁻¹ ^ 3 * D (D (D (2 * β ^ 3 / γ))) at hForceδ
  have hβδ := affine_square_root_cube_third δ p β scale hParam hβ (hConst _ hScale) hβSq
  have hMul (x : F) : δ (a * x) = a * δ x := by
    rw [δ.leibniz, hConst _ hDConst, smul_zero, add_zero, smul_eq_mul]
  apply path_adjacent_correction_polynomial_false δ p q c β γ scale a hParam hGap
    (hConst _ hShift) hCδ hγ hs (hConst _ hScale) (hConst _ hDConst) hβSq hγSq
  rw [map_sub, map_sub, map_sub, hMul, hMul, hMul, hForceδ, hForce, hβδ]
  dsimp only [a]
  field_simp [hs]
  ring

end SaariVerification
