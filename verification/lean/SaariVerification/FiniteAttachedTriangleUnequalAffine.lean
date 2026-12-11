import SaariVerification.FiniteAttachedTriangleUnequalCorrection
import SaariVerification.FiniteAlternatingPathAdjacentResidues
import SaariVerification.FiniteAlternatingPathAffineExclusion

namespace SaariVerification

open Polynomial

private theorem affine_square_root_cube_third_of_rate {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (β v : F) (hβ : β ≠ 0) (hv : v ≠ 0) (hv₀ : D v = 0) (hRate : D (β ^ 2) = v) :
    D (D (D (β ^ 3))) = -(3 * v ^ 3 / 8) * β⁻¹ ^ 3 := by
  let x := v⁻¹ * β ^ 2
  have hx : D x = 1 := by
    have hInv : D v⁻¹ = 0 := by rw [D.leibniz_inv, hv₀, smul_zero]
    rw [show x = v⁻¹ * β ^ 2 from rfl, D.leibniz, hInv, hRate,
      smul_zero, add_zero, smul_eq_mul, inv_mul_cancel₀ hv]
  have hSq : β ^ 2 = v * x := by rw [show x = v⁻¹ * β ^ 2 from rfl, ← mul_assoc,
    mul_inv_cancel₀ hv, one_mul]
  exact affine_square_root_cube_third D x β v hx hβ hv₀ hSq

set_option maxHeartbeats 8300000 in
/-- An affine weaker factor makes the leading potential correction
incompatible with a third derivative in the maximal inverse cube class. -/
theorem attached_triangle_affine_correction_third_derivative_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p : F) (hp : D p = 1)
    (s : derivationConstantSubfield D) (hs : s ≠ 0) (i j h : Fin 3)
    (hij : i ≠ j) (hih : i ≠ h) (hjh : j ≠ h)
    (A : (derivationConstantSubfield D)[X]) (hA : A ≠ 0) (hDegree : A.natDegree ≤ 1)
    (σ weight : derivationConstantSubfield D) (hσ : σ ≠ 0)
    (β γ η : F) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hη : η ≠ 0) :
    let K := derivationConstantSubfield D
    let L := attachedTriangleLargeFactors s
    (aeval p (C σ * L h) = β ^ 2) →
    (aeval p (L i * A) = γ ^ 2) →
    (aeval p (L j * A) = η ^ 2) →
    D (D (D (β ^ 3 / γ + β ^ 3 / η))) = algebraMap K F weight * β⁻¹ ^ 3 →
    False := by
  intro K L hβSq hγSq hηSq hForce
  let e : K[X] →ₐ[K] F := aeval p
  let B := C σ * L h
  have hB : B.natDegree = 1 := by
    change (C σ * L h).natDegree = 1
    rw [natDegree_mul (C_ne_zero.mpr hσ) (attached_triangle_large_factor_ne_zero s h),
      natDegree_C, attached_triangle_large_factor_degree, zero_add]
  obtain ⟨v, a, hLine⟩ := exists_eq_X_add_C_of_natDegree_le_one hB.le
  have hv : v ≠ 0 := by
    intro he
    rw [hLine, he, C_0, zero_mul, zero_add, natDegree_C] at hB
    exact zero_ne_one hB
  have hvF : algebraMap K F v ≠ 0 := (map_ne_zero (algebraMap K F)).mpr hv
  have hRate : D (β ^ 2) = algebraMap K F v := by
    change e B = β ^ 2 at hβSq
    rw [← hβSq, derivation_aeval_constant_coefficients D p, hp, mul_one, hLine,
      derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero, aeval_C]
  have hThird := affine_square_root_cube_third_of_rate D β (algebraMap K F v) hβ hvF v.property hRate
  let c : K := 8 * weight / (3 * v ^ 3)
  have hc : algebraMap K F c = 8 * algebraMap K F weight / (3 * (algebraMap K F v) ^ 3) := by
    simp only [c, map_div₀, map_mul, map_ofNat, map_pow]
  have hConstMul (a : F) : D (algebraMap K F c * a) = algebraMap K F c * D a := by
    rw [D.leibniz, show D (algebraMap K F c) = 0 from c.property, smul_zero, add_zero, smul_eq_mul]
  have hDerivative : D (D (D (β ^ 3 / γ + β ^ 3 / η + algebraMap K F c * β ^ 3))) = 0 := by
    simp only [map_add, hConstMul] at hForce ⊢
    rw [hForce, hThird, hc]
    field_simp [hvF]
    ring
  obtain ⟨Q, hEval⟩ := exists_polynomial_of_iterate_derivation_eq_zero D p hp 3 hDerivative
  exact attached_triangle_affine_potential_correction_not_polynomial p
    (aeval_injective_over_derivation_constants D p hp) s hs i j h hij hih hjh A hA hDegree
    σ c hσ β γ η hβ hγ hη hβSq hγSq hηSq Q hEval.symm

set_option maxHeartbeats 8300000 in
/-- The delayed comparison is impossible for either a maximal incident
edge or a maximal edge opposite the attachment. -/
theorem attached_triangle_delayed_unequal_residue_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p q C₀ scale weight β γ η : F)
    (hMove : D p ≠ 0) (hP : D (D p) = 0)
    (hSum : D (p + q) = 0) (hSumNe : p + q ≠ 0)
    (hC : D (D C₀) = 0) (hScale : D scale = 0) (hScaleNe : scale ≠ 0)
    (hWeight : D weight = 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hη : η ≠ 0)
    (i j h : Fin 3) (hij : i ≠ j) (hih : i ≠ h) (hjh : j ≠ h) :
    let l : Fin 3 → F := ![p, q, q - p]
    β ^ 2 = scale * l h → γ ^ 2 = l i * C₀ → η ^ 2 = l j * C₀ →
    D (D (D (β ^ 3 / γ + β ^ 3 / η))) = weight * β⁻¹ ^ 3 → False := by
  intro l hβSq hγSq hηSq hForce
  let δ : Derivation k F F := (D p)⁻¹ • D
  obtain ⟨hParam, hIter⟩ := affine_residue_derivation_normalization D p hMove hP
  change δ p = 1 at hParam
  have hConst (x : F) (hx : D x = 0) : δ x = 0 := by
    change (D p)⁻¹ * D x = 0
    rw [hx, mul_zero]
  let K := derivationConstantSubfield δ
  let s : K := ⟨p + q, hConst _ hSum⟩
  let σ : K := ⟨scale, hConst _ hScale⟩
  have hs : s ≠ 0 := fun he => hSumNe (congrArg (fun x : K => (x : F)) he)
  have hσ : σ ≠ 0 := fun he => hScaleNe (congrArg (fun x : K => (x : F)) he)
  have hDpInv : D ((D p)⁻¹) = 0 := by rw [D.leibniz_inv, hP, smul_zero]
  have hWeight₀ : D ((D p)⁻¹ ^ 3 * weight) = 0 := by
    simp only [D.leibniz, D.leibniz_pow, hDpInv, hWeight, smul_zero, add_zero]
  let w : K := ⟨(D p)⁻¹ ^ 3 * weight, hConst _ hWeight₀⟩
  let e : K[X] →ₐ[K] F := aeval p
  let L := attachedTriangleLargeFactors s
  have hCδ : δ (δ C₀) = 0 := by
    have he := hIter 2 C₀
    change δ (δ C₀) = (D p)⁻¹ ^ 2 * D (D C₀) at he
    rw [he, hC, mul_zero]
  obtain ⟨A, hDegree, hEval⟩ := affine_polynomial_of_derivation_twice_zero δ p C₀ hParam hCδ
  have hL (l₀ : Fin 3) : e (L l₀) = l l₀ := by
    fin_cases l₀
    · exact aeval_X p
    · change e (C s - X) = q
      rw [map_sub, aeval_C, aeval_X]
      change p + q - p = q
      ring
    · change e (C s - 2 * X) = q - p
      rw [map_sub, map_mul, map_ofNat, aeval_C, aeval_X]
      change p + q - 2 * p = q - p
      ring
  have hPoly (i₀ : Fin 3) : e (L i₀ * A) = l i₀ * C₀ := by
    rw [map_mul, hL, hEval]
  have hA : A ≠ 0 := by
    intro he
    have h0 := (hPoly i).trans hγSq.symm
    rw [he, mul_zero, map_zero] at h0
    exact (pow_ne_zero _ hγ) h0.symm
  have hB : e (C σ * L h) = β ^ 2 := by
    rw [map_mul, aeval_C, hL]
    exact hβSq.symm
  have hForceδ := hIter 3 (β ^ 3 / γ + β ^ 3 / η)
  change δ (δ (δ (β ^ 3 / γ + β ^ 3 / η))) =
    (D p)⁻¹ ^ 3 * D (D (D (β ^ 3 / γ + β ^ 3 / η))) at hForceδ
  rw [hForce, ← mul_assoc] at hForceδ
  exact attached_triangle_affine_correction_third_derivative_false δ p hParam s hs i j h hij hih hjh
    A hA hDegree σ w hσ β γ η hβ hγ hη hB ((hPoly i).trans hγSq.symm)
    ((hPoly j).trans hηSq.symm) hForceδ

end SaariVerification
