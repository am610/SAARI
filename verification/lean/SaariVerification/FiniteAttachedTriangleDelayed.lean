import SaariVerification.FiniteAttachedTriangleAffinePolynomials
import SaariVerification.FourSignedSquareClasses
import SaariVerification.FiniteAlternatingPathAffineExclusion
import SaariVerification.FiniteTrueTrianglePlaceModel

/-!
When the divided small components are affine, the four reciprocal
terms either share a square class or cancel in two pairs. The former
leaves distinct rational poles and the latter contradicts the affine
triangle differences.
-/

namespace SaariVerification

open Polynomial

private theorem square_constant_derivative_zero {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (x : F) (hx : x ≠ 0) (h : D (x ^ 2) = 0) : D x = 0 := by
  simp only [D.leibniz_pow, Nat.reduceSub, pow_one, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num : (2 : F) ≠ 0))).resolve_left hx

set_option maxHeartbeats 5800000 in
/-- Affine signed roots with distinct roots of their linear factors
have an uncanceled reciprocal pole even after adding a constant. -/
theorem attached_triangle_affine_distinct_poles_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (p : F) (hp : D p = 1)
    (s : derivationConstantSubfield D) (hs : s ≠ 0) (u : Fin 3 → F)
    (hU : ∀ i, u i ≠ 0) (t : derivationConstantSubfield D)
    (scale : Fin 3 → derivationConstantSubfield D)
    (hSquared : ∀ i, u i ^ 2 = algebraMap (derivationConstantSubfield D) F (scale i) *
      (aeval p (attachedTriangleLargeFactors s i)) ^ 2)
    (hPot : (u 0)⁻¹ + (u 1)⁻¹ + (u 2)⁻¹ + algebraMap (derivationConstantSubfield D) F t = 0) : False := by
  let C := derivationConstantSubfield D
  letI : CharZero C := inferInstanceAs (CharZero ↥(derivationConstantSubfield D))
  let L := attachedTriangleLargeFactors s
  let e : C[X] →ₐ[C] F := aeval p
  have he := aeval_injective_over_derivation_constants D p hp
  let l (i : Fin 3) := e (L i)
  have hl (i : Fin 3) : l i ≠ 0 := (map_ne_zero_iff e he).mpr (attached_triangle_large_factor_ne_zero s i)
  let v (i : Fin 3) := u i / l i
  have hv (i : Fin 3) : v i ≠ 0 := div_ne_zero (hU i) (hl i)
  have hVConst (i : Fin 3) : D (v i)⁻¹ = 0 := by
    have hSq : v i ^ 2 = algebraMap C F (scale i) := by
      change (u i / l i) ^ 2 = _
      rw [div_pow, hSquared i]
      change (algebraMap C F (scale i) * l i ^ 2) / l i ^ 2 = _
      rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 (hl i))]
    rw [D.leibniz_inv, square_constant_derivative_zero D (v i) (hv i)
      (by rw [hSq]; exact (scale i).property), smul_zero]
  let c (i : Fin 3) : C := ⟨(v i)⁻¹, hVConst i⟩
  have hCNe (i : Fin 3) : c i ≠ 0 := fun hz => (inv_ne_zero (hv i))
    (congrArg (fun x : C => (x : F)) hz)
  let P := Polynomial.C (c 0) * L 1 * L 2 + Polynomial.C (c 1) * L 0 * L 2 +
    Polynomial.C (c 2) * L 0 * L 1 + Polynomial.C t * L 0 * L 1 * L 2
  have hEval (i : Fin 3) : e (Polynomial.C (c i)) = l i * (u i)⁻¹ := by
    rw [aeval_C]
    change (u i / l i)⁻¹ = _
    rw [inv_div, div_eq_mul_inv]
  have hZero : P = 0 := by
    apply he
    change e P = e 0
    simp only [P, map_add, map_mul, map_zero, hEval]
    change l 0 * (u 0)⁻¹ * l 1 * l 2 + l 1 * (u 1)⁻¹ * l 0 * l 2 +
      l 2 * (u 2)⁻¹ * l 0 * l 1 + e (Polynomial.C t) * l 0 * l 1 * l 2 = 0
    rw [aeval_C]
    linear_combination l 0 * l 1 * l 2 * hPot
  have hAt := congrArg (eval (attachedTriangleRoots s 0)) hZero
  have hLR : (L 0).eval (attachedTriangleRoots s 0) = 0 := attached_triangle_large_factor_root s 0
  simp only [P, eval_add, eval_mul, eval_C, hLR, mul_zero, zero_mul, add_zero, eval_zero] at hAt
  have hEvalC : (Polynomial.C (c 0)).eval (attachedTriangleRoots s 0) = c 0 := Polynomial.eval_C
  rw [hEvalC] at hAt
  exact mul_ne_zero (mul_ne_zero (hCNe 0) (attached_triangle_large_factor_eval_ne_zero s hs 1 0 (by decide)))
    (attached_triangle_large_factor_eval_ne_zero s hs 2 0 (by decide)) hAt

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 10000000 in
/-- The attached-triangle reciprocal sum cannot vanish when all three
divided small coordinates are affine and the exterior shape varies. -/
theorem attached_triangle_delayed_affine_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p q w a b z u v σ τ : F)
    (hMove : D p ≠ 0) (hRate : D (D p) = 0)
    (hShift : D (q + p) = 0) (hShiftNe : q + p ≠ 0) (hW : D w = 0)
    (hA : D (D a) = 0) (hB : D (D b) = 0) (hZ : D (D z) = 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hσ : σ ≠ 0) (hτ : τ ≠ 0)
    (hSqU : u ^ 2 = p * a) (hSqV : v ^ 2 = q * b)
    (hSqSig : σ ^ 2 = (q - p) * (b - a)) (hSqTau : τ ^ 2 = w * z)
    (hPot : u⁻¹ + v⁻¹ + σ⁻¹ + τ⁻¹ = 0) : False := by
  let δ : Derivation k F F := (D p)⁻¹ • D
  obtain ⟨hp, hIterations⟩ := affine_residue_derivation_normalization D p hMove hRate
  change δ p = 1 at hp
  have hConst (y : F) (hy : D y = 0) : δ y = 0 := by
    change (D p)⁻¹ * D y = 0
    rw [hy, mul_zero]
  have hAffine (y : F) (hy : D (D y) = 0) : δ (δ y) = 0 := by
    have he := hIterations 2 y
    change δ (δ y) = (D p)⁻¹ ^ 2 * D (D y) at he
    rw [he, hy, mul_zero]
  let C := derivationConstantSubfield δ
  letI : CharZero C := inferInstanceAs (CharZero ↥(derivationConstantSubfield δ))
  let s : C := ⟨q + p, hConst _ hShift⟩
  have hs : s ≠ 0 := fun he => hShiftNe (congrArg (fun x : C => (x : F)) he)
  let L := attachedTriangleLargeFactors s
  let e : C[X] →ₐ[C] F := aeval p
  have he := aeval_injective_over_derivation_constants δ p hp
  obtain ⟨A₀, hdeg₀, hAeval₀⟩ := affine_polynomial_of_derivation_twice_zero δ p a hp (hAffine _ hA)
  obtain ⟨A₁, hdeg₁, hAeval₁⟩ := affine_polynomial_of_derivation_twice_zero δ p b hp (hAffine _ hB)
  have hWmul (y : F) : D (w * y) = w * D y := by
    rw [D.leibniz, hW, smul_zero, add_zero, smul_eq_mul]
  have hZaff : D (D (w * z)) = 0 := by rw [hWmul, hWmul, hZ, mul_zero]
  obtain ⟨Z, hZdeg, hZeval⟩ := affine_polynomial_of_derivation_twice_zero δ p (w * z) hp (hAffine _ hZaff)
  let A : Fin 3 → C[X] := ![A₀, A₁, A₁ - A₀]
  let P (i : Fin 3) := L i * A i
  let r : Fin 3 → F := ![u, v, σ]
  have hr (i : Fin 3) : r i ≠ 0 := by
    fin_cases i
    · exact hu
    · exact hv
    · exact hσ
  have hL₀ : e (L 0) = p := aeval_X p
  have hL₁ : e (L 1) = q := by
    change e (Polynomial.C s - X) = q
    rw [map_sub, aeval_C, aeval_X]
    change q + p - p = q
    exact add_sub_cancel_right q p
  have hL₂ : e (L 2) = q - p := by
    change e (Polynomial.C s - 2 * X) = q - p
    rw [map_sub, map_mul, map_ofNat, aeval_C, aeval_X]
    change q + p - 2 * p = q - p
    ring
  have hPoly (i : Fin 3) : e (P i) = r i ^ 2 := by
    fin_cases i
    · change e (L 0 * A₀) = u ^ 2
      rw [map_mul, hL₀, hAeval₀, hSqU]
    · change e (L 1 * A₁) = v ^ 2
      rw [map_mul, hL₁, hAeval₁, hSqV]
    · change e (L 2 * (A₁ - A₀)) = σ ^ 2
      rw [map_mul, hL₂, map_sub, hAeval₁, hAeval₀, hSqSig]
  have hTau : e Z = τ ^ 2 := hZeval.trans hSqTau.symm
  have hZne : Z ≠ 0 := by
    intro hz
    exact pow_ne_zero 2 hτ (hTau.symm.trans (by rw [hz, map_zero]))
  have hAne (i : Fin 3) : A i ≠ 0 := by
    intro hz
    have H := hPoly i
    change e (L i * A i) = r i ^ 2 at H
    rw [hz, mul_zero, map_zero] at H
    exact (pow_ne_zero 2 (hr i)) H.symm
  have hADeg (i : Fin 3) : (A i).natDegree ≤ 1 := by
    fin_cases i
    · exact hdeg₀
    · exact hdeg₁
    · exact (natDegree_sub_le _ _).trans (max_le hdeg₁ hdeg₀)
  let j := algebraMap C[X] (RatFunc C)
  let E : RatFunc C →ₐ[C] F := IsFractionRing.liftAlgHom he
  have hMap (Q : C[X]) : E (j Q) = e Q := IsFractionRing.lift_algebraMap (K := RatFunc C) he Q
  let S := E.toRingHom.fieldRange
  have hInvSq (i : Fin 3) : (r i)⁻¹ ^ 2 ∈ S := by
    rw [inv_pow, ← hPoly i, ← hMap]
    exact S.inv_mem (RingHom.mem_fieldRange_self _ _)
  have hTauInvSq : τ⁻¹ ^ 2 ∈ S := by
    rw [inv_pow, ← hTau, ← hMap]
    exact S.inv_mem (RingHom.mem_fieldRange_self _ _)
  have hSigned (a b : F) (h : a⁻¹ + b⁻¹ = 0) : a ^ 2 = b ^ 2 := by
    have he : b = -a := inv_injective (by rw [inv_neg]; exact eq_neg_of_add_eq_zero_right h)
    rw [he, neg_sq]
  have hOpp (i : Fin 3) (h : (r i)⁻¹ + τ⁻¹ = 0) : P i = Z :=
    he ((hPoly i).trans ((hSigned _ _ h).trans hTau.symm))
  have hEq (i j : Fin 3) (h : (r i)⁻¹ + (r j)⁻¹ = 0) : P i = P j :=
    he ((hPoly i).trans ((hSigned _ _ h).trans (hPoly j).symm))
  rcases four_signed_square_classes S u⁻¹ v⁻¹ σ⁻¹ τ⁻¹ (inv_ne_zero hu) (inv_ne_zero hv)
    (inv_ne_zero hσ) (inv_ne_zero hτ) (hInvSq 0) (hInvSq 1) (hInvSq 2) hTauInvSq hPot with
    hCommon | h₀ | h₁ | h₂
  · have hMem (i : Fin 3) : (r i)⁻¹ / τ⁻¹ ∈ S := by
      fin_cases i
      · exact hCommon.1
      · exact hCommon.2.1
      · exact hCommon.2.2
    have hRat (i : Fin 3) : IsSquare (j (P i) / j Z) := by
      obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hMem i)
      refine ⟨y⁻¹, E.injective ?_⟩
      have hy' : E y = (r i)⁻¹ / τ⁻¹ := hy
      change E (j (P i) / j Z) = E (y⁻¹ * y⁻¹)
      rw [map_div₀ E, map_mul E, map_inv₀ E, hMap, hMap, hPoly i, hTau, hy']
      field_simp [hr i, hτ]
      ring
    obtain ⟨hConstZ, hFactors⟩ :=
      attached_triangle_affine_common_square_shape s hs A Z hAne hADeg hZne hZdeg hRat
    choose scale hScale hFactor using hFactors
    have hτConst : δ (τ ^ 2) = 0 := by
      rw [← hTau, eq_C_of_natDegree_eq_zero hConstZ]
      change δ (e (Polynomial.C (Z.coeff 0))) = 0
      rw [aeval_C]
      exact (Z.coeff 0).property
    let t : C := ⟨τ⁻¹, by
      change δ τ⁻¹ = 0
      rw [δ.leibniz_inv, square_constant_derivative_zero δ τ hτ hτConst, smul_zero]⟩
    refine attached_triangle_affine_distinct_poles_false δ p hp s hs r hr t scale ?_ hPot
    intro i
    rw [← hPoly i]
    change e (L i * A i) = _
    rw [hFactor i, map_mul, map_mul, aeval_C]
    change e (L i) * ((scale i : F) * e (L i)) = (scale i : F) * e (L i) ^ 2
    ring
  · exact attached_triangle_affine_pairing_false s hs A Z hAne hADeg hZdeg rfl
      (Or.inl ⟨hOpp 0 h₀.1, hEq 1 2 h₀.2⟩)
  · exact attached_triangle_affine_pairing_false s hs A Z hAne hADeg hZdeg rfl
      (Or.inr (Or.inl ⟨hOpp 1 h₁.1, hEq 0 2 h₁.2⟩))
  · exact attached_triangle_affine_pairing_false s hs A Z hAne hADeg hZdeg rfl
      (Or.inr (Or.inr ⟨hOpp 2 h₂.1, hEq 0 1 h₂.2⟩))

end SaariVerification
