import SaariVerification.AdjacentAffineShape
import SaariVerification.AdjacentResidueLeadingSquare

/-!
The two simple roots of the leading squared signed length give a
coordinate in which the possible higher-order residue shapes are explicit.
-/
namespace SaariVerification

open Polynomial

private theorem affine_eval_slope {k F : Type*} [CommRing k] [Field F] [Algebra k F]
    (d : Derivation k F F) (z : F) (hz : d z = 1) (u v : derivationConstantSubfield d) :
    d (aeval z (C u * X + C v)) = (u : F) := by
  rw [map_add (aeval z), aeval_mul, aeval_C, aeval_X, aeval_C]
  change d ((u : F) * z + (v : F)) = (u : F)
  rw [map_add d, d.leibniz, hz, show d (u : F) = 0 from u.property,
    show d (v : F) = 0 from v.property, smul_eq_mul, mul_one, smul_zero, add_zero, add_zero]

private theorem adjacent_residue_both_large_components_vary {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    {d : Derivation k F F} {I U : F} {q : AdjacentHigherResidue d I U}
    (p : AdjacentResiduePolynomials q) (hI : I ≠ 0) : d q.h ≠ 0 ∧ d q.l ≠ 0 := by
  let K := derivationConstantSubfield d
  let B : K[X] := p.p 0 * p.p 4
  obtain ⟨c, v, w, hc, _, hB⟩ := adjacent_residue_leading_square_factors p hI
  have hBdeg : B.natDegree = 2 := by
    change (p.p 0 * p.p 4).natDegree = 2
    rw [hB, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) (X_sub_C_ne_zero v)) (X_sub_C_ne_zero w),
      natDegree_mul (C_ne_zero.mpr hc) (X_sub_C_ne_zero v), natDegree_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hDegree (i : Fin 6) : (p.p i).natDegree ≤ 1 := by
    obtain ⟨c, v, h⟩ := p.affine i
    rw [h]
    apply natDegree_add_le_of_degree_le
    · simpa only [pow_one] using natDegree_C_mul_X_pow_le c 1
    · rw [natDegree_C]
      omega
  have hNonconst (i j : Fin 6) (h : B = p.p i * p.p j) : d (aeval p.parameter (p.p i)) ≠ 0 := by
    intro hZero
    obtain ⟨a, b, ha⟩ := p.affine i
    rw [ha, affine_eval_slope d p.parameter p.derivative a b] at hZero
    have h₀ : a = 0 := Subtype.ext hZero
    have hConst : p.p i = C b := by simp [ha, h₀]
    have hLe : B.natDegree ≤ 1 := by
      rw [h, hConst]
      exact (natDegree_C_mul_le b _).trans (hDegree j)
    omega
  have hh : aeval p.parameter (p.p 0) = q.h := p.evaluates 0
  have hl : aeval p.parameter (p.p 1) = q.l := p.evaluates 1
  exact ⟨hh ▸ hNonconst 0 4 rfl, hl ▸ hNonconst 1 5 p.leading_equal⟩

set_option maxHeartbeats 1700000 in
/-- The affine factors of the leading square both vary. Normalizing
    the root of the first factor to zero leaves one residue shape. -/
theorem adjacent_residue_normalized_shape {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    {d : Derivation k F F} {I U : F} (q : AdjacentHigherResidue d I U) (hI : I ≠ 0) :
    let K := derivationConstantSubfield d
    ∃ (t : F) (δ a b c : K), δ ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      d t = (δ : F)⁻¹ ∧ q.β ^ 2 = (c : F) * (t * (t - 1)) ∧ q.h = (a : F) * t ∧
      q.l = (b : F) * (t - 1) ∧ q.x = (a : F) * (t - 1) ∧ q.y = (b : F) * t := by
  intro K
  have hConstEval (j u : K) : (C u : K[X]).eval j = u := eval_C
  obtain ⟨p⟩ := adjacent_residue_polynomials q hI
  obtain ⟨hVar, hVarL⟩ := adjacent_residue_both_large_components_vary p hI
  let B : K[X] := p.p 0 * p.p 4
  obtain ⟨s, e, hH⟩ : ∃ s e : K, p.p 0 = C s * X + C e := p.affine 0
  have hEvalH : aeval p.parameter (p.p 0) = q.h := p.evaluates 0
  have hs : s ≠ 0 := by
    intro he
    apply hVar
    rw [← hEvalH, hH, affine_eval_slope d p.parameter p.derivative s e, he]
    rfl
  let v : K := -e / s
  have hv : (p.p 0).eval v = 0 := by
    rw [hH, eval_add, eval_mul, eval_C, eval_X, eval_C]
    dsimp only [v]
    rw [mul_comm, div_mul_cancel₀ _ hs, neg_add_cancel]
  have hvB : B.eval v = 0 := by
    change (p.p 0 * p.p 4).eval v = 0
    rw [eval_mul, hv, zero_mul]
  obtain ⟨c₀, v₀, w₀, hc₀, hvw₀, hB₀⟩ : ∃ c v w : K, c ≠ 0 ∧ v ≠ w ∧
      B = C c * (X - C v) * (X - C w) := adjacent_residue_leading_square_factors p hI
  have hvEither : v = v₀ ∨ v = w₀ := by
    simp only [hB₀, eval_mul, eval_sub, eval_X, hConstEval] at hvB
    rcases mul_eq_zero.mp hvB with h | h
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc₀))
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨w, hvw, hB⟩ : ∃ w : K, v ≠ w ∧ B = C c₀ * (X - C v) * (X - C w) := by
    rcases hvEither with h | h
    · exact ⟨w₀, h ▸ hvw₀, h ▸ hB₀⟩
    · refine ⟨v₀, h ▸ hvw₀.symm, ?_⟩
      rw [hB₀, h]
      ring
  let δ : K := w - v
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hvw.symm
  have hδF : (δ : F) ≠ 0 := fun h => hδ (Subtype.ext h)
  let a : K := s * δ
  have ha : a ≠ 0 := mul_ne_zero hs hδ
  let f : K → K := fun t => δ * t + v
  let H : K → K := fun t => (p.p 0).eval (f t)
  let L : K → K := fun t => (p.p 1).eval (f t)
  let X₀ : K → K := fun t => (p.p 2).eval (f t)
  let Y₀ : K → K := fun t => (p.p 3).eval (f t)
  have hHnorm (t : K) : H t = a * t := by
    have hv' : s * v + e = 0 := by simpa only [hH, eval_add, eval_mul, eval_C, eval_X] using hv
    change (p.p 0).eval (f t) = _
    rw [hH, eval_add, eval_mul, eval_C, eval_X, eval_C]
    dsimp only [f, a]
    linear_combination hv'
  have hAffine (i : Fin 6) : ∃ b c : K,
      (fun t => (p.p i).eval (f t)) = fun t => b * t + c := by
    obtain ⟨b, c, he⟩ := p.affine i
    refine ⟨b * δ, b * v + c, ?_⟩
    funext t
    rw [he, eval_add, eval_mul, eval_C, eval_X, eval_C]
    dsimp only [f]
    ring
  have hBnorm (t : K) : B.eval (f t) = c₀ * (δ * t) * (δ * (t - 1)) := by
    simp only [hB, eval_mul, hConstEval, eval_sub, eval_X]
    dsimp only [δ, f]
    ring
  have hOutside (t : K) (h₀ : t ≠ 0) (h₁ : t ≠ 1) : B.eval (f t) ≠ 0 := by
    rw [hBnorm]
    exact mul_ne_zero (mul_ne_zero hc₀ (mul_ne_zero hδ h₀)) (mul_ne_zero hδ (sub_ne_zero.mpr h₁))
  have hBside (t : K) : B.eval (f t) = L t * (p.p 5).eval (f t) := by
    change (p.p 0 * p.p 4).eval (f t) = _
    rw [p.leading_equal, eval_mul]
  have hL (t : K) (h₀ : t ≠ 0) (h₁ : t ≠ 1) : L t ≠ 0 := by
    intro he
    exact hOutside t h₀ h₁ (by rw [hBside, he, zero_mul])
  have hLroots (t : K) (h : L t = 0) : t = 0 ∨ t = 1 := by
    exact or_iff_not_imp_left.mpr (fun h₀ => not_not.mp (fun h₁ => hL t h₀ h₁ h))
  have hRoots (t : K) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
      X₀ t ≠ 0 ∧ Y₀ t ≠ 0 ∧ X₀ t - a * t ≠ 0 ∧ Y₀ t - L t ≠ 0 := by
    have h := p.roots (f t) (hOutside t h₀ h₁)
    simpa only [eval_sub, ← hHnorm t, H, L, X₀, Y₀] using h
  let i₀ : K := ⟨I, q.inertia_constant⟩
  have hI₀ : i₀ ≠ 0 := fun h => hI (congrArg Subtype.val h)
  have hInertia (t : K) :
      3 * X₀ t * Y₀ t - (a * t) * Y₀ t - L t * X₀ t - (a * t) * L t = 4 * i₀ := by
    rw [← hHnorm t]
    have he : 3 * p.p 2 * p.p 3 - p.p 0 * p.p 3 - p.p 1 * p.p 2 - p.p 0 * p.p 1 = C (4 * i₀) :=
      p.inertia
    simpa only [eval_sub, eval_mul, hConstEval, eval_ofNat, H, L, X₀, Y₀] using congrArg (eval (f t)) he
  have hShapes := adjacent_normalized_affine_shapes a i₀ ha hI₀ L X₀ Y₀
    (hAffine 1) (hAffine 2) (hAffine 3) ⟨2, hL 2 (by norm_num) (by norm_num)⟩ hLroots hRoots hInertia
  let t := (p.parameter - (v : F)) / (δ : F)
  have ht : d t = (δ : F)⁻¹ := by
    dsimp only [t]
    rw [d.leibniz_div_const _ _ δ.property, map_sub, p.derivative,
      show d (v : F) = 0 from v.property, sub_zero, smul_eq_mul, mul_one]
  let fPoly : K[X] := C δ * X + C v
  have hfEval (j : K) : fPoly.eval j = f j := by simp only [fPoly, f, eval_add, eval_mul, hConstEval, eval_X]
  have hfAeval : aeval t fPoly = p.parameter := by
    dsimp only [fPoly]
    rw [map_add (aeval t), aeval_mul, aeval_C, aeval_X, aeval_C]
    change (δ : F) * ((p.parameter - (v : F)) / (δ : F)) + (v : F) = p.parameter
    rw [mul_comm, div_mul_cancel₀ _ hδF, sub_add_cancel]
  have hTransport (P Q : K[X]) (h : ∀ j : K, P.eval (f j) = Q.eval j) :
      aeval p.parameter P = aeval t Q := by
    have he : P.comp fPoly = Q := Polynomial.funext fun j => by rw [eval_comp, hfEval, h]
    rw [← he, aeval_comp, hfAeval]
  let c : K := c₀ * δ ^ 2
  have hc : c ≠ 0 := mul_ne_zero hc₀ (pow_ne_zero _ hδ)
  have hBEval : aeval p.parameter B = q.β ^ 2 := p.leading_evaluates
  have hLeading : q.β ^ 2 = (c : F) * (t * (t - 1)) := by
    rw [← hBEval, hTransport B (C c * (X * (X - 1))) (fun j => by
      rw [hBnorm j]
      simp only [eval_mul, hConstEval, eval_X, eval_sub, eval_one]
      dsimp only [c]
      ring)]
    simp only [aeval_mul, map_sub (aeval t : K[X] →ₐ[K] F), aeval_one, aeval_X, aeval_C]
    rfl
  have hLarge : q.h = (a : F) * t := by
    rw [← hEvalH, hTransport (p.p 0) (C a * X) (fun j => by
      rw [eval_mul, eval_C, eval_X]; exact hHnorm j), aeval_mul, aeval_C, aeval_X]
    rfl
  have hLval : aeval p.parameter (p.p 1) = q.l := p.evaluates 1
  have hXval : aeval p.parameter (p.p 2) = q.x := p.evaluates 2
  have hYval : aeval p.parameter (p.p 3) = q.y := p.evaluates 3
  rcases hShapes with ⟨b, hb, hl, hx, hy⟩ | ⟨b, hb, hl, hx, hy⟩
  · refine ⟨t, δ, a, b, c, hδ, ha, hb, hc, ht, hLeading, hLarge, ?_, ?_, ?_⟩
    · rw [← hLval, hTransport (p.p 1) (C b * (X - 1)) (fun j => by
        simp only [eval_mul, hConstEval, eval_sub, eval_X, eval_one]; exact congrFun hl j)]
      simp only [aeval_mul, aeval_C, map_sub (aeval t : K[X] →ₐ[K] F), aeval_X, aeval_one]
      rfl
    · rw [← hXval, hTransport (p.p 2) (C a * (X - 1)) (fun j => by
        simp only [eval_mul, hConstEval, eval_sub, eval_X, eval_one]; exact congrFun hx j)]
      simp only [aeval_mul, aeval_C, map_sub (aeval t : K[X] →ₐ[K] F), aeval_X, aeval_one]
      rfl
    · rw [← hYval, hTransport (p.p 3) (C b * X) (fun j => by
        simp only [eval_mul, hConstEval, eval_X]; exact congrFun hy j), aeval_mul, aeval_C, aeval_X]
      rfl
  · exfalso
    have hConst : q.l = (b : F) := by
      rw [← hLval, hTransport (p.p 1) (C b) (fun j => by rw [eval_C]; exact congrFun hl j), aeval_C]
      rfl
    exact hVarL (hConst.symm ▸ b.property)

end SaariVerification
