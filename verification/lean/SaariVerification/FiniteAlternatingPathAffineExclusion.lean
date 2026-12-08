import SaariVerification.FiniteTrueTrianglePlaceModel
import Mathlib.Algebra.Polynomial.Derivative

namespace SaariVerification

open Polynomial

/-- The polynomial relation obtained by squaring cancellation of three
signed reciprocals. The first and third arguments are the end squares. -/
def alternatingPathSquareRelation {A : Type*} [CommRing A] (a b c : A) : A :=
  (a * c) ^ 2 - 2 * (a * c) * b * (a + c) + b ^ 2 * (a - c) ^ 2

private theorem alternating_path_square_relation_swap {A : Type*} [CommRing A] (a b c : A) :
    alternatingPathSquareRelation c b a = alternatingPathSquareRelation a b c := by
  unfold alternatingPathSquareRelation
  ring

/-- Cancellation of the signed reciprocals forces the squared identity,
even when the separate signed roots are in a larger field. -/
theorem alternating_path_reciprocal_square_relation {F : Type*} [Field F]
    (u v w : F) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : u⁻¹ + v⁻¹ + w⁻¹ = 0) :
    alternatingPathSquareRelation (u ^ 2) (v ^ 2) (w ^ 2) = 0 := by
  have hCleared : u * w = -v * (u + w) := by
    field_simp [hu, hv, hw] at h
    linear_combination h
  have hSq := congrArg (fun a : F => a ^ 2) hCleared
  have hFactor : u ^ 2 * w ^ 2 - v ^ 2 * (u ^ 2 + w ^ 2) = 2 * v ^ 2 * (u * w) := by
    linear_combination hSq
  have hSq' := congrArg (fun a : F => a ^ 2) hFactor
  unfold alternatingPathSquareRelation
  linear_combination hSq'

set_option maxHeartbeats 2700000 in
/-- At the zero of the first end factor, a nonzero middle square forces
the other end square to have a simple zero there. The value and derivative
of the squared potential relation then give incompatible coefficients. -/
theorem alternating_path_polynomial_relation_false_at_end {K : Type*} [Field K] [CharZero K]
    (b c₁ c₀ : K) (a mid : K[X]) (hb : b ≠ 0) (hmid : mid.eval 0 ≠ 0)
    (hc : C c₁ * X + C c₀ ≠ 0)
    (hRel : alternatingPathSquareRelation (X * a) mid
      ((X + C b) * (C c₁ * X + C c₀)) = 0) : False := by
  have hEval := congrArg (eval 0) hRel
  have hc₀ : c₀ = 0 := by
    apply Classical.byContradiction
    intro hne
    apply mul_ne_zero (pow_ne_zero 2 hmid) (pow_ne_zero 2 (neg_ne_zero.mpr
      (mul_ne_zero hb hne)))
    simpa [alternatingPathSquareRelation] using hEval
  have hc₁ : c₁ ≠ 0 := by
    intro he
    apply hc
    simp [he, hc₀]
  let t := (X + C b) * C c₁
  have hFactor : (X + C b) * (C c₁ * X + C c₀) = X * t := by
    simp only [hc₀, map_zero, add_zero, t]
    ring
  let P := (a * t) ^ 2 * X ^ 2
  let Q := 2 * a * t * mid * (a + t) * X
  let R := mid ^ 2 * (a - t) ^ 2
  have hFactored : X ^ 2 * (P - Q + R) = 0 := by
    rw [hFactor] at hRel
    dsimp only [P, Q, R]
    unfold alternatingPathSquareRelation at hRel
    linear_combination hRel
  have hZero : P - Q + R = 0 := (mul_eq_zero.mp hFactored).resolve_left
    (pow_ne_zero 2 Polynomial.X_ne_zero)
  have ht : t.eval 0 = b * c₁ := by simp [t]
  have ht₀ : t.eval 0 ≠ 0 := ht.trans_ne (mul_ne_zero hb hc₁)
  have he := congrArg (eval 0) hZero
  have hEqual : a.eval 0 = t.eval 0 := by
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (n := 2) (by decide)).mp
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 hmid)
    simpa [P, Q, R] using he
  have hP : P.derivative.eval 0 = 0 := by
    simp [P, derivative_mul, derivative_sq]
  have hQ : Q.derivative.eval 0 =
      2 * a.eval 0 * t.eval 0 * mid.eval 0 * (a.eval 0 + t.eval 0) := by
    simp [Q, derivative_mul]
  have hR : R.derivative.eval 0 = 0 := by
    simp [R, derivative_mul, derivative_sq, hEqual]
  have hDerivative := congrArg (fun p : K[X] => p.derivative.eval 0) hZero
  simp only [derivative_add, derivative_sub, derivative_zero, eval_add, eval_sub, eval_zero,
    hP, hQ, hR, hEqual, zero_sub, add_zero, neg_eq_zero] at hDerivative
  rw [← two_mul] at hDerivative
  have hTwo : (2 : K) ≠ 0 := by norm_num
  exact (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hTwo ht₀) ht₀) hmid) (mul_ne_zero hTwo ht₀))
    hDerivative

private theorem alternating_path_affine_polynomial {k F : Type*} [Field k] [Field F]
    [Algebra k F] (D : Derivation k F F) (x p : F) (hp : D p = 1) (hx : D (D x) = 0) :
    let K := derivationConstantSubfield D
    ∃ a₁ a₀ : K, x = aeval p (C a₁ * X + C a₀) ∧ (a₀ : F) = x - D x * p := by
  intro K
  let a₁ : K := ⟨D x, hx⟩
  let a₀ : K := ⟨x - D x * p, by
    change D (x - D x * p) = 0
    rw [map_sub, D.leibniz, smul_eq_mul, smul_eq_mul, hp, hx, mul_one, mul_zero, add_zero, sub_self]⟩
  refine ⟨a₁, a₀, ?_, rfl⟩
  let f : K[X] →ₐ[K] F := aeval p
  have hEval (a : K) : f (C a) = (a : F) := aeval_C p a
  have hX : f X = p := aeval_X p
  change x = f (C a₁ * X + C a₀)
  rw [map_add, map_mul, hEval a₁, hEval a₀, hX]
  change x = D x * p + (x - D x * p)
  ring

/-- An element with zero second derivative is affine in a coordinate
whose derivative is one, over the differential constants. -/
theorem affine_polynomial_of_derivation_twice_zero {k F : Type*} [Field k] [Field F]
    [Algebra k F] (D : Derivation k F F) (p x : F) (hp : D p = 1) (hx : D (D x) = 0) :
    ∃ P : (derivationConstantSubfield D)[X], P.natDegree ≤ 1 ∧ aeval p P = x := by
  obtain ⟨a, b, he, _⟩ := alternating_path_affine_polynomial D x p hp hx
  exact ⟨C a * X + C b, natDegree_linear_le, he.symm⟩

set_option maxHeartbeats 2800000 in
private theorem alternating_path_affine_relation_false_at_end {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p q a mid c : F) (hP : D p = 1) (hGap : q - p ≠ 0) (hGapD : D (q - p) = 0)
    (hA : D (D a) = 0) (hMid : D (D mid) = 0) (hC : D (D c) = 0)
    (hc : c ≠ 0) (hAt : mid - D mid * p ≠ 0)
    (hRel : alternatingPathSquareRelation (p * a) mid (q * c) = 0) : False := by
  let K := derivationConstantSubfield D
  let b : K := ⟨q - p, hGapD⟩
  letI : CharZero K := inferInstanceAs (CharZero ↥(derivationConstantSubfield D))
  obtain ⟨a₁, a₀, ha, _⟩ := alternating_path_affine_polynomial D a p hP hA
  obtain ⟨c₁, c₀, hc', _⟩ := alternating_path_affine_polynomial D c p hP hC
  obtain ⟨m₁, m₀, hm, hm₀⟩ := alternating_path_affine_polynomial D mid p hP hMid
  let A := C a₁ * X + C a₀
  let M := C m₁ * X + C m₀
  have hb : b ≠ 0 := fun he => hGap (congrArg (fun x : K => (x : F)) he)
  have hEvalM : M.eval 0 ≠ 0 := by
    simp only [M, eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add]
    intro he
    apply hAt
    rw [← hm₀, he]
    rfl
  have hcPoly : C c₁ * X + C c₀ ≠ 0 := by
    intro he
    exact hc (hc'.trans (by rw [he, map_zero]))
  let f : K[X] →ₐ[K] F := aeval p
  have hQ : f (X + C b) = q := by
    rw [map_add, aeval_X, aeval_C]
    change p + (q - p) = q
    ring
  have hMap (x y z : K[X]) : f (alternatingPathSquareRelation x y z) =
      alternatingPathSquareRelation (f x) (f y) (f z) := by
    simp only [alternatingPathSquareRelation, map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hPolynomial : alternatingPathSquareRelation (X * A) M ((X + C b) * (C c₁ * X + C c₀)) = 0 := by
    apply aeval_injective_over_derivation_constants D p hP
    change f _ = f 0
    rw [hMap, map_zero, map_mul, map_mul, hQ, aeval_X]
    change alternatingPathSquareRelation (p * aeval p A) (aeval p M)
      (q * aeval p (C c₁ * X + C c₀)) = 0
    rw [← show a = aeval p A from ha, ← show mid = aeval p M from hm, ← hc']
    exact hRel
  exact alternating_path_polynomial_relation_false_at_end b c₁ c₀ A M hb hEvalM hcPoly hPolynomial

set_option maxHeartbeats 2400000 in
/-- When all three divided small components are affine, the leading
potential cannot cancel for an alternating path with distinct end roots. -/
theorem alternating_path_affine_small_components_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p h q a d c : F) (hMove : D p ≠ 0) (hP : D (D p) = 0) (hH : D h = 0)
    (hGap : q - p ≠ 0) (hGapD : D (q - p) = 0)
    (hA : D (D a) = 0) (hD : D (D d) = 0) (hC : D (D c) = 0)
    (u v w : F) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hU : u ^ 2 = p * a) (hV : v ^ 2 = h * d) (hW : w ^ 2 = q * c)
    (hPot : u⁻¹ + v⁻¹ + w⁻¹ = 0) : False := by
  let δ : Derivation k F F := (D p)⁻¹ • D
  obtain ⟨hParam, hIterations⟩ := affine_residue_derivation_normalization D p hMove hP
  change δ p = 1 at hParam
  have hSecond (x : F) (hx : D (D x) = 0) : δ (δ x) = 0 := by
    have he := hIterations 2 x
    change δ (δ x) = (D p)⁻¹ ^ 2 * D (D x) at he
    rw [he, hx, mul_zero]
  have hGapδ : δ (q - p) = 0 := by change (D p)⁻¹ * D (q - p) = 0; rw [hGapD, mul_zero]
  let mid := h * d
  have hMid : D (D mid) = 0 := by
    have he (x : F) : D (h * x) = h * D x := by
      rw [D.leibniz, hH]
      simp only [smul_eq_mul, mul_zero, add_zero]
    change D (D (h * d)) = 0
    rw [he, he, hD, mul_zero]
  have hMid₀ : mid ≠ 0 := by
    change h * d ≠ 0
    rw [← hV]
    exact pow_ne_zero 2 hv
  have ha₀ : a ≠ 0 := fun he => pow_ne_zero 2 hu (hU.trans (by rw [he, mul_zero]))
  have hc₀ : c ≠ 0 := fun he => pow_ne_zero 2 hw (hW.trans (by rw [he, mul_zero]))
  have hRel := alternating_path_reciprocal_square_relation u v w hu hv hw hPot
  rw [hU, hV, hW] at hRel
  by_cases hAt : mid - δ mid * p = 0
  · have hBoth : δ mid ≠ 0 := fun he => hMid₀ (by simpa only [he, zero_mul, sub_zero] using hAt)
    have hSecondEnd : mid - δ mid * q ≠ 0 := by
      have he : mid - δ mid * q = -(δ mid * (q - p)) := by linear_combination hAt
      rw [he]
      exact neg_ne_zero.mpr (mul_ne_zero hBoth hGap)
    have hQ : δ q = 1 := by rw [map_sub, hParam] at hGapδ; exact sub_eq_zero.mp hGapδ
    have hGap' : p - q ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hGap).symm
    have hGapD' : δ (p - q) = 0 := by rw [map_sub, hParam, hQ, sub_self]
    exact alternating_path_affine_relation_false_at_end δ q p c mid a hQ hGap' hGapD'
      (hSecond c hC) (hSecond mid hMid) (hSecond a hA) ha₀ hSecondEnd
      ((alternating_path_square_relation_swap (p * a) mid (q * c)).trans hRel)
  · exact alternating_path_affine_relation_false_at_end δ p q a mid c hParam hGap hGapδ
      (hSecond a hA) (hSecond mid hMid) (hSecond c hC) hc₀ hAt hRel

end SaariVerification
