import SaariVerification.FiniteAttachedTriangleAffinePolynomials
import SaariVerification.FourSignedSquareClasses

/-!
The two weaker signed lengths of an unequal attached triangle
have distinct square classes. Neither has the class of the maximal
square when the common small factor is affine.
-/

namespace SaariVerification

open Polynomial

private theorem attached_triangle_large_factor_multiplicity {K : Type*} [Field K] [CharZero K]
    (s : K) (i : Fin 3) :
    (attachedTriangleLargeFactors s i).rootMultiplicity (attachedTriangleRoots s i) = 1 :=
  affine_polynomial_root_multiplicity_one _ _ (attached_triangle_large_factor_ne_zero s i)
    (attached_triangle_large_factor_degree s i).le (attached_triangle_large_factor_root s i)

/-- No ratio of two distinct large affine triangle factors is a square
in the rational parameter field. -/
theorem attached_triangle_distinct_large_factor_ratio_not_square {K : Type*} [Field K] [CharZero K]
    (s : K) (hs : s ≠ 0) (i j : Fin 3) (hij : i ≠ j) :
    let L := attachedTriangleLargeFactors s
    let e := algebraMap K[X] (RatFunc K)
    ¬ IsSquare (e (L i) / e (L j)) := by
  intro L e hSquare
  have hParity := root_multiplicity_parity_of_rational_square_ratio (L i) (L j)
    (attached_triangle_large_factor_ne_zero s i) (attached_triangle_large_factor_ne_zero s j)
    (attachedTriangleRoots s i) hSquare
  rw [attached_triangle_large_factor_multiplicity,
    rootMultiplicity_eq_zero (attached_triangle_large_factor_eval_ne_zero s hs j i hij.symm)] at hParity
  omega

/-- Multiplying one large triangle factor by an affine small factor
cannot give the square class of a different large triangle factor. -/
theorem attached_triangle_weak_square_ratio_not_square {K : Type*} [Field K] [CharZero K]
    (s : K) (hs : s ≠ 0) (i j : Fin 3) (hij : i ≠ j)
    (A : K[X]) (hA : A ≠ 0) (hDegree : A.natDegree ≤ 1) (c : K) (hc : c ≠ 0) :
    let L := attachedTriangleLargeFactors s
    let e := algebraMap K[X] (RatFunc K)
    ¬ IsSquare (e (L i * A) / e (C c * L j)) := by
  intro L e hSquare
  let a := attachedTriangleRoots s i
  let b := attachedTriangleRoots s j
  have hLi : L i ≠ 0 := attached_triangle_large_factor_ne_zero s i
  have hLj : L j ≠ 0 := attached_triangle_large_factor_ne_zero s j
  have hP := mul_ne_zero hLi hA
  have hQ := mul_ne_zero (C_ne_zero.mpr hc) hLj
  have hParity (x : K) := root_multiplicity_parity_of_rational_square_ratio
    (L i * A) (C c * L j) hP hQ x hSquare
  have hAroot : A.IsRoot a := by
    by_contra hNo
    have hAt := hParity a
    rw [rootMultiplicity_mul hP, rootMultiplicity_mul hQ, rootMultiplicity_C, zero_add,
      attached_triangle_large_factor_multiplicity, rootMultiplicity_eq_zero hNo,
      rootMultiplicity_eq_zero (attached_triangle_large_factor_eval_ne_zero s hs j i hij.symm)] at hAt
    omega
  obtain ⟨d, hd, he⟩ := affine_polynomial_root_proportional A (L i) a hA hLi
    hDegree (attached_triangle_large_factor_degree s i).le hAroot
    (attached_triangle_large_factor_root s i)
  have hAt := hParity b
  have hEval : (L i).eval b ≠ 0 := attached_triangle_large_factor_eval_ne_zero s hs i j hij
  have hN : ¬ A.IsRoot b := by
    rw [he, IsRoot.def, eval_mul, eval_C]
    exact mul_ne_zero hd hEval
  rw [rootMultiplicity_mul hP, rootMultiplicity_mul hQ, rootMultiplicity_C, zero_add,
    rootMultiplicity_eq_zero hEval, rootMultiplicity_eq_zero hN,
    attached_triangle_large_factor_multiplicity] at hAt
  omega

private theorem quotient_mem_of_square_add_mem {F : Type*} [Field F] [CharZero F]
    (L : Subfield F) (a b : F) (hb : b ≠ 0) (haSq : a ^ 2 ∈ L) (hbSq : b ^ 2 ∈ L)
    (hSum : (a + b) ^ 2 ∈ L) : a / b ∈ L := by
  have hTwo : (2 : F) ∈ L := by simpa only [one_add_one_eq_two] using L.add_mem L.one_mem L.one_mem
  have hProd : a * b ∈ L := by
    have he : a * b = ((a + b) ^ 2 - a ^ 2 - b ^ 2) / 2 := by
      apply (eq_div_iff (by norm_num : (2 : F) ≠ 0)).mpr
      ring
    rw [he]
    exact L.div_mem (L.sub_mem (L.sub_mem hSum haSq) hbSq) hTwo
  have he : a / b = (a * b) / (b ^ 2) := by field_simp [hb]; ring
  rw [he]
  exact L.div_mem hProd hbSq

/-- Three signed square roots with a zero sum lie in one square class. -/
theorem three_signed_square_classes {F : Type*} [Field F] [CharZero F]
    (L : Subfield F) (a b c : F) (hc : c ≠ 0)
    (haSq : a ^ 2 ∈ L) (hbSq : b ^ 2 ∈ L) (hcSq : c ^ 2 ∈ L)
    (hSum : a + b + c = 0) : a / c ∈ L ∧ b / c ∈ L := by
  have hA : a + c = -b := by linear_combination hSum
  have hB : b + c = -a := by linear_combination hSum
  exact ⟨quotient_mem_of_square_add_mem L a c hc haSq hcSq (by rw [hA, neg_sq]; exact hbSq),
    quotient_mem_of_square_add_mem L b c hc hbSq hcSq (by rw [hB, neg_sq]; exact haSq)⟩

/-- A sum of two distinct nonrational square-root classes cannot
equal a rational element plus one square-root class. -/
theorem independent_square_root_sum_not_rational_plus_root {F : Type*} [Field F] [CharZero F]
    (L : Subfield F) (a b c r : F) (ha : a ∉ L) (hb : b ∉ L) (hab : a / b ∉ L)
    (haSq : a ^ 2 ∈ L) (hbSq : b ^ 2 ∈ L) (hcSq : c ^ 2 ∈ L) (hr : r ∈ L)
    (hSum : a + b + c = r) : False := by
  have hBn : b ≠ 0 := fun he => hb (he.symm ▸ L.zero_mem)
  by_cases hc : c = 0
  · have he : a + b = r := by simpa only [hc, add_zero] using hSum
    exact hab (quotient_mem_of_square_add_mem L a b hBn haSq hbSq (he.symm ▸ L.pow_mem hr 2))
  by_cases hR : r = 0
  · have he : a + b = -c := (eq_neg_iff_add_eq_zero).mpr (hSum.trans hR)
    exact hab (quotient_mem_of_square_add_mem L a b hBn haSq hbSq (by rw [he, neg_sq]; exact hcSq))
  have hAn : a ≠ 0 := fun he => ha (he.symm ▸ L.zero_mem)
  have hN : a + b + c + (-r) = 0 := by rw [hSum, add_neg_cancel]
  have hr' : -r ∈ L := L.neg_mem hr
  rcases four_signed_square_classes L a b c (-r) hAn hBn hc (neg_ne_zero.mpr hR)
      haSq hbSq hcSq (by rw [neg_sq]; exact L.pow_mem hr 2) hN with
    hAll | h | h | h
  · exact ha (by simpa only [div_mul_cancel₀ _ (neg_ne_zero.mpr hR)] using L.mul_mem hAll.1 hr')
  · exact ha ((eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h.1 : a - r = 0)).symm ▸ hr)
  · exact hb ((eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h.1 : b - r = 0)).symm ▸ hr)
  · have hLast : (a + b) ^ 2 ∈ L := by
      rw [h.2, zero_pow (by decide)]
      exact L.zero_mem
    exact hab (quotient_mem_of_square_add_mem L a b hBn haSq hbSq hLast)

end SaariVerification
