import SaariVerification.FiniteTrueTriangleHigherProportional
import SaariVerification.DifferentialPolynomials

/-!
The two roots of a compared product identify its affine factors.
A rational square ratio gives the same restriction by root parity.
-/

namespace SaariVerification

open Polynomial

private theorem affine_root_factor {K : Type*} [Field K]
    (P : K[X]) (x : K) (hP : P ≠ 0) (hDegree : P.natDegree ≤ 1)
    (hRoot : P.IsRoot x) :
    ∃ c : K, c ≠ 0 ∧ P = C c * (X - C x) := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hRoot
  have hQNe : Q ≠ 0 := by
    intro h
    exact hP (by rw [hQ, h, mul_zero])
  have hDegreeQ := natDegree_mul (X_sub_C_ne_zero x) hQNe
  rw [natDegree_X_sub_C, ← hQ] at hDegreeQ
  have hQ₀ : Q.natDegree = 0 := by omega
  have hConst := eq_C_of_natDegree_eq_zero hQ₀
  have hCoeff : Q.coeff 0 ≠ 0 := by
    intro he
    exact hQNe (by rw [hConst, he, C_0])
  exact ⟨Q.coeff 0, hCoeff, by rw [hQ, hConst, mul_comm, coeff_C_zero]⟩

/-- A root of a nonzero polynomial of degree at most one is simple. -/
theorem affine_polynomial_root_multiplicity_one {K : Type*} [Field K]
    (P : K[X]) (x : K) (hP : P ≠ 0) (hDegree : P.natDegree ≤ 1) (hRoot : P.IsRoot x) :
    P.rootMultiplicity x = 1 := by
  obtain ⟨c, hc, hFactor⟩ := affine_root_factor P x hP hDegree hRoot
  rw [hFactor, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) (X_sub_C_ne_zero x)),
    rootMultiplicity_C, rootMultiplicity_X_sub_C_self, zero_add]

/-- A nonzero affine polynomial with the same root as a nonconstant
affine polynomial is its nonzero constant multiple. -/
theorem affine_polynomial_root_proportional {K : Type*} [Field K]
    (P Q : K[X]) (x : K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPDeg : P.natDegree ≤ 1) (hQDeg : Q.natDegree ≤ 1)
    (hPRoot : P.IsRoot x) (hQRoot : Q.IsRoot x) :
    ∃ c : K, c ≠ 0 ∧ P = C c * Q := by
  obtain ⟨p, hpNe, hp⟩ := affine_root_factor P x hP hPDeg hPRoot
  obtain ⟨q, hqNe, hq⟩ := affine_root_factor Q x hQ hQDeg hQRoot
  exact ⟨p / q, div_ne_zero hpNe hqNe, by rw [hp, hq, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hqNe]⟩

/-- Equal products of two affine factors with distinct specified roots
have their other factors exchanged, up to one nonzero constant. -/
theorem affine_equal_products_exchange_factors {K : Type*} [Field K]
    (L M A B : K[X]) (y : K) (hM : M ≠ 0) (hA : A ≠ 0)
    (hMDeg : M.natDegree ≤ 1) (hADeg : A.natDegree ≤ 1)
    (hLAtY : L.eval y ≠ 0) (hMAtY : M.IsRoot y) (hEq : L * A = M * B) :
    ∃ c : K, c ≠ 0 ∧ A = C c * M ∧ B = C c * L := by
  have he := congrArg (eval y) hEq
  have hZero : M.eval y = 0 := hMAtY
  rw [eval_mul, eval_mul, hZero, zero_mul] at he
  have hAAtY : A.IsRoot y := (mul_eq_zero.mp he).resolve_left hLAtY
  obtain ⟨c, hNe, hAC⟩ := affine_polynomial_root_proportional A M y hA hM hADeg hMDeg hAAtY hMAtY
  refine ⟨c, hNe, hAC, ?_⟩
  apply mul_left_cancel₀ hM
  rw [hAC] at hEq
  linear_combination -hEq

/-- A product with a nonconstant affine factor and a nonzero remainder
of degree at most one can be affine only when the remainder is constant. -/
theorem factor_remaining_constant_of_affine_product {K : Type*} [Field K]
    (L A Z : K[X]) (hL : L ≠ 0) (hA : A ≠ 0) (hLDeg : L.natDegree = 1)
    (hZDeg : Z.natDegree ≤ 1) (hEq : L * A = Z) : A.natDegree = 0 := by
  have he := natDegree_mul hL hA
  rw [hEq, hLDeg] at he
  omega

end SaariVerification
