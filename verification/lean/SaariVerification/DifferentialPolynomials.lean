import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-!
In characteristic zero, a field element killed by an iterated
derivation is polynomial in any parameter with derivative one,
with coefficients in the constant subfield.
-/
namespace SaariVerification

open Polynomial Function

noncomputable section

variable {k F : Type*} [CommRing k] [Field F] [Algebra k F]

/-- The subfield of elements killed by the derivation. -/
def derivationConstantSubfield (D : Derivation k F F) : Subfield F where
  carrier := {a | D a = 0}
  zero_mem' := D.map_zero
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro a b ha hb
    change D (a + b) = 0
    simp only [map_add, show D a = 0 from ha, show D b = 0 from hb, add_zero]
  neg_mem' := by
    intro a ha
    change D (-a) = 0
    simp only [map_neg, show D a = 0 from ha, neg_zero]
  mul_mem' := by
    intro a b ha hb
    change D (a * b) = 0
    simp only [D.leibniz, show D a = 0 from ha, show D b = 0 from hb, smul_zero, add_zero]
  inv_mem' := by
    intro a ha
    change D a⁻¹ = 0
    simp only [D.leibniz_inv, show D a = 0 from ha, smul_zero]

/-- Polynomial differentiation over the constant subfield commutes
    with a derivation by the chain rule. -/
theorem derivation_aeval_constant_coefficients (D : Derivation k F F)
    (x : F) (p : (derivationConstantSubfield D)[X]) :
    D (aeval x p) = aeval x p.derivative * D x := by
  have hC (a : derivationConstantSubfield D) :
      D (algebraMap (derivationConstantSubfield D) F a) = 0 := a.property
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, derivative_add, add_mul]
  | monomial n a =>
    simp only [derivative_monomial, aeval_monomial, D.leibniz, D.leibniz_pow, hC,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, mul_zero, mul_one, add_zero, zero_add]
    ring

private theorem iterate_derivation_aeval_constants (D : Derivation k F F)
    (x : F) (hx : D x = 1) (n : ℕ) (p : (derivationConstantSubfield D)[X]) :
    ((D : F → F)^[n]) (aeval x p) = aeval x ((derivative^[n]) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      derivation_aeval_constant_coefficients D x, hx, mul_one]

variable [CharZero F]

/-- Evaluation at a parameter with derivative one is injective over
    the constant subfield. -/
theorem aeval_injective_over_derivation_constants (D : Derivation k F F)
    (x : F) (hx : D x = 1) :
    Function.Injective (aeval x : (derivationConstantSubfield D)[X] →ₐ[derivationConstantSubfield D] F) := by
  let C := derivationConstantSubfield D
  have hZero (p : C[X]) (hp : aeval x p = 0) : p = 0 := by
    by_contra hp₀
    let n := p.natDegree
    let q := (derivative^[n]) p
    have hqdeg : q.natDegree = 0 := by
      have h := natDegree_iterate_derivative p n
      exact Nat.eq_zero_of_le_zero (by simpa only [n, Nat.sub_self] using h)
    have hqCoeff : q.coeff 0 ≠ 0 := by
      change ((derivative^[n]) p).coeff 0 ≠ 0
      rw [coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        ((leadingCoeff_ne_zero).mpr hp₀)
    have h := congrArg ((D : F → F)^[n]) hp
    rw [iterate_derivation_aeval_constants D x hx, Function.iterate_fixed D.map_zero] at h
    change aeval x q = 0 at h
    rw [eq_C_of_natDegree_eq_zero hqdeg, aeval_C] at h
    exact hqCoeff ((map_eq_zero_iff (algebraMap C F) (algebraMap C F).injective).mp h)
  intro p q h
  refine sub_eq_zero.mp (hZero (p - q) ?_)
  rw [map_sub, h, sub_self]

/-- Over a field of characteristic zero every polynomial has an
antiderivative. -/
theorem exists_polynomial_antiderivative {K : Type*} [Field K] [CharZero K]
    (p : K[X]) : ∃ q : K[X], q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by rw [derivative_add, hp', hq']⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / ((n + 1 : ℕ) : K)), ?_⟩
    rw [derivative_monomial_succ]
    congr 1
    have hn : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simpa only [Nat.cast_succ] using div_mul_cancel₀ a hn

/-- An element killed by an iterated derivative is a polynomial in
    a parameter with derivative one, over the constant subfield. -/
theorem exists_polynomial_of_iterate_derivation_eq_zero (D : Derivation k F F)
    (x : F) (hx : D x = 1) (n : ℕ) {a : F} (ha : ((D : F → F)^[n]) a = 0) :
    ∃ p : (derivationConstantSubfield D)[X], aeval x p = a := by
  let C := derivationConstantSubfield D
  induction n generalizing a with
  | zero => exact ⟨0, by simpa only [Function.iterate_zero_apply, map_zero] using ha.symm⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (a := D a) (by simpa only [Function.iterate_succ_apply] using ha)
    obtain ⟨q, hq⟩ := exists_polynomial_antiderivative p
    have hR : D (a - aeval x q) = 0 := by
      rw [map_sub, derivation_aeval_constant_coefficients D x, hx, mul_one, hq, hp, sub_self]
    let b : C := ⟨a - aeval x q, hR⟩
    refine ⟨q + Polynomial.C b, ?_⟩
    rw [map_add, aeval_C]
    change aeval x q + (a - aeval x q) = a
    ring

end

end SaariVerification
