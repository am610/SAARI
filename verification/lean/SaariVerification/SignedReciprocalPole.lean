import SaariVerification.FourBodyDistanceRelations
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
A single vanishing radicand at a point of a polynomial parameter
prevents a sum of signed reciprocals from being polynomial.
-/
namespace SaariVerification

open scoped BigOperators
open Polynomial

noncomputable section

/-- If exactly one signed square-root branch vanishes over a point of
    the parameter line, the sum of their reciprocals is not polynomial
    in the parameter. -/
theorem signed_reciprocal_sum_not_polynomial {k F E : Type*} [Field k] [Field F]
    [Algebra k F] [Fintype E] [DecidableEq E] (x : F)
    (hx : Function.Injective (aeval x : k[X] →ₐ[k] F))
    (r : E → F) (hr : ∀ e, r e ≠ 0) (p : E → k[X])
    (hSquare : ∀ e, r e ^ 2 = aeval x (p e)) (a : k) (e₀ : E)
    (hZero : (p e₀).eval a = 0) (hOther : ∀ e, e ≠ e₀ → (p e).eval a ≠ 0)
    (P : k[X]) : (∑ e, (r e)⁻¹) ≠ aeval x P := by
  intro hSum
  let R := k[X]
  let j : R →ₐ[k] F := aeval x
  letI : Algebra R F := j.toRingHom.toAlgebra
  let C := integralClosure R F
  let i := algebraMap C F
  let m := algebraMap R C
  have hBase (a : R) : i (m a) = j a := rfl
  have hm : Function.Injective m := by
    intro a b h
    apply hx
    exact congrArg i h
  have hIntegral (e : E) : IsIntegral R (r e) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hSquare]
    exact isIntegral_algebraMap
  let u (e : E) : C := ⟨r e, hIntegral e⟩
  have hU (e : E) : i (u e) = r e := rfl
  have hSq (e : E) : u e ^ 2 = m (p e) := by
    apply Subtype.ext
    change i (u e ^ 2) = i (m (p e))
    rw [map_pow, hU, hBase, hSquare]
  let q := RingHom.ker (evalRingHom a)
  letI : q.IsPrime := RingHom.ker_isPrime _
  have hKer : RingHom.ker m ≤ q := by
    intro t ht
    have ht' : m t = 0 := RingHom.mem_ker.mp ht
    have ht₀ : t = 0 := hm (ht'.trans (map_zero m).symm)
    rw [ht₀]
    exact q.zero_mem
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := C) q hKer
  letI : Q.IsPrime := hQ
  let ρ := Ideal.Quotient.mk Q
  have hResidue (e : E) : ρ (u e) = 0 ↔ (p e).eval a = 0 := by
    rw [← pow_eq_zero_iff (n := 2) (by decide), ← map_pow, hSq, Ideal.Quotient.eq_zero_iff_mem]
    change p e ∈ Q.comap m ↔ _
    rw [hQq]
    rfl
  have hC : m P * (∏ e, u e) = ∑ e, ∏ f ∈ Finset.univ.erase e, u f := by
    apply Subtype.ext
    change i (m P * (∏ e, u e)) = i (∑ e, ∏ f ∈ Finset.univ.erase e, u f)
    simp only [map_mul, map_prod, map_sum, hBase, hU]
    rw [← hSum]
    exact NewtonianTrajectory.reciprocal_sum_mul_prod r hr
  have hReduced := congrArg ρ hC
  simp only [map_mul, map_prod, map_sum] at hReduced
  have hZ : ρ (u e₀) = 0 := (hResidue e₀).mpr hZero
  have hFull : (∏ e, ρ (u e)) = 0 := Finset.prod_eq_zero (Finset.mem_univ e₀) hZ
  have hErased : (∑ e, ∏ f ∈ Finset.univ.erase e, ρ (u f)) =
      ∏ f ∈ Finset.univ.erase e₀, ρ (u f) := by
    apply Finset.sum_eq_single e₀
    · intro e _ he
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨he.symm, Finset.mem_univ e₀⟩) hZ
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hNonzero : (∏ f ∈ Finset.univ.erase e₀, ρ (u f)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro e he
    exact fun h => hOther e (Finset.mem_erase.mp he).1 ((hResidue e).mp h)
  rw [hFull, mul_zero, hErased] at hReduced
  exact hNonzero hReduced.symm

end

end SaariVerification
