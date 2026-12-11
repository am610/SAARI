import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Analysis.Complex.Basic

/-!
Specialization of a sum of square roots in an integral extension.
This permits checking that a fixed signed potential genuinely cuts down
a Gram chart by evaluating the base chart at one regular configuration.
-/
namespace SaariVerification

open scoped BigOperators

section

variable {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  [Algebra.IsIntegral A B]

/-- Any sum of square roots that is identically a complex constant in an
    integral extension remains such a sum after specializing the base
    ring to a complex point, with some choice of signs at that point. -/
theorem sum_of_square_roots_specializes
    (hinj : Function.Injective (algebraMap A B)) (f : A →ₐ[ℂ] ℂ)
    (a : ι → A) (z : ι → B) (r : ι → ℂ) (U : ℂ)
    (hz : ∀ i, (z i) ^ 2 = algebraMap A B (a i))
    (hr : ∀ i, (r i) ^ 2 = f (a i))
    (hU : ∑ i, z i = algebraMap ℂ B U) :
    ∃ sign : ι → Bool, (∑ i, if sign i then r i else -r i) = U := by
  classical
  let P : Ideal A := RingHom.ker f.toRingHom
  letI : P.IsPrime := RingHom.ker_isPrime f.toRingHom
  have hker : (⊥ : Ideal B).comap (algebraMap A B) ≤ P := by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨Q, _, hQ, heq⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal B) hker
  letI : Q.IsPrime := hQ
  let mk := Ideal.Quotient.mk Q
  let k : ℂ →+* B ⧸ Q := mk.comp (algebraMap ℂ B)
  have hk : Function.Injective k := k.injective
  have hspec (b : A) : mk (algebraMap A B b) = k (f b) := by
    have hP : b - algebraMap ℂ A (f b) ∈ P := by
      change f (b - algebraMap ℂ A (f b)) = 0
      rw [map_sub, f.commutes]
      exact sub_self (f b)
    rw [← heq] at hP
    have hQ' : algebraMap A B (b - algebraMap ℂ A (f b)) ∈ Q := hP
    have hzero : mk (algebraMap A B (b - algebraMap ℂ A (f b))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hQ'
    rw [map_sub, map_sub, ← IsScalarTower.algebraMap_apply, sub_eq_zero] at hzero
    exact hzero
  have hsign (i : ι) : ∃ e : Bool, mk (z i) = k (if e then r i else -r i) := by
    have hsq : (mk (z i)) ^ 2 = (k (r i)) ^ 2 := by
      rw [← map_pow, ← map_pow, hz, hr, hspec]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨true, by simpa only [if_true] using h⟩
    · exact ⟨false, by simpa only [Bool.false_eq_true, if_false, map_neg] using h⟩
  choose sign hsign using hsign
  refine ⟨sign, hk ?_⟩
  rw [map_sum]
  simp_rw [← hsign]
  rw [← map_sum, hU]
  rfl

end
end SaariVerification
