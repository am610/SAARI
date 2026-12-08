import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

namespace SaariVerification

open UniqueFactorizationMonoid

/-- A hypersurface in a factorial ring has at most one component at a
point where a directional derivative is nonzero. -/
theorem principal_minimalPrimes_unique_of_direction {A K : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field K] (ev : A →+* K) (δ : A → K)
    (hZero : δ 0 = 0) (hMul : ∀ a b, δ (a * b) = ev a * δ b + ev b * δ a)
    (f : A) (hf : ev f = 0) (hδ : δ f ≠ 0) {P Q : Ideal A}
    (hP : P ∈ (Ideal.span {f}).minimalPrimes) (hQ : Q ∈ (Ideal.span {f}).minimalPrimes)
    (hPe : P ≤ RingHom.ker ev) (hQe : Q ≤ RingHom.ker ev) : P = Q := by
  classical
  let M := RingHom.ker ev
  have hM : M.IsPrime := RingHom.ker_isPrime ev
  have hf₀ : f ≠ 0 := fun he => hδ (he ▸ hZero)
  have hfprod : (factors f).prod ∈ M := by
    obtain ⟨u, hu⟩ := factors_prod hf₀
    have hmem : f ∈ M := hf
    rwa [← hu, Ideal.mul_unit_mem_iff_mem _ u.isUnit] at hmem
  obtain ⟨p, hp, hpM⟩ := (hM.multiset_prod_mem_iff_exists_mem (factors f)).mp hfprod
  have hpPrime := prime_of_factor p hp
  obtain ⟨q, hq⟩ := dvd_of_mem_factors hp
  have hp₀ : ev p = 0 := hpM
  have hq₀ : ev q ≠ 0 := by
    intro hz
    exact hδ (by rw [hq, hMul, hp₀, hz, zero_mul, zero_mul, add_zero])
  let J := Ideal.span ({p} : Set A)
  have hJ : J.IsPrime := (Ideal.span_singleton_prime hpPrime.ne_zero).mpr hpPrime
  have hfJ : Ideal.span {f} ≤ J := Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <|
    Ideal.mem_span_singleton.mpr ⟨q, hq⟩
  have hUnique (I : Ideal A) (hI : I ∈ (Ideal.span {f}).minimalPrimes) (hIM : I ≤ M) : I = J := by
    have hfI := hI.1.2 (Ideal.subset_span (Set.mem_singleton f))
    rw [hq] at hfI
    have hpI := (hI.1.1.mem_or_mem hfI).resolve_right (fun he => hq₀ (hIM he))
    have hJI : J ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpI)
    exact le_antisymm (hI.2 ⟨hJ, hfJ⟩ hJI) hJI
  exact (hUnique P hP hPe).trans (hUnique Q hQ hQe).symm

end SaariVerification
