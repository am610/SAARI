import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Basic
import SaariVerification.SignedDistances

/-!
An injective integral extension preserves Krull dimension. Contraction
strictly preserves comparable primes, and going up lifts each finite chain.
-/
namespace SaariVerification

section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

private theorem strictMono_prime_comap :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro P Q h
  have h' : P.asIdeal < Q.asIdeal := h
  obtain ⟨hle, x, hxQ, hxP⟩ := SetLike.lt_iff_le_and_exists.mp h'
  letI : P.asIdeal.IsPrime := P.isPrime
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hxQ, hxP⟩
    (Algebra.IsIntegral.isIntegral (R := R) x)

private theorem lift_prime_chain (hinj : Function.Injective (algebraMap R S))
    (c : LTSeries (PrimeSpectrum R)) :
    ∃ d : LTSeries (PrimeSpectrum S), d.length = c.length ∧
      PrimeSpectrum.comap (algebraMap R S) d.last = c.last := by
  have hker : RingHom.ker (algebraMap R S) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hinj
  suffices H : ∀ (n : ℕ) (c : LTSeries (PrimeSpectrum R)), c.length = n →
      ∃ d : LTSeries (PrimeSpectrum S), d.length = c.length ∧
        PrimeSpectrum.comap (algebraMap R S) d.last = c.last by exact H c.length c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c hlenC
    by_cases hn : n = 0
    · let P := c.last.asIdeal
      letI : P.IsPrime := c.last.isPrime
      obtain ⟨Q, _, hQ, hcomap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal S) (by
          rw [← RingHom.ker_eq_comap_bot, hker]
          exact bot_le)
      let q : PrimeSpectrum S := ⟨Q, hQ⟩
      refine ⟨RelSeries.singleton (· < ·) q, ?_, ?_⟩
      · simpa only [RelSeries.singleton_length, hlenC] using hn.symm
      · apply PrimeSpectrum.ext
        simpa only [RelSeries.last_singleton] using hcomap
    · have hlast : c.eraseLast.last < c.last :=
        c.eraseLast_last_rel_last (by simpa only [hlenC] using hn)
      obtain ⟨d, hlen, hlastD⟩ := ih c.eraseLast.length (by
        rw [RelSeries.eraseLast_length, hlenC]
        omega) c.eraseLast rfl
      let P := c.last.asIdeal
      letI : P.IsPrime := c.last.isPrime
      have hp : d.last.asIdeal.comap (algebraMap R S) ≤ P := by
        change PrimeSpectrum.comap (algebraMap R S) d.last ≤ c.last
        rw [hlastD]
        exact hlast.le
      obtain ⟨Q, hq, hQ, hcomap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral P d.last.asIdeal hp
      let q : PrimeSpectrum S := ⟨Q, hQ⟩
      have hqmap : PrimeSpectrum.comap (algebraMap R S) q = c.last :=
        PrimeSpectrum.ext hcomap
      have hlt : d.last < q := by
        refine lt_of_le_of_ne hq (fun he => ?_)
        exact hlast.ne (hlastD.symm.trans
          ((congrArg (PrimeSpectrum.comap (algebraMap R S)) he).trans hqmap))
      refine ⟨d.snoc q hlt, ?_, ?_⟩
      · rw [RelSeries.snoc_length, hlen, RelSeries.eraseLast_length, hlenC]
        omega
      · simpa only [RelSeries.last_snoc] using hqmap

/-- Krull dimension is preserved by an injective integral extension. -/
theorem ringKrullDim_eq_of_integral_injection [Nontrivial R]
    (hinj : Function.Injective (algebraMap R S)) : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · exact Order.krullDim_le_of_strictMono _
      (strictMono_prime_comap (R := R) (S := S))
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    letI : Nontrivial S := hinj.nontrivial
    rw [Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length, WithBot.coe_le_coe]
    apply iSup_le
    intro c
    obtain ⟨d, he, _⟩ := lift_prime_chain hinj c
    exact he ▸ le_iSup (fun p : LTSeries (PrimeSpectrum S) => (p.length : ℕ∞)) d

/-- A prime subvariety in a finite integral cover has the same dimension
    as the prime subvariety defined by its contraction. -/
theorem ringKrullDim_quotient_eq_of_integral (P : Ideal S) [P.IsPrime] :
    ringKrullDim (S ⧸ P) = ringKrullDim (R ⧸ P.comap (algebraMap R S)) := by
  letI : (P.comap (algebraMap R S)).IsPrime := Ideal.comap_isPrime _ P
  exact ringKrullDim_eq_of_integral_injection (Ideal.quotientMap_injective
    (I := P) (f := algebraMap R S))

end

namespace NewtonianTrajectory

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- The squared-distance and signed-distance coordinate rings have
    the same Krull dimension. -/
theorem distance_ring_krullDim_eq [q.signedDistanceIdeal.IsPrime] :
    ringKrullDim q.SignedDistanceCoordinateRing = ringKrullDim q.DistanceCoordinateRing := by
  letI : q.distanceIdeal.IsPrime := q.distanceIdeal_isPrime_of_signed
  letI : Algebra q.DistanceCoordinateRing q.SignedDistanceCoordinateRing :=
    q.squaredToSigned.toRingHom.toAlgebra
  letI : Algebra.IsIntegral q.DistanceCoordinateRing q.SignedDistanceCoordinateRing :=
    ⟨q.squaredToSigned_isIntegral⟩
  exact ringKrullDim_eq_of_integral_injection q.squaredToSigned_injective

end NewtonianTrajectory
end SaariVerification
