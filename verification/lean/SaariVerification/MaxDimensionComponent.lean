import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace SaariVerification

open Order

private theorem ringKrullDim_succ_le_of_nonzero_kernel {R S : Type*}
    [CommRing R] [IsDomain R] [CommRing S] (f : R →+* S) (hf : Function.Surjective f)
    (hKer : RingHom.ker f ≠ ⊥) (n : ℕ) (hn : n ≤ ringKrullDim S) :
    (n + 1 : ℕ) ≤ ringKrullDim R := by
  obtain ⟨c, hc⟩ := le_krullDim_iff.mp hn
  let g : PrimeSpectrum S → PrimeSpectrum R := PrimeSpectrum.comap f
  have hg : StrictMono g := Monotone.strictMono_of_injective
    (fun _ _ hab => Ideal.comap_mono hab)
    (fun _ _ h => PrimeSpectrum.ext_iff.mpr <| Ideal.comap_injective_of_surjective f hf <|
      congrArg PrimeSpectrum.asIdeal h)
  let tail := c.map g hg
  let botPrime : PrimeSpectrum R := ⟨⊥, Ideal.bot_prime⟩
  have hUnder : RingHom.ker f ≤ tail.head.asIdeal := by
    change RingHom.ker f ≤ c.head.asIdeal.comap f
    rw [RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le
  have hLe : botPrime ≤ tail.head := show (⊥ : Ideal R) ≤ tail.head.asIdeal from bot_le
  have hBot : botPrime < tail.head := lt_of_le_of_ne hLe (by
    intro h
    rw [← h] at hUnder
    exact hKer (le_bot_iff.mp hUnder))
  have hc' : (tail.cons botPrime hBot).length = n + 1 := by
    simp [tail, hc, Nat.add_comm]
  exact le_krullDim_iff.mpr ⟨tail.cons botPrime hBot, hc'⟩

/-- A prime quotient attaining the largest possible dimension cannot
be properly contained as a closed subset of another prime component
having that same dimension bound. -/
theorem prime_eq_of_quotient_krullDim_bounds {A : Type*} [CommRing A] (J I : Ideal A)
    [J.IsPrime] (hJI : J ≤ I) (n : ℕ) (hMax : ringKrullDim (A ⧸ J) ≤ n)
    (hDim : n ≤ ringKrullDim (A ⧸ I)) : J = I := by
  by_contra hNe
  letI : IsDomain (A ⧸ J) := (Ideal.Quotient.isDomain_iff_prime J).mpr ‹J.IsPrime›
  let f := Ideal.Quotient.factor hJI
  have hKer : RingHom.ker f ≠ ⊥ := by
    intro h
    have hInj := (RingHom.injective_iff_ker_eq_bot f).mpr h
    apply hNe
    apply le_antisymm hJI
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hInj
    rw [show f (Ideal.Quotient.mk J a) = Ideal.Quotient.mk I a from Ideal.Quotient.factor_mk hJI a, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hLarger := ringKrullDim_succ_le_of_nonzero_kernel f (Ideal.Quotient.factor_surjective hJI) hKer n hDim
  have h := hLarger.trans hMax
  exact (Nat.not_succ_le_self n) (by exact_mod_cast h)

end SaariVerification
