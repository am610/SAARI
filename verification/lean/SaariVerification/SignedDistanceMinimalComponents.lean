import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Localization.AtPrime
import SaariVerification.IntegralDimension
import SaariVerification.MaxDimensionComponent
import SaariVerification.RectangleShapeComponent

namespace SaariVerification

open Order

/-- A domain localization at a point admits only one minimal prime
through that point. -/
theorem minimalPrimes_eq_of_atPrime_domain {A : Type*} [CommRing A] (M : Ideal A) [M.IsPrime]
    [IsDomain (Localization.AtPrime M)] {P Q : Ideal A}
    (hP : P ∈ minimalPrimes A) (hQ : Q ∈ minimalPrimes A) (hPM : P ≤ M) (hQM : Q ≤ M) : P = Q := by
  let e := IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime M) M
  let zeroPrime : {p : Ideal (Localization.AtPrime M) // p.IsPrime} := ⟨⊥, Ideal.bot_prime⟩
  let P' : {p : Ideal A // p.IsPrime ∧ p ≤ M} := ⟨P, hP.1.1, hPM⟩
  let Q' : {p : Ideal A // p.IsPrime ∧ p ≤ M} := ⟨Q, hQ.1.1, hQM⟩
  have hUnderP : (e zeroPrime).val ≤ P := by
    change e zeroPrime ≤ P'
    rw [← e.apply_symm_apply P']
    exact e.monotone (show (⊥ : Ideal (Localization.AtPrime M)) ≤ (e.symm P').val from bot_le)
  have hUnderQ : (e zeroPrime).val ≤ Q := by
    change e zeroPrime ≤ Q'
    rw [← e.apply_symm_apply Q']
    exact e.monotone (show (⊥ : Ideal (Localization.AtPrime M)) ≤ (e.symm Q').val from bot_le)
  have hPrime : (e zeroPrime).val.IsPrime := (e zeroPrime).property.1
  exact (le_antisymm (hP.2 ⟨hPrime, bot_le⟩ hUnderP) hUnderP).trans
    (le_antisymm hUnderQ (hQ.2 ⟨hPrime, bot_le⟩ hUnderQ))

theorem prime_mem_minimalPrimes_of_krullDim {A : Type*} [CommRing A] (J I : Ideal A)
    [I.IsPrime] (hJI : J ≤ I) (n : ℕ) (hMax : ∀ P ∈ J.minimalPrimes, P ≤ I → ringKrullDim (A ⧸ P) ≤ n)
    (hDim : n ≤ ringKrullDim (A ⧸ I)) : I ∈ J.minimalPrimes := by
  obtain ⟨P, hP, hPI⟩ := Ideal.exists_minimalPrimes_le hJI
  letI : P.IsPrime := hP.1.1
  have he := prime_eq_of_quotient_krullDim_bounds P I hPI n (hMax P hP hPI) hDim
  exact he ▸ hP

namespace NewtonianTrajectory

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

theorem signedDistanceIdeal_mem_minimalPrimes [q.signedDistanceIdeal.IsPrime]
    (J : Ideal (DistancePolynomial ι)) (hJI : J ≤ q.signedDistanceIdeal) (n : ℕ)
    (hMax : ∀ P ∈ J.minimalPrimes, P ≤ q.signedDistanceIdeal → ringKrullDim (DistancePolynomial ι ⧸ P) ≤ n)
    (hn : n ≤ ringKrullDim q.DistanceCoordinateRing) : q.signedDistanceIdeal ∈ J.minimalPrimes :=
  prime_mem_minimalPrimes_of_krullDim J q.signedDistanceIdeal hJI n hMax
    (q.distance_ring_krullDim_eq.symm ▸ hn)

end NewtonianTrajectory

open NewtonianTrajectory

theorem signedDistanceZeroSet_covered_by_minimalPrimes {ι : Type*} (J : Ideal (DistancePolynomial ι))
    (r : (ι × ι) → ℂ) (hr : r ∈ signedDistanceZeroSet J) :
    ∃ P ∈ J.minimalPrimes, r ∈ signedDistanceZeroSet P := by
  let e : DistancePolynomial ι →+* ℂ := (MvPolynomial.aeval r).toRingHom
  letI : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  have hJ : J ≤ RingHom.ker e := hr
  obtain ⟨P, hP, hPe⟩ := Ideal.exists_minimalPrimes_le hJ
  exact ⟨P, hP, fun f hf => RingHom.mem_ker.mp (hPe hf)⟩

namespace NewtonianTrajectory

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)

/-- A full-dimensional orbit selects a minimal prime of the level ideal.
Uniqueness on a preconnected real set transfers the orbit's rectangle tests
using the finite cover by those primes. -/
theorem rectangle_tests_of_minimal_components (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (J : Ideal (DistancePolynomial (Fin 4))) (hJI : J ≤ q.signedDistanceIdeal)
    (hMax : ∀ P ∈ J.minimalPrimes, P ≤ q.signedDistanceIdeal →
      ringKrullDim (DistancePolynomial (Fin 4) ⧸ P) ≤ 3)
    (hDimension : 3 ≤ ringKrullDim q.DistanceCoordinateRing)
    (S : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ))) (hS : IsPreconnected S)
    (hLevel : ∀ p ∈ S, shapeSignedLengths p ∈ signedDistanceZeroSet J)
    (hUnique : ∀ p ∈ S, ∀ P Q : J.minimalPrimes, shapeSignedLengths p ∈ signedDistanceZeroSet P.val →
      shapeSignedLengths p ∈ signedDistanceZeroSet Q.val → P = Q)
    (hAnchor : (q.x t₀, q.y t₀) ∈ S) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hRect : (rectangleX a, rectangleY b) ∈ S) (hMoment : inertia (rectangleX a) (rectangleY b) = q.moment t₀) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ^ 2 + 2 * t - 1 ≠ 0 ∧
      ∃ w : Fin 4 → ℂ, ∀ n, 0 < n → n ≤ 59 →
        MvPolynomial.eval w (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0 := by
  letI : q.signedDistanceIdeal.IsPrime := q.signedDistanceIdeal_isPrime ho hc ⟨t₀, ht₀⟩
  letI : Finite J.minimalPrimes :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (DistancePolynomial (Fin 4)) J).to_subtype
  let P : J.minimalPrimes := ⟨q.signedDistanceIdeal, q.signedDistanceIdeal_mem_minimalPrimes J hJI 3 hMax hDimension⟩
  have hCover (p) (hp : p ∈ S) : ∃! j : J.minimalPrimes, shapeSignedLengths p ∈ signedDistanceZeroSet j.val := by
    obtain ⟨Q, hQ, hPoint⟩ := signedDistanceZeroSet_covered_by_minimalPrimes J (shapeSignedLengths p) (hLevel p hp)
    refine ⟨⟨Q, hQ⟩, hPoint, ?_⟩
    intro Q' hQ'
    exact hUnique p hp Q' ⟨Q, hQ⟩ hQ' hPoint
  exact q.rectangle_tests_of_shape_component ho hc hcenter ht₀ hI S hS Subtype.val P rfl hCover hAnchor a b ha hb hab hRect hMoment

end NewtonianTrajectory

end SaariVerification
