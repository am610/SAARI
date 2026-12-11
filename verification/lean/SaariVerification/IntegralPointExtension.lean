import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.GoingUp

namespace SaariVerification

open Polynomial

/-- An algebraically closed point of the base ring extends across an
injective integral extension. -/
theorem exists_algHom_extension_of_integral {K A B : Type*} [Field K] [IsAlgClosed K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Algebra A B]
    [IsScalarTower K A B] [Algebra.IsIntegral A B] (hInj : Function.Injective (algebraMap A B))
    (f : A →ₐ[K] K) :
    ∃ g : B →ₐ[K] K, g.comp (IsScalarTower.toAlgHom K A B) = f := by
  classical
  let P := RingHom.ker f.toRingHom
  letI : P.IsPrime := RingHom.ker_isPrime f.toRingHom
  have hker : (⊥ : Ideal B).comap (algebraMap A B) ≤ P := by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hInj]
    exact bot_le
  obtain ⟨Q, _, hQ, heq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal B) hker
  letI : Q.IsPrime := hQ
  let mk := Ideal.Quotient.mkₐ K Q
  have hspec (a : A) : mk (algebraMap A B a) = algebraMap K (B ⧸ Q) (f a) := by
    have hP : a - algebraMap K A (f a) ∈ P := by
      change f (a - algebraMap K A (f a)) = 0
      rw [map_sub, f.commutes]
      exact sub_self _
    rw [← heq] at hP
    have hz : mk (algebraMap A B (a - algebraMap K A (f a))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hP
    rw [map_sub, map_sub, ← IsScalarTower.algebraMap_apply K A B, mk.commutes, sub_eq_zero] at hz
    exact hz
  have hMap : mk.toRingHom.comp (algebraMap A B) = (algebraMap K (B ⧸ Q)).comp f.toRingHom :=
    RingHom.ext hspec
  letI : Algebra.IsIntegral K (B ⧸ Q) := ⟨by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective K Q y
    obtain ⟨p, hpMonic, hp⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    refine ⟨p.map f.toRingHom, hpMonic.map _, ?_⟩
    have h := congrArg mk hp
    simp only [Polynomial.aeval_def, map_zero] at h ⊢
    rw [Polynomial.eval₂_map, ← hMap]
    change p.eval₂ (mk.toRingHom.comp (algebraMap A B)) (mk.toRingHom b) = 0
    rw [← Polynomial.hom_eval₂]
    exact h⟩
  let e := AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ Q))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := B ⧸ Q))
  refine ⟨e.symm.toAlgHom.comp mk, ?_⟩
  ext a
  change e.symm (mk (algebraMap A B a)) = f a
  rw [hspec]
  exact e.symm_apply_apply _

end SaariVerification
