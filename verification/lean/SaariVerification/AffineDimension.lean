import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.NoetherNormalization
import SaariVerification.IntegralDimension
import SaariVerification.TranscendenceDrop

/-!
Noether normalization identifies the Krull dimension of an affine
domain with the transcendence degree of its fraction field.
-/
namespace SaariVerification

noncomputable section

universe u

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]

theorem affine_trdeg_eq_fractionField (K : Type u) [Field K] [Algebra R K] [Algebra k K]
    [IsScalarTower k R K] [IsFractionRing R K] :
    Algebra.trdeg k R = Algebra.trdeg k K := by
  letI : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  have h₀ : Algebra.trdeg R K = 0 := trdeg_eq_zero
  simpa only [h₀, add_zero] using (trdeg_add_eq k R (A := K))

/-- The Krull dimension of a finite-type domain over a field equals
    its finite transcendence degree. -/
theorem ringKrullDim_eq_trdeg_of_affine_domain [Algebra.FiniteType k R] :
    ringKrullDim R = ((Algebra.trdeg k R).toNat : WithBot ℕ∞) := by
  obtain ⟨n, f, hInj, hInt⟩ := exists_integral_inj_algHom_of_fg k R
  let A := MvPolynomial (Fin n) k
  letI : Algebra A R := f.toRingHom.toAlgebra
  letI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  letI : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hInj
  letI : Algebra.IsIntegral A R := ⟨hInt⟩
  have h₀ : Algebra.trdeg A R = 0 := trdeg_eq_zero
  have ht : Algebra.trdeg k A = Algebra.trdeg k R := by
    simpa only [h₀, add_zero] using (trdeg_add_eq k A (A := R))
  have hn : (Algebra.trdeg k R).toNat = n := by
    rw [← ht]
    simp [A, MvPolynomial.trdeg_of_isDomain]
  apply le_antisymm (ringKrullDim_le_trdeg k R)
  rw [hn, ringKrullDim_eq_of_integral_injection hInj]
  have h := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := k) (Fin n)
  simpa [ringKrullDim_eq_zero_of_field] using h

/-- The Krull dimension of an affine domain equals the finite
    transcendence degree of its function field. -/
theorem ringKrullDim_eq_trdeg_fractionField_of_affine_domain [Algebra.FiniteType k R]
    (K : Type u) [Field K] [Algebra R K] [Algebra k K] [IsScalarTower k R K] [IsFractionRing R K] :
    ringKrullDim R = ((Algebra.trdeg k K).toNat : WithBot ℕ∞) := by
  rw [← affine_trdeg_eq_fractionField k R K]
  exact ringKrullDim_eq_trdeg_of_affine_domain k R

end
end SaariVerification
