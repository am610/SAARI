import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
A derivation extends to a localization through the dual numbers.
The primal component of each denominator image is a unit.
-/
namespace SaariVerification

open scoped DualNumber nonZeroDivisors
open TrivSqZeroExt

noncomputable section

variable {K A F : Type*} [CommRing K] [CommRing A] [Algebra K A] [CommRing F]
  [Algebra K F] [Algebra A F] [IsScalarTower K A F]

private def derivationToDual (D : Derivation K A A) : A →ₐ[K] F[ε] where
  toFun a := ⟨algebraMap A F a, algebraMap A F (D a)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [D.leibniz, smul_eq_mul]
      ring
  commutes' c := by
    ext <;> simp [← IsScalarTower.algebraMap_apply K A F, algebraMap_eq_inl']

section Localization

variable (M : Submonoid A) [IsLocalization M F]

private theorem derivationToDual_units (D : Derivation K A A) (a : M) :
    IsUnit (derivationToDual (F := F) D (a : A)) := by
  apply isUnit_iff_isUnit_fst.mpr
  change IsUnit (algebraMap A F (a : A))
  exact IsLocalization.map_units F a

private def derivationDualLift (D : Derivation K A A) : F →ₐ[K] F[ε] :=
  IsLocalization.liftAlgHom (derivationToDual_units M D)

private theorem derivationDualLift_on_ring (D : Derivation K A A) (a : A) :
    derivationDualLift (F := F) M D
      (algebraMap A F a) = derivationToDual D a := by
  exact IsLocalization.lift_eq _ _

private theorem derivationDualLift_fst (D : Derivation K A A) (z : F) :
    (derivationDualLift M D z : F[ε]).fst = z := by
  let E : F →ₐ[K] F[ε] := derivationDualLift M D
  let p : F[ε] →ₐ[K] F := fstHom K F F
  have h : p.toRingHom.comp E.toRingHom = RingHom.id F := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro a
    change (E (algebraMap A F a)).fst = algebraMap A F a
    rw [show E (algebraMap A F a) = derivationToDual D a from derivationDualLift_on_ring M D a]
    rfl
  exact RingHom.congr_fun h z

/-- Extend a derivation to a localization. -/
def localizationDerivation (D : Derivation K A A) : Derivation K F F where
  toFun z := (derivationDualLift M D z : F[ε]).snd
  map_add' x y := by rw [map_add, snd_add]
  map_smul' c x := by
    rw [Algebra.smul_def, map_mul, DualNumber.snd_mul, (derivationDualLift M D).commutes]
    simp [Algebra.smul_def, algebraMap_eq_inl']
  map_one_eq_zero' := by
    change (derivationDualLift M D (1 : F) : F[ε]).snd = 0
    rw [map_one, snd_one]
  leibniz' x y := by
    change (derivationDualLift M D (x * y) : F[ε]).snd =
      x • (derivationDualLift M D y : F[ε]).snd + y • (derivationDualLift M D x : F[ε]).snd
    rw [map_mul, DualNumber.snd_mul, derivationDualLift_fst M, derivationDualLift_fst M]
    simp [smul_eq_mul, mul_comm]

theorem localizationDerivation_algebraMap (D : Derivation K A A) (a : A) :
    localizationDerivation (F := F) M D (algebraMap A F a) = algebraMap A F (D a) := by
  change (derivationDualLift M D (algebraMap A F a) : F[ε]).snd = _
  rw [derivationDualLift_on_ring M]
  rfl

/-- Compatible derivations on the base ring remain compatible after
    localizing the source. -/
theorem localizationDerivation_compatible {L : Type*} [CommRing L] [Algebra K L]
    (D : Derivation K A A) (g : F →ₐ[K] L) (E : Derivation K L L)
    (hBase : ∀ a, E (g (algebraMap A F a)) = g (algebraMap A F (D a))) (x : F) :
    E (g x) = g (localizationDerivation M D x) := by
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj M x
  let d := localizationDerivation (F := F) M D
  have hd (a : A) : d (algebraMap A F a) = algebraMap A F (D a) :=
    localizationDerivation_algebraMap M D a
  have h₁ := congrArg (fun z => E (g z)) hx
  have h₂ := congrArg (fun z => g (d z)) hx
  simp only [map_mul, E.leibniz, smul_eq_mul, hBase] at h₁
  simp only [d.leibniz, smul_eq_mul, hd, map_add, map_mul] at h₂
  exact ((IsLocalization.map_units F s).map g).mul_left_cancel
    (add_left_cancel (h₁.trans h₂.symm))

end Localization

variable [IsFractionRing A F]

/-- Extend a derivation on a domain to its fraction field. -/
def fractionDerivation (D : Derivation K A A) : Derivation K F F :=
  localizationDerivation (nonZeroDivisors A) D

theorem fractionDerivation_algebraMap (D : Derivation K A A) (a : A) :
    fractionDerivation (F := F) D (algebraMap A F a) = algebraMap A F (D a) :=
  localizationDerivation_algebraMap (nonZeroDivisors A) D a

end
end SaariVerification
