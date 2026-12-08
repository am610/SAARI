import SaariVerification.DifferentialFunctionField
import SaariVerification.ProjectiveResidueDimension

/-!
A nonzero tangent residue derivation detects a varying affine
coordinate on a normalized divisor whose image is a curve.
-/
namespace SaariVerification

universe u

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 2200000 in
/-- At a finite normalized chart with a curve image, the nonzero
    residue derivation detects variation of an affine coordinate. -/
theorem normalized_chart_affine_residue_varies {k K L : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] {ι : Type*}
    (coords : Option ι → K) (hOne : coords none = 1) {j : Option ι} (hj : coords j ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    (hImage : ringKrullDim (projectiveChartRing k coords j ⧸
      p.under (projectiveChartRing k coords j)) = 1)
    (f : Localization.AtPrime p →+* L) (hInj : Function.Injective f)
    (hf : ∀ a : integralClosure (projectiveChartRing k coords j) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (r : ι → Localization.AtPrime p) (hr : ∀ a, f (r a) = algebraMap K L (coords (some a))) :
    let R := projectiveChartRing k coords j
    let C := integralClosure R L
    let A := Localization.AtPrime p
    letI : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
    letI : Algebra k A :=
      ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap k R))).toAlgebra
    ∀ (_ : Algebra.FiniteType k C)
      (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A)),
      d ≠ 0 → ∃ a, d (IsLocalRing.residue A (r a)) ≠ 0 := by
  intro R C A hFinite d hd
  letI : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
  letI : Algebra k A :=
    ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap k R))).toAlgebra
  letI : Algebra.FiniteType k C := hFinite
  letI : IsScalarTower k C p.ResidueField := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hDim : ringKrullDim (C ⧸ p) = 1 :=
    (ringKrullDim_quotient_eq_of_integral (R := R) p).trans hImage
  have hNZ : ringKrullDim (R ⧸ p.under R) ≠ 0 := by rw [hImage]; decide
  obtain ⟨a, ha⟩ := normalized_chart_exists_nonconstant_affine_residue coords hOne hj p hNZ f hInj hf r hr
  exact ⟨a, affine_nonconstant_residue_derivative_ne_zero p hDim d hd ha⟩

end SaariVerification
