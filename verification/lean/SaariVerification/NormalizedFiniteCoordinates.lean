import SaariVerification.ProjectiveInfinitySupport

namespace SaariVerification

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1900000 in
/-- At a normalized divisor in the finite part of the projective shape
    space, every affine signed coordinate has a lift in the divisor ring. -/
theorem normalized_finite_chart_affine_lifts {k K L ι : Type*}
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]
    (coords : Option ι → K) (hOne : coords none = 1) {j : Option ι} (hj : coords j ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    (f : Localization.AtPrime p →+* L)
    (hfC : ∀ a : integralClosure (projectiveChartRing k coords j) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hFinite : normalizedChartResidue coords j p (projectiveChartCoordinate coords j none) ≠ 0) :
    ∃ r : ι → Localization.AtPrime p, ∀ a, f (r a) = algebraMap K L (coords (some a)) := by
  let R := projectiveChartRing k coords j
  let C := integralClosure R L
  let A := Localization.AtPrime p
  let g : R →+* A := (algebraMap C A).comp (algebraMap R C)
  let x (a : Option ι) : R := projectiveChartCoordinate coords j a
  have hF (a : Option ι) : f (g (x a)) = algebraMap K L (coords a / coords j) := by
    change f (algebraMap C A (algebraMap R C (x a))) = algebraMap K L (coords a / coords j)
    calc
      _ = algebraMap C L (algebraMap R C (x a)) := hfC _
      _ = algebraMap R L (x a) := (IsScalarTower.algebraMap_apply R C L _).symm
      _ = _ := IsScalarTower.algebraMap_apply R K L _
  have hUnit : IsUnit (g (x none)) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hFinite
  let u := hUnit.unit
  have hu : (u : A) = g (x none) := hUnit.unit_spec
  refine ⟨fun a => g (x (some a)) * (↑u⁻¹ : A), fun a => ?_⟩
  have hFu : f (u : A) ≠ 0 := (u.isUnit.map f).ne_zero
  apply mul_right_cancel₀ hFu
  calc
    _ = f ((g (x (some a)) * (↑u⁻¹ : A)) * (u : A)) := (f.map_mul _ _).symm
    _ = f (g (x (some a))) := congrArg f (by rw [mul_assoc, Units.inv_mul, mul_one])
    _ = _ := by
      rw [hF, hu, hF none, hOne, ← map_mul (algebraMap K L)]
      congr 1
      field_simp

end SaariVerification
