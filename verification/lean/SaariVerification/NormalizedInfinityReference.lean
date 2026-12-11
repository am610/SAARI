import SaariVerification.ProjectiveInfinitySupport

namespace SaariVerification

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 5100000 in
/-- The chart pivot at infinity is a signed length of maximal pole order.
Its inverse is a positive power of the uniformizer times a unit. Scaling
all signed lengths by this power gives the projective distance residues
up to that same unit. -/
theorem normalized_infinite_reference_scale {k K L ι : Type*}
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]
    (coords : Option ι → K) (hOne : coords none = 1)
    {chart : Option ι} (hChart : coords chart ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords chart) L)) [p.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime p)]
    (f : Localization.AtPrime p →+* L) (hfC : ∀ a : integralClosure (projectiveChartRing k coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (z : Localization.AtPrime p) (hz : Irreducible z)
    (hInfinite : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) = 0) :
    let A := Localization.AtPrime p
    let ρ := IsLocalRing.residue A
    ∃ (e : ι) (n : ℕ) (u : Aˣ) (r : ι → A),
      chart = some e ∧ 0 < n ∧ r e = (↑u⁻¹ : A) ∧
      (∀ a, f (r a) = f z ^ n * algebraMap K L (coords (some a))) ∧
      (∀ a, normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some a)) =
        ρ (u : A) * ρ (r a)) := by
  intro A ρ
  let R := projectiveChartRing k coords chart
  let C := integralClosure R L
  let g : R →+* A := (algebraMap C A).comp (algebraMap R C)
  let x (a : Option ι) : R := projectiveChartCoordinate coords chart a
  have hSelf : x chart = 1 := by
    apply Subtype.ext
    exact div_self hChart
  have hNotNone : chart ≠ none := by
    intro h
    have hs : ρ (g (x none)) = 0 := hInfinite
    rw [← h, hSelf, map_one, map_one] at hs
    exact one_ne_zero hs
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hNotNone
  have hEval (a : Option ι) : f (g (x a)) = algebraMap K L (coords a / coords chart) := by
    change f (algebraMap C A (algebraMap R C (x a))) = _
    calc
      _ = algebraMap C L (algebraMap R C (x a)) := hfC _
      _ = algebraMap R L (x a) := (IsScalarTower.algebraMap_apply R C L _).symm
      _ = _ := IsScalarTower.algebraMap_apply R K L _
  let s := g (x none)
  have hs : f s = (algebraMap K L (coords chart))⁻¹ := by
    rw [show f s = algebraMap K L (coords none / coords chart) from hEval none,
      hOne, one_div, map_inv₀]
  have hsNe : s ≠ 0 := by
    intro hz₀
    rw [hz₀, map_zero] at hs
    exact (inv_ne_zero ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hChart)) hs.symm
  obtain ⟨n, u, hFactor⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (R := A) hsNe hz
  have hn : 0 < n := by
    by_contra! h
    have hn₀ : n = 0 := by omega
    have hZero : ρ s = 0 := hInfinite
    rw [hFactor, hn₀, pow_zero, mul_one] at hZero
    exact (u.map ρ.toMonoidHom).ne_zero hZero
  let r (a : ι) := (↑u⁻¹ : A) * g (x (some a))
  have hMul (a : ι) : (u : A) * r a = g (x (some a)) := by
    rw [show r a = (↑u⁻¹ : A) * g (x (some a)) from rfl, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨e, n, u, r, he, hn, ?_, ?_, ?_⟩
  · rw [show r e = (↑u⁻¹ : A) * g (x (some e)) from rfl, ← he, hSelf, map_one, mul_one]
  · intro a
    have h₀ : f (g (x (some a))) = f s * algebraMap K L (coords (some a)) := by
      rw [hs, hEval, map_div₀, div_eq_mul_inv, mul_comm]
    rw [hFactor, map_mul, map_pow] at h₀
    rw [show r a = (↑u⁻¹ : A) * g (x (some a)) from rfl, map_mul, h₀, ← mul_assoc,
      ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · intro a
    change ρ (g (x (some a))) = _
    rw [← map_mul ρ, hMul]

end SaariVerification
