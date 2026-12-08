import SaariVerification.NormalizedInfinityVariation

namespace SaariVerification

universe u

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4600000 in
/-- Projective variation on the normalized tangent divisor is detected
by a signed length divided by the maximal-pole pivot. -/
theorem normalized_infinite_scaled_length_ratio_varies {k K L : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] {ι : Type*}
    (coords : Option ι → K) {chart : Option ι}
    (p : Ideal (integralClosure (projectiveChartRing k coords chart) L)) [p.IsPrime]
    (hImage : ringKrullDim (projectiveChartRing k coords chart ⧸
      p.under (projectiveChartRing k coords chart)) = 1)
    (hInfinite : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) = 0)
    (pivot : ι) (u : (Localization.AtPrime p)ˣ) (r : ι → Localization.AtPrime p)
    (hPivot : r pivot = (↑u⁻¹ : Localization.AtPrime p))
    (hRatio : ∀ a, normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some a)) =
      IsLocalRing.residue _ (u : Localization.AtPrime p) * IsLocalRing.residue _ (r a)) :
    let R := projectiveChartRing k coords chart
    let C := integralClosure R L
    let A := Localization.AtPrime p
    letI : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
    letI : Algebra k A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap k R))).toAlgebra
    ∀ (_ : Algebra.FiniteType k C)
      (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A)),
      d ≠ 0 → ∃ a, d (IsLocalRing.residue A (r a) / IsLocalRing.residue A (r pivot)) ≠ 0 := by
  intro R C A hFinite d hd
  let ρ := IsLocalRing.residue A
  let s (a : ι) : A := (u : A) * r a
  have hS : s pivot = (↑(1 : Aˣ)⁻¹ : A) := by
    change (u : A) * r pivot = 1
    rw [hPivot, Units.mul_inv]
  have hScale (a : ι) : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some a)) =
      ρ ((1 : Aˣ) : A) * ρ (s a) := by
    change _ = ρ (1 : A) * ρ ((u : A) * r a)
    rw [map_one, one_mul, map_mul]
    exact hRatio a
  obtain ⟨a, ha⟩ := normalized_infinite_scaled_length_varies coords p hImage hInfinite pivot 1 s hS hScale hFinite d hd
  have hSame : ρ (r a) / ρ (r pivot) = ρ (s a) := by
    rw [hPivot, map_units_inv, div_inv_eq_mul, mul_comm, show s a = (u : A) * r a from rfl, map_mul]
  exact ⟨a, hSame.symm ▸ ha⟩

end SaariVerification
