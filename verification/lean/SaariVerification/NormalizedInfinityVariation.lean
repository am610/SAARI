import SaariVerification.ProjectiveInfinitySupport
import SaariVerification.DifferentialFunctionField

namespace SaariVerification

universe u

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4700000 in
/-- A tangent residue derivation on a normalized divisor with a curve
image detects a varying scaled signed length at infinity. The unit which
relates the scaling to the projective coordinates is fixed by the pivot. -/
theorem normalized_infinite_scaled_length_varies {k K L : Type u}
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
      d ≠ 0 → ∃ a, d (IsLocalRing.residue A (r a)) ≠ 0 := by
  intro R C A hFinite d hd
  letI : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
  letI : Algebra k A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap k R))).toAlgebra
  letI : Algebra.FiniteType k C := hFinite
  letI : IsScalarTower k C p.ResidueField := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let ρ := IsLocalRing.residue A
  let g : R →ₐ[k] IsLocalRing.ResidueField A :=
    { toRingHom := normalizedChartResidue coords chart p, commutes' := fun _ => rfl }
  have hKer : RingHom.ker g.toRingHom = p.under R := by
    change Ideal.comap (algebraMap R C) (Ideal.comap (algebraMap C A) (RingHom.ker ρ)) = p.under R
    rw [IsLocalRing.ker_residue, Localization.AtPrime.comap_maximalIdeal, Ideal.under_def]
  have hNZ : ringKrullDim (R ⧸ RingHom.ker g.toRingHom) ≠ 0 := by rw [hKer, hImage]; decide
  obtain ⟨a, ha⟩ := exists_nonconstant_projectiveChartCoordinate coords chart g hNZ
  have hDim : ringKrullDim (C ⧸ p) = 1 :=
    (ringKrullDim_quotient_eq_of_integral (R := R) p).trans hImage
  have hVar := affine_nonconstant_residue_derivative_ne_zero p hDim d hd ha
  cases a with
  | none =>
    have hZero : g (projectiveChartCoordinate coords chart none) = 0 := hInfinite
    exact (hVar (by rw [hZero, map_zero])).elim
  | some a =>
    by_contra! hAll
    have hMul : ρ (u : A) * ρ (r pivot) = 1 := by
      rw [hPivot, ← map_mul ρ, Units.mul_inv, map_one]
    have hu : d (ρ (u : A)) = 0 := by
      have he := congrArg d hMul
      rw [d.leibniz, smul_eq_mul, smul_eq_mul, hAll pivot, mul_zero, zero_add, d.map_one_eq_zero] at he
      have hn : ρ (r pivot) ≠ 0 := right_ne_zero_of_mul (by rw [hMul]; exact one_ne_zero)
      exact (mul_eq_zero.mp he).resolve_left hn
    apply hVar
    change d (normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some a))) = 0
    rw [hRatio, d.leibniz, smul_eq_mul, smul_eq_mul, hu, hAll, mul_zero, mul_zero, zero_add]

end SaariVerification
