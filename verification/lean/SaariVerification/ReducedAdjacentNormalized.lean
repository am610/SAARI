import SaariVerification.PrimitiveCoordinateVariation
import SaariVerification.ReducedAdjacentHorizontal

/-!
A primitive tangent scaling converts signed-length residue variation
into the strengthened adjacent order bound in the reduced phase field.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 2600000 in
/-- A primitive tangent scaling at a finite divisor with two adjacent
    vanishing lengths gives a contradiction when every nonzero residue
    derivation detects variation in a signed length. -/
theorem reducedField_finite_primitive_tangential_adjacent_false (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (z : A) (hz : Irreducible z) (m : ℕ) (c : A)
    (hPositions : let p := q.reducedFieldCoordinate (i := i) (j := j)
      ∀ a, p (.inl (0, a)) ∈ f.toRingHom.range ∧ p (.inl (1, a)) ∈ f.toRingHom.range)
    (hRegular : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ a, f z ^ m * D (f a) ∈ f.toRingHom.range)
    (hTangent : f z ^ m * q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij (f z) = f (z * c))
    (hPrimitive : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∃ a, ∃ u : Aˣ, f z ^ m * D (f a) = f (u : A))
    (r : Fin 6 → A)
    (hLength : ∀ e, f (r e) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength e))
    (hZero : r 0 ∈ IsLocalRing.maximalIdeal A)
    (hR : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4)) →
      q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, b)) ∈ f.toRingHom.range)
    (hDetect : ∀ d : Derivation ℂ (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A),
      d ≠ 0 → ∃ e, d (IsLocalRing.residue A (r e)) ≠ 0) :
    False := by
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  have hVar : ∃ (e : Fin 6) (a : A), IsUnit a ∧ f a = f z ^ m * D (f (r e)) :=
    primitive_tangent_coordinate_derivative_isUnit (k := ℂ) (A := A)
      (F := q.ReducedPhaseFunctionField i j) f hf D (z := z) hz m
      hRegular c hTangent hPrimitive r hDetect
  exact q.reducedField_finite_tangential_adjacent_false hij ho hc ht₀ hcenter hI
    f hf z hz m c hPositions hRegular hTangent r hLength hZero hR hVar

/-- The order bound for the two adjacent lengths at a finite tangent boundary. -/
theorem reducedField_finite_primitive_tangential_adjacent_order_ge (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (z : A) (hz : Irreducible z) (m : ℕ) (c : A)
    (hPositions : let p := q.reducedFieldCoordinate (i := i) (j := j)
      ∀ a, p (.inl (0, a)) ∈ f.toRingHom.range ∧ p (.inl (1, a)) ∈ f.toRingHom.range)
    (hRegular : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ a, f z ^ m * D (f a) ∈ f.toRingHom.range)
    (hTangent : f z ^ m * q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij (f z) = f (z * c))
    (hPrimitive : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∃ a, ∃ u : Aˣ, f z ^ m * D (f a) = f (u : A))
    (r : Fin 6 → A)
    (hLength : ∀ e, f (r e) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength e))
    (hZero : r 0 ∈ IsLocalRing.maximalIdeal A)
    (hR : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4)) →
      q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, b)) ∈ f.toRingHom.range)
    (hDetect : ∀ d : Derivation ℂ (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A),
      d ≠ 0 → ∃ e, d (IsLocalRing.residue A (r e)) ≠ 0) :
    ∃ (n : ℕ) (u v : Aˣ), n ≠ 0 ∧ r 0 = z ^ n * (u : A) ∧ r 1 = z ^ n * (v : A) ∧
      IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A) ∧
      z ^ n ∣ (u : A) ^ 2 - (v : A) ^ 2 ∧ 6 * n ≤ 2 * m := by
  exact (q.reducedField_finite_primitive_tangential_adjacent_false hij ho hc ht₀ hcenter hI
    f hf z hz m c hPositions hRegular hTangent hPrimitive r hLength hZero hR hDetect).elim

end

end SaariVerification.NewtonianTrajectory
