import Mathlib.RingTheory.Localization.Algebra
import SaariVerification.TangentLocalRotation

namespace SaariVerification

open Polynomial
open scoped nonZeroDivisors

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4200000 in
/-- When the original ambient field is the coefficient fraction
field, the polynomial local extension has the rational function
field as its fraction field. -/
theorem local_polynomial_embedding_isFractionRing {k A F : Type*}
    [CommRing k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F)
    (hFrac : letI : Algebra A F := f.toRingHom.toAlgebra; IsFractionRing A F) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    ∀ (g : B →ₐ[k] RatFunc F), Function.Injective g →
      (∀ p : A[X], g (algebraMap A[X] B p) = algebraMap F[X] (RatFunc F) (p.map f)) →
      letI : Algebra B (RatFunc F) := g.toRingHom.toAlgebra
      IsFractionRing B (RatFunc F) := by
  intro B g hg hG
  let H := RatFunc F
  letI : Algebra A F := f.toRingHom.toAlgebra
  letI : IsFractionRing A F := hFrac
  letI : Algebra B H := g.toRingHom.toAlgebra
  letI : FaithfulSMul B H := (faithfulSMul_iff_algebraMap_injective B H).mpr hg
  letI : Algebra A[X] F[X] := (Polynomial.mapRingHom (algebraMap A F)).toAlgebra
  let M := A⁰.map (Polynomial.C : A →+* A[X])
  letI : IsLocalization M F[X] := Polynomial.isLocalization (A⁰) F
  let j := algebraMap A[X] B
  let i := algebraMap F[X] H
  have hMap (p : A[X]) : g (j p) = i (algebraMap A[X] F[X] p) := hG p
  have hRepresent (p : F[X]) :
      ∃ a b : B, g b ≠ 0 ∧ i p = g a / g b := by
    obtain ⟨⟨a, b⟩, hEq⟩ := IsLocalization.surj M p
    have hB : g (j (b : A[X])) ≠ 0 := by
      rw [hMap]
      exact ((IsLocalization.map_units F[X] b).map i).ne_zero
    refine ⟨j a, j (b : A[X]), hB, (eq_div_iff hB).mpr ?_⟩
    rw [hMap, hMap, ← map_mul, hEq]
  apply IsFractionRing.of_field
  intro x
  obtain ⟨p, q, hq, hx⟩ := IsFractionRing.div_surjective (A := F[X]) x
  obtain ⟨pa, pb, hpB, hpEq⟩ := hRepresent p
  obtain ⟨qa, qb, hqB, hqEq⟩ := hRepresent q
  have hqA : g qa ≠ 0 := by
    intro he
    rw [he, zero_div] at hqEq
    exact ((map_ne_zero_iff i (IsFractionRing.injective F[X] H)).mpr (nonZeroDivisors.ne_zero hq)) hqEq
  refine ⟨pa * qb, pb * qa, ?_⟩
  change x = g (pa * qb) / g (pb * qa)
  rw [← hx, hpEq, hqEq, map_mul g, map_mul g]
  field_simp [hpB, hqB, hqA]

end SaariVerification
