import SaariVerification.LocalPolynomialFractionField
import SaariVerification.TransverseTaylorLaurent

namespace SaariVerification

noncomputable section

open Polynomial
open scoped LaurentSeries PowerSeries

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4500000 in
/-- A transverse derivation extends to a transverse Laurent chart for the
local polynomial ring when it extends regularly and agrees on the parameter. -/
theorem exists_transverse_local_polynomial_chart {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F)
    (hFrac : letI : Algebra A F := f.toRingHom.toAlgebra; IsFractionRing A F)
    {z : A} (hz : Irreducible z) (m : ℤ) (u : Aˣ) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let H := RatFunc F
    let i := algebraMap F H
    let j := (algebraMap A[X] B).comp C
    ∀ (g : B →ₐ[k] H), Function.Injective g →
      (∀ p : A[X], g (algebraMap A[X] B p) = algebraMap F[X] H (p.map f)) →
    ∀ (δ : Derivation k B B) (E : Derivation k H H),
      (∀ a : B, g (δ a) = (i (f z)) ^ m * E (g a)) →
      (i (f z)) ^ m * E (i (f z)) = i (f (u : A)) →
    let K := IsLocalRing.ResidueField B
    let t : K⸨X⸩ := HahnSeries.single 1 1
    ∃ (P : B →ₐ[k] K⟦X⟧) (h : H →ₐ[k] K⸨X⸩),
      P (j z) = PowerSeries.X ∧
      (∀ a, PowerSeries.constantCoeff K (P a) = IsLocalRing.residue B a) ∧
      (∀ a, h (g a) = (P a : K⸨X⸩)) ∧
      ∀ x, h (E x) = (t ^ (-(m + 1)) * (P (j (u : A)) : K⸨X⸩)) *
        laurentEulerWithCoefficients (0 : Derivation k K K) (h x) := by
  intro B H i j g hg hPolynomial δ E hScale hTrans K t
  letI : Algebra B H := g.toRingHom.toAlgebra
  letI : IsScalarTower k B H := IsScalarTower.of_algebraMap_eq (fun a => (g.commutes a).symm)
  letI : IsFractionRing B H := local_polynomial_embedding_isFractionRing f hFrac g hg hPolynomial
  obtain ⟨hB, hZ⟩ := local_polynomial_discreteValuationRing hz
  letI : IsDiscreteValuationRing B := hB
  have hC (a : A) : g (j a) = i (f a) := by
    change g (algebraMap A[X] B (C a)) = _
    rw [hPolynomial, map_C]
    rfl
  have hRegular (a : B) : (algebraMap B H (j z)) ^ m * E (algebraMap B H a) ∈
      (algebraMap B H).range := by
    change g (j z) ^ m * E (g a) ∈ (algebraMap B H).range
    rw [hC, ← hScale]
    exact ⟨δ a, rfl⟩
  let U := u.map j.toMonoidHom
  have hTransverse : (algebraMap B H (j z)) ^ m * E (algebraMap B H (j z)) =
      algebraMap B H (U : B) := by
    change g (j z) ^ m * E (g (j z)) = g (j (u : A))
    simpa only [hC] using hTrans
  exact exists_transverse_taylor_laurent_chart E hZ m hRegular U hTransverse

end

end SaariVerification
