import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Invariant

/-!
Going down for an integral extension of a normal domain, embedded in
a finite extension of its characteristic-zero fraction field.
-/
namespace SaariVerification

noncomputable section

open scoped Pointwise

private theorem goingDown_of_invariant_cover (G A B C : Type*) [Group G] [Finite G]
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] [MulSemiringAction G C] [SMulCommClass G A C]
    [Algebra.IsInvariant A C G] [Algebra.IsIntegral A C] [Algebra.IsIntegral B C]
    (hAC : Function.Injective (algebraMap A C)) (hBC : Function.Injective (algebraMap B C)) :
    Algebra.HasGoingDown A B := by
  constructor
  intro p hp Q hQ hpq
  let q := Q.under A
  letI : q.IsPrime := Ideal.IsPrime.under A Q
  have hkerAC : RingHom.ker (algebraMap A C) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot (algebraMap A C)).mp hAC
  have hkerBC : RingHom.ker (algebraMap B C) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot (algebraMap B C)).mp hBC
  have h₀ : (⊥ : Ideal C).comap (algebraMap A C) ≤ p := by
    rw [← RingHom.ker_eq_comap_bot, hkerAC]
    exact bot_le
  obtain ⟨P₀, _, hP₀, hP₀A⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p ⊥ h₀
  have hp₀ : P₀.comap (algebraMap A C) ≤ q := hP₀A ▸ hpq.le
  obtain ⟨P₁, h₁, hP₁, hP₁A⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q P₀ hp₀
  have hQ₀ : (⊥ : Ideal C).comap (algebraMap B C) ≤ Q := by
    rw [← RingHom.ker_eq_comap_bot, hkerBC]
    exact bot_le
  obtain ⟨Q₁, _, hQ₁, hQ₁B⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q ⊥ hQ₀
  have hQ₁A : Q₁.under A = q := by
    rw [← Ideal.under_under (B := B), Ideal.under_def B, hQ₁B]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A C G P₁ Q₁
    (hP₁A.trans hQ₁A.symm)
  let P := (g • P₀).under B
  have hP₀' : (g • P₀).IsPrime := hP₀.smul g
  have hP : P.IsPrime := hP₀'.under B
  have hP₀Q₁ : g • P₀ ≤ Q₁ := by
    rw [hg]
    exact Ideal.map_mono h₁
  have hPQ : P ≤ Q := by
    rw [← hQ₁B]
    exact Ideal.comap_mono hP₀Q₁
  have hPA : P.under A = p := by
    rw [Ideal.under_under, Ideal.under_smul, Ideal.under_def, hP₀A]
  exact ⟨P, hPQ, hP, ⟨hPA.symm⟩⟩

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
/-- Prime chains lift down an integral extension of a normal domain
    in a finite characteristic-zero fraction field extension. -/
theorem integral_hasGoingDown_of_normal_base (A B K L : Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [Field K] [Field L] [CharZero K]
    [Algebra A B] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra B L]
    [Algebra K L] [IsScalarTower A B L] [IsScalarTower A K L]
    [Algebra.IsIntegral A B] [FiniteDimensional K L]
    (hBL : Function.Injective (algebraMap B L)) : Algebra.HasGoingDown A B := by
  let M := AlgebraicClosure K
  let m : L →ₐ[K] M := IsAlgClosed.lift
  letI : Algebra L M := m.toRingHom.toAlgebra
  letI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun a => (m.commutes a).symm)
  let N := IntermediateField.normalClosure K L M
  letI : Algebra A N := ((algebraMap K N).comp (algebraMap A K)).toAlgebra
  letI : IsScalarTower A K N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra B N := ((algebraMap L N).comp (algebraMap B L)).toAlgebra
  letI : IsScalarTower A B N := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap K N (algebraMap A K a) =
      algebraMap L N (algebraMap B L (algebraMap A B a))
    rw [← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A K L,
      ← IsScalarTower.algebraMap_apply K L N])
  let C := integralClosure A N
  let b : B →ₐ[A] C := (IsScalarTower.toAlgHom A B N).codRestrict C
    (fun a => (Algebra.IsIntegral.isIntegral (R := A) a).algebraMap (B := N))
  letI : Algebra B C := b.toRingHom.toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun a => (b.commutes a).symm)
  letI : IsFractionRing C N := integralClosure.isFractionRing_of_finite_extension K N
  letI : IsGalois K N := ⟨⟩
  let G := N ≃ₐ[K] N
  letI : MulSemiringAction G C := IsIntegralClosure.MulSemiringAction A K N C
  letI : Algebra.IsInvariant A C G := Algebra.isInvariant_of_isGalois A K N C
  letI : SMulCommClass G A C := ⟨fun g a c => by
    change galRestrict A K N C g (a • c) = a • galRestrict A K N C g c
    exact map_smul (galRestrict A K N C g) a c⟩
  letI : Algebra.IsIntegral B C := ⟨fun c =>
    (IsIntegralClosure.isIntegral A N c).tower_top⟩
  have hAC : Function.Injective (algebraMap A C) := by
    intro a b h
    apply (IsFractionRing.injective A K)
    apply (algebraMap K N).injective
    simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap C N) h
  apply goingDown_of_invariant_cover G A B C hAC
  intro x y h
  apply hBL
  apply (algebraMap L N).injective
  exact congrArg Subtype.val h

end
end SaariVerification
