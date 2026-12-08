import SaariVerification.NormalizedPolynomialPlace
import SaariVerification.AlgebraicResidueTransverse
import SaariVerification.LocalDerivation

/-!
The derivative with respect to the affine parameter is transverse at
the finite places of a normalized polynomial line.
-/
namespace SaariVerification

open Polynomial

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 3300000 in
/-- A derivation taking the parameter to one has a transverse
    primitive scaling by a nonnegative uniformizer power at every
    normalized finite place of the parameter line. -/
theorem normalized_polynomial_place_transverse_scaling {k F : Type*}
    [Field k] [CharZero k] [Field F] [Algebra k F]
    [Algebra k[X] F] [IsScalarTower k k[X] F]
    [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] (D : Derivation k F F)
    (hX : D (algebraMap k[X] F X) = 1)
    (a : k) (p : Ideal (integralClosure k[X] F))
    [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)]
    (hUnder : p.under k[X] = RingHom.ker (evalRingHom a))
    (f : Localization.AtPrime p →+* F) (hInj : Function.Injective f)
    (hf : ∀ c : integralClosure k[X] F,
      f (algebraMap _ (Localization.AtPrime p) c) = algebraMap _ F c) :
    let A := Localization.AtPrime p
    ∃ (z : A), Irreducible z ∧ ∃ (m : ℕ),
      (∀ b : A, f z ^ m * D (f b) ∈ f.range) ∧
      ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A) := by
  let R := k[X]
  let C := integralClosure R F
  let A := Localization.AtPrime p
  let m := algebraMap R C
  let j := algebraMap C A
  letI : Algebra k C := (m.comp (algebraMap k R)).toAlgebra
  letI : Algebra k A := (j.comp (m.comp (algebraMap k R))).toAlgebra
  letI : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower k C F := IsScalarTower.of_algebraMap_eq (fun t =>
    (IsScalarTower.algebraMap_apply k R F t).trans
      (IsScalarTower.algebraMap_apply R C F (algebraMap k R t)))
  letI : Algebra A F := f.toAlgebra
  letI : IsScalarTower C A F := IsScalarTower.of_algebraMap_eq (fun t => (hf t).symm)
  letI : IsFractionRing C F := integralClosure.isFractionRing_of_finite_extension (RatFunc k) F
  letI : IsFractionRing A F := fractionField_of_prime_localization p f hf
  letI : Algebra.IsAlgebraic k (IsLocalRing.ResidueField A) :=
    normalized_polynomial_place_residue_isAlgebraic a p hUnder
  letI : CharZero (RatFunc k) := Algebra.charZero_of_charZero k (RatFunc k)
  letI : Module.Finite R C := IsIntegralClosure.finite R (RatFunc k) F C
  let hFiniteR : Algebra.FiniteType k R := Algebra.FiniteType.polynomial k
  let hFiniteRC : Algebra.FiniteType R C := inferInstance
  letI : Algebra.FiniteType k C := Algebra.FiniteType.trans hFiniteR hFiniteRC
  have hD : D ≠ 0 := by
    intro h
    rw [h, Derivation.zero_apply] at hX
    exact zero_ne_one hX
  obtain ⟨z, hz⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, hReg, hPrim⟩ := derivation_primitive_after_uniformizer_power (k := k) (R := C) (K := F)
    D hD p A (z := z) hz
  have hfGround (t : k) : f (j (m (algebraMap k R t))) = algebraMap k F t :=
    (hf _).trans ((IsScalarTower.algebraMap_apply R C F (algebraMap k R t)).symm.trans
      (IsScalarTower.algebraMap_apply k R F t).symm)
  let g : A →ₐ[k] F := { toRingHom := f, commutes' := hfGround }
  have hgInj : Function.Injective g := hInj
  have hgReg (x : A) : g z ^ n * D (g x) ∈ g.toRingHom.range := hReg x
  have hgPrim : ∃ x : A, ∃ u : Aˣ, g z ^ n * D (g x) = g (u : A) := hPrim
  have hParam : g (j (m X)) = algebraMap R F X :=
    (hf _).trans (IsScalarTower.algebraMap_apply R C F (X : R)).symm
  have hPower : (f z : F) ^ (n : ℤ) ∈ Set.range (f : Localization.AtPrime p → F) := by
    have h := hgReg (j (m X))
    rw [hParam, hX, mul_one] at h
    exact h
  have hMax : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸
    Ideal.subset_span (Set.mem_singleton _)
  have hn : 0 ≤ n := local_zpow_nonneg_of_mem_range (A := A) (F := F)
    f hInj (z := z) hz.ne_zero hMax (m := n) hPower
  have hCast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
  obtain ⟨u, hu⟩ := primitive_scaled_uniformizer_unit_of_algebraic_residue
    (k := k) (A := A) (F := F) g hgInj D (z := z) hz n hgReg hgPrim
  refine ⟨z, hz, n.toNat, fun x => ?_, u, ?_⟩
  · change (f z : F) ^ n.toNat * D (f x) ∈ Set.range (f : Localization.AtPrime p → F)
    rw [← zpow_natCast, hCast]
    exact hgReg x
  · have h : f z ^ n * D (f z) = f (u : A) := hu
    rwa [← zpow_natCast, hCast]

end SaariVerification
