import SaariVerification.FiniteTrueTriangleSelectedPlace
import SaariVerification.FiniteTrueTriangleSelectedZeroExclusion
import Mathlib.Algebra.Ring.Units

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 10000000 in
/-- The normalized exterior place realizes the coefficient-ring data
for the finite-jet contradiction at a triangle with one true edge. -/
theorem finite_true_triangle_false_at_normalized_exterior_place {k C A F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field C] [CharZero C] [IsAlgClosed C] [Algebra k C]
    [Field F] [Algebra C F] [Algebra k F] [IsScalarTower k C F]
    [Algebra C[X] F] [IsScalarTower C C[X] F]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0)
    (m s t : ℕ) (ht : 0 < t) (hst : t < s) (hTime : 3 * s + 2 * (s - t) < 2 * m)
    (c exteriorForce : Fin 4 → A) (center centerForce : Fin 2 → A)
    (b outsideLength : Fin 3 → Aˣ) (U α : k)
    (hSquareP : (b 0 : A) ^ 2 = c 0 * c 2)
    (hSquareH : (b 1 : A) ^ 2 = c 1 * c 3)
    (hSquareR : (b 2 : A) ^ 2 =
      (c 1 - z ^ (2 * (s - t)) * c 0) * (z ^ (2 * (s - t)) * c 3 - c 2))
    (hSquareExterior : (outsideLength 2 : A) ^ 2 =
      (center 0 + algebraMap k A α * (z ^ (2 * (s - t)) * c 0 - c 1 - c 1)) *
      (center 1 + algebraMap k A α * (z ^ (2 * t) * c 2 - z ^ (2 * s) * c 3 - z ^ (2 * s) * c 3)))
    (hForce : let j := 2 * m - (3 * s + 2 * (s - t))
      let δ := 2 * m - 3 * s
      let order : Fin 4 → ℕ := ![2 * (s - t), 0, 2 * t, 2 * s]
      ∀ i, D (D (c i)) = trueTriangleDividedInteriorForce z (s - t) j δ c (fun a => ↑(b a)⁻¹) i +
          z ^ (2 * m - order i) * exteriorForce i)
    (hCenterForce : ∀ i, D (D (center i)) = z ^ (2 * m) * centerForce i)
    (hPotential : let n : Fin 3 → ℕ := ![s, s, t]
      (∑ i, z ^ (s - n i) * (↑(b i)⁻¹ : A)) + z ^ s * (∑ i, (↑(outsideLength i)⁻¹ : A)) =
        z ^ s * algebraMap k A U)
    (dC dParameter : Derivation C F F) (hCurve : Algebra.trdeg C F ≤ 1)
    (i : IsLocalRing.ResidueField A →ₐ[k] F) (hi : ∀ a, dC (i a) = i (d a))
    (rate : Cˣ) (hRate : ∀ a, dC a = algebraMap C F (rate : C) * dParameter a)
    (a : C) (x y : A) (y₀ : Cˣ)
    (hSquareX : (outsideLength 0 : A) ^ 2 = x * y)
    (hSquareY : (outsideLength 1 : A) ^ 2 =
      (x - z ^ (2 * (s - t)) * c 0) * (y - z ^ (2 * t) * c 2)) :
    let ρ := IsLocalRing.residue A
    let lead := fun v : A => i (ρ v)
    d (ρ (c 1)) ≠ 0 →
    (∀ j, d (d (ρ ((Sum.elim c center) j))) = 0) →
    ρ (b 1 : A) = -ρ (b 0 : A) →
    algebraMap C[X] F X = lead (c 1) →
    lead y = algebraMap C F (y₀ : C) →
    TrueTriangleTransverseExteriorPlaceExists dParameter a
      ![lead (b 0 : A), lead (b 2 : A), lead (outsideLength 0 : A), lead (outsideLength 2 : A)] →
    False := by
  intro ρ lead hMove hAffine hOpp hParameter hy hPlace
  let N := integralClosure C[X] F
  obtain ⟨ξ, edge, hEdge, _, p, hp, _, hDvr, f, lift, _, hFraction, hMap, hLift, hZero, hUnit, _,
    w, hw, ramification, speed, _, hTransverse⟩ := hPlace
  letI : p.IsPrime := hp
  let V := Localization.AtPrime p
  letI : IsDiscreteValuationRing V := hDvr
  letI fAlgebra : Algebra V F := f.toAlgebra
  letI : IsFractionRing V F := hFraction
  let j : C[X] →+* V := (algebraMap N V).comp (algebraMap C[X] N)
  have hj (q : C[X]) : f (j q) = algebraMap C[X] F q := by
    change f (algebraMap N V (algebraMap C[X] N q)) = algebraMap C[X] F q
    rw [hMap, ← IsScalarTower.algebraMap_apply C[X] N F]
  letI cAlgebra : Algebra C V := (j.comp (algebraMap C C[X])).toAlgebra
  letI hCVF : @IsScalarTower C V F Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun q => by
      change algebraMap C F q = f (j (algebraMap C C[X] q))
      rw [hj, ← IsScalarTower.algebraMap_apply C C[X] F]
  letI kAlgebra : Algebra k V := ((algebraMap C V).comp (algebraMap k C)).toAlgebra
  letI hKCV : @IsScalarTower k C V Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  let rateV := rate.map (algebraMap C V).toMonoidHom
  let yV := y₀.map (algebraMap C V).toMonoidHom
  let speedV : Vˣ := speed
  have hRateV : f (rateV : V) = algebraMap C F (rate : C) :=
    (IsScalarTower.algebraMap_apply C V F (rate : C)).symm
  have hSpeed : f w ^ ramification * dC (f w) = f (↑(rateV * speedV : Vˣ) : V) := by
    rw [hRate, ← hRateV]
    calc
      f w ^ ramification * (f (rateV : V) * dParameter (f w)) =
          f (rateV : V) * (f w ^ ramification * dParameter (f w)) := by ring
      _ = f (↑(rateV * speedV : Vˣ) : V) := by rw [hTransverse, Units.val_mul, map_mul]
  have hUnit₀ : IsUnit (lift 0) := hUnit 0 (by rcases hEdge with rfl | rfl <;> decide)
  have hUnit₁ : IsUnit (lift 1) := hUnit 1 (by rcases hEdge with rfl | rfl <;> decide)
  have hUnitNeg : IsUnit (-(lift 0 : V)) := by
    have hMinus : IsUnit (algebraMap C V (-1)) :=
      (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)).map (algebraMap C V)
    have hProduct := hMinus.mul hUnit₀
    convert hProduct using 1
    rw [map_neg, map_one]
    ring
  let u : Fin 3 → Vˣ := ![hUnit₀.unit, hUnitNeg.unit, hUnit₁.unit]
  have hLift₀ : f (lift 0) = lead (b 0 : A) := hLift 0
  have hLift₁ : f (lift 1) = lead (b 2 : A) := hLift 1
  have hUnits (l : Fin 3) : lead (b l : A) = f (u l : V) := by
    fin_cases l
    · change lead (b 0 : A) = f (hUnit₀.unit : V)
      rw [IsUnit.unit_spec, hLift₀]
    · change i (ρ (b 1 : A)) = f (hUnitNeg.unit : V)
      rw [hOpp, map_neg, IsUnit.unit_spec, map_neg, hLift₀]
    · change lead (b 2 : A) = f (hUnit₁.unit : V)
      rw [IsUnit.unit_spec, hLift₁]
  have hChoice : (¬ IsUnit (lift 2) ∧ IsUnit (lift 3)) ∨ (IsUnit (lift 2) ∧ ¬ IsUnit (lift 3)) := by
    rcases hEdge with rfl | rfl
    · exact Or.inl ⟨hZero, hUnit 3 (by decide)⟩
    · exact Or.inr ⟨hUnit 2 (by decide), hZero⟩
  have hParameterV : lead (c 1) ∈ (algebraMap V F).range :=
    ⟨j X, (hj X).trans hParameter⟩
  have hyV : lead y = f (yV : V) :=
    hy.trans (IsScalarTower.algebraMap_apply C V F (y₀ : C))
  refine @finite_true_triangle_false_at_selected_exterior_zero k C A V F
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance hDvr cAlgebra kAlgebra hKCV
    inferInstance inferInstance inferInstance inferInstance fAlgebra hCVF hFraction
    D d hd hDim z hz hDz m s t ht hst hTime c exteriorForce center centerForce b outsideLength U α
    hSquareP hSquareH hSquareR hSquareExterior hForce hCenterForce hPotential dC hCurve i hi
    w ?_ ramification (rateV * speedV) ?_ (lift 2) (lift 3) yV u x y hSquareX hSquareY
    hMove hAffine hParameterV hUnits (hLift 2).symm (hLift 3).symm hyV hChoice
  · exact hw
  · exact hSpeed

end SaariVerification
