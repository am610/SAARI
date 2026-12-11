import SaariVerification.InfinityAdjacentExteriorPlace
import SaariVerification.InfinityAdjacentTransverseCoefficient
import SaariVerification.DifferentialFunctionField

namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 255000 in
set_option maxRecDepth 4450 in
set_option maxHeartbeats 2600000 in
/-- The normalized exterior zero gives regular leading positions and
velocities and a polar reciprocal sum for the horizontal tangent jet. -/
theorem infinity_adjacent_false_at_selected_coefficient_place {k C A F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field C] [IsAlgClosed C] [CharZero C] [Algebra k C]
    [Field F] [Algebra C F] [Algebra k F] [IsScalarTower k C F]
    [Algebra C[X] F] [IsScalarTower C C[X] F]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (s n : ℕ) (hs : 0 < s)
    (p : Fin 6 → A) (b : Fin 2 → Aˣ) (ext : A) (U : k)
    (hSq₀ : (b 0 : A) ^ 2 = p 0 * p 4) (hSq₁ : (b 1 : A) ^ 2 = p 1 * p 5)
    (dC dParam : Derivation C F F) (hCurve : Algebra.trdeg C F ≤ 1)
    (i : IsLocalRing.ResidueField A →ₐ[k] F) (hi : ∀ a, dC (i a) = i (d a))
    (rate : Cˣ) (hRate : ∀ a, dC a = algebraMap C F (rate : C) * dParam a)
    (c : C) (r : Fin 4 → F) :
    let ρ := IsLocalRing.residue A
    let lead (a : A) := i (ρ a)
    let N := s + n + 1
    let force (j : Fin 6) :=
      if j = 4 then z ^ s * (0 - p 1 * (↑(b 1)⁻¹ : A) ^ 3)
      else if j = 5 then z ^ s * (0 - p 0 * (↑(b 0)⁻¹ : A) ^ 3)
      else 0
    d (ρ (p 0)) ≠ 0 → (∀ j, d (d (ρ (p j))) = 0) → ρ (b 1 : A) = -ρ (b 0 : A) →
    algebraMap C[X] F X = lead (p 0) → lead ext = ∑ j, (r j)⁻¹ →
    (∀ j, z ^ N ∣ D (D (p j)) - force j) →
    z ^ N ∣ p 0 * p 4 - p 1 * p 5 -
      z ^ s * (((b 0 : A) - (b 1 : A)) * (b 0 : A) * (b 1 : A) * (algebraMap k A U - z ^ n * ext)) →
    InfinityAdjacentExteriorPlaceExists dParam c (lead (b 0 : A)) r → False := by
  intro ρ lead N force hMove hAffine hOpp hParam hEx hAcc hPot hPlace
  let M := integralClosure C[X] F
  obtain ⟨q, hq, _, hDvr, f, _, hFraction, hLift, ⟨u, hu⟩, hPole, w, m, speed, hw, _, hSpeed⟩ := hPlace
  letI : q.IsPrime := hq
  let V := Localization.AtPrime q
  letI : IsDiscreteValuationRing V := hDvr
  letI fAlgebra : Algebra V F := f.toAlgebra
  letI : IsFractionRing V F := hFraction
  let j : C[X] →+* V := (algebraMap M V).comp (algebraMap C[X] M)
  have hj (p : C[X]) : f (j p) = algebraMap C[X] F p :=
    (hLift _).trans (IsScalarTower.algebraMap_apply C[X] M F p).symm
  letI cAlgebra : Algebra C V := (j.comp (algebraMap C C[X])).toAlgebra
  letI kAlgebra : Algebra k V := ((algebraMap C V).comp (algebraMap k C)).toAlgebra
  letI hKCV : @IsScalarTower k C V Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI hCVF : @IsScalarTower C V F Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap C F a = f (j (algebraMap C C[X] a))
      rw [hj, ← IsScalarTower.algebraMap_apply C C[X] F]
  let rateV := rate.map (algebraMap C V).toMonoidHom
  have hRateV : f (rateV : V) = algebraMap C F (rate : C) :=
    (IsScalarTower.algebraMap_apply C V F (rate : C)).symm
  have hTime : f w ^ m * dC (f w) = f (↑(rateV * speed : Vˣ) : V) := by
    rw [hRate, ← hRateV]
    calc
      f w ^ m * (f (rateV : V) * dParam (f w)) = f (rateV : V) * (f w ^ m * dParam (f w)) := by ring
      _ = f (↑(rateV * speed : Vˣ) : V) := by rw [hSpeed, Units.val_mul, map_mul]
  letI : CharZero F := Algebra.charZero_of_charZero C F
  have hLeadD (a : A) : dC (lead a) = lead (D a) := by
    change dC (i (ρ a)) = i (ρ (D a))
    rw [hi, hd]
  have hAff (a : Fin 6) : dC (dC (lead (p a))) = 0 := by
    change dC (dC (i (ρ (p a)))) = 0
    rw [hi, hi, hAffine, map_zero]
  let h := lead (p 0)
  have hMoveC : dC h ≠ 0 := by
    change dC (i (ρ (p 0))) ≠ 0
    rw [hi]
    exact (map_ne_zero_iff i i.injective).mpr hMove
  have hDC : dC ≠ 0 := fun he => hMoveC (by rw [he, Derivation.zero_apply])
  have hConst {a : F} (ha : dC a = 0) : a ∈ Set.range (f : V → F) := by
    obtain ⟨t, ht⟩ := derivation_constants_of_trdeg_le_one dC hDC hCurve ha
    exact ⟨algebraMap C V t, (IsScalarTower.algebraMap_apply C V F t).symm.trans ht⟩
  have hP (a : Fin 6) : lead (p a) ∈ Set.range (f : V → F) := by
    let t := dC (lead (p a)) / dC h
    have ht : dC t = 0 := by
      change dC (dC (lead (p a)) / dC h) = 0
      rw [dC.leibniz_div_const _ _ (hAff 0), hAff a, smul_zero]
    have he : dC (lead (p a) - t * h) = 0 := by
      have hMul : t * dC h = dC (lead (p a)) := div_mul_cancel₀ _ hMoveC
      rw [map_sub, dC.leibniz, smul_eq_mul, smul_eq_mul, ht, mul_zero, add_zero, hMul, sub_self]
    have hSum : t * h + (lead (p a) - t * h) = lead (p a) := by ring
    obtain ⟨a₀, ha₀⟩ := hConst ht
    obtain ⟨b₀, hb₀⟩ := hConst he
    refine ⟨a₀ * j X + b₀, ?_⟩
    change f (a₀ * j X + b₀) = lead (p a)
    rw [map_add, map_mul, ha₀, hj, hParam, hb₀]
    exact hSum
  obtain ⟨a, ha⟩ := derivation_constants_of_trdeg_le_one dC hDC hCurve (hAff 0)
  have ha₀ : a ≠ 0 := fun he => hMoveC (by simpa only [he, map_zero] using ha.symm)
  let τ := ((isUnit_iff_ne_zero.mpr ha₀).map (algebraMap C V)).unit
  have hτ : lead (D (p 0)) = f (τ : V) := by
    rw [← hLeadD, IsUnit.unit_spec]
    exact ha.symm.trans (IsScalarTower.algebraMap_apply C V F a)
  have hClock : IsUnit (D (p 0)) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (fun he => hMove ((hd _).trans he))
  have hV (j : Fin 6) : lead (D (p j)) ∈ Set.range (f : V → F) := by
    rw [← hLeadD]
    exact hConst (hAff j)
  have hB : lead (b 1 : A) = -f (u : V) := by
    change i (ρ (b 1 : A)) = _
    rw [hOpp, map_neg, hu]
  have hExt : lead ext ∉ Set.range (f : V → F) := by rwa [hEx]
  exact @infinity_adjacent_false_at_transverse_coefficient_place k C A V F
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance hDvr cAlgebra kAlgebra hKCV
    inferInstance inferInstance inferInstance inferInstance fAlgebra hCVF hFraction
    D d hd hDim z hz hDz s n hs p b ext U hClock hSq₀ hSq₁ dC hCurve i hi w hw m (rateV * speed) τ u
    hTime hP hV hτ hu.symm hB hAcc hPot hExt

end SaariVerification
