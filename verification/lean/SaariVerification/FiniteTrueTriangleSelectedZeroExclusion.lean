import SaariVerification.FiniteTrueTriangleTransverseExclusion
import SaariVerification.FiniteTrueTrianglePolynomialPlace
import SaariVerification.DifferentialFunctionField

namespace SaariVerification

open scoped BigOperators

universe u

private theorem affine_curve_value_regular {C F V : Type u}
    [Field C] [IsAlgClosed C] [Field F] [CharZero F] [Algebra C F]
    [CommRing V] [Algebra C V] (f : V →ₐ[C] F) (D : Derivation C F F)
    (hDim : Algebra.trdeg C F ≤ 1) (h p : F) (hMove : D h ≠ 0)
    (hAffine : D (D h) = 0) (hPAffine : D (D p) = 0) (hIn : h ∈ f.toRingHom.range) :
    p ∈ f.toRingHom.range ∧ D p ∈ f.toRingHom.range := by
  have hD : D ≠ 0 := fun he => hMove (by rw [he, Derivation.zero_apply])
  have hConst {a : F} (ha : D a = 0) : a ∈ f.toRingHom.range := by
    obtain ⟨c, hc⟩ := derivation_constants_of_trdeg_le_one D hD hDim ha
    exact ⟨algebraMap C V c, (f.commutes c).trans hc⟩
  let v := D p / D h
  have hv : D v = 0 := by
    change D (D p / D h) = 0
    rw [D.leibniz_div_const _ _ hAffine, hPAffine, smul_zero]
  have hMul : v * D h = D p := div_mul_cancel₀ _ hMove
  have hIntercept : D (p - v * h) = 0 := by
    rw [map_sub, D.leibniz, smul_eq_mul, smul_eq_mul, hv, mul_zero, add_zero, hMul, sub_self]
  have he : v * h + (p - v * h) = p := by ring
  exact ⟨he ▸ f.toRingHom.range.add_mem (f.toRingHom.range.mul_mem (hConst hv) hIn)
    (hConst hIntercept), hConst hPAffine⟩

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 12500000 in
/-- At a selected exterior zero, the affine residue coordinates are
regular. The two possible exterior pole cases then contradict the
true triangle's divided equations in the transported jets. -/
theorem finite_true_triangle_false_at_selected_exterior_zero {k C A V F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field C] [CharZero C] [IsAlgClosed C] [Algebra k C]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra C V] [Algebra k V] [IsScalarTower k C V]
    [Field F] [Algebra C F] [Algebra k F] [IsScalarTower k C F]
    [Algebra V F] [IsScalarTower C V F] [IsFractionRing V F]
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
    (dC : Derivation C F F) (hCurve : Algebra.trdeg C F ≤ 1)
    (i : IsLocalRing.ResidueField A →ₐ[k] F) (hi : ∀ a, dC (i a) = i (d a))
    (w : V) (hw : Irreducible w) (ramification : ℕ) (speed : Vˣ)
    (hTransverse : algebraMap V F w ^ ramification * dC (algebraMap V F w) =
      algebraMap V F (speed : V))
    (lengthPair lengthThird : V) (yPlace : Vˣ) (u : Fin 3 → Vˣ) (x y : A)
    (hSquareX : (outsideLength 0 : A) ^ 2 = x * y)
    (hSquareY : (outsideLength 1 : A) ^ 2 =
      (x - z ^ (2 * (s - t)) * c 0) * (y - z ^ (2 * t) * c 2)) :
    let ρ := IsLocalRing.residue A
    let lead := fun a : A => i (ρ a)
    let f := algebraMap V F
    d (ρ (c 1)) ≠ 0 →
    (∀ j, d (d (ρ ((Sum.elim c center) j))) = 0) →
    lead (c 1) ∈ f.range →
    (∀ j, lead (b j : A) = f (u j : V)) →
    lead (outsideLength 0 : A) = f lengthPair →
    lead (outsideLength 2 : A) = f lengthThird →
    lead y = f (yPlace : V) →
    ((¬ IsUnit lengthPair ∧ IsUnit lengthThird) ∨ (IsUnit lengthPair ∧ ¬ IsUnit lengthThird)) → False := by
  intro ρ lead f hMove hAffine hParameter hUnits hPair hThird hY hPlace
  letI : CharZero F := Algebra.charZero_of_charZero C F
  letI : IsScalarTower k V F := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k C F, IsScalarTower.algebraMap_apply k C V,
      ← IsScalarTower.algebraMap_apply C V F]
  let fC : V →ₐ[C] F := IsScalarTower.toAlgHom C V F
  let g : V →ₐ[k] F := IsScalarTower.toAlgHom k V F
  have hg : Function.Injective g := IsFractionRing.injective V F
  let h := lead (c 1)
  let p := Sum.elim c center
  let l : A →ₐ[k] F := i.comp (IsScalarTower.toAlgHom k A (IsLocalRing.ResidueField A))
  have hLeadD (a : A) : dC (lead a) = lead (D a) := by
    change dC (i (ρ a)) = i (ρ (D a))
    rw [hi, hd]
  have hAff (j : Fin 4 ⊕ Fin 2) : dC (dC (lead (p j))) = 0 := by
    change dC (dC (i (ρ (p j)))) = 0
    rw [hi, hi, hAffine, map_zero]
  have hMoveC : dC h ≠ 0 := by
    change dC (i (ρ (c 1))) ≠ 0
    rw [hi]
    exact (map_ne_zero_iff i i.injective).mpr hMove
  have hDC : dC ≠ 0 := fun he => hMoveC (by rw [he, Derivation.zero_apply])
  have hDP (j : Fin 4 ⊕ Fin 2) : lead (p j) ∈ f.range ∧ dC (lead (p j)) ∈ f.range :=
    affine_curve_value_regular fC dC hCurve h (lead (p j)) hMoveC (hAff (.inl 1)) (hAff j) hParameter
  obtain ⟨rate, hRate⟩ := derivation_constants_of_trdeg_le_one dC hDC hCurve (hAff (.inl 1))
  have hRate₀ : rate ≠ 0 := fun he => hMoveC (by simpa only [he, map_zero] using hRate.symm)
  let τ := ((isUnit_iff_ne_zero.mpr hRate₀).map (algebraMap C V)).unit
  have hτ : lead (D (c 1)) = f (τ : V) := by
    rw [← hLeadD, IsUnit.unit_spec, ← IsScalarTower.algebraMap_apply C V F]
    exact hRate.symm
  have hClock : IsUnit (D (c 1)) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (fun he => hMove ((hd _).trans he))
  apply finite_true_triangle_false_at_transverse_curve_place D d hd hDim hz hDz m s t hst hTime
    c exteriorForce center centerForce b outsideLength U α hClock hSquareP hSquareH hSquareR
    hSquareExterior hForce hCenterForce hPotential dC hCurve i hi w hw ramification speed τ hTransverse u
    hτ (fun j => (hDP j).1) (fun j => by
      change lead (D (p j)) ∈ f.range
      rw [← hLeadD]
      exact (hDP j).2)
    (fun j => by
      change dC (lead (D (p j))) ∈ f.range
      rw [← hLeadD, hAff]
      exact f.range.zero_mem) hUnits
  have hz₀ : ρ z = 0 := by
    apply Classical.byContradiction
    intro he
    exact hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp he)
  have hzLead : l z = 0 := by change i (ρ z) = 0; rw [hz₀, map_zero]
  have hA₀ : l (z ^ (2 * (s - t))) = 0 := by
    rw [map_pow, hzLead, zero_pow (by omega : 2 * (s - t) ≠ 0)]
  have hB₀ : l (z ^ (2 * t)) = 0 := by
    rw [map_pow, hzLead, zero_pow (by omega : 2 * t ≠ 0)]
  have hSquareX₀ : lead (outsideLength 0 : A) ^ 2 = lead x * lead y := by
    change l (outsideLength 0 : A) ^ 2 = l x * l y
    rw [← map_pow, hSquareX, map_mul]
  have hEqual : lead (outsideLength 1 : A) ^ 2 = f lengthPair ^ 2 := by
    rw [← hPair, hSquareX₀]
    change l (outsideLength 1 : A) ^ 2 = l x * l y
    rw [← map_pow, hSquareY]
    simp only [map_mul, map_sub, hA₀, hB₀, zero_mul, sub_zero]
  have hLengthPair : lengthPair ≠ 0 := by
    intro he
    exact (map_ne_zero_iff i i.injective).mpr
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (outsideLength 0).isUnit)
      (by change lead (outsideLength 0 : A) = 0; rw [hPair, he, map_zero])
  have hLengthThird : lengthThird ≠ 0 := by
    intro he
    exact (map_ne_zero_iff i i.injective).mpr
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (outsideLength 2).isUnit)
      (by change lead (outsideLength 2 : A) = 0; rw [hThird, he, map_zero])
  obtain hBad | ⟨hPairNonunit, hOpp⟩ :=
    finite_true_triangle_leading_exterior_pole_or_cancellation g hg lengthPair lengthThird hLengthPair
      hLengthThird (lead (outsideLength 1 : A)) hEqual hPlace
  · left
    intro he
    apply hBad
    change (f lengthPair)⁻¹ + (lead (outsideLength 1 : A))⁻¹ + (f lengthThird)⁻¹ ∈ f.range
    rw [← hPair, ← hThird]
    simpa only [Fin.sum_univ_three] using he
  have hOpp' : ρ (outsideLength 1 : A) = -ρ (outsideLength 0 : A) := by
    apply i.injective
    rw [map_neg]
    exact hOpp.trans (congrArg Neg.neg hPair.symm)
  have hThirdOK : IsUnit lengthThird := hPlace.elim And.right (fun he => (hPairNonunit he.1).elim)
  obtain ⟨pLoc, hpLoc⟩ := (hDP (.inl 0)).1
  obtain ⟨qLoc, hqLoc⟩ := (hDP (.inl 2)).1
  change f pLoc = l (c 0) at hpLoc
  change f qLoc = l (c 2) at hqLoc
  have hProd : pLoc * qLoc = (u 0 : V) ^ 2 := by
    apply hg
    change f (pLoc * qLoc) = f ((u 0 : V) ^ 2)
    have hu : l (b 0 : A) = f (u 0 : V) := hUnits 0
    rw [map_mul, map_pow, ← hu, hpLoc, hqLoc, ← map_mul, ← hSquareP, map_pow]
  have hUnitProduct : IsUnit (pLoc * qLoc) := hProd.symm ▸ (u 0).isUnit.pow 2
  let σ := IsLocalRing.residue V
  have hProductR := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hUnitProduct
  change σ (pLoc * qLoc) ≠ 0 at hProductR
  rw [map_mul] at hProductR
  have hPUnit : IsUnit pLoc := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (fun he => hProductR (by rw [he, zero_mul]))
  have hQUnit : IsUnit qLoc := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (fun he => hProductR (by rw [he, mul_zero]))
  let pUnit := hPUnit.unit
  let qUnit := hQUnit.unit
  let xLoc := lengthPair ^ 2 * (↑yPlace⁻¹ : V)
  have hx : lead x = f xLoc := by
    have hy : f (yPlace : V) ≠ 0 := (yPlace.map f.toMonoidHom).ne_zero
    dsimp only [xLoc]
    rw [map_mul, map_pow, map_units_inv, ← hPair, hSquareX₀, hY, mul_assoc, mul_inv_cancel₀ hy, mul_one]
  have hLengthZero : IsLocalRing.residue V lengthPair = 0 := by
    apply Classical.byContradiction
    intro he
    exact hPairNonunit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp he)
  obtain ⟨paired, hPaired, hPairedPole⟩ := finite_true_triangle_paired_correction_at_coefficient_place
    hz (2 * (s - t)) (2 * t) (by omega) x y (c 0) (c 2) (outsideLength 0) (outsideLength 1)
    hSquareX hSquareY hOpp' i g hg lengthPair xLoc hLengthPair hLengthZero yPlace pUnit qUnit
    hPair hx hY (by change l (c 0) = f (pUnit : V); rw [IsUnit.unit_spec, hpLoc])
    (by change l (c 2) = f (qUnit : V); rw [IsUnit.unit_spec, hqLoc])
  exact Or.inr ⟨min (2 * (s - t)) (2 * t), paired, hThirdOK.unit, Nat.min_le_left _ _, hPaired,
    hThird.trans (congrArg f hThirdOK.unit_spec).symm, hPairedPole⟩

end SaariVerification
