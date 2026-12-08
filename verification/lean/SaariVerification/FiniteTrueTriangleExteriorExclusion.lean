import SaariVerification.FiniteTrueTrianglePairedJetExclusion
import SaariVerification.FiniteTrueTrianglePolynomialPlace
import SaariVerification.DifferentialFunctionField
import SaariVerification.TransverseLinearDynamics

namespace SaariVerification

open scoped BigOperators

universe u

private theorem affine_regular_at_place {k F B : Type u}
    [Field k] [IsAlgClosed k] [Field F] [CharZero F] [Algebra k F]
    [CommRing B] [Algebra k B] (f : B →ₐ[k] F) (d : Derivation k F F)
    (hDim : Algebra.trdeg k F ≤ 1) (h x : F) (hVar : d h ≠ 0)
    (hH : d (d h) = 0) (hX : d (d x) = 0) (hh : h ∈ f.toRingHom.range) :
    x ∈ f.toRingHom.range ∧ d x ∈ f.toRingHom.range := by
  have hd : d ≠ 0 := by
    intro he
    exact hVar (by rw [he, Derivation.zero_apply])
  have hRegular {a : F} (ha : d a = 0) : a ∈ f.toRingHom.range := by
    obtain ⟨r, hr⟩ := derivation_constants_of_trdeg_le_one d hd hDim ha
    exact ⟨algebraMap k B r, (f.commutes r).trans hr⟩
  let slope := d x / d h
  have hSlope : d slope = 0 := by
    change d (d x / d h) = 0
    rw [d.leibniz_div_const _ _ hH, hX, smul_zero]
  have hProduct : slope * d h = d x := div_mul_cancel₀ _ hVar
  have hIntercept : d (x - slope * h) = 0 := by
    rw [map_sub, d.leibniz, smul_eq_mul, smul_eq_mul, hSlope, mul_zero, add_zero, hProduct, sub_self]
  have he : slope * h + (x - slope * h) = x := by ring
  exact ⟨he ▸ f.toRingHom.range.add_mem (f.toRingHom.range.mul_mem (hRegular hSlope) hh)
    (hRegular hIntercept), hRegular hX⟩

set_option maxHeartbeats 11000000 in
/-- A finite true triangle with the exact divided equations cannot have
a transverse exterior coefficient place away from the internal roots. -/
theorem finite_true_triangle_false_at_exterior_coefficient_place
    {k A B R : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra R (IsLocalRing.ResidueField A)] [IsFractionRing R (IsLocalRing.ResidueField A)]
    [IsScalarTower k R (IsLocalRing.ResidueField A)]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0)
    (m s t : ℕ) (ht : 0 < t) (hst : t < s) (hTime : 3 * s + 2 * (s - t) < 2 * m)
    (c exteriorForce : Fin 4 → A) (center centerForce : Fin 2 → A)
    (b outsideLength : Fin 3 → Aˣ) (U α : k) (x y : A)
    (hSquareP : (b 0 : A) ^ 2 = c 0 * c 2)
    (hSquareH : (b 1 : A) ^ 2 = c 1 * c 3)
    (hSquareR : (b 2 : A) ^ 2 =
      (c 1 - z ^ (2 * (s - t)) * c 0) * (z ^ (2 * (s - t)) * c 3 - c 2))
    (hSquareX : (outsideLength 0 : A) ^ 2 = x * y)
    (hSquareY : (outsideLength 1 : A) ^ 2 = (x - z ^ (2 * (s - t)) * c 0) * (y - z ^ (2 * t) * c 2))
    (hSquareExterior : (outsideLength 2 : A) ^ 2 =
      (center 0 + algebraMap k A α * (z ^ (2 * (s - t)) * c 0 - c 1 - c 1)) *
      (center 1 + algebraMap k A α *
        (z ^ (2 * t) * c 2 - z ^ (2 * s) * c 3 - z ^ (2 * s) * c 3)))
    (hForce : let j := 2 * m - (3 * s + 2 * (s - t))
      let δ := 2 * m - 3 * s
      let d : Fin 4 → ℕ := ![2 * (s - t), 0, 2 * t, 2 * s]
      ∀ i, D (D (c i)) = trueTriangleDividedInteriorForce z (s - t) j δ c (fun a => ↑(b a)⁻¹) i +
          z ^ (2 * m - d i) * exteriorForce i)
    (hCenterForce : ∀ i, D (D (center i)) = z ^ (2 * m) * centerForce i)
    (hPotential : let n : Fin 3 → ℕ := ![s, s, t]
      (∑ i, z ^ (s - n i) * (↑(b i)⁻¹ : A)) + z ^ s * (∑ i, (↑(outsideLength i)⁻¹ : A)) =
        z ^ s * algebraMap k A U)
    {w : B} (hw : Irreducible w) (ramification : ℕ) (speed : Bˣ)
    (hPlaceRegular : ∀ a : B, algebraMap B (IsLocalRing.ResidueField A) w ^ ramification *
      d (algebraMap B (IsLocalRing.ResidueField A) a) ∈ (algebraMap B (IsLocalRing.ResidueField A)).range)
    (hTransverse : algebraMap B (IsLocalRing.ResidueField A) w ^ ramification *
      d (algebraMap B (IsLocalRing.ResidueField A) w) =
        algebraMap B (IsLocalRing.ResidueField A) (speed : B))
    (lengthPair lengthThird : B) (yPlace : Bˣ) (u : Fin 3 → Bˣ) :
    let K := IsLocalRing.ResidueField A
    let ρ := IsLocalRing.residue A
    let f := algebraMap B K
    d (ρ (c 1)) ≠ 0 →
    (∀ i, d (d (ρ ((Sum.elim c center) i))) = 0) →
    ρ (c 1) ∈ f.range →
    (∀ i, ρ (b i : A) = f (u i : B)) →
    ρ (outsideLength 0 : A) = f lengthPair →
    ρ (outsideLength 2 : A) = f lengthThird →
    ρ y = f (yPlace : B) →
    ((¬ IsUnit lengthPair ∧ IsUnit lengthThird) ∨ (IsUnit lengthPair ∧ ¬ IsUnit lengthThird)) → False := by
  intro K ρ f hVar hAffine hParameter hUnits hPair hThird hY hPlace
  letI : CharZero K := Algebra.charZero_of_charZero k K
  let g : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  have hg : Function.Injective g := IsFractionRing.injective B K
  let h := ρ (c 1)
  let p := Sum.elim c center
  have hHa : d (d h) = 0 := hAffine (.inl 1)
  have hClock : IsUnit (D (c 1)) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [← hd]
    exact hVar
  have hDP (i : Fin 4 ⊕ Fin 2) : ρ (p i) ∈ f.range ∧ d (ρ (p i)) ∈ f.range :=
    affine_regular_at_place g d hDim h (ρ (p i)) hVar hHa (hAffine i) hParameter
  have hDV (i : Fin 4 ⊕ Fin 2) : d (ρ (D (p i))) ∈ f.range := by
    rw [← hd, hAffine i]
    exact f.range.zero_mem
  have hV (i : Fin 4 ⊕ Fin 2) : ρ (D (p i)) ∈ f.range := by
    rw [← hd]
    exact (hDP i).2
  have hNZ : d ≠ 0 := by intro he; exact hVar (by rw [he, Derivation.zero_apply])
  obtain ⟨αClock, hαClock⟩ := derivation_constants_of_trdeg_le_one d hNZ hDim hHa
  have hα₀ : αClock ≠ 0 := by
    intro he
    rw [he, map_zero] at hαClock
    exact hVar hαClock.symm
  let τ := ((isUnit_iff_ne_zero.mpr hα₀).map (algebraMap k B)).unit
  have hτ : ρ (D (c 1)) = f (τ : B) := by
    rw [← hd, IsUnit.unit_spec, ← IsScalarTower.algebraMap_apply k B K]
    exact hαClock.symm
  have hW : f w ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective B K)).mpr hw.ne_zero
  have hWM : w ∈ IsLocalRing.maximalIdeal B :=
    hw.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hPoleStep (j : ℤ) (hj : j < 0) (u₀ : Bˣ) : ∃ v : Bˣ,
      d (f w ^ j * f (u₀ : B)) = f w ^ (j - (ramification + 1 : ℕ)) * f (v : B) :=
    scaled_transverse_derivation_uniformizer_term d hW hWM ramification hPlaceRegular
      speed.isUnit hTransverse u₀ (ne_of_lt hj)
  have hNoPole := finite_true_triangle_leading_potential_regular_of_horizontal_chart (R := R)
    D d hd hDim hz hDz m s t hst hTime c exteriorForce b outsideLength U hClock
    hSquareP hSquareH hSquareR hForce hPotential hw ramification τ u hPoleStep
    (fun i => (hDP (.inl i)).1) (fun i => hV (.inl i)) (fun i => (hDP (.inl i)).2)
    (fun i => hDV (.inl i)) hτ hUnits
  have hz₀ : ρ z = 0 := by
    apply Classical.byContradiction
    exact fun he => hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp he)
  have hA₀ : ρ (z ^ (2 * (s - t))) = 0 := by
    rw [map_pow, hz₀, zero_pow (by omega : 2 * (s - t) ≠ 0)]
  have hB₀ : ρ (z ^ (2 * t)) = 0 := by
    rw [map_pow, hz₀, zero_pow (by omega : 2 * t ≠ 0)]
  have hSquareX₀ : ρ (outsideLength 0 : A) ^ 2 = ρ x * ρ y := by
    rw [← map_pow, hSquareX, map_mul]
  have hEqual : ρ (outsideLength 1 : A) ^ 2 = f lengthPair ^ 2 := by
    rw [← hPair, hSquareX₀, ← map_pow, hSquareY]
    simp only [map_mul, map_sub, hA₀, hB₀, zero_mul, sub_zero]
  have hLengthPair : lengthPair ≠ 0 := by
    intro he
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (outsideLength 0).isUnit
      (by rw [hPair, he, map_zero])
  have hLengthThird : lengthThird ≠ 0 := by
    intro he
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (outsideLength 2).isUnit
      (by rw [hThird, he, map_zero])
  obtain hBad | ⟨hPairNonunit, hOpp⟩ :=
    finite_true_triangle_leading_exterior_pole_or_cancellation g hg lengthPair lengthThird hLengthPair
      hLengthThird (ρ (outsideLength 1 : A)) hEqual hPlace
  · apply hBad
    change (f lengthPair)⁻¹ + (ρ (outsideLength 1 : A))⁻¹ + (f lengthThird)⁻¹ ∈ f.range
    rw [← hPair, ← hThird]
    simpa only [Fin.sum_univ_three] using hNoPole
  have hOpp' : ρ (outsideLength 1 : A) = -ρ (outsideLength 0 : A) := hOpp.trans (congrArg Neg.neg hPair.symm)
  have hThirdOK : IsUnit lengthThird := hPlace.elim And.right (fun he => (hPairNonunit he.1).elim)
  obtain ⟨pLoc, hpLoc⟩ := (hDP (.inl 0)).1
  obtain ⟨qLoc, hqLoc⟩ := (hDP (.inl 2)).1
  have hpLoc' : f pLoc = ρ (c 0) := hpLoc
  have hqLoc' : f qLoc = ρ (c 2) := hqLoc
  have hProd : pLoc * qLoc = (u 0 : B) ^ 2 := by
    apply hg
    change f (pLoc * qLoc) = f ((u 0 : B) ^ 2)
    rw [map_mul, map_pow, ← hUnits, hpLoc', hqLoc', ← map_mul, ← hSquareP, map_pow]
  have hUnitProduct : IsUnit (pLoc * qLoc) := hProd.symm ▸ (u 0).isUnit.pow 2
  let σ := IsLocalRing.residue B
  have hProductR := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hUnitProduct
  change σ (pLoc * qLoc) ≠ 0 at hProductR
  rw [map_mul] at hProductR
  have hPUnit : IsUnit pLoc := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (fun he => hProductR (by rw [he, zero_mul]))
  have hQUnit : IsUnit qLoc := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (fun he => hProductR (by rw [he, mul_zero]))
  let pUnit := hPUnit.unit
  let qUnit := hQUnit.unit
  let xLoc := lengthPair ^ 2 * (↑yPlace⁻¹ : B)
  have hx : ρ x = f xLoc := by
    have hy : f (yPlace : B) ≠ 0 := (yPlace.map f.toMonoidHom).ne_zero
    dsimp only [xLoc]
    rw [map_mul, map_pow, map_units_inv, ← hPair, hSquareX₀, hY, mul_assoc, mul_inv_cancel₀ hy, mul_one]
  have hLengthZero : IsLocalRing.residue B lengthPair = 0 := by
    apply Classical.byContradiction
    exact fun he => hPairNonunit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp he)
  let res : K →ₐ[k] K := AlgHom.id k K
  obtain ⟨paired, hPaired, hPairedPole⟩ := finite_true_triangle_paired_correction_at_coefficient_place
    hz (2 * (s - t)) (2 * t) (by omega) x y (c 0) (c 2) (outsideLength 0) (outsideLength 1)
    hSquareX hSquareY hOpp' res g hg lengthPair xLoc hLengthPair hLengthZero yPlace pUnit qUnit
    hPair hx hY (by change ρ (c 0) = f (pUnit : B); rw [IsUnit.unit_spec, hpLoc'])
    (by change ρ (c 2) = f (qUnit : B); rw [IsUnit.unit_spec, hqLoc'])
  exact finite_true_triangle_paired_pole_false_of_horizontal_chart (R := R)
    D d hd hDim hz hDz m s t (min (2 * (s - t)) (2 * t)) hst hTime (Nat.min_le_left _ _)
    c exteriorForce center centerForce b outsideLength U α hClock
    hSquareP hSquareH hSquareR hSquareExterior hForce hCenterForce hPotential
    paired hPaired hw ramification τ hThirdOK.unit u hPoleStep (fun i => (hDP i).1) hV
    (fun i => (hDP i).2) hDV hτ hUnits
    (hThird.trans (congrArg f hThirdOK.unit_spec).symm) hPairedPole

end SaariVerification
