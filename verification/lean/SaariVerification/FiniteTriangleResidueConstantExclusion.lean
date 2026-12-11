import SaariVerification.HorizontalTriangleCurvePlaceExclusion
import SaariVerification.FiniteTriangleUnequalOuterPole
import SaariVerification.FiniteCurveConstantExtension
import SaariVerification.TriangleExteriorPoleTransport
import SaariVerification.FiniteTriangleHorizontalExclusion

/-!
Select the exterior pole over the differential constants of the leading
curve, and use it to contradict the original divided local equations.
-/
namespace SaariVerification

open scoped BigOperators IntermediateField.algebraAdjoinAdjoin

universe u

private theorem map_newton_triangle_force {F J : Type*} [Field F] [Field J]
    (i : F →+* J) (b x : Fin 3 → F) (j : Fin 3) :
    i (triangleNewtonForce b x j) = triangleNewtonForce (i ∘ b) (i ∘ x) j := by
  fin_cases j <;> simp [triangleNewtonForce, Function.comp_def, map_div₀]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 5300000 in
/-- The divided triangle equations are inconsistent when their leading
residue is a curve over its differential constants and the two outer
circular residues are nonzero constants. -/
theorem horizontal_triangle_false_over_residue_constants {k A B : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (L N : ℕ) (hN : 0 < N)
    (c : (Fin 3 ⊕ Fin 3) → A) (u e : Fin 3 → Aˣ)
    (hCenterX : (∑ i : Fin 3, c (.inl i)) = 0) (hCenterY : (∑ i : Fin 3, c (.inr i)) = 0)
    (hKinetic : L = 0 → let ρ := IsLocalRing.residue A
      (∑ i : Fin 3, d (ρ (c (.inl i))) * d (ρ (c (.inr i)))) = 0)
    (hVariation : L ≠ 0 → ∃ j : Fin 3, d (IsLocalRing.residue A (c (.inl j))) ≠ 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct (c ∘ Sum.inl) (c ∘ Sum.inr) i)
    (g : (Fin 3 ⊕ Fin 3) → A)
    (hForce : let f := Sum.elim (triangleLiftedForce u (c ∘ Sum.inl)) (triangleLiftedForce u (c ∘ Sum.inr))
      ∀ i, D (D (c i)) = z ^ L * f i + z ^ N * g i)
    (wPlus wMinus : IsLocalRing.ResidueField A) (hPlus : wPlus ≠ 0) (hMinus : wMinus ≠ 0)
    (hConstPlus : d wPlus = 0) (hConstMinus : d wMinus = 0)
    (hExterior : ∀ j, IsLocalRing.residue A (e j : A) ^ 2 =
      wMinus * (wPlus + IsLocalRing.residue A (c (.inl j))))
    (weights : (Fin 3 ⊕ Fin 3) → Fin 3 → IsLocalRing.ResidueField A)
    (hConstWeights : ∀ i j, d (weights i j) = 0)
    (hLeadingForce : ∀ i, IsLocalRing.residue A (g i) =
      ∑ j, weights i j * (IsLocalRing.residue A (e j : A) ^ 3)⁻¹)
    (U : k)
    (hPotential : (∑ i, (↑(u i)⁻¹ : A)) + z ^ N * (∑ j, (↑(e j)⁻¹ : A)) = z ^ N * algebraMap k A U) :
    False := by
  let K := IsLocalRing.ResidueField A
  let ρ := IsLocalRing.residue A
  let x (j : Fin 3) := ρ (c (.inl j))
  let y (j : Fin 3) := ρ (c (.inr j))
  let β (j : Fin 3) := ρ (u j : A)
  let r (j : Fin 3) := ρ (e j : A)
  have hzR : ρ z = 0 :=
    (IsLocalRing.residue_eq_zero_iff z).mpr (hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _))
  have hβ (j : Fin 3) : β j ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u j).isUnit
  have hr (j : Fin 3) : r j ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (e j).isUnit
  have hβSq (j : Fin 3) : β j ^ 2 = triangleEdgeProduct x y j := by
    simpa only [map_pow, map_triangle_edge_product, β, x, y, Function.comp_def] using congrArg ρ (hSq j)
  have hx : (∑ i, x i) = 0 := by simp only [x, ← map_sum, hCenterX, map_zero]
  have hy : (∑ i, y i) = 0 := by simp only [y, ← map_sum, hCenterY, map_zero]
  have hU : (∑ i, (β i)⁻¹) = 0 := by
    have he := congrArg ρ hPotential
    simpa only [map_add, map_sum, map_mul, map_pow, map_units_inv, hzR, zero_pow hN.ne',
      zero_mul, add_zero, β] using he
  have hdρ (a : A) : d (ρ a) = ρ (D a) := hd a
  have hd₂ (i : Fin 3 ⊕ Fin 3) : d (d (ρ (c i))) = ρ z ^ L *
      ρ (Sum.elim (triangleLiftedForce u (c ∘ Sum.inl)) (triangleLiftedForce u (c ∘ Sum.inr)) i) := by
    rw [hdρ, hdρ, hForce, map_add, map_mul, map_mul, map_pow, map_pow, hzR,
      zero_pow hN.ne', zero_mul, add_zero]
  have hAccX (i : Fin 3) : d (d (x i)) = if L = 0 then triangleNewtonForce β x i else 0 := by
    change d (d (ρ (c (.inl i)))) = _
    rw [hd₂, hzR]
    by_cases hL : L = 0
    · rw [hL, pow_zero, one_mul, if_pos rfl]
      exact triangle_lifted_force_residue u (c ∘ Sum.inl) i
    · rw [zero_pow hL, zero_mul, if_neg hL]
  have hAccY (i : Fin 3) : d (d (y i)) = if L = 0 then triangleNewtonForce β y i else 0 := by
    change d (d (ρ (c (.inr i)))) = _
    rw [hd₂, hzR]
    by_cases hL : L = 0
    · rw [hL, pow_zero, one_mul, if_pos rfl]
      exact triangle_lifted_force_residue u (c ∘ Sum.inr) i
    · rw [zero_pow hL, zero_mul, if_neg hL]
  obtain ⟨E, hClosed, s, hs, j₀, dC, hj₀, hD, hJC, hConst⟩ :=
    exists_finite_curve_extension_with_closed_constants (B := B) d hDim
  let H := AlgebraicClosure K
  let C := derivationConstantSubfield E
  let J := IntermediateField.adjoin C s
  letI : IsAlgClosed C := hClosed
  letI : Algebra C J := Subalgebra.algebra J.toSubalgebra
  letI : Module J J := Semiring.toModule
  let cMap : k →+* C := (algebraMap k H).codRestrict C (fun a => E.map_algebraMap a)
  letI : Algebra k C := cMap.toAlgebra
  letI : CharZero C := Algebra.charZero_of_charZero k C
  letI : Algebra k J := ((algebraMap C J).comp (algebraMap k C)).toAlgebra
  letI : @IsScalarTower k C J Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  let i : K →ₐ[k] J :=
    { toRingHom := j₀
      commutes' := fun a => by
        apply Subtype.ext
        change (j₀ (algebraMap k K a) : H) = algebraMap k H a
        rw [hj₀, ← IsScalarTower.algebraMap_apply k K H] }
  let B' := Algebra.adjoin C s
  letI : Algebra.FiniteType C B' :=
    (Subalgebra.fg_iff_finiteType B').mp (Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩)
  let X := i ∘ x
  let Y := i ∘ y
  let β' := i ∘ β
  let r' := i ∘ r
  have hβ' (j : Fin 3) : β' j ≠ 0 := (map_ne_zero_iff i i.injective).mpr (hβ j)
  have hr' (j : Fin 3) : r' j ≠ 0 := (map_ne_zero_iff i i.injective).mpr (hr j)
  have hSq' (j : Fin 3) : β' j ^ 2 = triangleEdgeProduct X Y j := by
    change i (β j) ^ 2 = _
    rw [← map_pow, hβSq]
    exact map_triangle_edge_product i.toRingHom x y j
  have hX' : (∑ j, X j) = 0 := by simp only [X, Function.comp_apply, ← map_sum, hx, map_zero]
  have hY' : (∑ j, Y j) = 0 := by simp only [Y, Function.comp_apply, ← map_sum, hy, map_zero]
  have hU' : (∑ j, (β' j)⁻¹) = 0 := by simp only [β', Function.comp_apply, ← map_inv₀, ← map_sum, hU, map_zero]
  have hDi (a : K) : dC (i a) = i (d a) := hD a
  have hT (hL : L = 0) : (∑ j, dC (X j) * dC (Y j)) = 0 := by
    have he := congrArg i (hKinetic hL)
    simpa only [X, Y, Function.comp_apply, hDi, map_mul, map_sum, map_zero] using he
  have hForceX (j : Fin 3) : dC (dC (X j)) = if L = 0 then triangleNewtonForce β' X j else 0 := by
    change dC (dC (i (x j))) = _
    rw [hDi, hDi, hAccX]
    split_ifs with hL
    · exact map_newton_triangle_force i.toRingHom β x j
    · exact map_zero i
  have hForceY (j : Fin 3) : dC (dC (Y j)) = if L = 0 then triangleNewtonForce β' Y j else 0 := by
    change dC (dC (i (y j))) = _
    rw [hDi, hDi, hAccY]
    split_ifs with hL
    · exact map_newton_triangle_force i.toRingHom β y j
    · exact map_zero i
  have hVar (hL : L ≠ 0) : ∃ j, dC (X j) ≠ 0 := by
    obtain ⟨j, hj⟩ := hVariation hL
    refine ⟨j, ?_⟩
    change dC (i (x j)) ≠ 0
    rw [hDi]
    exact (map_ne_zero_iff i i.injective).mpr hj
  obtain ⟨a, ha⟩ := hConst wPlus hConstPlus
  obtain ⟨b, hb⟩ := hConst wMinus hConstMinus
  have ha₀ : a ≠ 0 := fun he => by
    rw [he, map_zero] at ha
    exact (map_ne_zero_iff i i.injective).mpr hPlus ha.symm
  have hb₀ : b ≠ 0 := fun he => by
    rw [he, map_zero] at hb
    exact (map_ne_zero_iff i i.injective).mpr hMinus hb.symm
  have hGeom (j : Fin 3) : r' j ^ 2 = algebraMap C J b * (algebraMap C J a + X j) := by
    change (i (r j)) ^ 2 = _
    rw [← map_pow, hExterior j, map_mul, map_add, ha, hb]
    rfl
  obtain ⟨h, l, P, hPos, hVel, ⟨u', hUnits⟩, τ, hRate⟩ :=
    triangle_exterior_place_of_unequal_outer_constants (B := B') dC hJC L β' X Y hβ' hSq'
      hX' hY' hU' hT hForceX hForceY hVar a b ha₀ hb₀ r' hr' hGeom
  let V := P.ring
  letI : IsDiscreteValuationRing V := P.dvr
  letI : IsFractionRing V J := P.fraction
  letI : Algebra C V := ((algebraMap C J).codRestrict V P.ground).toAlgebra
  letI : Algebra k V := ((algebraMap C V).comp (algebraMap k C)).toAlgebra
  letI : @IsScalarTower k C V Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : @IsScalarTower C V J Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hMove : IsUnit (D (c (.inl 1) - c (.inl 0))) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro he
    have hZero : dC (X 1 - X 0) = 0 := by
      change dC (i (ρ (c (.inl 1))) - i (ρ (c (.inl 0)))) = 0
      rw [← map_sub i, ← map_sub ρ, hDi, hdρ, he, map_zero]
    exact (τ.map V.subtype.toMonoidHom).ne_zero (hRate.trans hZero)
  have hWeight (a : Fin 3 ⊕ Fin 3) (b : Fin 3) :
      ∃ W : C, algebraMap C J W = i (weights a b) := hConst _ (hConstWeights a b)
  choose W hW using hWeight
  have hMem (x : J) (hx : x ∈ V) : x ∈ (algebraMap V J).range := ⟨⟨x, hx⟩, rfl⟩
  refine horizontal_triangle_false_at_curve_place (C := C) (V := V) (F := J)
    D d hd hz hDz L N hN c u e hMove hSq g hForce U hPotential hDim dC hJC i hDi
    P.z P.irreducible_z P.order P.speed τ P.transverse u' ?_ ?_ ?_ ?_ ?_ ?_
  · change i (ρ (D (c (.inl 1) - c (.inl 0)))) = ((τ : V) : J)
    rw [hRate]
    change _ = dC (i (ρ (c (.inl 1))) - i (ρ (c (.inl 0))))
    rw [← map_sub i, ← map_sub ρ, hDi, hdρ]
  · intro j
    apply hMem
    cases j with
    | inl i => exact (hPos i).1
    | inr i => exact (hPos i).2
  · intro j
    apply hMem
    change i (ρ (D (c j))) ∈ V
    rw [← hdρ, ← hDi]
    cases j with
    | inl i => exact (hVel i).1
    | inr i => exact (hVel i).2
  · intro j
    exact (hUnits j).symm
  · intro j
    apply hMem
    change (P.z : J) ^ (2 * (P.order + 1)) * i (ρ (g j)) ∈ V
    rw [hLeadingForce, map_sum]
    simp only [map_mul, map_pow, map_inv₀, ← hW]
    exact P.exterior_weighted_force_bound (W j)
  · intro he
    obtain ⟨a, ha⟩ := he
    apply P.potential_pole
    change (a : J) = ∑ j, (r' j)⁻¹ at ha
    exact ha ▸ a.property

end SaariVerification
