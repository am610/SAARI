import SaariVerification.FiniteAttachedTriangleOppositeAffine
import SaariVerification.FiniteAttachedTriangleOppositePole
import SaariVerification.FiniteCurveConstantExtension

namespace SaariVerification

open scoped LaurentSeries IntermediateField.algebraAdjoinAdjoin

noncomputable section

universe u

set_option synthInstance.maxHeartbeats 270000 in
set_option maxHeartbeats 7400000 in
/-- The weak critical comparison for opposite maximal edges is
inconsistent on a residue curve over its differential constants. -/
theorem critical_opposite_attached_triangle_false_over_curve {k B F : Type u}
    [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] [Field F] [Algebra k F] [Algebra B F]
    [IsScalarTower k B F] [IsFractionRing B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg (derivationConstantSubfield D) F ≤ 1)
    (p q C β γ η scale w weight : F)
    (hP : D (D p) = 0) (hp : D p ≠ 0) (hSum : D (p + q) = 0) (hSumNe : p + q ≠ 0)
    (hScale : scale ≠ 0) (hDs : D scale = 0) (hw : w ≠ 0) (hW : D w = 0) (hWeight : D weight = 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hη : η ≠ 0)
    (hSq : β ^ 2 = scale * (q - p)) (hγSq : γ ^ 2 = p * C) (hηSq : η ^ 2 = q * C)
    (hAcc : D (D C) = w * β⁻¹ ^ 3)
    (hForce : D (D (D (2 * (β ^ 3 / γ + β ^ 3 / η)))) =
      weight * β⁻¹ ^ 3 + w * D ((γ⁻¹ + η⁻¹) / C)) : False := by
  letI : CharZero F := Algebra.charZero_of_charZero k F
  obtain ⟨hMoveβ, c₀, c₁, c₂, hD₀, hD₁, hD₂, hc₂, hAffine⟩ :=
    critical_opposite_attached_triangle_integrated_factor D p q C β scale w hP hp hSum
      hScale hDs hw hW hβ hSq hAcc
  obtain ⟨E, hClosed, s, hs, i, d, _, hiD, hiDim, hiConst⟩ :=
    exists_finite_curve_extension_with_closed_constants (B := B) D hDim
  let G := derivationConstantSubfield E
  letI : IsAlgClosed G := hClosed
  let kG : k →+* G := (algebraMap k (AlgebraicClosure F)).codRestrict G (fun a => E.map_algebraMap a)
  letI : Algebra k G := kG.toAlgebra
  letI : CharZero G := Algebra.charZero_of_charZero k G
  let R := Algebra.adjoin G s
  letI : Algebra.FiniteType G R :=
    (Subalgebra.fg_iff_finiteType R).mp (Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩)
  obtain ⟨rateG, hRate⟩ := hiConst (D p) hP
  obtain ⟨sumG, hSumG⟩ := hiConst (p + q) hSum
  obtain ⟨scaleG, hScaleG⟩ := hiConst scale hDs
  obtain ⟨wG, hWg⟩ := hiConst w hW
  obtain ⟨weightG, hWt⟩ := hiConst weight hWeight
  obtain ⟨c₀G, hc₀G⟩ := hiConst c₀ hD₀
  obtain ⟨c₁G, hc₁G⟩ := hiConst c₁ hD₁
  obtain ⟨c₂G, hc₂G⟩ := hiConst c₂ hD₂
  have hNe (a : G) (b : F) (he : algebraMap G _ a = i b) (hb : b ≠ 0) : a ≠ 0 := by
    intro h
    exact ((map_ne_zero i).mpr hb) (by simpa only [h, map_zero] using he.symm)
  have hScaleG₀ := hNe scaleG scale hScaleG hScale
  have hSumG₀ := hNe sumG (p + q) hSumG hSumNe
  obtain ⟨α, hα, hBranch⟩ := opposite_attached_triangle_select_branch
    (scaleG * sumG) c₀G c₂G (mul_ne_zero hScaleG₀ hSumG₀) (hNe c₂G c₂ hc₂G hc₂)
  let v := i β - algebraMap G _ α
  have hDv : d v ≠ 0 := by
    dsimp only [v]
    rw [map_sub, d.map_algebraMap, sub_zero, hiD]
    exact (map_ne_zero i).mpr hMoveβ
  have hv : v ≠ 0 := fun he => hDv (he.symm ▸ d.map_zero)
  have hInvD : d v⁻¹ ≠ 0 := by
    rw [d.leibniz_inv]
    exact smul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hv))) hDv
  have hProd : 2 * (β ^ 3 / γ + β ^ 3 / η) = 2 * (β ^ 3 * (γ⁻¹ + η⁻¹)) := by
    simp only [div_eq_mul_inv, mul_add]
  rw [hProd] at hForce
  refine with_laurent_chart_at_parameter_pole (R := R) hiDim d (v⁻¹) hInvD ?_
  intro K _ _ _ g H hgD hPole
  refine critical_opposite_attached_triangle_false_at_branch d (i p) (i q) (i C) (i β) (i γ) (i η)
    rateG sumG scaleG wG weightG α c₀G c₁G c₂G (hNe rateG _ hRate hp) hSumG₀ hScaleG₀ (hNe wG w hWg hw)
    hα hBranch ((hiD p).trans hRate.symm) ?_ ?_ ?_ ((map_ne_zero i).mpr hγ) ((map_ne_zero i).mpr hη)
    ?_ ?_ ?_ g H hgD hPole
  · rw [← map_add, hSumG]
  · rw [← map_pow, hSq, map_mul, map_sub, ← hScaleG]
  · rw [hAffine, map_add, map_add, map_mul, map_mul, ← hc₀G, ← hc₁G, ← hc₂G]
  · rw [← map_pow, hγSq, map_mul]
  · rw [← map_pow, hηSq, map_mul]
  · have he := congrArg i hForce
    simpa only [← hiD, map_mul, map_ofNat, map_pow, map_add, map_inv₀, map_div₀, ← hWt, ← hWg] using he

end

end SaariVerification
