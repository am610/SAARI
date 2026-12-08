import SaariVerification.FiniteTriangleAffineRatios
import SaariVerification.FiniteTriangleConstantRatios
import SaariVerification.FiniteTriangleCriticalRatiosConstant
import SaariVerification.FiniteCurveConstantExtension

namespace SaariVerification

open scoped BigOperators IntermediateField.algebraAdjoinAdjoin

/-- Variation of a normalized polar length gives variation of a ratio
of the large centered circular coordinates. -/
theorem infinity_star_large_ratio_varies {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (x u : Fin 3 → F) (scale : F) (hSquare : ∀ i, u i ^ 2 = scale * x i)
    (pivot : Fin 3) (hPivot : u pivot = 1) (hVar : ∃ i, D (u i) ≠ 0) :
    ∃ i, D (x i / x pivot) ≠ 0 := by
  have hP := hSquare pivot
  rw [hPivot, one_pow] at hP
  have hP₀ : x pivot ≠ 0 := right_ne_zero_of_mul (by rw [← hP]; exact one_ne_zero)
  obtain ⟨i, hi⟩ := hVar
  have hu : u i ≠ 0 := fun h => hi (by rw [h, map_zero])
  have hRatio : x i / x pivot = u i ^ 2 := by
    apply (div_eq_iff hP₀).mpr
    rw [hSquare i]
    linear_combination x i * hP
  refine ⟨i, ?_⟩
  have hDer : D (u i ^ 2) = 2 * u i * D (u i) := by
    rw [D.leibniz_pow]
    simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, two_nsmul, smul_eq_mul]
    ring
  rw [hRatio, hDer]
  exact mul_ne_zero (mul_ne_zero (by norm_num : (2 : F) ≠ 0) hu) hi

universe u

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 3800000 in
/-- Neither affine motion nor the zero-energy Newtonian triangle can
support varying projective ratios of the large column of a star. -/
theorem infinity_star_triangle_residue_false {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg k F ≤ 1)
    (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hPotential : (∑ i, (β i)⁻¹) = 0)
    (pivot : Fin 3) (hVar : ∃ i, D (x i / x pivot) ≠ 0)
    (hDynamics :
      ((∀ i, D (D (x i)) = 0) ∧ (∀ i, D (D (y i)) = 0)) ∨
      ((∑ i, D (x i) * D (y i)) = 0 ∧
        (∀ i, D (D (x i)) = triangleNewtonForce β x i) ∧
        (∀ i, D (D (y i)) = triangleNewtonForce β y i))) : False := by
  letI : CharZero F := Algebra.charZero_of_charZero k F
  obtain ⟨i, hi⟩ := hVar
  have hMove : ∃ j, D (x j) ≠ 0 := by
    by_contra! h
    apply hi
    simp only [D.leibniz_div, h i, h pivot, smul_zero, sub_zero, mul_zero]
  have hRatios : ∀ j, D (β j / β 0) = 0 := by
    rcases hDynamics with ⟨hX, hY⟩ | ⟨hK, hX, hY⟩
    · exact affine_accelerations_triangle_signed_length_ratios_constant (B := B) D hDim
        β x y hβ hSq hPotential hX hY hMove
    · exact critical_triangle_signed_length_ratios_constant (B := B) D hDim
        β x y hβ hSq hx hy hPotential hK hX hY
  obtain ⟨ha, _, hX, _⟩ := triangle_divided_columns_of_constant_length_ratios
    D β x y (hβ 0) hSq hx hy (hRatios 1) (hRatios 2)
  apply hi
  have he : x i / x pivot = (x i / (x 1 - x 0)) / (x pivot / (x 1 - x 0)) := by
    rw [div_div_div_cancel_right₀ ha]
  rw [he, D.leibniz_div, hX i, hX pivot]
  simp

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 5300000 in
/-- Extending the curve to algebraically closed differential constants
preserves the divided star equations and the varying circular ratio. -/
theorem infinity_star_triangle_residue_false_over_constants {k B F : Type u}
    [Field k] [CharZero k] [Field F] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg (derivationConstantSubfield D) F ≤ 1)
    (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hU : (∑ i, (β i)⁻¹) = 0)
    (pivot : Fin 3) (hVar : ∃ i, D (x i / x pivot) ≠ 0)
    (hDynamics :
      ((∀ i, D (D (x i)) = 0) ∧ (∀ i, D (D (y i)) = 0)) ∨
      ((∑ i, D (x i) * D (y i)) = 0 ∧
        (∀ i, D (D (x i)) = triangleNewtonForce β x i) ∧
        (∀ i, D (D (y i)) = triangleNewtonForce β y i))) : False := by
  obtain ⟨E, hClosed, s, hs, i, d, _, hD, hCurve, _⟩ :=
    exists_finite_curve_extension_with_closed_constants (B := B) D hDim
  let H := AlgebraicClosure F
  let C := derivationConstantSubfield E
  let J := IntermediateField.adjoin C s
  letI : IsAlgClosed C := hClosed
  letI : Algebra C J := Subalgebra.algebra J.toSubalgebra
  letI : Module J J := Semiring.toModule
  letI : CharZero F := Algebra.charZero_of_charZero k F
  letI : CharZero H := Algebra.charZero_of_charZero F H
  letI : CharZero C := inferInstanceAs (CharZero (derivationConstantSubfield E))
  let B' := Algebra.adjoin C s
  letI : Algebra.FiniteType C B' :=
    (Subalgebra.fg_iff_finiteType B').mp (Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩)
  let X := i ∘ x
  let Y := i ∘ y
  let β' := i ∘ β
  have hβ' (j : Fin 3) : β' j ≠ 0 := (map_ne_zero_iff i i.injective).mpr (hβ j)
  have hSq' (j : Fin 3) : β' j ^ 2 = triangleEdgeProduct X Y j := by
    change i (β j) ^ 2 = _
    rw [← map_pow, hSq]
    exact map_triangle_edge_product i x y j
  have hX' : (∑ j, X j) = 0 := by simp only [X, Function.comp_apply, ← map_sum, hx, map_zero]
  have hY' : (∑ j, Y j) = 0 := by simp only [Y, Function.comp_apply, ← map_sum, hy, map_zero]
  have hU' : (∑ j, (β' j)⁻¹) = 0 := by simp only [β', Function.comp_apply, ← map_inv₀, ← map_sum, hU, map_zero]
  have hVar' : ∃ j, d (X j / X pivot) ≠ 0 := by
    obtain ⟨j, hj⟩ := hVar
    refine ⟨j, ?_⟩
    change d (i (x j) / i (x pivot)) ≠ 0
    rw [← map_div₀, hD]
    exact (map_ne_zero_iff i i.injective).mpr hj
  apply infinity_star_triangle_residue_false (B := B') d hCurve β' X Y hβ' hSq' hX' hY' hU' pivot hVar'
  have hA (v : Fin 3 → F) (hv : ∀ j, D (D (v j)) = 0) (j : Fin 3) :
      d (d (i (v j))) = 0 := by rw [hD, hD, hv, map_zero]
  have hForce (v : Fin 3 → F) (hv : ∀ j, D (D (v j)) = triangleNewtonForce β v j) (j : Fin 3) :
      d (d (i (v j))) = triangleNewtonForce β' (i ∘ v) j := by
    rw [hD, hD, hv]
    fin_cases j <;> simp [triangleNewtonForce, β', Function.comp_def, map_div₀]
  rcases hDynamics with ⟨hX, hY⟩ | ⟨hT, hX, hY⟩
  · exact Or.inl ⟨hA x hX, hA y hY⟩
  · have hT' : (∑ j, d (X j) * d (Y j)) = 0 := by
      simpa only [X, Y, Function.comp_apply, hD, map_sum, map_mul, map_zero] using congrArg i hT
    exact Or.inr ⟨hT', hForce x hX, hForce y hY⟩

end SaariVerification
