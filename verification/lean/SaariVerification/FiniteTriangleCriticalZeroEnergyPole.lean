import SaariVerification.FiniteTriangleConstantRatios
import SaariVerification.FiniteTriangleCriticalPole
import SaariVerification.FiniteTriangleCriticalRatiosConstant
import SaariVerification.FiniteTriangleNullInertia

/-!
The divided zero-energy Newtonian equations supply the scalar dynamics
and constant shape needed for the exterior potential pole.
-/
namespace SaariVerification

open scoped BigOperators

universe u

set_option maxHeartbeats 2300000 in
/-- The divided zero-energy Newtonian equations select a common pole
place where the leading positions are regular and the signed internal
lengths are units. -/
theorem critical_triangle_exterior_place_of_zero_energy {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg k F ≤ 1)
    (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (hU : (∑ i, (β i)⁻¹) = 0) (hT : (∑ i, D (x i) * D (y i)) = 0)
    (hForceX : ∀ i, D (D (x i)) = triangleNewtonForce β x i)
    (hForceY : ∀ i, D (D (y i)) = triangleNewtonForce β y i)
    (w : k) (hw : w ≠ 0) (r : Fin 3 → F) (hr : ∀ j, r j ≠ 0)
    (hExterior : ∀ j, r j ^ 2 = algebraMap k F w * (algebraMap k F w + x j)) :
    let a := x 1 - x 0
    let b := y 1 - y 0
    ∃ P : CriticalTriangleExteriorPlace D a b (β 0) r,
      (∀ i, x i ∈ P.ring ∧ y i ∈ P.ring) ∧
      (∀ i, D (x i) ∈ P.ring ∧ D (y i) ∈ P.ring) ∧
      ∃ u : Fin 3 → P.ringˣ, ∀ i, ((u i : P.ring) : F) = β i := by
  letI : CharZero F := Algebra.charZero_of_charZero k F
  intro a b
  have hRatios := critical_triangle_signed_length_ratios_constant (B := B) D hDim β x y hβ hSq
    hCenterX hCenterY hU hT hForceX hForceY
  obtain ⟨ha, hb, hShapeX, hShapeY⟩ := triangle_divided_columns_of_constant_length_ratios D β x y (hβ 0)
    hSq hCenterX hCenterY (hRatios 1) (hRatios 2)
  obtain ⟨l₁, l₂, hX, hY⟩ := critical_triangle_force_eigenvectors_of_constant_length_ratios D β x y (hβ 0)
    hSq hCenterX hCenterY (hRatios 1) (hRatios 2) hForceX hForceY
  have hNull := critical_triangle_circular_pairing_eq_zero β x y hβ hSq hU l₁ l₂ hX hY
  obtain ⟨-, -, -, hSquared⟩ := critical_triangle_proportional_null_columns β x y hβ hSq hU hCenterX hCenterY l₁ l₂ hX hY
  obtain ⟨hDistinct, hX₀⟩ := centered_null_triangle_column_distinct_nonzero β x y hβ hSq hCenterX hSquared
  obtain ⟨-, hAB, hAccA, hAccB⟩ := critical_triangle_null_inertia_scalar_dynamics D β x y hβ hSq hU
    hCenterX hCenterY hNull hForceX hForceY
  change a ≠ 0 at ha
  change D (D a) = -3 / (β 0) ^ 3 * a at hAccA
  have hc₀ : (-3 : F) ≠ 0 := by norm_num
  have hD : D ≠ 0 := by
    intro he
    have hf := hAccA
    rw [he, Derivation.zero_apply] at hf
    exact (mul_ne_zero (div_ne_zero hc₀ (pow_ne_zero 3 (hβ 0))) ha) hf.symm
  have hShape (i : Fin 3) : ∃ p : k, algebraMap k F p = x i / a :=
    derivation_constants_of_trdeg_le_one D hD hDim (hShapeX i)
  choose p hp using hShape
  have hColumn (i : Fin 3) : x i = a * algebraMap k F (p i) := by
    rw [hp, mul_div_cancel₀ _ ha]
  have hInj : Function.Injective p := by
    intro i j he
    apply hDistinct
    rw [hColumn i, hColumn j, he]
  have hp₀ (i : Fin 3) : p i ≠ 0 := by
    intro he
    apply hX₀ i
    rw [hColumn, he, map_zero, mul_zero]
  have hc : D (-3 : F) = 0 := by rw [map_neg, show D (3 : F) = 0 from D.map_natCast 3, neg_zero]
  have hGeom (j : Fin 3) : r j ^ 2 = algebraMap k F w *
      (algebraMap k F w + a * algebraMap k F (p j)) := by
    rw [← hColumn j]
    exact hExterior j
  obtain ⟨P⟩ := critical_triangle_exterior_place_of_scalar_dynamics (B := B) D a b (β 0) (-3) (hβ 0) hc₀ hc
    hAB hAccA hAccB hDim w hw p hInj hp₀ r hr hGeom
  refine ⟨P, ?_⟩
  exact P.regular_triangle_data_of_constant_shape D β hD hDim x y hβ hRatios p hColumn hb hShapeY

/-- The exterior reciprocal sum has a pole for a divided critical triangle
with the indicated constant outer separation. -/
theorem critical_triangle_exterior_pole_of_zero_energy {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg k F ≤ 1)
    (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (hU : (∑ i, (β i)⁻¹) = 0) (hT : (∑ i, D (x i) * D (y i)) = 0)
    (hForceX : ∀ i, D (D (x i)) = triangleNewtonForce β x i)
    (hForceY : ∀ i, D (D (y i)) = triangleNewtonForce β y i)
    (w : k) (hw : w ≠ 0) (r : Fin 3 → F) (hr : ∀ j, r j ≠ 0)
    (hExterior : ∀ j, r j ^ 2 = algebraMap k F w * (algebraMap k F w + x j)) :
    ∃ (A : Subring F), IsDiscreteValuationRing A ∧
      (∑ j, (r j)⁻¹) ∉ A ∧ ∃ (i : Fin 3) (s : Fin 3 → A),
        (∀ j, (s j : F) = r j) ∧ ¬IsUnit (s i) ∧ ∀ j, j ≠ i → IsUnit (s j) := by
  obtain ⟨P, -, -, -⟩ := critical_triangle_exterior_place_of_zero_energy (B := B) D hDim β x y hβ hSq
    hCenterX hCenterY hU hT hForceX hForceY w hw r hr hExterior
  exact ⟨P.ring, P.dvr, P.potential_pole, P.edge, P.lengths, P.length_eq, P.edge_nonunit, P.other_units⟩

end SaariVerification
