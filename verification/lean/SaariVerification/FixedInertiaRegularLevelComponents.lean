import SaariVerification.RegularUnitShapeLevel
import SaariVerification.SignedRegularLevelRectangle

namespace SaariVerification.NewtonianTrajectory

open Set Topology
open scoped BigOperators

private abbrev Shape := CartesianFour × CartesianFour
private abbrev ShapeSphere := centeredUnitInertiaSphere (Fin 4)

private def scaleCartesianShape (s : ℝ) (p : Shape) : Shape :=
  (fun i => s * p.1 i, fun i => s * p.2 i)

private theorem continuous_scaleCartesianShape (s : ℝ) : Continuous (scaleCartesianShape s) := by
  unfold scaleCartesianShape
  fun_prop

private theorem regularShape_level_scale {I U s : ℝ} (hI : 0 < I) (hs : 0 < s)
    {p : Shape} (hp : p ∈ regularNoncollinearShapeLevel I U) :
    scaleCartesianShape s p ∈ regularNoncollinearShapeLevel (s ^ 2 * I) (s⁻¹ * U) := by
  obtain ⟨hx, hy, hMom, hP, hD, ⟨i, j, k, hTri⟩, hN⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [scaleCartesianShape, ← Finset.mul_sum, hx, mul_zero]
  · simp only [scaleCartesianShape, ← Finset.mul_sum, hy, mul_zero]
  · rw [scaleCartesianShape, inertia_coordinate_scale, hMom]
  · rw [scaleCartesianShape, newtonPotential_coordinate_scale p.1 p.2 s hs.le, hP]
  · intro i j hij he
    exact hD i j hij (Prod.ext (mul_left_cancel₀ hs.ne' (congrArg Prod.fst he))
      (mul_left_cancel₀ hs.ne' (congrArg Prod.snd he)))
  · refine ⟨i, j, k, ?_⟩
    have h : (s * p.1 i - s * p.1 k) * (s * p.2 j - s * p.2 k) -
      (s * p.2 i - s * p.2 k) * (s * p.1 j - s * p.1 k) =
      s ^ 2 * ((p.1 i - p.1 k) * (p.2 j - p.2 k) - (p.2 i - p.2 k) * (p.1 j - p.1 k)) := by ring
    exact h.symm ▸ mul_ne_zero (pow_ne_zero 2 hs.ne') hTri
  · intro hS
    apply hN
    constructor
    · intro i
      have h := hS.1 i
      dsimp only [scaleCartesianShape] at h
      rw [shapeAcceleration_scale s hs] at h
      calc
        _ = -(s⁻¹ * U / (s ^ 2 * I)) * (s * p.1 i) * s ^ 2 := (div_eq_iff (pow_ne_zero 2 hs.ne')).mp h
        _ = _ := by field_simp [hs.ne', hI.ne']; ring
    · intro i
      have h := hS.2 i
      dsimp only [scaleCartesianShape] at h
      rw [shapeAcceleration_scale s hs] at h
      calc
        _ = -(s⁻¹ * U / (s ^ 2 * I)) * (s * p.2 i) * s ^ 2 := (div_eq_iff (pow_ne_zero 2 hs.ne')).mp h
        _ = _ := by field_simp [hs.ne', hI.ne']; ring

private theorem normalizedLevel_membership {U : ℝ} (hU : 0 < U) (p : ShapeSphere) :
    p.val ∈ regularNoncollinearShapeLevel 1 U ↔ p ∈ unitRegularLevel U ∧ ¬planarCollinear p.val := by
  rw [mem_unitRegularLevel_coordinates hU p]
  constructor
  · rintro ⟨_, _, _, hP, hd, ⟨i, j, k, ht⟩, hN⟩
    exact ⟨⟨hd, hP, by simpa only [div_one] using hN⟩, fun h => ht (h i j k)⟩
  · rintro ⟨⟨hd, hP, hN⟩, ht⟩
    have ht' : ∃ i j k : Fin 4, (p.val.1 i - p.val.1 k) * (p.val.2 j - p.val.2 k) -
      (p.val.2 i - p.val.2 k) * (p.val.1 j - p.val.1 k) ≠ 0 := by
      unfold planarCollinear at ht
      push_neg at ht
      exact ht
    exact ⟨p.property.1, p.property.2.1, p.property.2.2, hP, hd, ht', by simpa only [div_one] using hN⟩

/-- On a fixed-inertia potential level, every regular noncollinear
shape can be connected to the target component after relabeling its
signed profile. -/
theorem regularNoncollinearShapeLevel_profile_transitive {I U : ℝ} (hI : 0 < I) (hU : 0 < U)
    {p q : Shape} (hp : p ∈ regularNoncollinearShapeLevel I U) (hq : q ∈ regularNoncollinearShapeLevel I U) :
    ∃ e : Equiv.Perm (Fin 4), ∃ S ⊆ regularNoncollinearShapeLevel I U,
      IsPreconnected S ∧ shapeSignedLengths (p.1 ∘ e, p.2 ∘ e) ∈ shapeSignedLengths '' S ∧ q ∈ S := by
  let c := Real.sqrt I
  let V := c * U
  have hc : 0 < c := Real.sqrt_pos.mpr hI
  have hV : 0 < V := mul_pos hc hU
  have hc2 : c ^ 2 = I := Real.sq_sqrt hI.le
  have hk2 : c⁻¹ ^ 2 * I = 1 := by rw [inv_pow, hc2, inv_mul_cancel₀ hI.ne']
  have hInv : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have hU' : c⁻¹ * V = U := by rw [show V = c * U from rfl, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hNorm (w : Shape) (hw : w ∈ regularNoncollinearShapeLevel I U) :
      scaleCartesianShape c⁻¹ w ∈ regularNoncollinearShapeLevel 1 V := by
    have h := regularShape_level_scale hI (inv_pos.mpr hc) hw
    simpa only [hk2, inv_inv] using h
  have hUnscale (w : ShapeSphere) (hw : w.val ∈ regularNoncollinearShapeLevel 1 V) :
      scaleCartesianShape c w.val ∈ regularNoncollinearShapeLevel I U := by
    have h := regularShape_level_scale (by norm_num : (0 : ℝ) < 1) hc hw
    simpa only [hc2, mul_one, hU'] using h
  have hA := hNorm p hp
  have hB := hNorm q hq
  let a : ShapeSphere := ⟨scaleCartesianShape c⁻¹ p, hA.1, hA.2.1, hA.2.2.1⟩
  let b : ShapeSphere := ⟨scaleCartesianShape c⁻¹ q, hB.1, hB.2.1, hB.2.2.1⟩
  have ha := (normalizedLevel_membership hV a).mp hA
  have hb := (normalizedLevel_membership hV b).mp hB
  obtain ⟨g, T, hT, hTC, haT, hbT⟩ := centeredUnit_noncollinearLevel_components_transitive V hV ha.1 hb.1 ha.2 hb.2
  let image (w : ShapeSphere) : Shape := scaleCartesianShape c w.val
  let S := image '' T
  have hS : S ⊆ regularNoncollinearShapeLevel I U := by
    rintro _ ⟨w, hw, rfl⟩
    exact hUnscale w ((normalizedLevel_membership hV w).mpr (hT hw))
  refine ⟨g.1, S, hS, hTC.image _ (((continuous_scaleCartesianShape c).comp continuous_subtype_val).continuousOn), ?_, ?_⟩
  · refine ⟨image (unitShapeSymmetry g a), ⟨unitShapeSymmetry g a, haT, rfl⟩, ?_⟩
    funext ij
    obtain ⟨i, j⟩ := ij
    let y := (unitShapeSymmetry g a).val
    have hEq := congrFun (congrFun (unitShapeSymmetry_profile g a) i) j
    change newtonDistance y.1 y.2 i j ^ 2 = newtonDistance a.val.1 a.val.2 (g.1 i) (g.1 j) ^ 2 at hEq
    have hDist : newtonDistance y.1 y.2 i j = newtonDistance a.val.1 a.val.2 (g.1 i) (g.1 j) :=
      (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hEq
    change (newtonDistance (scaleCartesianShape c y).1 (scaleCartesianShape c y).2 i j : ℂ) =
      (newtonDistance p.1 p.2 (g.1 i) (g.1 j) : ℂ)
    apply congrArg Complex.ofReal
    change newtonDistance (fun i => c * y.1 i) (fun i => c * y.2 i) i j = _
    rw [newtonDistance_coordinate_scale y.1 y.2 c hc.le, hDist]
    change c * newtonDistance (fun i => c⁻¹ * p.1 i) (fun i => c⁻¹ * p.2 i) (g.1 i) (g.1 j) = _
    rw [newtonDistance_coordinate_scale p.1 p.2 c⁻¹ (inv_pos.mpr hc).le, ← mul_assoc, hInv, one_mul]
  · refine ⟨b, hbT, Prod.ext ?_ ?_⟩ <;> funext i <;>
      simp only [image, b, scaleCartesianShape, ← mul_assoc, hInv, one_mul]

end SaariVerification.NewtonianTrajectory
