import Mathlib.Analysis.Calculus.Deriv.Slope
import SaariVerification.CenteredShapeSphere
import SaariVerification.PotentialMinimumCritical

namespace SaariVerification

open Set Filter Topology

private abbrev ShapeSphere := centeredUnitInertiaSphere (Fin 4)

/-- On the unit-inertia sphere the negative extended reciprocal potential
orders collision-free shapes by increasing potential. -/
noncomputable def orderedUnitPotential (p : ShapeSphere) : ℝ := -extendedInversePotential p.val

theorem continuous_orderedUnitPotential : Continuous orderedUnitPotential :=
  (continuous_extendedInversePotential.comp continuous_subtype_val).neg

private theorem ultimately_lt_left_of_hasDerivAt {f : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (h : HasDerivAt f d 0) : ∀ᶠ t in 𝓝[<] (0 : ℝ), f t < f 0 := by
  have hSlope := h.tendsto_slope_zero_left.eventually (isOpen_Ioi.mem_nhds hd)
  filter_upwards [hSlope, self_mem_nhdsWithin] with t ht ht₀
  have hPos : 0 < t⁻¹ * (f t - f 0) := by simpa only [zero_add, smul_eq_mul] using ht
  have hDen : t⁻¹ < 0 := inv_lt_zero.mpr (show t < 0 from ht₀)
  by_contra! hle
  exact (not_le_of_gt hPos) (mul_nonpos_of_nonpos_of_nonneg hDen.le (sub_nonneg.mpr hle))

/-- A regular shape is approached by a single strict potential sublevel
component, along a continuous normalized force variation. -/
theorem noncentral_unitShape_mem_closure_sublevel_component (p : ShapeSphere)
    (hpD : ∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j))
    (hpR : ¬((∀ i, newtonAcceleration p.val.1 p.val.2 p.val.1 i = -newtonPotential p.val.1 p.val.2 * p.val.1 i) ∧
      (∀ i, newtonAcceleration p.val.1 p.val.2 p.val.2 i = -newtonPotential p.val.1 p.val.2 * p.val.2 i))) :
    ∃ q, orderedUnitPotential q < orderedUnitPotential p ∧ p ∈ closure (connectedComponentIn
      {q | orderedUnitPotential q < orderedUnitPotential p} q) := by
  classical
  have hpS : p.val ∈ centeredUnitShapeSet (Fin 4) := ⟨p.property.1, p.property.2.1, p.property.2.2, hpD⟩
  obtain ⟨X, Y, hX, hY, hShape, hContinuous, hUnit, d, hd, hDeriv⟩ :=
    centeredUnit_noncentral_potential_regular_continuous p.val.1 p.val.2 hpS hpR
  let γ (t : ℝ) : ShapeSphere := ⟨(X t, Y t), hUnit t⟩
  have hγ : Continuous γ := hContinuous.subtype_mk hUnit
  have hγ₀ : γ 0 = p := Subtype.ext (Prod.ext hX hY)
  have hPos (x y : Fin 4 → ℝ) (hD : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j)) :
      0 < newtonPotential x y :=
    (inv_pos.mpr (newtonDistance_pos x y 0 1 (hD 0 1 (by decide)))).trans_le
      (inverse_distance_le_potential _ _ (show (0 : Fin 4) ≠ 1 by decide))
  have hNear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < 0 → orderedUnitPotential (γ t) < orderedUnitPotential p := by
    filter_upwards [hShape, eventually_nhdsWithin_iff.mp (ultimately_lt_left_of_hasDerivAt hd hDeriv)]
      with t ht ht' ht₀
    have hD : ∀ i j, i ≠ j → (X t i, Y t i) ≠ (X t j, Y t j) := ht.2.2.2
    have hlt := ht' (show t ∈ Iio (0 : ℝ) from ht₀)
    rw [hX, hY] at hlt
    change -extendedInversePotential (X t, Y t) < -extendedInversePotential p.val
    simpa only [extendedInversePotential, if_pos hD, if_pos hpD, neg_lt_neg_iff] using
      (inv_lt_inv₀ (hPos _ _ hpD) (hPos _ _ hD)).mpr hlt
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  have hLower (t : ℝ) (ht : t ∈ Ioo (-δ) 0) : orderedUnitPotential (γ t) < orderedUnitPotential p := by
    have htB : t ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht.2]
      exact neg_lt_of_neg_lt ht.1
    exact hBall htB ht.2
  simpa only [hγ₀] using mem_closure_strictSublevel_component_of_curve
    orderedUnitPotential (orderedUnitPotential p) γ hγ hδ hLower

/-- Every collision-free local minimum on the unit sphere is central. -/
theorem orderedUnitPotential_localMin_isCentral (p : ShapeSphere)
    (hpD : ∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j))
    (hMin : IsLocalMin orderedUnitPotential p) :
    (∀ i, newtonAcceleration p.val.1 p.val.2 p.val.1 i = -newtonPotential p.val.1 p.val.2 * p.val.1 i) ∧
    (∀ i, newtonAcceleration p.val.1 p.val.2 p.val.2 i = -newtonPotential p.val.1 p.val.2 * p.val.2 i) := by
  by_contra hpR
  obtain ⟨q, _, hq⟩ := noncentral_unitShape_mem_closure_sublevel_component p hpD hpR
  have hp := closure_mono (connectedComponentIn_subset {q | orderedUnitPotential q < orderedUnitPotential p} q) hq
  rw [mem_closure_iff_frequently] at hp
  exact hp (hMin.mono (fun q hq => not_lt_of_ge hq))

end SaariVerification
