import SaariVerification.BilinearRegularLevelChart
import SaariVerification.CenteredHorizontalCoordinates
import SaariVerification.PotentialMinimumCritical
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace SaariVerification

open scoped BigOperators

private abbrev Blocks (x : CartesianFour) := AxialBlocks (horizontalTangent x)

/-- The centered Cartesian shape represented by the two axial blocks. -/
noncomputable def axialCartesian (x : CartesianFour) (hx : coordinateSum x = 0) (hxx : coordinateDot x x = 1)
    (w : Blocks x) : CartesianFour × CartesianFour :=
  let e := centeredAxisCoordinates x hx hxx
  ((e w.1).val, (e w.2).val)

theorem axialCartesian_formula (x : CartesianFour) (hx : coordinateSum x = 0) (hxx : coordinateDot x x = 1)
    (w : Blocks x) : axialCartesian x hx hxx w = (w.1.1 • x + w.1.2.val, w.2.1 • x + w.2.2.val) := rfl

private theorem axialCartesian_base (x : CartesianFour) (hx : coordinateSum x = 0) (hxx : coordinateDot x x = 1) :
    axialCartesian x hx hxx axialBase = (x, 0) := by
  simp [axialCartesian_formula, axialBase]

private theorem axialCartesian_line (x : CartesianFour) (hx : coordinateSum x = 0) (hxx : coordinateDot x x = 1)
    (w : Blocks x) (t : ℝ) :
    axialCartesian x hx hxx (axialBase + t • w) =
      (x + t • (axialCartesian x hx hxx w).1, t • (axialCartesian x hx hxx w).2) := by
  simp only [axialCartesian_formula, axialBase, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, one_smul,
    zero_add, add_smul, smul_add, smul_smul, add_assoc]
  norm_num

private noncomputable def chartInertia (x : CartesianFour) (hx : coordinateSum x = 0) (hxx : coordinateDot x x = 1)
    (w : Blocks x) : ℝ := inertia (axialCartesian x hx hxx w).1 (axialCartesian x hx hxx w).2

private noncomputable def chartPotential (x : CartesianFour) (hx : coordinateSum x = 0) (hxx : coordinateDot x x = 1)
    (w : Blocks x) : ℝ := newtonPotential (axialCartesian x hx hxx w).1 (axialCartesian x hx hxx w).2

private theorem chart_coordinate_smooth (x : CartesianFour) (hx : coordinateSum x = 0) (hxx : coordinateDot x x = 1)
    (i : Fin 4) : ContDiff ℝ 1 (fun w : Blocks x => (axialCartesian x hx hxx w).1 i) ∧
      ContDiff ℝ 1 (fun w : Blocks x => (axialCartesian x hx hxx w).2 i) := by
  let e := centeredAxisCoordinates x hx hxx
  have hC : ContDiff ℝ 1 (fun w : ℝ × horizontalTangent x => (e w).val i) :=
    ((ContinuousLinearMap.proj i).comp ((CenteredCoordinates.subtypeL).comp
      (e : (ℝ × horizontalTangent x) →L[ℝ] CenteredCoordinates))).contDiff
  exact ⟨hC.comp contDiff_fst, hC.comp contDiff_snd⟩

private theorem chartInertia_smooth (x : CartesianFour) (hx : coordinateSum x = 0) (hxx : coordinateDot x x = 1) :
    ContDiffAt ℝ 1 (chartInertia x hx hxx) axialBase := by
  unfold chartInertia inertia
  exact ContDiffAt.sum fun i _ =>
    (((chart_coordinate_smooth x hx hxx i).1.contDiffAt).pow 2).add
      (((chart_coordinate_smooth x hx hxx i).2.contDiffAt).pow 2)

private theorem chartInertia_line (x : CartesianFour) (hx : coordinateSum x = 0) (hxx : coordinateDot x x = 1)
    (w : Blocks x) : HasDerivAt (fun t : ℝ => chartInertia x hx hxx (axialBase + t • w)) (2 * w.1.1) 0 := by
  let X := (axialCartesian x hx hxx w).1
  let Y := (axialCartesian x hx hxx w).2
  have h (i : Fin 4) :
      HasDerivAt (fun t : ℝ => (x i + t * X i) ^ 2 + (t * Y i) ^ 2) (2 * x i * X i) 0 := by
    convert (((((hasDerivAt_id (0 : ℝ)).mul_const (X i)).const_add (x i)).pow 2).add
      (((hasDerivAt_id (0 : ℝ)).mul_const (Y i)).pow 2)) using 1
    simp
  have hS : (∑ i, 2 * x i * X i) = 2 * w.1.1 := by
    have hDot : coordinateDot x X = w.1.1 := by
      rw [show X = w.1.1 • x + w.1.2.val from rfl, map_add, map_smul, hxx,
        (mem_horizontalTangent x _).mp w.1.2.property |>.2, smul_eq_mul, mul_one, add_zero]
    rw [← hDot]
    change _ = 2 * (∑ i, x i * X i)
    simp only [Finset.mul_sum, mul_assoc]
  have ht := HasDerivAt.sum (u := Finset.univ) (fun i _ => h i)
  rw [hS] at ht
  simpa only [chartInertia, axialCartesian_line, inertia, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ht

private theorem chartPotential_smooth (x : CartesianFour) (hx : coordinateSum x = 0) (hxx : coordinateDot x x = 1)
    (hD : Function.Injective x) : ContDiffAt ℝ 1 (chartPotential x hx hxx) axialBase := by
  unfold chartPotential newtonPotential
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  by_cases hij : i = j
  · subst j
    simpa only [newtonDistance_self, inv_zero] using (contDiffAt_const :
      ContDiffAt ℝ 1 (fun _ : Blocks x => (0 : ℝ)) axialBase)
  · let f (w : Blocks x) := ((axialCartesian x hx hxx w).1 i - (axialCartesian x hx hxx w).1 j) ^ 2 +
        ((axialCartesian x hx hxx w).2 i - (axialCartesian x hx hxx w).2 j) ^ 2
    have hf : ContDiffAt ℝ 1 f axialBase := by
      have hi := chart_coordinate_smooth x hx hxx i
      have hj := chart_coordinate_smooth x hx hxx j
      exact (((hi.1.contDiffAt).sub (hj.1.contDiffAt)).pow 2).add
        (((hi.2.contDiffAt).sub (hj.2.contDiffAt)).pow 2)
    have hn : 0 < f axialBase := by
      simpa only [f, axialCartesian_base, Pi.zero_apply, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
        using sq_pos_of_ne_zero (sub_ne_zero.mpr (hD.ne hij))
    change ContDiffAt ℝ 1 (fun w => (Real.sqrt (f w))⁻¹) axialBase
    exact (hf.sqrt hn.ne').inv (Real.sqrt_pos.mpr hn).ne'

private theorem chartPotential_horizontalDerivative (x : CartesianFour) (hx : coordinateSum x = 0)
    (hxx : coordinateDot x x = 1) (hD : Function.Injective x) (u : horizontalTangent x) :
    fderiv ℝ (chartPotential x hx hxx) axialBase (axialHorizontal u) =
      ∑ i, u.val i * newtonAcceleration x 0 x i := by
  let P := chartPotential x hx hxx
  let w : Blocks x := axialHorizontal u
  have hCont := chartPotential_smooth x hx hxx hD
  have hLine : HasDerivAt (fun t : ℝ => axialBase + t • w) w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add axialBase)
  have hp : HasFDerivAt P (fderiv ℝ P axialBase) (axialBase + (0 : ℝ) • w) := by
    simpa using (hCont.differentiableAt (by norm_num)).hasFDerivAt
  have hFirst := hp.comp_hasDerivAt 0 hLine
  let X (t : ℝ) (i : Fin 4) := x i + t * u.val i
  have hX₀ : X 0 = x := by funext i; simp [X]
  have hDistinct : ∀ i j, i ≠ j → (X 0 i, (0 : CartesianFour) i) ≠ (X 0 j, (0 : CartesianFour) j) := by
    intro i j hij He
    exact hD.ne hij (by simpa only [hX₀] using congrArg Prod.fst He)
  have hSecond := hasDerivAt_newtonPotential_along X (fun _ => (0 : CartesianFour)) u.val 0 0 hDistinct
    (fun i => by simpa only [X, id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (u.val i)).const_add (x i))
    (fun i => by simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hEq (t : ℝ) : P (axialBase + t • w) = newtonPotential (X t) 0 := by
    have he : x + t • u.val = X t := by
      funext i
      rfl
    simp [P, chartPotential, axialCartesian_line, axialCartesian_formula, w, axialHorizontal, axialBase, he]
  change HasDerivAt (fun t : ℝ => P (axialBase + t • w)) (fderiv ℝ P axialBase w) 0 at hFirst
  rw [show (fun t : ℝ => P (axialBase + t • w)) = (fun t => newtonPotential (X t) 0) from funext hEq] at hFirst
  simpa only [hX₀, Pi.zero_apply, zero_mul, add_zero] using hFirst.unique hSecond

private theorem chartPotential_nonzero_direction (x : CartesianFour) (hx : coordinateSum x = 0)
    (hxx : coordinateDot x x = 1) (hD : Function.Injective x)
    (hR : ¬∀ i, newtonAcceleration x 0 x i = -newtonPotential x 0 * x i) :
    ∃ v : horizontalTangent x, fderiv ℝ (chartPotential x hx hxx) axialBase (axialHorizontal v) = 1 := by
  let U := newtonPotential x 0
  let u (i : Fin 4) := newtonAcceleration x 0 x i + U * x i
  have hx0 : (∑ i, x i) = 0 := hx
  have hx1 : (∑ i, x i * x i) = 1 := hxx
  have hCenter : coordinateSum u = 0 := by
    change (∑ i, (newtonAcceleration x 0 x i + U * x i)) = 0
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx0, mul_zero, add_zero, sum_newtonAcceleration_zero]
  have hDot : coordinateDot x u = 0 := by
    have hV : (∑ i, x i * newtonAcceleration x 0 x i) = -U := by
      simpa only [Pi.zero_apply, zero_mul, add_zero] using newton_virial_force x (0 : CartesianFour)
    have h : (∑ i, x i * u i) = (∑ i, x i * newtonAcceleration x 0 x i) + U * ∑ i, x i * x i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [u]
      ring
    change (∑ i, x i * u i) = 0
    rw [h, hV, hx1, mul_one, neg_add_cancel]
  let v : horizontalTangent x := ⟨u, (mem_horizontalTangent x u).mpr ⟨hCenter, hDot⟩⟩
  let d := fderiv ℝ (chartPotential x hx hxx) axialBase
  have hDv : d (axialHorizontal v) = ∑ i, u i ^ 2 := by
    rw [show d (axialHorizontal v) = ∑ i, u i * newtonAcceleration x 0 x i from
      chartPotential_horizontalDerivative x hx hxx hD v]
    have hSub : (∑ i, u i ^ 2) = (∑ i, u i * newtonAcceleration x 0 x i) + U * coordinateDot x u := by
      change (∑ i, u i ^ 2) = _ + U * (∑ i, x i * u i)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [u]
      ring
    rw [hDot, mul_zero, add_zero] at hSub
    exact hSub.symm
  have hPos : 0 < d (axialHorizontal v) := by
    rw [hDv]
    apply Finset.sum_pos' (fun i _ => sq_nonneg (u i))
    push_neg at hR
    obtain ⟨i, hi⟩ := hR
    refine ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero ?_⟩
    intro h
    apply hi
    change newtonAcceleration x 0 x i + U * x i = 0 at h
    linarith only [h]
  refine ⟨(d (axialHorizontal v))⁻¹ • v, ?_⟩
  change d (axialHorizontal ((d (axialHorizontal v))⁻¹ • v)) = 1
  rw [show ∀ (c : ℝ), axialHorizontal (c • v) = c • axialHorizontal v from fun c => by simp [axialHorizontal],
    map_smul, smul_eq_mul, inv_mul_cancel₀ hPos.ne']

/-- At a regular horizontal shape, local coordinates simultaneously
rectify the inertia, potential, and collinear constraints. -/
theorem horizontalNewtonian_level_chart (x : CartesianFour) (hx : coordinateSum x = 0)
    (hxx : coordinateDot x x = 1) (hD : Function.Injective x)
    (hR : ¬∀ i, newtonAcceleration x 0 x i = -newtonPotential x 0 * x i) :
    ∃ (e : PartialHomeomorph (Blocks x) (Blocks x)) (L : horizontalTangent x →L[ℝ] ℝ),
      axialBase ∈ e.source ∧ e axialBase = axialBase ∧
      ∀ w, (e w).1.1 = chartInertia x hx hxx w ∧
        L (e w).1.2 = chartPotential x hx hxx w - newtonPotential x 0 ∧
        (e w).2.2 = axialTransverse w := by
  obtain ⟨v, hv⟩ := chartPotential_nonzero_direction x hx hxx hD hR
  obtain ⟨e, he, hA, hU, hV, hW⟩ :=
    exists_bilinear_regularLevel_chart (chartInertia x hx hxx) (chartPotential x hx hxx)
      (chartInertia_smooth x hx hxx) (chartPotential_smooth x hx hxx hD)
      (chartInertia_line x hx hxx) v hv
  let d := fderiv ℝ (chartPotential x hx hxx) axialBase
  let inU : horizontalTangent x →L[ℝ] Blocks x :=
    (ContinuousLinearMap.prod (0 : horizontalTangent x →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ _)).prod 0
  refine ⟨e, d.comp inU, he, ?_, ?_⟩
  · have hOne : chartInertia x hx hxx axialBase = 1 := by
      rw [chartInertia, axialCartesian_base]
      simpa only [inertia, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, pow_two] using hxx
    exact Prod.ext (Prod.ext (hA.trans hOne) hU) hV
  · intro w
    obtain ⟨hI, hP, hT⟩ := hW w
    refine ⟨hI, ?_, hT⟩
    change d (axialHorizontal (e w).1.2) = _
    simpa only [chartPotential, axialCartesian_base] using hP

end SaariVerification
