import SaariVerification.UnitShapeSymmetries
import SaariVerification.HorizontalNewtonianLevelChart
import SaariVerification.RegularLevelPuncturedChart
import SaariVerification.LocalDeletionComponents

namespace SaariVerification

open Set Topology Metric Filter
open scoped BigOperators Topology

private abbrev Shape := CartesianFour × CartesianFour
private abbrev ShapeSphere := centeredUnitInertiaSphere (Fin 4)

def planarCollinear (p : Shape) : Prop :=
  ∀ i j k : Fin 4, (p.1 i - p.1 k) * (p.2 j - p.2 k) -
    (p.2 i - p.2 k) * (p.1 j - p.1 k) = 0

private def CollisionFreeShape : Set Shape :=
  {p | ∀ i j, i ≠ j → (p.1 i, p.2 i) ≠ (p.1 j, p.2 j)}

private def CentralShape (p : Shape) : Prop :=
  (∀ i, newtonAcceleration p.1 p.2 p.1 i = -newtonPotential p.1 p.2 * p.1 i) ∧
  (∀ i, newtonAcceleration p.1 p.2 p.2 i = -newtonPotential p.1 p.2 * p.2 i)

private def RegularRawShape (U : ℝ) : Set Shape :=
  {p | p ∈ CollisionFreeShape ∧ ¬CentralShape p ∧ inertia p.1 p.2 = 1 ∧ newtonPotential p.1 p.2 = U}

def unitRegularLevel (U : ℝ) : Set ShapeSphere :=
  {p | p ∉ unitPotentialCriticalSet U ∧ orderedUnitPotential p = -U⁻¹}

private theorem open_collisionFreeShape : IsOpen CollisionFreeShape := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have he (i : Fin 4) : Continuous (fun q : Shape => (q.1 i, q.2 i)) :=
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
  · exact ((ContinuousAt.ne_iff_eventually_ne (he i).continuousAt (he j).continuousAt).mp
      (hp i j hij)).mono fun _ h _ => h

private theorem open_noncentral_collisionFree : IsOpen {q ∈ CollisionFreeShape | ¬CentralShape q} := by
  have hEval (i : Fin 4) : Continuous (fun q : Shape => q.1 i) ∧ Continuous (fun q : Shape => q.2 i) :=
    ⟨(continuous_apply i).comp continuous_fst, (continuous_apply i).comp continuous_snd⟩
  have hD (i j : Fin 4) : Continuous (fun p : Shape => newtonDistance p.1 p.2 i j) := by
    unfold newtonDistance squaredDistance
    fun_prop
  have hAcc (Z : Shape → CartesianFour) (hZ : ∀ i, Continuous (fun q => Z q i)) (i : Fin 4) :
      ContinuousOn (fun q : Shape => newtonAcceleration q.1 q.2 (Z q) i) CollisionFreeShape := by
    unfold newtonAcceleration
    apply continuousOn_finset_sum
    intro j _
    by_cases hij : i = j
    · subst j
      simp only [sub_self, zero_div]
      exact continuousOn_const
    · exact ((hZ j).sub (hZ i)).continuousOn.div (((hD i j).pow 3).continuousOn)
        (fun q hq => pow_ne_zero _ (newtonDistance_pos _ _ _ _ (hq i j hij)).ne')
  have hPotential : ContinuousOn (fun q : Shape => newtonPotential q.1 q.2) CollisionFreeShape :=
    continuousOn_newtonPotential_collisionFree
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hCD : CollisionFreeShape ∈ 𝓝 p := open_collisionFreeShape.mem_nhds hp.1
  by_cases hX : ∀ i, newtonAcceleration p.1 p.2 p.1 i = -newtonPotential p.1 p.2 * p.1 i
  · have hY : ∃ i, newtonAcceleration p.1 p.2 p.2 i ≠ -newtonPotential p.1 p.2 * p.2 i := by
      exact not_forall.mp (fun h => hp.2 ⟨hX, h⟩)
    obtain ⟨i, hi⟩ := hY
    have hc := (ContinuousAt.ne_iff_eventually_ne
      ((hAcc Prod.snd (fun i => (hEval i).2) i).continuousAt hCD)
      (((hPotential.neg).mul (hEval i).2.continuousOn).continuousAt hCD)).mp hi
    exact ((show ∀ᶠ a in 𝓝 p, a ∈ CollisionFreeShape from hCD)).and hc
      |>.mono (fun a ha => ⟨ha.1, fun h => ha.2 (h.2 i)⟩)
  · push_neg at hX
    obtain ⟨i, hi⟩ := hX
    have hc := (ContinuousAt.ne_iff_eventually_ne
      ((hAcc Prod.fst (fun i => (hEval i).1) i).continuousAt hCD)
      (((hPotential.neg).mul (hEval i).1.continuousOn).continuousAt hCD)).mp hi
    exact (show ∀ᶠ a in 𝓝 p, a ∈ CollisionFreeShape from hCD).and hc
      |>.mono (fun a ha => ⟨ha.1, fun h => ha.2 (h.1 i)⟩)

private theorem mem_unitRegularLevel_iff_raw {U : ℝ} (hU : 0 < U) (p : ShapeSphere) :
    p ∈ unitRegularLevel U ↔ p.val ∈ RegularRawShape U := by
  classical
  have hNonzero : -U⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_pos.mpr hU).ne'
  constructor
  · intro h
    have hD : p.val ∈ CollisionFreeShape := by
      by_contra hD
      have hq := h.2
      simp only [CollisionFreeShape, mem_setOf_eq] at hD
      rw [orderedUnitPotential, extendedInversePotential, if_neg hD, neg_zero] at hq
      exact hNonzero hq.symm
    have hN : ¬CentralShape p.val := fun hC => h.1 ⟨h.2, hC.1, hC.2⟩
    have hEq := h.2
    have hDF := hD
    simp only [CollisionFreeShape, mem_setOf_eq] at hDF
    rw [orderedUnitPotential, extendedInversePotential, if_pos hDF] at hEq
    exact ⟨hD, hN, p.property.2.2, inv_injective (neg_injective hEq)⟩
  · intro h
    have hEq : orderedUnitPotential p = -U⁻¹ := by
      have hDF := h.1
      simp only [CollisionFreeShape, mem_setOf_eq] at hDF
      simp only [orderedUnitPotential, extendedInversePotential, if_pos hDF, h.2.2.2]
    exact ⟨fun hp => h.2.1 ⟨hp.2.1, hp.2.2⟩, hEq⟩

/-- Cartesian description of the regular unit-inertia potential level. -/
theorem mem_unitRegularLevel_coordinates {U : ℝ} (hU : 0 < U) (p : ShapeSphere) :
    p ∈ unitRegularLevel U ↔
      (∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j)) ∧
      newtonPotential p.val.1 p.val.2 = U ∧
      ¬((∀ i, newtonAcceleration p.val.1 p.val.2 p.val.1 i = -U * p.val.1 i) ∧
        (∀ i, newtonAcceleration p.val.1 p.val.2 p.val.2 i = -U * p.val.2 i)) := by
  rw [mem_unitRegularLevel_iff_raw hU]
  constructor
  · intro h
    refine ⟨h.1, h.2.2.2, ?_⟩
    have hn := h.2.1
    simpa only [CentralShape, h.2.2.2] using hn
  · intro h
    refine ⟨h.1, ?_, p.property.2.2, h.2.1⟩
    simpa only [CentralShape, h.2.1] using h.2.2

private abbrev ABlock (x : CartesianFour) := AxialBlocks (horizontalTangent x)

private def axialRegularSet (U : ℝ) (x : CartesianFour) (hx : coordinateSum x = 0)
    (hxx : coordinateDot x x = 1) : Set (ABlock x) :=
  axialCartesian x hx hxx ⁻¹' RegularRawShape U

private noncomputable def axialRegularHomeomorph {U : ℝ} (hU : 0 < U) (x : CartesianFour)
    (hx : coordinateSum x = 0) (hxx : coordinateDot x x = 1) :
    axialRegularSet U x hx hxx ≃ₜ unitRegularLevel U := by
  let e := centeredAxisCoordinates x hx hxx
  let f (w : axialRegularSet U x hx hxx) : ShapeSphere :=
    ⟨axialCartesian x hx hxx w.val, (e w.val.1).property, (e w.val.2).property, w.property.2.2.1⟩
  let g (p : unitRegularLevel U) : ABlock x :=
    (e.symm ⟨p.val.val.1, p.val.property.1⟩, e.symm ⟨p.val.val.2, p.val.property.2.1⟩)
  have hg (p : unitRegularLevel U) : axialCartesian x hx hxx (g p) = p.val.val := by
    have h₁ := congrArg Subtype.val (e.apply_symm_apply ⟨p.val.val.1, p.val.property.1⟩)
    have h₂ := congrArg Subtype.val (e.apply_symm_apply ⟨p.val.val.2, p.val.property.2.1⟩)
    exact Prod.ext h₁ h₂
  refine {
    toFun := fun w => ⟨f w, (mem_unitRegularLevel_iff_raw hU (f w)).mpr w.property⟩
    invFun := fun p => ⟨g p, by
      change axialCartesian x hx hxx (g p) ∈ RegularRawShape U
      rw [hg]; exact (mem_unitRegularLevel_iff_raw hU p.val).mp p.property⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_
  }
  · intro w
    apply Subtype.ext
    change g ⟨f w, _⟩ = w.val
    apply Prod.ext
    · exact e.symm_apply_apply w.val.1
    · exact e.symm_apply_apply w.val.2
  · intro w
    apply Subtype.ext
    exact Subtype.ext (hg w)
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hC1 := continuous_subtype_val.comp (e.continuous.comp (continuous_fst.comp
      (continuous_subtype_val : Continuous (fun w : axialRegularSet U x hx hxx => w.val))))
    have hC2 := continuous_subtype_val.comp (e.continuous.comp (continuous_snd.comp
      (continuous_subtype_val : Continuous (fun w : axialRegularSet U x hx hxx => w.val))))
    exact hC1.prodMk hC2
  · apply Continuous.subtype_mk
    have hPV : Continuous (fun p : unitRegularLevel U => p.val.val) := continuous_subtype_val.comp continuous_subtype_val
    exact (e.symm.continuous.comp ((continuous_fst.comp hPV).subtype_mk _)).prodMk
      (e.symm.continuous.comp ((continuous_snd.comp hPV).subtype_mk _))

private theorem closed_collinear_in_unitRegular (U : ℝ) :
    IsClosed {p : unitRegularLevel U | planarCollinear p.val.val} := by

  have hEq : {p : unitRegularLevel U | planarCollinear p.val.val} =
    ⋂ i : Fin 4, ⋂ j : Fin 4, ⋂ k : Fin 4, {p : unitRegularLevel U |
    (p.val.val.1 i - p.val.val.1 k) * (p.val.val.2 j - p.val.val.2 k) -
      (p.val.val.2 i - p.val.val.2 k) * (p.val.val.1 j - p.val.val.1 k) = 0} := by
    ext p
    simp only [planarCollinear, mem_setOf_eq, mem_iInter]
  rw [hEq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k => isClosed_eq ?_ continuous_const
  have hPV : Continuous (fun p : unitRegularLevel U => p.val.val) := continuous_subtype_val.comp continuous_subtype_val
  have hX (l : Fin 4) : Continuous (fun p : unitRegularLevel U => p.val.val.1 l) :=
    (continuous_apply l).comp (continuous_fst.comp hPV)
  have hY (l : Fin 4) : Continuous (fun p : unitRegularLevel U => p.val.val.2 l) :=
    (continuous_apply l).comp (continuous_snd.comp hPV)
  fun_prop

private theorem local_puncture_transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X ≃ₜ Y) {N A : Set X} {B : Set Y} {p : X}
    (hN : IsOpen N) (hp : p ∈ N) (hConn : IsPreconnected N) (hPunct : IsPreconnected (N \ A))
    (hClose : p ∈ closure (N \ A)) (hB : ∀ q ∈ N, q ∈ A ↔ F q ∈ B) :
    ∃ M : Set Y, IsOpen M ∧ F p ∈ M ∧ IsPreconnected M ∧
      IsPreconnected (M \ B) ∧ F p ∈ closure (M \ B) := by
  have hEq : F '' (N \ A) = (F '' N) \ B := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq.1, rfl⟩, (hB q hq.1).not.mp hq.2⟩
    · rintro _ ⟨⟨q, hq, rfl⟩, hA⟩
      exact ⟨q, ⟨hq, (hB q hq).not.mpr hA⟩, rfl⟩
  refine ⟨F '' N, F.isOpenMap _ hN, ⟨p, hp, rfl⟩, hConn.image _ F.continuous.continuousOn, ?_, ?_⟩
  · rw [← hEq]
    exact hPunct.image _ F.continuous.continuousOn
  · rw [← hEq]
    exact F.continuous.continuousAt.continuousWithinAt.mem_closure_image hClose

private theorem continuous_axialCartesian (x : CartesianFour) (hx : coordinateSum x = 0)
    (hxx : coordinateDot x x = 1) : Continuous (axialCartesian x hx hxx) := by
  let e := centeredAxisCoordinates x hx hxx
  have h : Continuous (fun q : ℝ × horizontalTangent x => (e q).val) :=
    continuous_subtype_val.comp e.continuous
  exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)

private theorem horizontalRegular_local_puncture {U : ℝ} (hU : 0 < U) (p : unitRegularLevel U)
    (hZero : p.val.val.2 = 0) :
    ∃ N : Set (unitRegularLevel U), IsOpen N ∧ p ∈ N ∧ IsPreconnected N ∧
      IsPreconnected (N \ {q | planarCollinear q.val.val}) ∧
      p ∈ closure (N \ {q | planarCollinear q.val.val}) := by
  let x := p.val.val.1
  have hx : coordinateSum x = 0 := p.val.property.1
  have hxx : coordinateDot x x = 1 := by
    have hI := p.val.property.2.2
    rw [hZero] at hI
    simpa only [inertia, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, pow_two] using hI
  have hRaw := (mem_unitRegularLevel_iff_raw hU p.val).mp p.property
  have hp : p.val.val = (x, 0) := Prod.ext rfl hZero
  rw [hp] at hRaw
  have hd : Function.Injective x := by
    intro i j he
    by_contra! hij
    exact hRaw.1 i j hij (Prod.ext he rfl)
  have hR : ¬∀ i, newtonAcceleration x 0 x i = -newtonPotential x 0 * x i := by
    intro h
    refine hRaw.2.1 ⟨h, fun i => ?_⟩
    simp only [newtonAcceleration, Pi.zero_apply, sub_self, zero_div, Finset.sum_const_zero, mul_zero]
  let R := axialRegularSet U x hx hxx
  let A := axialCartesian x hx hxx
  let G : Set (ABlock x) := {w | 0 < w.1.1} ∩ A ⁻¹' {q ∈ CollisionFreeShape | ¬CentralShape q}
  have hOpenG : IsOpen G := (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
    ((continuous_axialCartesian x hx hxx).isOpen_preimage _ open_noncentral_collisionFree)
  have hA₀ : A axialBase = (x, 0) := by
    simp [A, axialCartesian_formula, axialBase]
  have hBase : axialBase ∈ R := by
    change A axialBase ∈ RegularRawShape U
    rwa [hA₀]
  have hGood : axialBase ∈ G := by
    refine ⟨by norm_num [axialBase], ?_⟩
    change A axialBase ∈ {q ∈ CollisionFreeShape | ¬CentralShape q}
    rw [hA₀]
    exact ⟨hRaw.1, hRaw.2.1⟩
  obtain ⟨e, L, he, he0, hE⟩ := horizontalNewtonian_level_chart x hx hxx hd hR
  have hChar (w : ABlock x) (hw : w ∈ e.source ∩ G) :
      w ∈ R ↔ (e w).1.1 = 1 ∧ L (e w).1.2 = 0 := by
    have hwG : A w ∈ {q ∈ CollisionFreeShape | ¬CentralShape q} := hw.2.2
    obtain ⟨hI, hP, _⟩ := hE w
    change (e w).1.1 = inertia (A w).1 (A w).2 at hI
    change L (e w).1.2 = newtonPotential (A w).1 (A w).2 - newtonPotential x 0 at hP
    have hU' : newtonPotential x 0 = U := hRaw.2.2.2
    change A w ∈ RegularRawShape U ↔ _
    rw [hI, hP, hU', sub_eq_zero]
    exact ⟨fun h => h.2.2, fun h => ⟨hwG.1, hwG.2, h⟩⟩
  obtain ⟨N, hN, hpN, hNG, hC, hP, hCS⟩ :=
    axialRegularLevel_local_puncture e L hOpenG hBase he hGood he0 (horizontalTangent_one_lt_rank x) hChar
  let F := axialRegularHomeomorph hU x hx hxx
  have hFp : F ⟨axialBase, hBase⟩ = p := by
    apply Subtype.ext
    apply Subtype.ext
    exact hA₀.trans hp.symm
  have hLocal (w : R) (hw : w ∈ N) : (e w.val).2.2 = 0 ↔ planarCollinear (F w).val.val := by
    have hA : 0 < w.val.1.1 := (hNG w hw).2.1
    rw [(hE w.val).2.2]
    exact (collinear_centeredAxis_iff x hx hxx w.val.1.1 w.val.2.1 hA.ne' w.val.1.2 w.val.2.2).symm
  rw [← hFp]
  exact local_puncture_transport F hN hpN hC hP hCS hLocal

private theorem planarCollinear_rotate (p : Shape) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    planarCollinear (rotateShape c s p) ↔ planarCollinear p := by
  have he (i j k : Fin 4) :
      let q := rotateShape c s p
      (q.1 i - q.1 k) * (q.2 j - q.2 k) - (q.2 i - q.2 k) * (q.1 j - q.1 k) =
      (p.1 i - p.1 k) * (p.2 j - p.2 k) - (p.2 i - p.2 k) * (p.1 j - p.1 k) := by
    dsimp only [rotateShape]
    linear_combination ((p.1 i - p.1 k) * (p.2 j - p.2 k) - (p.2 i - p.2 k) * (p.1 j - p.1 k)) * hcs
  exact ⟨fun h i j k => (he i j k).symm.trans (h i j k), fun h i j k => (he i j k).trans (h i j k)⟩

private theorem planarCollinear_reflect (p : Shape) : planarCollinear (p.1, -p.2) ↔ planarCollinear p := by
  have he (i j k : Fin 4) :
      (p.1 i - p.1 k) * ((-p.2) j - (-p.2) k) - ((-p.2) i - (-p.2) k) * (p.1 j - p.1 k) =
      -((p.1 i - p.1 k) * (p.2 j - p.2 k) - (p.2 i - p.2 k) * (p.1 j - p.1 k)) := by
    simp only [Pi.neg_apply]
    ring
  constructor
  · intro h i j k
    exact neg_eq_zero.mp ((he i j k).symm.trans (h i j k))
  · intro h i j k
    rw [he, h i j k, neg_zero]

private theorem planarCollinear_relabel (p : Shape) (g : Equiv.Perm (Fin 4)) :
    planarCollinear (p.1 ∘ g, p.2 ∘ g) ↔ planarCollinear p := by
  constructor
  · intro h i j k
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (g.symm i) (g.symm j) (g.symm k)
  · exact fun h i j k => h (g i) (g j) (g k)

theorem planarCollinear_unitShapeSymmetry (g : UnitShapeSymmetry) (p : ShapeSphere) :
    planarCollinear (unitShapeSymmetry g p).val ↔ planarCollinear p.val := by
  rw [unitShapeSymmetry_coordinates, planarCollinear_rotate _ _ _ g.2.2.property]
  cases h : g.2.1
  · simpa only [h, Bool.false_eq_true, if_false] using planarCollinear_relabel p.val g.1
  · simpa only [h, if_true] using
      (planarCollinear_reflect (p.val.1 ∘ g.1, p.val.2 ∘ g.1)).trans (planarCollinear_relabel p.val g.1)

private theorem unitRegularLevel_symmetry {U : ℝ} (hU : 0 < U) (g : UnitShapeSymmetry) (p : ShapeSphere) :
    unitShapeSymmetry g p ∈ unitRegularLevel U ↔ p ∈ unitRegularLevel U := by
  change (_ ∉ unitPotentialCriticalSet U ∧ orderedUnitPotential (unitShapeSymmetry g p) = _) ↔ _
  rw [orderedUnitPotential_symmetry, ← unitPotentialCriticalSet_symmetry hU]
  rfl

private theorem regular_local_puncture {U : ℝ} (hU : 0 < U) (p : unitRegularLevel U)
    (hCol : planarCollinear p.val.val) :
    ∃ N : Set (unitRegularLevel U), IsOpen N ∧ p ∈ N ∧ IsPreconnected N ∧
      IsPreconnected (N \ {q | planarCollinear q.val.val}) ∧
      p ∈ closure (N \ {q | planarCollinear q.val.val}) := by
  let x := p.val.val.1
  let y := p.val.val.2
  have hS : inertia x y = 1 := p.val.property.2.2
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, 0 < x i ^ 2 + y i ^ 2 := by
    by_contra! h
    have he (i : Fin 4) : x i ^ 2 + y i ^ 2 = 0 := le_antisymm (h i) (by positivity)
    simp only [inertia, he, Finset.sum_const_zero] at hS
    norm_num at hS
  let r := Real.sqrt (x i ^ 2 + y i ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hi
  have hr2 : r ^ 2 = x i ^ 2 + y i ^ 2 := Real.sq_sqrt hi.le
  let c := x i / r
  let s := y i / r
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr.ne')]
  let g : UnitShapeSymmetry := (Equiv.refl _, false, ⟨(c, s), hcs⟩)
  let F := (unitShapeSymmetry g).subtype fun q => (unitRegularLevel_symmetry hU g q).symm
  have hZero : (F p).val.val.2 = 0 := by
    change (unitShapeSymmetry g p.val).val.2 = 0
    rw [unitShapeSymmetry_coordinates]
    funext j
    change c * y j - s * x j = 0
    have h := NewtonianTrajectory.centered_shape_collinear_cross_zero x y p.val.property.1
      p.val.property.2.1 hCol i j
    simp only [c, s, div_mul_eq_mul_div, ← sub_div, h, zero_div]
  obtain ⟨N, hN, hpN, hC, hNC, hpC⟩ := horizontalRegular_local_puncture hU (F p) hZero
  have hLocal (q : unitRegularLevel U) (_hq : q ∈ N) :
      planarCollinear q.val.val ↔ planarCollinear (F.symm q).val.val := by
    have h := planarCollinear_unitShapeSymmetry g (F.symm q).val
    have he : F (F.symm q) = q := F.apply_symm_apply q
    have hv : unitShapeSymmetry g (F.symm q).val = q.val := congrArg Subtype.val he
    rwa [hv] at h
  have he := local_puncture_transport F.symm (B := {q : unitRegularLevel U | planarCollinear q.val.val})
    hN hpN hC hNC hpC (fun q hq => hLocal q hq)
  simpa only [Homeomorph.symm_apply_apply] using he

/-- Removing the collinear locus preserves connected components of
the regular unit-inertia level on their noncollinear portions. -/
theorem centeredUnit_noncollinearLevel_components_transitive (U : ℝ) (hU : 0 < U)
    {p q : ShapeSphere} (hp : p ∈ unitRegularLevel U) (hq : q ∈ unitRegularLevel U)
    (hpN : ¬planarCollinear p.val) (hqN : ¬planarCollinear q.val) :
    ∃ g, ∃ S ⊆ {a ∈ unitRegularLevel U | ¬planarCollinear a.val},
      IsPreconnected S ∧ unitShapeSymmetry g p ∈ S ∧ q ∈ S := by
  obtain ⟨g, S, hS, hConn, hpS, hqS⟩ :=
    centeredUnit_regularLevel_components_transitive_symmetries U hU hp.2 hq.2 hp.1 hq.1
  let R := unitRegularLevel U
  let a : R := ⟨unitShapeSymmetry g p, hS hpS⟩
  let b : R := ⟨q, hq⟩
  let C : Set R := Subtype.val ⁻¹' S
  have hC : IsPreconnected C := by
    have hIm : Subtype.val '' C = S := by
      apply Subset.antisymm
      · rintro _ ⟨w, hw, rfl⟩
        exact hw
      · intro w hw
        exact ⟨⟨w, hS hw⟩, hw, rfl⟩
    exact IsInducing.subtypeVal.isPreconnected_image.mp (hIm.symm ▸ hConn)
  have ha : a ∈ connectedComponent b := hC.subset_connectedComponent hqS hpS
  let B : Set R := {r | planarCollinear r.val.val}
  have hB : IsClosed B := closed_collinear_in_unitRegular U
  have hS' := connectedComponent_diff_preconnected hB (regular_local_puncture hU) b
  let S' : Set ShapeSphere := Subtype.val '' (connectedComponent b \ B)
  refine ⟨g, S', ?_, hS'.image _ continuous_subtype_val.continuousOn, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.property, hw.2⟩
  · exact ⟨a, ⟨ha, (planarCollinear_unitShapeSymmetry g p).not.mpr hpN⟩, rfl⟩
  · exact ⟨b, ⟨mem_connectedComponent, hqN⟩, rfl⟩

end SaariVerification
