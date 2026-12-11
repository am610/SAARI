import SaariVerification.UnitRegularLevelFiniteCritical
import SaariVerification.FourBodyLocalMinima

namespace SaariVerification

open Set
open scoped BigOperators

private abbrev ShapeSphere := centeredUnitInertiaSphere (Fin 4)
private abbrev RotationParameter := {v : ℝ × ℝ // v.1 ^ 2 + v.2 ^ 2 = 1}
abbrev UnitShapeSymmetry := Equiv.Perm (Fin 4) × Bool × RotationParameter

private def rotateUnitSphere (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : ShapeSphere) : ShapeSphere := by
  refine ⟨rotateShape c s p.val, ?_, ?_, ?_⟩
  · simp only [rotateShape, Finset.sum_add_distrib, ← Finset.mul_sum, p.property.1, p.property.2.1,
      mul_zero, add_zero]
  · simp only [rotateShape, Finset.sum_sub_distrib, ← Finset.mul_sum, p.property.1, p.property.2.1,
      mul_zero, sub_zero]
  · refine Eq.trans ?_ p.property.2.2
    unfold inertia
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [rotateShape]
    linear_combination (p.val.1 i ^ 2 + p.val.2 i ^ 2) * hcs

private theorem rotateUnitSphere_inverse (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (p : ShapeSphere) :
    rotateUnitSphere c (-s) (by simpa only [neg_sq] using h) (rotateUnitSphere c s h p) = p := by
  apply Subtype.ext
  apply Prod.ext <;> funext i <;> dsimp only [rotateUnitSphere, rotateShape]
  · linear_combination p.val.1 i * h
  · linear_combination p.val.2 i * h

private def rotateUnitHomeomorph (a : RotationParameter) : ShapeSphere ≃ₜ ShapeSphere where
  toFun := rotateUnitSphere a.val.1 a.val.2 a.property
  invFun := rotateUnitSphere a.val.1 (-a.val.2) (by simpa only [neg_sq] using a.property)
  left_inv := rotateUnitSphere_inverse _ _ a.property
  right_inv p := by
    simpa only [neg_neg] using rotateUnitSphere_inverse a.val.1 (-a.val.2)
      (by simpa only [neg_sq] using a.property) p
  continuous_toFun :=
    ((rotateShape_continuous _ _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((rotateShape_continuous _ _).comp continuous_subtype_val).subtype_mk _

private theorem reflectUnitSphere_involutive : Function.Involutive reflectUnitSphere := by
  intro p
  apply Subtype.ext
  simp only [reflectUnitSphere, neg_neg]

private def reflectUnitHomeomorph : ShapeSphere ≃ₜ ShapeSphere where
  toFun := reflectUnitSphere
  invFun := reflectUnitSphere
  left_inv := reflectUnitSphere_involutive
  right_inv := reflectUnitSphere_involutive
  continuous_toFun := by
    exact ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _
  continuous_invFun := by
    exact ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _

private def relabelUnitHomeomorph (e : Equiv.Perm (Fin 4)) : ShapeSphere ≃ₜ ShapeSphere where
  toFun := relabelUnitSphere e
  invFun := relabelUnitSphere e.symm
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp only [relabelUnitSphere, Function.comp_apply, Equiv.apply_symm_apply]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp only [relabelUnitSphere, Function.comp_apply, Equiv.symm_apply_apply]
  continuous_toFun := continuous_relabelUnitSphere e
  continuous_invFun := continuous_relabelUnitSphere e.symm

/-- Relabel the bodies, optionally reflect the plane, and apply a
common rotation. -/
def unitShapeSymmetry (g : UnitShapeSymmetry) : ShapeSphere ≃ₜ ShapeSphere :=
  ((relabelUnitHomeomorph g.1).trans
    (if g.2.1 then reflectUnitHomeomorph else Homeomorph.refl _)).trans
      (rotateUnitHomeomorph g.2.2)

private theorem ordered_eq_of_distances (p q : ShapeSphere)
    (h : ∀ i j, newtonDistance q.val.1 q.val.2 i j = newtonDistance p.val.1 p.val.2 i j) :
    orderedUnitPotential q = orderedUnitPotential p := by
  classical
  have hd :
      (∀ i j, i ≠ j → (q.val.1 i, q.val.2 i) ≠ (q.val.1 j, q.val.2 j)) ↔
      (∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j)) :=
    ⟨isCollisionFree_of_distances _ _ _ _ (fun i j => (h i j).symm), isCollisionFree_of_distances _ _ _ _ h⟩
  by_cases hD : ∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j)
  · simp only [orderedUnitPotential, extendedInversePotential, if_pos hD, if_pos (hd.mpr hD),
      potential_eq_of_distances _ _ _ _ h]
  · simp only [orderedUnitPotential, extendedInversePotential, if_neg hD, if_neg (fun hq => hD (hd.mp hq))]

private theorem ordered_relabel (e : Equiv.Perm (Fin 4)) (p : ShapeSphere) :
    orderedUnitPotential (relabelUnitSphere e p) = orderedUnitPotential p := by
  classical
  have hEq : (∀ i j, i ≠ j → ((relabelUnitSphere e p).val.1 i, (relabelUnitSphere e p).val.2 i) ≠
      ((relabelUnitSphere e p).val.1 j, (relabelUnitSphere e p).val.2 j)) ↔
      (∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j)) := by
    constructor
    · intro h i j hij
      simpa only [relabelUnitSphere, Function.comp_apply, Equiv.apply_symm_apply] using
        h (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    · intro h i j hij
      exact h (e i) (e j) (e.injective.ne hij)
  have hU : newtonPotential (relabelUnitSphere e p).val.1 (relabelUnitSphere e p).val.2 =
      newtonPotential p.val.1 p.val.2 := NewtonianTrajectory.newtonPotential_relabel _ _ e
  by_cases hD : ∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j)
  · simp only [orderedUnitPotential, extendedInversePotential, if_pos hD, if_pos (hEq.mpr hD), hU]
  · simp only [orderedUnitPotential, extendedInversePotential, if_neg hD, if_neg (fun hq => hD (hEq.mp hq))]

private theorem rotateUnitHomeomorph_distances (a : RotationParameter) (p : ShapeSphere) (i j : Fin 4) :
    newtonDistance (rotateUnitHomeomorph a p).val.1 (rotateUnitHomeomorph a p).val.2 i j =
      newtonDistance p.val.1 p.val.2 i j :=
  NewtonianTrajectory.rotate_distance a.val.1 a.val.2 a.property p.val.1 p.val.2 i j

/-- The unit shape symmetries preserve the extended ordered potential. -/
theorem orderedUnitPotential_symmetry (g : UnitShapeSymmetry) (p : ShapeSphere) :
    orderedUnitPotential (unitShapeSymmetry g p) = orderedUnitPotential p := by
  rcases g with ⟨e, flip, a⟩
  cases flip
  · change orderedUnitPotential (rotateUnitHomeomorph a (relabelUnitSphere e p)) = _
    rw [ordered_eq_of_distances _ _ (rotateUnitHomeomorph_distances a _), ordered_relabel]
  · let q := relabelUnitSphere e p
    change orderedUnitPotential (rotateUnitHomeomorph a (reflectUnitSphere q)) = _
    calc
      _ = orderedUnitPotential (reflectUnitSphere q) :=
        ordered_eq_of_distances _ _ (rotateUnitHomeomorph_distances a _)
      _ = orderedUnitPotential q :=
        ordered_eq_of_distances q (reflectUnitSphere q) (newtonDistance_reflect_vertical q.val.1 q.val.2)
      _ = _ := ordered_relabel e p

private theorem critical_relabel (e : Equiv.Perm (Fin 4)) {U : ℝ} (p : ShapeSphere)
    (hp : p ∈ unitPotentialCriticalSet U) : relabelUnitSphere e p ∈ unitPotentialCriticalSet U := by
  refine ⟨(ordered_relabel e p).trans hp.1, ?_, ?_⟩
  · intro i
    change newtonAcceleration (p.val.1 ∘ e) (p.val.2 ∘ e) (p.val.1 ∘ e) i =
      -newtonPotential (p.val.1 ∘ e) (p.val.2 ∘ e) * (p.val.1 ∘ e) i
    rw [NewtonianTrajectory.acceleration_relabel, NewtonianTrajectory.newtonPotential_relabel]
    exact hp.2.1 (e i)
  · intro i
    change newtonAcceleration (p.val.1 ∘ e) (p.val.2 ∘ e) (p.val.2 ∘ e) i =
      -newtonPotential (p.val.1 ∘ e) (p.val.2 ∘ e) * (p.val.2 ∘ e) i
    rw [NewtonianTrajectory.acceleration_relabel, NewtonianTrajectory.newtonPotential_relabel]
    exact hp.2.2 (e i)

private theorem critical_rotate {U : ℝ} (hU : 0 < U) (a : RotationParameter) (p : ShapeSphere)
    (hp : p ∈ unitPotentialCriticalSet U) : rotateUnitHomeomorph a p ∈ unitPotentialCriticalSet U :=
  criticalSet_rotation hU hp a.val.1 (-a.val.2) (by simpa only [neg_sq] using a.property) (by
    change rotateShape a.val.1 a.val.2 p.val = _
    simp only [rotateShape, neg_mul, sub_eq_add_neg, neg_neg, add_comm])

private theorem critical_rotate_iff {U : ℝ} (hU : 0 < U) (a : RotationParameter) (p : ShapeSphere) :
    p ∈ unitPotentialCriticalSet U ↔ rotateUnitHomeomorph a p ∈ unitPotentialCriticalSet U := by
  refine ⟨critical_rotate hU a p, fun h => ?_⟩
  let b : RotationParameter := ⟨(a.val.1, -a.val.2), by simpa only [neg_sq] using a.property⟩
  have hh := critical_rotate hU b (rotateUnitHomeomorph a p) h
  change (rotateUnitHomeomorph a).symm (rotateUnitHomeomorph a p) ∈ unitPotentialCriticalSet U at hh
  rwa [Homeomorph.symm_apply_apply] at hh

private theorem critical_relabel_iff (e : Equiv.Perm (Fin 4)) {U : ℝ} (p : ShapeSphere) :
    p ∈ unitPotentialCriticalSet U ↔ relabelUnitSphere e p ∈ unitPotentialCriticalSet U := by
  refine ⟨critical_relabel e p, fun h => ?_⟩
  have hh := critical_relabel e.symm _ h
  change (relabelUnitHomeomorph e).symm (relabelUnitHomeomorph e p) ∈ unitPotentialCriticalSet U at hh
  rwa [Homeomorph.symm_apply_apply] at hh

/-- The unit shape symmetries preserve central configurations on the
given positive level. -/
theorem unitPotentialCriticalSet_symmetry {U : ℝ} (hU : 0 < U) (g : UnitShapeSymmetry) (p : ShapeSphere) :
    p ∈ unitPotentialCriticalSet U ↔ unitShapeSymmetry g p ∈ unitPotentialCriticalSet U := by
  rcases g with ⟨e, flip, a⟩
  cases flip
  · exact (critical_relabel_iff e p).trans (critical_rotate_iff hU a _)
  · change _ ↔ rotateUnitHomeomorph a (reflectUnitSphere (relabelUnitSphere e p)) ∈ _
    rw [← critical_rotate_iff hU a _, critical_relabel_iff e p]
    refine ⟨criticalSet_reflect hU _, fun h => ?_⟩
    have hh := criticalSet_reflect hU _ h
    rw [reflectUnitSphere_involutive (relabelUnitSphere e p)] at hh
    exact hh

/-- Cartesian action of the unit shape symmetry. -/
theorem unitShapeSymmetry_coordinates (g : UnitShapeSymmetry) (p : ShapeSphere) :
    let q := (p.val.1 ∘ g.1, p.val.2 ∘ g.1)
    (unitShapeSymmetry g p).val =
      rotateShape g.2.2.val.1 g.2.2.val.2 (q.1, if g.2.1 then -q.2 else q.2) := by
  rcases g with ⟨e, flip, a⟩
  cases flip <;> rfl

/-- The full labelled squared-distance array changes solely by the
specified permutation of the body labels. -/
theorem unitShapeSymmetry_profile (g : UnitShapeSymmetry) (p : ShapeSphere) :
    let q := unitShapeSymmetry g p
    fourBodyDistanceSquareProfile q.val.1 q.val.2 =
      relabelFourBodyProfile g.1 (fourBodyDistanceSquareProfile p.val.1 p.val.2) := by
  rcases g with ⟨e, flip, a⟩
  cases flip <;> funext i j
  · exact congrArg (· ^ 2) (rotateUnitHomeomorph_distances a (relabelUnitSphere e p) i j)
  · exact congrArg (· ^ 2) ((rotateUnitHomeomorph_distances a (reflectUnitSphere (relabelUnitSphere e p)) i j).trans
      (newtonDistance_reflect_vertical _ _ i j))

private theorem collisionFree_below_positive_level {U : ℝ} (hU : 0 < U) (p : ShapeSphere)
    (hp : orderedUnitPotential p < -U⁻¹) :
    ∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j) := by
  classical
  by_contra hd
  rw [orderedUnitPotential, extendedInversePotential, if_neg hd, neg_zero] at hp
  exact (not_lt_of_ge (neg_nonpos.mpr (inv_pos.mpr hU).le)) hp

/-- The collision-free local minima below a positive level are
transitive under the unit shape symmetries. -/
theorem unitShapeSymmetry_localMinima_below {U : ℝ} (hU : 0 < U) (p q : ShapeSphere)
    (hp : orderedUnitPotential p < -U⁻¹) (hq : orderedUnitPotential q < -U⁻¹)
    (hpMin : IsLocalMin orderedUnitPotential p) (hqMin : IsLocalMin orderedUnitPotential q) :
    ∃ g, unitShapeSymmetry g p = q := by
  have hpD := collisionFree_below_positive_level hU p hp
  have hqD := collisionFree_below_positive_level hU q hq
  obtain ⟨e, he⟩ := orderedUnitPotential_localMin_square_profile p hpD hpMin
  obtain ⟨f, hf⟩ := orderedUnitPotential_localMin_square_profile q hqD hqMin
  let a := relabelUnitSphere e p
  let b := relabelUnitSphere f q
  have hEdge : (a.val.1 0, a.val.2 0) ≠ (a.val.1 1, a.val.2 1) :=
    hpD (e 0) (e 1) (e.injective.ne (by decide))
  have hEq : fourBodyDistanceSquareProfile b.val.1 b.val.2 =
      fourBodyDistanceSquareProfile a.val.1 a.val.2 := hf.trans he.symm
  obtain ⟨r, hr, c, s, hcs, hR⟩ := profile_eq_implies_rotation a b hEdge hEq
  let rot : RotationParameter := ⟨(c, -s), by simpa only [neg_sq] using hcs⟩
  have hX (i : Fin 4) : q.val.1 i = c * r.val.1 (f.symm i) - s * r.val.2 (f.symm i) := by
    have h := congrFun (congrArg Prod.fst hR) (f.symm i)
    simpa only [b, relabelUnitSphere, Function.comp_apply, Equiv.apply_symm_apply] using h
  have hY (i : Fin 4) : q.val.2 i = s * r.val.1 (f.symm i) + c * r.val.2 (f.symm i) := by
    have h := congrFun (congrArg Prod.snd hR) (f.symm i)
    simpa only [b, relabelUnitSphere, Function.comp_apply, Equiv.apply_symm_apply] using h
  rcases hr with rfl | rfl
  · refine ⟨⟨f.symm.trans e, false, rot⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · funext i
      change c * p.val.1 (e (f.symm i)) + (-s) * p.val.2 (e (f.symm i)) = q.val.1 i
      rw [hX]
      simp only [a, relabelUnitSphere, Function.comp_apply, neg_mul, sub_eq_add_neg]
    · funext i
      change c * p.val.2 (e (f.symm i)) - (-s) * p.val.1 (e (f.symm i)) = q.val.2 i
      rw [hY]
      simp only [a, relabelUnitSphere, Function.comp_apply, neg_mul, sub_neg_eq_add, add_comm]
  · refine ⟨⟨f.symm.trans e, true, rot⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · funext i
      change c * p.val.1 (e (f.symm i)) + (-s) * -(p.val.2 (e (f.symm i))) = q.val.1 i
      rw [hX]
      simp only [reflectUnitSphere, a, relabelUnitSphere, Pi.neg_apply, Function.comp_apply, mul_neg,
        neg_mul, neg_neg, sub_neg_eq_add]
    · funext i
      change c * -(p.val.2 (e (f.symm i))) - (-s) * p.val.1 (e (f.symm i)) = q.val.2 i
      rw [hY]
      simp only [reflectUnitSphere, a, relabelUnitSphere, Pi.neg_apply, Function.comp_apply, mul_neg,
        neg_mul, sub_neg_eq_add, add_comm]

/-- Every pair of regular points on a positive unit-inertia level
can be put in one connected component by the unit shape symmetries. -/
theorem centeredUnit_regularLevel_components_transitive_symmetries (U : ℝ) (hU : 0 < U)
    {p q : ShapeSphere} (hp : orderedUnitPotential p = -U⁻¹) (hq : orderedUnitPotential q = -U⁻¹)
    (hpR : p ∉ unitPotentialCriticalSet U) (hqR : q ∉ unitPotentialCriticalSet U) :
    ∃ g, ∃ S ⊆ {a | a ∉ unitPotentialCriticalSet U ∧ orderedUnitPotential a = -U⁻¹},
      IsPreconnected S ∧ unitShapeSymmetry g p ∈ S ∧ q ∈ S :=
  centeredUnit_regularLevel_transitive_of_minima_below U hU unitShapeSymmetry
    orderedUnitPotential_symmetry (unitPotentialCriticalSet_symmetry hU) (unitShapeSymmetry_localMinima_below hU)
    hp hq hpR hqR

end SaariVerification
