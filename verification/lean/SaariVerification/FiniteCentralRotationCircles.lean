import SaariVerification.FourBodyCentralProfiles
import SaariVerification.CenteredRegularPotentialLevel
import SaariVerification.CenteredShapeCongruence

namespace SaariVerification

open Metric Set
open scoped BigOperators ComplexConjugate

private abbrev E := EuclideanSpace ℝ (Fin 6)
private abbrev ShapeSphere := centeredUnitInertiaSphere (Fin 4)

theorem criticalSet_collisionFree {U : ℝ} (hU : 0 < U) (p : ShapeSphere)
    (hp : p ∈ unitPotentialCriticalSet U) :
    ∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j) := by
  classical
  by_contra h
  have hu := hp.1
  rw [orderedUnitPotential, extendedInversePotential, if_neg h, neg_zero] at hu
  exact (neg_ne_zero.mpr (inv_pos.mpr hU).ne') hu.symm

theorem potential_eq_of_distances (x y a b : Fin 4 → ℝ)
    (h : ∀ i j, newtonDistance x y i j = newtonDistance a b i j) :
    newtonPotential x y = newtonPotential a b := by
  simp only [newtonPotential, h]

theorem isCollisionFree_of_distances (x y a b : Fin 4 → ℝ)
    (h : ∀ i j, newtonDistance x y i j = newtonDistance a b i j)
    (hDistinct : ∀ i j, i ≠ j → (a i, b i) ≠ (a j, b j)) :
    ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j) := by
  intro i j hij he
  have hPos := newtonDistance_pos a b i j (hDistinct i j hij)
  have hZ : newtonDistance x y i j = 0 := by unfold newtonDistance; rw [he]; simp [squaredDistance]
  rw [h i j] at hZ
  exact hPos.ne' hZ

theorem criticalSet_rotation {U : ℝ} (hU : 0 < U) {p q : ShapeSphere}
    (hp : p ∈ unitPotentialCriticalSet U) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hr : q.val = ((fun i => c * p.val.1 i - s * p.val.2 i),
      (fun i => s * p.val.1 i + c * p.val.2 i))) :
    q ∈ unitPotentialCriticalSet U := by
  let x := p.val.1
  let y := p.val.2
  have hcs' : c ^ 2 + (-s) ^ 2 = 1 := by simpa only [neg_sq] using hcs
  have hRot : q.val = ((fun i => c * x i + (-s) * y i), (fun i => c * y i - (-s) * x i)) := by
    simpa only [neg_mul, sub_eq_add_neg, neg_neg, add_comm] using hr
  have hDist (i j : Fin 4) : newtonDistance q.val.1 q.val.2 i j = newtonDistance x y i j := by
    rw [hRot]
    exact NewtonianTrajectory.rotate_distance c (-s) hcs' x y i j
  have hpD := criticalSet_collisionFree hU p hp
  have hqD := isCollisionFree_of_distances q.val.1 q.val.2 x y hDist hpD
  have hP := potential_eq_of_distances q.val.1 q.val.2 x y hDist
  refine ⟨?_, ?_, ?_⟩
  · have h := hp.1
    simpa only [orderedUnitPotential, extendedInversePotential, if_pos hpD, if_pos hqD, hP] using h
  · intro i
    have h := NewtonianTrajectory.rotate_acceleration c (-s) hcs' c (-s) x y x y i
    change _ = c * newtonAcceleration p.val.1 p.val.2 p.val.1 i +
      (-s) * newtonAcceleration p.val.1 p.val.2 p.val.2 i at h
    rw [hp.2.1, hp.2.2] at h
    rw [hP, hRot]
    dsimp only
    exact h.trans (by ring)
  · intro i
    have h := NewtonianTrajectory.rotate_acceleration c (-s) hcs' s c x y x y i
    change _ = s * newtonAcceleration p.val.1 p.val.2 p.val.1 i +
      c * newtonAcceleration p.val.1 p.val.2 p.val.2 i at h
    rw [hp.2.1, hp.2.2] at h
    have hY : (fun i => c * y i - (-s) * x i) = (fun i => s * x i + c * y i) := by
      funext i
      ring
    rw [hP, hRot]
    dsimp only
    rw [hY]
    rw [hY] at h
    exact h.trans (by ring)

def reflectUnitSphere (p : ShapeSphere) : ShapeSphere :=
  ⟨(p.val.1, -p.val.2), p.property.1,
    by simp only [Pi.neg_apply, Finset.sum_neg_distrib, p.property.2.1, neg_zero],
    by simpa only [inertia, Pi.neg_apply, neg_sq] using p.property.2.2⟩

theorem criticalSet_reflect {U : ℝ} (hU : 0 < U) (p : ShapeSphere)
    (hp : p ∈ unitPotentialCriticalSet U) : reflectUnitSphere p ∈ unitPotentialCriticalSet U := by
  let x := p.val.1
  let y := p.val.2
  have hDist := newtonDistance_reflect_vertical x y
  have hpD := criticalSet_collisionFree hU p hp
  have hqD := isCollisionFree_of_distances x (-y) x y hDist hpD
  have hPot := potential_eq_of_distances x (-y) x y hDist
  refine ⟨?_, ?_, ?_⟩
  · change -extendedInversePotential (x, -y) = -U⁻¹
    have h := hp.1
    change -extendedInversePotential (x, y) = -U⁻¹ at h
    rw [extendedInversePotential, if_pos hpD] at h
    rw [extendedInversePotential, if_pos hqD, hPot]
    exact h
  · intro i
    change newtonAcceleration x (-y) x i = -newtonPotential x (-y) * x i
    rw [newtonAcceleration_reflect_vertical, hPot]
    exact hp.2.1 i
  · intro i
    change newtonAcceleration x (-y) (-y) i = -newtonPotential x (-y) * (-y) i
    rw [newtonAcceleration_reflect_vertical, newtonAcceleration_neg_direction, hPot, Pi.neg_apply]
    have h := hp.2.2 i
    change newtonAcceleration x y y i = -newtonPotential x y * y i at h
    rw [h]
    ring

theorem profile_eq_implies_rotation (p q : ShapeSphere)
    (hd : (p.val.1 0, p.val.2 0) ≠ (p.val.1 1, p.val.2 1))
    (h : fourBodyDistanceSquareProfile q.val.1 q.val.2 = fourBodyDistanceSquareProfile p.val.1 p.val.2) :
    ∃ r : ShapeSphere, (r = p ∨ r = reflectUnitSphere p) ∧ ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      q.val = ((fun i => c * r.val.1 i - s * r.val.2 i), (fun i => s * r.val.1 i + c * r.val.2 i)) := by
  let a (i : Fin 4) : ℂ := ⟨p.val.1 i, p.val.2 i⟩
  let b (i : Fin 4) : ℂ := ⟨q.val.1 i, q.val.2 i⟩
  have hCenter (r : ShapeSphere) : ∑ i : Fin 4, (⟨r.val.1 i, r.val.2 i⟩ : ℂ) = 0 := by
    apply Complex.ext
    · change (∑ i : Fin 4, (⟨r.val.1 i, r.val.2 i⟩ : ℂ)).re = _
      simpa only [map_sum, Complex.reCLM_apply, Complex.zero_re] using
        (show (∑ i, r.val.1 i) = 0 from r.property.1)
    · change (∑ i : Fin 4, (⟨r.val.1 i, r.val.2 i⟩ : ℂ)).im = _
      simpa only [map_sum, Complex.imCLM_apply, Complex.zero_im] using
        (show (∑ i, r.val.2 i) = 0 from r.property.2.1)
  have hEdge : a 1 - a 0 ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    exact hd (Prod.ext (congrArg Complex.re he'.symm) (congrArg Complex.im he'.symm))
  have hDist (i j : Fin 4) : Complex.normSq (b i - b j) = Complex.normSq (a i - a j) := by
    have he : newtonDistance q.val.1 q.val.2 i j ^ 2 = newtonDistance p.val.1 p.val.2 i j ^ 2 :=
      congrFun (congrFun h i) j
    rw [newtonDistance_sq, newtonDistance_sq] at he
    simpa only [squaredDistance, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, a, b, pow_two] using he
  rcases centered_complex_shapes_of_equal_distances a b (hCenter p) (hCenter q) 0 1 hEdge hDist with
    ⟨c, hc, hB⟩ | ⟨c, hc, hB⟩
  · refine ⟨p, Or.inl rfl, c.re, c.im, ?_, ?_⟩
    · simpa only [Complex.normSq_apply, pow_two] using hc
    · apply Prod.ext <;> funext i
      · simpa only [Complex.mul_re, a, b] using congrArg Complex.re (hB i)
      · simpa only [Complex.mul_im, a, b, add_comm] using congrArg Complex.im (hB i)
  · refine ⟨reflectUnitSphere p, Or.inr rfl, c.re, c.im, ?_, ?_⟩
    · simpa only [Complex.normSq_apply, pow_two] using hc
    · apply Prod.ext <;> funext i
      · simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im, a, b, reflectUnitSphere, Pi.neg_apply]
          using congrArg Complex.re (hB i)
      · simpa only [Complex.mul_im, Complex.conj_re, Complex.conj_im, a, b, reflectUnitSphere, Pi.neg_apply, add_comm]
          using congrArg Complex.im (hB i)

/-- The critical points at a positive unit-inertia potential level form
the intersection of the sphere with finitely many rotation planes. -/
theorem unitPotentialCriticalSet_finite_rotation_planes (U : ℝ) (hU : 0 < U) :
    ∃ (P : Finset (Submodule ℝ E)),
      (∀ V ∈ P, Module.finrank ℝ V ≤ 2) ∧
      ∀ z : sphere (0 : E) 1, centeredUnitSphereHomeomorph z ∈ unitPotentialCriticalSet U ↔
        ∃ V ∈ P, z.val ∈ V := by
  classical
  let D (p : ShapeSphere) := fourBodyDistanceSquareProfile p.val.1 p.val.2
  let C := unitPotentialCriticalSet U
  have hFin : (D '' C).Finite := finite_fourBody_unit_central_profiles.subset (by
    rintro _ ⟨p, hp, rfl⟩
    have hd := criticalSet_collisionFree hU p hp
    have hP : 0 < newtonPotential p.val.1 p.val.2 :=
      (inv_pos.mpr (newtonDistance_pos _ _ _ _ (hd 0 1 (by decide)))).trans_le
        (inverse_distance_le_potential _ _ (by decide : (0 : Fin 4) ≠ 1))
    exact ⟨p.val.1, p.val.2, _, hP, ⟨p.property.1, p.property.2.1, p.property.2.2, hd⟩, hp.2.1, hp.2.2, rfl⟩)
  let pick (d : D '' C) : ShapeSphere := d.property.choose
  have hPick (d : D '' C) : pick d ∈ C ∧ D (pick d) = d.val := d.property.choose_spec
  let P (p : ShapeSphere) := shapeRotationPlane (centeredUnitSphereHomeomorph.symm p).val
  letI : Fintype (D '' C) := hFin.fintype
  let F := (Finset.univ.image fun d : D '' C => P (pick d)) ∪
    (Finset.univ.image fun d : D '' C => P (reflectUnitSphere (pick d)))
  refine ⟨F, ?_, ?_⟩
  · intro V hV
    rcases Finset.mem_union.mp hV with h | h
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h
      exact shapeRotationPlane_finrank_le _
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h
      exact shapeRotationPlane_finrank_le _
  · intro z
    let q := centeredUnitSphereHomeomorph z
    constructor
    · intro hq
      let d : D '' C := ⟨D q, ⟨q, hq, rfl⟩⟩
      have hp := (hPick d).1
      have hD : D q = D (pick d) := (hPick d).2.symm
      have hd := criticalSet_collisionFree hU (pick d) hp 0 1 (by decide)
      obtain ⟨r, hr, c, s, hcs, hqR⟩ := profile_eq_implies_rotation (pick d) q hd hD
      have hMem : z.val ∈ P r := (mem_shapeRotationPlane_iff (centeredUnitSphereHomeomorph.symm r) z).mpr
        ⟨c, s, hcs, by simpa only [Homeomorph.apply_symm_apply] using hqR⟩
      refine ⟨P r, ?_, hMem⟩
      rcases hr with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
    · rintro ⟨V, hV, hz⟩
      have hFrom (r : ShapeSphere) (hr : r ∈ C) (hMem : z.val ∈ P r) : q ∈ C := by
        obtain ⟨c, s, hcs, hR⟩ := (mem_shapeRotationPlane_iff (centeredUnitSphereHomeomorph.symm r) z).mp hMem
        exact criticalSet_rotation hU hr c s hcs (by simpa only [Homeomorph.apply_symm_apply] using hR)
      rcases Finset.mem_union.mp hV with h | h
      · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h
        exact hFrom (pick d) (hPick d).1 hz
      · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h
        exact hFrom (reflectUnitSphere (pick d)) (criticalSet_reflect hU _ (hPick d).1) hz

end SaariVerification
