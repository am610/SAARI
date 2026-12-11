import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.NormedSpace.Connected
import SaariVerification.ExtendedInversePotential
import SaariVerification.RegularLevelTopology

namespace SaariVerification

open Set Metric
open scoped BigOperators

private abbrev E := EuclideanSpace ℝ (Fin 6)
private abbrev Shape := (Fin 4 → ℝ) × (Fin 4 → ℝ)

private noncomputable def hadamardCoordinate (a b c : ℝ) (i : Fin 4) : ℝ :=
  ((![(1 : ℝ), 1, -1, -1] : Fin 4 → ℝ) i * a + (![(1 : ℝ), -1, 1, -1] : Fin 4 → ℝ) i * b +
    (![(1 : ℝ), -1, -1, 1] : Fin 4 → ℝ) i * c) / 2

private noncomputable def jacobiShape (z : E) : Shape :=
  (hadamardCoordinate (z 0) (z 1) (z 2), hadamardCoordinate (z 3) (z 4) (z 5))

private def jacobiVector (p : Shape) : Fin 6 → ℝ :=
  ![p.1 0 + p.1 1, p.1 0 + p.1 2, p.1 0 + p.1 3, p.2 0 + p.2 1, p.2 0 + p.2 2, p.2 0 + p.2 3]

private noncomputable def jacobiCoordinates (p : Shape) : E := (EuclideanSpace.equiv (Fin 6) ℝ).symm (jacobiVector p)

private theorem had0 (a b c : ℝ) : hadamardCoordinate a b c 0 = (a + b + c) / 2 := by
  change ((1 : ℝ) * a + 1 * b + 1 * c) / 2 = _
  simp only [one_mul]

private theorem had1 (a b c : ℝ) : hadamardCoordinate a b c 1 = (a - b - c) / 2 := by
  change ((1 : ℝ) * a + (-1) * b + (-1) * c) / 2 = _
  ring

private theorem had2 (a b c : ℝ) : hadamardCoordinate a b c 2 = (-a + b - c) / 2 := by
  change ((-1 : ℝ) * a + 1 * b + (-1) * c) / 2 = _
  ring

private theorem had3 (a b c : ℝ) : hadamardCoordinate a b c 3 = (-a - b + c) / 2 := by
  change ((-1 : ℝ) * a + (-1) * b + 1 * c) / 2 = _
  ring

private theorem jacobiShape_centered (z : E) : (∑ i, (jacobiShape z).1 i) = 0 ∧ (∑ i, (jacobiShape z).2 i) = 0 := by
  constructor <;> simp only [jacobiShape, Fin.sum_univ_four, had0, had1, had2, had3] <;> ring

private theorem jacobiShape_inertia (z : E) : inertia (jacobiShape z).1 (jacobiShape z).2 = ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  have he : (∑ i : Fin 6, z i ^ 2) = z 0 ^ 2 + (z 1 ^ 2 + (z 2 ^ 2 + (z 3 ^ 2 + (z 4 ^ 2 + z 5 ^ 2)))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  rw [he]
  simp only [jacobiShape, inertia, Fin.sum_univ_four, had0, had1, had2, had3]
  ring

private theorem jacobiCoordinates_jacobiShape (z : E) : jacobiCoordinates (jacobiShape z) = z := by
  apply (EuclideanSpace.equiv (Fin 6) ℝ).injective
  rw [jacobiCoordinates, ContinuousLinearEquiv.apply_symm_apply]
  funext i
  fin_cases i
  all_goals
    first
    | change hadamardCoordinate (z 0) (z 1) (z 2) 0 + hadamardCoordinate (z 0) (z 1) (z 2) 1 = z 0
    | change hadamardCoordinate (z 0) (z 1) (z 2) 0 + hadamardCoordinate (z 0) (z 1) (z 2) 2 = z 1
    | change hadamardCoordinate (z 0) (z 1) (z 2) 0 + hadamardCoordinate (z 0) (z 1) (z 2) 3 = z 2
    | change hadamardCoordinate (z 3) (z 4) (z 5) 0 + hadamardCoordinate (z 3) (z 4) (z 5) 1 = z 3
    | change hadamardCoordinate (z 3) (z 4) (z 5) 0 + hadamardCoordinate (z 3) (z 4) (z 5) 2 = z 4
    | change hadamardCoordinate (z 3) (z 4) (z 5) 0 + hadamardCoordinate (z 3) (z 4) (z 5) 3 = z 5
    simp only [had0, had1, had2, had3]
    ring

private theorem jacobiShape_jacobiCoordinates (p : Shape) (hx : ∑ i, p.1 i = 0) (hy : ∑ i, p.2 i = 0) :
    jacobiShape (jacobiCoordinates p) = p := by
  have hX : p.1 3 = -(p.1 0 + p.1 1 + p.1 2) := by
    simp only [Fin.sum_univ_four] at hx
    linarith only [hx]
  have hY : p.2 3 = -(p.2 0 + p.2 1 + p.2 2) := by
    simp only [Fin.sum_univ_four] at hy
    linarith only [hy]
  apply Prod.ext <;> funext i <;> fin_cases i
  all_goals
    first
    | change hadamardCoordinate (p.1 0 + p.1 1) (p.1 0 + p.1 2) (p.1 0 + p.1 3) 0 = p.1 0
    | change hadamardCoordinate (p.1 0 + p.1 1) (p.1 0 + p.1 2) (p.1 0 + p.1 3) 1 = p.1 1
    | change hadamardCoordinate (p.1 0 + p.1 1) (p.1 0 + p.1 2) (p.1 0 + p.1 3) 2 = p.1 2
    | change hadamardCoordinate (p.1 0 + p.1 1) (p.1 0 + p.1 2) (p.1 0 + p.1 3) 3 = p.1 3
    | change hadamardCoordinate (p.2 0 + p.2 1) (p.2 0 + p.2 2) (p.2 0 + p.2 3) 0 = p.2 0
    | change hadamardCoordinate (p.2 0 + p.2 1) (p.2 0 + p.2 2) (p.2 0 + p.2 3) 1 = p.2 1
    | change hadamardCoordinate (p.2 0 + p.2 1) (p.2 0 + p.2 2) (p.2 0 + p.2 3) 2 = p.2 2
    | change hadamardCoordinate (p.2 0 + p.2 1) (p.2 0 + p.2 2) (p.2 0 + p.2 3) 3 = p.2 3
    simp only [had0, had1, had2, had3, hX, hY]
    ring

private theorem continuous_jacobiShape : Continuous jacobiShape := by
  have hz (i : Fin 6) : Continuous (fun z : E => z i) := (EuclideanSpace.proj i).continuous
  unfold jacobiShape hadamardCoordinate
  refine Continuous.prodMk (continuous_pi ?_) (continuous_pi ?_) <;> intro i <;> fun_prop

private theorem continuous_jacobiCoordinates : Continuous jacobiCoordinates := by
  refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.comp (continuous_pi ?_)
  intro i
  have hx (j : Fin 4) : Continuous (fun p : Shape => p.1 j) := (continuous_apply j).comp continuous_fst
  have hy (j : Fin 4) : Continuous (fun p : Shape => p.2 j) := (continuous_apply j).comp continuous_snd
  fin_cases i <;>
    first
    | exact (hx 0).add (hx 1)
    | exact (hx 0).add (hx 2)
    | exact (hx 0).add (hx 3)
    | exact (hy 0).add (hy 1)
    | exact (hy 0).add (hy 2)
    | exact (hy 0).add (hy 3)

private theorem jacobiShape_mem (z : sphere (0 : E) 1) : jacobiShape z.val ∈ centeredUnitInertiaSphere (Fin 4) := by
  refine ⟨(jacobiShape_centered z.val).1, (jacobiShape_centered z.val).2, ?_⟩
  rw [jacobiShape_inertia, norm_eq_of_mem_sphere z, one_pow]

private theorem jacobiCoordinates_mem (p : centeredUnitInertiaSphere (Fin 4)) : jacobiCoordinates p.val ∈ sphere (0 : E) 1 := by
  have h := (jacobiShape_inertia (jacobiCoordinates p.val)).symm
  rw [jacobiShape_jacobiCoordinates p.val p.property.1 p.property.2.1, p.property.2.2] at h
  change dist (jacobiCoordinates p.val) 0 = 1
  rw [dist_zero_right]
  nlinarith only [h, norm_nonneg (jacobiCoordinates p.val)]

/-- Hadamard coordinates identify the centered unit-inertia sphere of
four planar bodies with the unit sphere in six real dimensions. -/
noncomputable def centeredUnitSphereHomeomorph : sphere (0 : E) 1 ≃ₜ centeredUnitInertiaSphere (Fin 4) where
  toFun z := ⟨jacobiShape z.val, jacobiShape_mem z⟩
  invFun p := ⟨jacobiCoordinates p.val, jacobiCoordinates_mem p⟩
  left_inv z := Subtype.ext (jacobiCoordinates_jacobiShape z.val)
  right_inv p := Subtype.ext (jacobiShape_jacobiCoordinates p.val p.property.1 p.property.2.1)
  continuous_toFun := (continuous_jacobiShape.comp continuous_subtype_val).subtype_mk jacobiShape_mem
  continuous_invFun := (continuous_jacobiCoordinates.comp continuous_subtype_val).subtype_mk jacobiCoordinates_mem

private noncomputable def shapeQuarterTurn (z : E) : E := (EuclideanSpace.equiv (Fin 6) ℝ).symm
  ![-z 3, -z 4, -z 5, z 0, z 1, z 2]

/-- The plane in which a unit-inertia shape rotates, expressed in the
six-dimensional coordinates of the centered shape sphere. -/
noncomputable def shapeRotationPlane (z : E) : Submodule ℝ E := Submodule.span ℝ {z, shapeQuarterTurn z}

theorem shapeRotationPlane_finrank_le (z : E) : Module.finrank ℝ (shapeRotationPlane z) ≤ 2 := by
  classical
  have h := finrank_span_finset_le_card (R := ℝ) ({z, shapeQuarterTurn z} : Finset E)
  have hCard : ({z, shapeQuarterTurn z} : Finset E).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have h' := h.trans hCard
  have hCoe : (({z, shapeQuarterTurn z} : Finset E) : Set E) = {z, shapeQuarterTurn z} := by simp
  rw [hCoe] at h'
  exact h'

private theorem coordinateRotate_norm_sq (z : E) (c s : ℝ) :
    ‖c • z + s • shapeQuarterTurn z‖ ^ 2 = (c ^ 2 + s ^ 2) * ‖z‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hSum (p : E) : (∑ i : Fin 6, p i ^ 2) = p 0 ^ 2 + (p 1 ^ 2 + (p 2 ^ 2 +
      (p 3 ^ 2 + (p 4 ^ 2 + p 5 ^ 2)))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  rw [hSum, hSum]
  change (c * z 0 + s * -z 3) ^ 2 + ((c * z 1 + s * -z 4) ^ 2 + ((c * z 2 + s * -z 5) ^ 2 +
    ((c * z 3 + s * z 0) ^ 2 + ((c * z 4 + s * z 1) ^ 2 + (c * z 5 + s * z 2) ^ 2)))) = _
  ring

private theorem jacobiShape_rotate (z : E) (c s : ℝ) :
    jacobiShape (c • z + s • shapeQuarterTurn z) =
    ((fun i => c * (jacobiShape z).1 i - s * (jacobiShape z).2 i),
      (fun i => s * (jacobiShape z).1 i + c * (jacobiShape z).2 i)) := by
  apply Prod.ext <;> funext i
  · change hadamardCoordinate (c * z 0 + s * -z 3) (c * z 1 + s * -z 4) (c * z 2 + s * -z 5) i = _
    dsimp only [jacobiShape, hadamardCoordinate]
    ring
  · change hadamardCoordinate (c * z 3 + s * z 0) (c * z 4 + s * z 1) (c * z 5 + s * z 2) i = _
    dsimp only [jacobiShape, hadamardCoordinate]
    ring

/-- The intersection of a rotation plane with the unit sphere is exactly
the common planar rotations of its initial shape. -/
theorem mem_shapeRotationPlane_iff (z w : sphere (0 : E) 1) :
    w.val ∈ shapeRotationPlane z.val ↔ ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      (centeredUnitSphereHomeomorph w).val =
      ((fun i => c * (centeredUnitSphereHomeomorph z).val.1 i - s * (centeredUnitSphereHomeomorph z).val.2 i),
        (fun i => s * (centeredUnitSphereHomeomorph z).val.1 i + c * (centeredUnitSphereHomeomorph z).val.2 i)) := by
  constructor
  · intro hw
    obtain ⟨c, s, he⟩ := Submodule.mem_span_pair.mp hw
    have h := coordinateRotate_norm_sq z.val c s
    rw [he, norm_eq_of_mem_sphere w, norm_eq_of_mem_sphere z, one_pow, mul_one] at h
    refine ⟨c, s, h.symm, ?_⟩
    change jacobiShape w.val = _
    exact (congrArg jacobiShape he.symm).trans (jacobiShape_rotate z.val c s)
  · rintro ⟨c, s, hcs, hw⟩
    have h := coordinateRotate_norm_sq z.val c s
    rw [hcs, norm_eq_of_mem_sphere z, one_pow, one_mul] at h
    let t : sphere (0 : E) 1 := ⟨c • z.val + s • shapeQuarterTurn z.val, by
      rw [mem_sphere_zero_iff_norm]
      nlinarith only [h, norm_nonneg (c • z.val + s • shapeQuarterTurn z.val)]⟩
    have hEq : centeredUnitSphereHomeomorph t = centeredUnitSphereHomeomorph w :=
      Subtype.ext ((jacobiShape_rotate z.val c s).trans hw.symm)
    have hTw : t = w := centeredUnitSphereHomeomorph.injective hEq
    exact Submodule.mem_span_pair.mpr ⟨c, s, congrArg Subtype.val hTw⟩

instance : LocallyConnectedSpace (centeredUnitInertiaSphere (Fin 4)) := by
  letI : LocallyConnectedSpace (sphere (0 : E) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 5)) (sphere (0 : E) 1)
  exact centeredUnitSphereHomeomorph.symm.locallyConnectedSpace

private def collisionPair (i j : Fin 4) : Set (centeredUnitInertiaSphere (Fin 4)) :=
  {p | (p.val.1 i, p.val.2 i) = (p.val.1 j, p.val.2 j)}

private theorem jacobiShape_collision01 (z : E) :
    ((jacobiShape z).1 0, (jacobiShape z).2 0) = ((jacobiShape z).1 1, (jacobiShape z).2 1) ↔
      z 1 + z 2 = 0 ∧ z 4 + z 5 = 0 := by
  simp only [Prod.mk.injEq, jacobiShape, had0, had1]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨by linarith only [hx], by linarith only [hy]⟩
  · rintro ⟨hx, hy⟩
    exact ⟨by linarith only [hx], by linarith only [hy]⟩

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private noncomputable def collision01Embedding (z : E4) : E := (EuclideanSpace.equiv (Fin 6) ℝ).symm
  ![z 0, z 1 / Real.sqrt 2, -(z 1 / Real.sqrt 2), z 2, z 3 / Real.sqrt 2, -(z 3 / Real.sqrt 2)]

private theorem collision01Embedding_norm (z : E4) : ‖collision01Embedding z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hSum (p : E) : (∑ i : Fin 6, p i ^ 2) = p 0 ^ 2 + (p 1 ^ 2 + (p 2 ^ 2 +
      (p 3 ^ 2 + (p 4 ^ 2 + p 5 ^ 2)))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  rw [hSum, Fin.sum_univ_four]
  change z 0 ^ 2 + ((z 1 / Real.sqrt 2) ^ 2 + ((-(z 1 / Real.sqrt 2)) ^ 2 +
    (z 2 ^ 2 + ((z 3 / Real.sqrt 2) ^ 2 + (-(z 3 / Real.sqrt 2)) ^ 2)))) = _
  simp only [neg_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem continuous_collision01Embedding : Continuous collision01Embedding := by
  refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.comp (continuous_pi ?_)
  intro i
  have h (j : Fin 4) : Continuous (fun z : E4 => z j) := (EuclideanSpace.proj j).continuous
  fin_cases i <;>
    first
    | exact h 0
    | exact (h 1).div_const _
    | exact ((h 1).div_const _).neg
    | exact h 2
    | exact (h 3).div_const _
    | exact ((h 3).div_const _).neg

private theorem collision01Embedding_surj (z : E) (h₁ : z 1 + z 2 = 0) (h₂ : z 4 + z 5 = 0) :
    ∃ w : E4, collision01Embedding w = z := by
  let r := Real.sqrt 2
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let w : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm ![z 0, z 1 * r, z 3, z 4 * r]
  refine ⟨w, ?_⟩
  apply (EuclideanSpace.equiv (Fin 6) ℝ).injective
  rw [collision01Embedding, ContinuousLinearEquiv.apply_symm_apply]
  funext i
  fin_cases i
  all_goals
    first
    | change z 0 = z 0
    | change z 1 * r / r = z 1
    | change -(z 1 * r / r) = z 2
    | change z 3 = z 3
    | change z 4 * r / r = z 4
    | change -(z 4 * r / r) = z 5
    simp only [mul_div_cancel_right₀ _ hr] <;> linarith only [h₁, h₂]

private theorem isPathConnected_collision01 : IsPathConnected (collisionPair 0 1) := by
  let V := sphere (0 : E4) 1
  let f (z : V) : centeredUnitInertiaSphere (Fin 4) := centeredUnitSphereHomeomorph
    ⟨collision01Embedding z.val, by
      change dist (collision01Embedding z.val) 0 = 1
      rw [dist_zero_right, collision01Embedding_norm, norm_eq_of_mem_sphere z]⟩
  have hF : Continuous f := centeredUnitSphereHomeomorph.continuous.comp
    ((continuous_collision01Embedding.comp continuous_subtype_val).subtype_mk _)
  have hRank : 1 < Module.rank ℝ E4 := by
    rw [← Module.finrank_eq_rank]
    norm_num [E4]
  have hSphere := isPathConnected_sphere hRank (0 : E4) (by norm_num : (0 : ℝ) ≤ 1)
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp hSphere
  have hConn : IsPathConnected (range f) := isPathConnected_range hF
  have hRange : range f = collisionPair 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      apply (jacobiShape_collision01 (collision01Embedding z.val)).mpr
      change z.val 1 / Real.sqrt 2 + -(z.val 1 / Real.sqrt 2) = 0 ∧
        z.val 3 / Real.sqrt 2 + -(z.val 3 / Real.sqrt 2) = 0
      simp only [add_neg_cancel, and_self]
    · intro p hp
      let z := centeredUnitSphereHomeomorph.symm p
      have he : centeredUnitSphereHomeomorph z = p := centeredUnitSphereHomeomorph.apply_symm_apply p
      have hp' : centeredUnitSphereHomeomorph z ∈ collisionPair 0 1 := he.symm ▸ hp
      obtain ⟨h₁, h₂⟩ := (jacobiShape_collision01 z.val).mp hp'
      obtain ⟨w, hw⟩ := collision01Embedding_surj z.val h₁ h₂
      have hwSphere : w ∈ V := by
        change dist w 0 = 1
        rw [dist_zero_right, ← collision01Embedding_norm, hw, norm_eq_of_mem_sphere z]
      refine ⟨⟨w, hwSphere⟩, ?_⟩
      have hEq : (⟨collision01Embedding w, by
          change dist (collision01Embedding w) 0 = 1
          rw [dist_zero_right, hw, norm_eq_of_mem_sphere z]⟩ : sphere (0 : E) 1) = z := Subtype.ext hw
      exact (congrArg centeredUnitSphereHomeomorph hEq).trans he
  exact hRange ▸ hConn

def relabelUnitSphere (e : Equiv.Perm (Fin 4)) (p : centeredUnitInertiaSphere (Fin 4)) :
    centeredUnitInertiaSphere (Fin 4) := by
  refine ⟨(p.val.1 ∘ e, p.val.2 ∘ e), ?_, ?_, ?_⟩
  · exact (Equiv.sum_comp e p.val.1).trans p.property.1
  · exact (Equiv.sum_comp e p.val.2).trans p.property.2.1
  · exact (Equiv.sum_comp e (fun i => (p.val.1 i) ^ 2 + (p.val.2 i) ^ 2)).trans p.property.2.2

theorem continuous_relabelUnitSphere (e : Equiv.Perm (Fin 4)) : Continuous (relabelUnitSphere e) := by
  have hp : Continuous (fun p : centeredUnitInertiaSphere (Fin 4) => p.val) := continuous_subtype_val
  unfold relabelUnitSphere
  apply Continuous.subtype_mk
  refine Continuous.prodMk (continuous_pi (fun i => ?_)) (continuous_pi (fun i => ?_))
  · exact (continuous_apply (e i)).comp (continuous_fst.comp hp)
  · exact (continuous_apply (e i)).comp (continuous_snd.comp hp)

private theorem isPathConnected_collisionPair (i j : Fin 4) (hij : i ≠ j) : IsPathConnected (collisionPair i j) := by
  let u := Equiv.swap i 0
  have hui : u i = 0 := Equiv.swap_apply_left _ _
  have huj : u j ≠ 0 := fun h => hij (u.injective (hui.trans h.symm))
  let v := Equiv.swap (u j) 1
  let e := u.trans v
  have he₀ : e i = 0 := by
    change v (u i) = 0
    rw [hui]
    exact Equiv.swap_apply_of_ne_of_ne huj.symm (by decide)
  have he₁ : e j = 1 := Equiv.swap_apply_left _ _
  have hImage : relabelUnitSphere e '' collisionPair 0 1 = collisionPair i j := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      change (p.val.1 (e i), p.val.2 (e i)) = (p.val.1 (e j), p.val.2 (e j))
      rwa [he₀, he₁]
    · intro p hp
      have h₀ : e.symm 0 = i := (congrArg e.symm he₀).symm.trans (e.symm_apply_apply i)
      have h₁ : e.symm 1 = j := (congrArg e.symm he₁).symm.trans (e.symm_apply_apply j)
      have hRel : relabelUnitSphere e.symm p ∈ collisionPair 0 1 := by
        change (p.val.1 (e.symm 0), p.val.2 (e.symm 0)) = (p.val.1 (e.symm 1), p.val.2 (e.symm 1))
        rwa [h₀, h₁]
      refine ⟨relabelUnitSphere e.symm p, hRel, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> funext k <;> simp only [relabelUnitSphere, Function.comp_apply, Equiv.symm_apply_apply]
  exact hImage ▸ isPathConnected_collision01.image' (continuous_relabelUnitSphere e).continuousOn

private theorem collisionPair_inter_nonempty (i j k l : Fin 4) : (collisionPair i j ∩ collisionPair k l).Nonempty := by
  classical
  have hBool : ∀ i j k l : Fin 4, ∃ f : Fin 4 → Bool,
      f i = f j ∧ f k = f l ∧ ∃ a b, f a ≠ f b := by decide +kernel
  obtain ⟨f, hij, hkl, a, b, hab⟩ := hBool i j k l
  let A (i : Fin 4) : ℝ := if f i then 1 else 0
  let X (i : Fin 4) := A i - (∑ j, A j) / 4
  have hX : (∑ i, X i) = 0 := by
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  have habA : A a ≠ A b := by
    dsimp only [A]
    cases ha : f a <;> cases hb : f b <;> simp_all
  have habX : X a ≠ X b := by
    intro h
    apply habA
    dsimp only [X] at h
    linarith only [h]
  have hPos : 0 < inertia X 0 := by
    by_contra! he
    have hZ (i : Fin 4) : X i = 0 := by
      have hi : X i ^ 2 ≤ inertia X 0 := by
        simp only [inertia, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
        exact Finset.single_le_sum (f := fun i => X i ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
      exact pow_eq_zero (le_antisymm (hi.trans he) (sq_nonneg _))
    exact habX ((hZ a).trans (hZ b).symm)
  let s := (Real.sqrt (inertia X 0))⁻¹
  let x (i : Fin 4) := s * X i
  have hs : (x, 0) ∈ centeredUnitInertiaSphere (Fin 4) := by
    refine ⟨by simp only [x, ← Finset.mul_sum, hX, mul_zero], by simp, ?_⟩
    have hScale : inertia x 0 = s ^ 2 * inertia X 0 := by
      simpa only [x, Pi.zero_apply, mul_zero] using inertia_coordinate_scale X 0 s
    change inertia x 0 = 1
    rw [hScale, show s ^ 2 = (inertia X 0)⁻¹ by dsimp only [s]; rw [inv_pow, Real.sq_sqrt hPos.le],
      inv_mul_cancel₀ hPos.ne']
  have hA₁ : A i = A j := by simp only [A, hij]
  have hA₂ : A k = A l := by simp only [A, hkl]
  exact ⟨⟨(x, 0), hs⟩, Prod.ext (by simp only [x, X, hA₁]) rfl, Prod.ext (by simp only [x, X, hA₂]) rfl⟩

/-- The collision set on the centered four-body unit sphere is preconnected. -/
theorem isPreconnected_centeredUnitCollisionSet : IsPreconnected centeredUnitCollisionSet := by
  let I := {ij : Fin 4 × Fin 4 // ij.1 ≠ ij.2}
  let C (ij : I) := collisionPair ij.val.1 ij.val.2
  let i₀ : I := ⟨(0, 1), by decide⟩
  have hC (ij : I) : IsPreconnected (C ij) := (isPathConnected_collisionPair _ _ ij.property).isConnected.isPreconnected
  have hInter (i j : I) : (C i ∩ C j).Nonempty := collisionPair_inter_nonempty _ _ _ _
  have hUnion : IsPreconnected (⋃ i : I, C i₀ ∪ C i) := by
    obtain ⟨p, hp, _⟩ := hInter i₀ i₀
    apply isPreconnected_iUnion ⟨p, mem_iInter.mpr (fun _ => Or.inl hp)⟩
    intro i
    exact IsPreconnected.union' (hInter i₀ i) (hC i₀) (hC i)
  have hEq : centeredUnitCollisionSet = ⋃ i : I, C i₀ ∪ C i := by
    ext p
    simp only [centeredUnitCollisionSet, mem_setOf_eq, mem_iUnion]
    push_neg
    constructor
    · rintro ⟨i, j, hij, he⟩
      exact ⟨⟨(i, j), hij⟩, Or.inr he⟩
    · rintro ⟨i, hp | hp⟩
      · exact ⟨0, 1, by decide, hp⟩
      · exact ⟨i.val.1, i.val.2, i.property, hp⟩
  exact hEq.symm ▸ hUnion

theorem centeredUnitCollisionSet_nonempty : centeredUnitCollisionSet.Nonempty := by
  obtain ⟨p, hp, _⟩ := isPathConnected_collision01
  refine ⟨p, fun h => ?_⟩
  exact h 0 1 (by decide) hp

/-- Every strict four-body potential superlevel with its collisions
adjoined is preconnected on the centered unit-inertia sphere. -/
theorem strictPotentialSuperlevel_with_collisions_isPreconnected_on_sphere (U : ℝ) (hU : 0 < U) :
    IsPreconnected {p : centeredUnitInertiaSphere (Fin 4) | extendedInversePotential p.val < U⁻¹} :=
  strictPotentialSuperlevel_with_collisions_isPreconnected U hU isPreconnected_centeredUnitCollisionSet

/-- The weak potential superlevel with collisions adjoined is the closure
of the strict superlevel on the centered unit-inertia sphere. -/
theorem closure_strictPotentialSuperlevel_with_collisions (U : ℝ) (hU : 0 < U) :
    closure {p : centeredUnitInertiaSphere (Fin 4) | extendedInversePotential p.val < U⁻¹} =
      {p : centeredUnitInertiaSphere (Fin 4) | extendedInversePotential p.val ≤ U⁻¹} := by
  classical
  let S := centeredUnitInertiaSphere (Fin 4)
  let f (p : S) := -(extendedInversePotential p.val)
  have hF : Continuous f := (continuous_extendedInversePotential.comp continuous_subtype_val).neg
  have h := closure_strictSuperlevel_eq f hF (-U⁻¹) ?_
  · simpa only [f, neg_lt_neg_iff, neg_le_neg_iff] using h
  · intro p hp hm
    have hpU : extendedInversePotential p.val = U⁻¹ := neg_injective hp
    have hpD : ∀ i j, i ≠ j → (p.val.1 i, p.val.2 i) ≠ (p.val.1 j, p.val.2 j) := by
      by_contra h
      rw [extendedInversePotential, if_neg h] at hpU
      exact (inv_pos.mpr hU).ne' hpU.symm
    exact centeredUnit_inversePotential_no_localMin p hpD (by simpa only [f, neg_neg] using hm.neg)

end SaariVerification
