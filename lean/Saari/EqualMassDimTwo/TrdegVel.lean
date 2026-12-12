import Saari.EqualMassDimTwo.TrdegSpec
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Equal-Mass (`no_dim_two`): velocities are algebraic over the shape field

For a `DimTwoSurfaceModel` `M`, assuming line-potential rigidity (`LinePotentialRigid`, proved in
`Saari.EqualMassDimTwo.TrdegAlg`), every velocity coordinate `x j` (`5 ≤ j < 11`) is algebraic over the
shape field `ℂ(x_k : k shape index)`: `velocity_isAlgebraic_of_linePotentialRigid`.

Proof by contradiction. If `x j` is transcendental over the shape field:
* `exists_valuationSubring_of_transcendental`: a valuation ring `A ⊇ ℂ[shape]` of `M.L` centred at a
  real trajectory point of the shape coordinates, at which `x j` has a pole;
* normalise by the velocity `x m` of largest valuation, `π = (x m)⁻¹ ∈ 𝔪_A`; the rescaled
  derivation `π • D` preserves `Bsub M π = ℂ[shape, π • velocities, π]` (`Bsub_le_stableSub`);
* `rescaled_velocity_residue_eq_zero`: the Taylor map of `π • D` at the residue point kills `π`,
  turning the flow into a reparametrised free motion with constant potential; rigidity forces all
  rescaled velocities to vanish at the residue point, contradicting `π • x m = 1`.

Also exported: the frame identities `D_fP1`, `D_fP2`, `D_fV1`, `D_fV2`, `Z_eq_frame`.
TeX: `saari_equal_mass.tex` Section `sec:generic-shape-exclusion`.
-/

open scoped BigOperators
open Finset

namespace Saari.EqualMass

namespace DimTwoTrdeg

open DimTwoDivisor

/-! ## Rotating-frame identities in the function field -/

section Frame

variable (M : DimTwoSurfaceModel)

instance instDecidablePredShapeIdx : DecidablePred shapeIdx := fun k => by unfold shapeIdx; infer_instance

/-- Frame positions, first component. -/
noncomputable def fP1 : Fin 4 → M.L := ![M.x 0, M.x 1, M.x 3, 0]
/-- Frame positions, second component. -/
noncomputable def fP2 : Fin 4 → M.L := ![0, M.x 2, M.x 4, 0]
/-- Frame velocities, first component. -/
noncomputable def fV1 : Fin 4 → M.L := ![M.x 5, M.x 7, M.x 9, 0]
/-- Frame velocities, second component. -/
noncomputable def fV2 : Fin 4 → M.L := ![M.x 6, M.x 8, M.x 10, 0]
/-- Frame angular velocity. -/
noncomputable def fOm : M.L := M.x 13 * M.x 6
/-- Newtonian accelerations (polynomials in the shape coordinates). -/
noncomputable def fAcc1 (i : Fin 4) : M.L :=
  ∑ j ∈ univ.erase i, M.x (jetRecipIdx i j) ^ 3 * (fP1 M j - fP1 M i)
/-- Newtonian accelerations, second component. -/
noncomputable def fAcc2 (i : Fin 4) : M.L :=
  ∑ j ∈ univ.erase i, M.x (jetRecipIdx i j) ^ 3 * (fP2 M j - fP2 M i)

lemma aeval_jetPos1 (i : Fin 4) :
    MvPolynomial.aeval M.x (MvPolynomial.map (algebraMap ℝ ℂ) (jetPos1 i)) = fP1 M i := by
  fin_cases i <;> simp [jetPos1, fP1]

lemma aeval_jetPos2 (i : Fin 4) :
    MvPolynomial.aeval M.x (MvPolynomial.map (algebraMap ℝ ℂ) (jetPos2 i)) = fP2 M i := by
  fin_cases i <;> simp [jetPos2, fP2]

lemma aeval_jetAccel1 (i : Fin 4) :
    MvPolynomial.aeval M.x (MvPolynomial.map (algebraMap ℝ ℂ) (jetAccel1 i)) = fAcc1 M i := by
  unfold jetAccel1 fAcc1 jetRecip
  simp only [map_sum, map_mul, map_pow, map_sub, MvPolynomial.map_X, MvPolynomial.aeval_X,
    aeval_jetPos1]

lemma aeval_jetAccel2 (i : Fin 4) :
    MvPolynomial.aeval M.x (MvPolynomial.map (algebraMap ℝ ℂ) (jetAccel2 i)) = fAcc2 M i := by
  unfold jetAccel2 fAcc2 jetRecip
  simp only [map_sum, map_mul, map_pow, map_sub, MvPolynomial.map_X, MvPolynomial.aeval_X,
    aeval_jetPos2]

/-- `D P₁ = V₁ + ω P₂`. -/
lemma D_fP1 (i : Fin 4) : M.D (fP1 M i) = fV1 M i + fOm M * fP2 M i := by
  fin_cases i
  · have h := M.hODE 0
    unfold jetFlow17C jetFlow17 at h
    simpa [fP1, fV1, fP2] using h
  · have h := M.hODE 1
    unfold jetFlow17C jetFlow17 jetOmega at h
    simpa [fP1, fV1, fP2, fOm] using h
  · have h := M.hODE 3
    unfold jetFlow17C jetFlow17 jetOmega at h
    simpa [fP1, fV1, fP2, fOm] using h
  · simp [fP1, fV1, fP2]

/-- `D P₂ = V₂ - ω P₁`. -/
lemma D_fP2 (i : Fin 4) : M.D (fP2 M i) = fV2 M i - fOm M * fP1 M i := by
  fin_cases i
  · have h := M.hx0_r13
    simp only [fP1, fV2, fP2, fOm, Fin.zero_eta, Matrix.cons_val_zero, map_zero]
    linear_combination (M.x 6) * h
  · have h := M.hODE 2
    unfold jetFlow17C jetFlow17 jetOmega at h
    simpa [fP1, fV2, fP2, fOm] using h
  · have h := M.hODE 4
    unfold jetFlow17C jetFlow17 jetOmega at h
    simpa [fP1, fV2, fP2, fOm] using h
  · simp [fP1, fV2, fP2]

/-- `D V₁ = (A₁ - A₁(3)) + ω V₂`. -/
lemma D_fV1 (i : Fin 4) :
    M.D (fV1 M i) = fAcc1 M i - fAcc1 M 3 + fOm M * fV2 M i := by
  fin_cases i
  · have h := M.hODE 5
    unfold jetFlow17C jetFlow17 jetOmega at h
    simpa [fV1, fV2, fOm, aeval_jetAccel1] using h
  · have h := M.hODE 7
    unfold jetFlow17C jetFlow17 jetOmega at h
    simpa [fV1, fV2, fOm, aeval_jetAccel1] using h
  · have h := M.hODE 9
    unfold jetFlow17C jetFlow17 jetOmega at h
    simpa [fV1, fV2, fOm, aeval_jetAccel1] using h
  · simp [fV1, fV2]

/-- `D V₂ = (A₂ - A₂(3)) - ω V₁`. -/
lemma D_fV2 (i : Fin 4) :
    M.D (fV2 M i) = fAcc2 M i - fAcc2 M 3 - fOm M * fV1 M i := by
  fin_cases i
  · have h := M.hODE 6
    unfold jetFlow17C jetFlow17 jetOmega at h
    simpa [fV1, fV2, fOm, aeval_jetAccel2] using h
  · have h := M.hODE 8
    unfold jetFlow17C jetFlow17 jetOmega at h
    simpa [fV1, fV2, fOm, aeval_jetAccel2] using h
  · have h := M.hODE 10
    unfold jetFlow17C jetFlow17 jetOmega at h
    simpa [fV1, fV2, fOm, aeval_jetAccel2] using h
  · simp [fV1, fV2]

/-- The squared distance of an edge in frame coordinates. -/
lemma Z_eq_frame (e : Fin 6) : M.Z e =
    (fP1 M (sqDistPair e).2 - fP1 M (sqDistPair e).1) *
        (fP1 M (sqDistPair e).2 - fP1 M (sqDistPair e).1) +
      (fP2 M (sqDistPair e).2 - fP2 M (sqDistPair e).1) *
        (fP2 M (sqDistPair e).2 - fP2 M (sqDistPair e).1) := by
  rw [M.hZ_def]
  unfold jetSqDistC jetPos1C jetPos2C
  simp only [map_add, map_pow, map_sub, aeval_jetPos1, aeval_jetPos2]
  ring

lemma vel_cases {k : Fin 17} (hk : ¬ shapeIdx k) :
    ∃ i : Fin 4, M.x k = fV1 M i ∨ M.x k = fV2 M i := by
  fin_cases k <;> first
    | exact absurd (by unfold shapeIdx; decide) hk
    | exact ⟨0, Or.inl rfl⟩ | exact ⟨0, Or.inr rfl⟩ | exact ⟨1, Or.inl rfl⟩
    | exact ⟨1, Or.inr rfl⟩ | exact ⟨2, Or.inl rfl⟩ | exact ⟨2, Or.inr rfl⟩

lemma shape_cases {k : Fin 17} (hk : shapeIdx k) :
    (∃ i : Fin 4, M.x k = fP1 M i ∨ M.x k = fP2 M i) ∨ ∃ e : Fin 6, k = jetEdgeRecipIdx e := by
  fin_cases k <;> first
    | exact absurd hk (by unfold shapeIdx; decide)
    | exact Or.inl ⟨0, Or.inl rfl⟩ | exact Or.inl ⟨1, Or.inl rfl⟩ | exact Or.inl ⟨1, Or.inr rfl⟩
    | exact Or.inl ⟨2, Or.inl rfl⟩ | exact Or.inl ⟨2, Or.inr rfl⟩
    | exact Or.inr ⟨0, rfl⟩ | exact Or.inr ⟨1, rfl⟩ | exact Or.inr ⟨2, rfl⟩
    | exact Or.inr ⟨3, rfl⟩ | exact Or.inr ⟨4, rfl⟩ | exact Or.inr ⟨5, rfl⟩

lemma shapeIdx_jetRecipIdx (i j : Fin 4) : shapeIdx (jetRecipIdx i j) := by
  fin_cases i <;> fin_cases j <;> (unfold shapeIdx; decide)

lemma shapeIdx_jetEdgeRecipIdx (e : Fin 6) : shapeIdx (jetEdgeRecipIdx e) :=
  shapeIdx_jetRecipIdx _ _

end Frame

/-! ## The rescaled coordinate algebra and its derivation -/

section Rescaled

variable (M : DimTwoSurfaceModel) (π : M.L)

/-- Rescaled coordinates: shape coordinates unchanged, velocities multiplied by `π`. -/
noncomputable def scaled (k : Fin 17) : M.L := if shapeIdx k then M.x k else M.x k * π

/-- The `ℂ`-algebra generated by the rescaled coordinates and `π`. -/
noncomputable def Bsub : Subalgebra ℂ M.L := Algebra.adjoin ℂ (Set.range (scaled M π) ∪ {π})

lemma x_mem {k : Fin 17} (hk : shapeIdx k) : M.x k ∈ Bsub M π :=
  Algebra.subset_adjoin (Or.inl ⟨k, by simp [scaled, hk]⟩)

lemma xπ_mem {k : Fin 17} (hk : ¬ shapeIdx k) : M.x k * π ∈ Bsub M π :=
  Algebra.subset_adjoin (Or.inl ⟨k, by simp [scaled, hk]⟩)

lemma π_mem : π ∈ Bsub M π := Algebra.subset_adjoin (Or.inr rfl)

lemma fP1_mem (i : Fin 4) : fP1 M i ∈ Bsub M π := by
  fin_cases i
  · exact x_mem M π (k := 0) (by unfold shapeIdx; decide)
  · exact x_mem M π (k := 1) (by unfold shapeIdx; decide)
  · exact x_mem M π (k := 3) (by unfold shapeIdx; decide)
  · exact zero_mem _

lemma fP2_mem (i : Fin 4) : fP2 M i ∈ Bsub M π := by
  fin_cases i
  · exact zero_mem _
  · exact x_mem M π (k := 2) (by unfold shapeIdx; decide)
  · exact x_mem M π (k := 4) (by unfold shapeIdx; decide)
  · exact zero_mem _

lemma fU1_mem (i : Fin 4) : fV1 M i * π ∈ Bsub M π := by
  fin_cases i
  · exact xπ_mem M π (k := 5) (by unfold shapeIdx; decide)
  · exact xπ_mem M π (k := 7) (by unfold shapeIdx; decide)
  · exact xπ_mem M π (k := 9) (by unfold shapeIdx; decide)
  · simp [fV1]

lemma fU2_mem (i : Fin 4) : fV2 M i * π ∈ Bsub M π := by
  fin_cases i
  · exact xπ_mem M π (k := 6) (by unfold shapeIdx; decide)
  · exact xπ_mem M π (k := 8) (by unfold shapeIdx; decide)
  · exact xπ_mem M π (k := 10) (by unfold shapeIdx; decide)
  · simp [fV2]

lemma fW_mem : fOm M * π ∈ Bsub M π := by
  have h : fOm M * π = M.x 13 * (M.x 6 * π) := by unfold fOm; ring
  rw [h]
  exact mul_mem (x_mem M π (by unfold shapeIdx; decide)) (xπ_mem M π (by unfold shapeIdx; decide))

lemma fAcc1_mem (i : Fin 4) : fAcc1 M i ∈ Bsub M π :=
  sum_mem fun j _ => mul_mem (pow_mem (x_mem M π (shapeIdx_jetRecipIdx i j)) 3)
    (sub_mem (fP1_mem M π j) (fP1_mem M π i))

lemma fAcc2_mem (i : Fin 4) : fAcc2 M i ∈ Bsub M π :=
  sum_mem fun j _ => mul_mem (pow_mem (x_mem M π (shapeIdx_jetRecipIdx i j)) 3)
    (sub_mem (fP2_mem M π j) (fP2_mem M π i))

/-- The part of `Bsub` mapped into `Bsub` by `π • D`. -/
noncomputable def stableSub : Subalgebra ℂ M.L where
  carrier := {f | f ∈ Bsub M π ∧ π * M.D f ∈ Bsub M π}
  mul_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨mul_mem hf hg, ?_⟩
    have h : π * M.D (f * g) = f * (π * M.D g) + g * (π * M.D f) := by
      rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring
    rw [h]
    exact add_mem (mul_mem hf hg') (mul_mem hg hf')
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨add_mem hf hg, ?_⟩
    rw [map_add, mul_add]
    exact add_mem hf' hg'
  zero_mem' := ⟨zero_mem _, by simp⟩
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, by simp⟩

lemma mem_stableSub {f : M.L} :
    f ∈ stableSub M π ↔ f ∈ Bsub M π ∧ π * M.D f ∈ Bsub M π := Iff.rfl

lemma fP1_stable (i : Fin 4) : fP1 M i ∈ stableSub M π := by
  refine ⟨fP1_mem M π i, ?_⟩
  have h : π * M.D (fP1 M i) = fV1 M i * π + fOm M * π * fP2 M i := by rw [D_fP1]; ring
  rw [h]
  exact add_mem (fU1_mem M π i) (mul_mem (fW_mem M π) (fP2_mem M π i))

lemma fP2_stable (i : Fin 4) : fP2 M i ∈ stableSub M π := by
  refine ⟨fP2_mem M π i, ?_⟩
  have h : π * M.D (fP2 M i) = fV2 M i * π - fOm M * π * fP1 M i := by rw [D_fP2]; ring
  rw [h]
  exact sub_mem (fU2_mem M π i) (mul_mem (fW_mem M π) (fP1_mem M π i))

lemma sq_D_vel_mem {k : Fin 17} (hk : ¬ shapeIdx k) : π * π * M.D (M.x k) ∈ Bsub M π := by
  obtain ⟨i, h | h⟩ := vel_cases M hk
  · have h' : π * π * M.D (M.x k) =
        π * π * (fAcc1 M i - fAcc1 M 3) + fOm M * π * (fV2 M i * π) := by
      rw [h, D_fV1]; ring
    rw [h']
    exact add_mem (mul_mem (mul_mem (π_mem M π) (π_mem M π))
      (sub_mem (fAcc1_mem M π i) (fAcc1_mem M π 3))) (mul_mem (fW_mem M π) (fU2_mem M π i))
  · have h' : π * π * M.D (M.x k) =
        π * π * (fAcc2 M i - fAcc2 M 3) - fOm M * π * (fV1 M i * π) := by
      rw [h, D_fV2]; ring
    rw [h']
    exact sub_mem (mul_mem (mul_mem (π_mem M π) (π_mem M π))
      (sub_mem (fAcc2_mem M π i) (fAcc2_mem M π 3))) (mul_mem (fW_mem M π) (fU1_mem M π i))

variable {M π}

lemma D_π_eq {m : Fin 17} (hπm : π * M.x m = 1) : M.D π = -(π * π * M.D (M.x m)) := by
  have h := congrArg M.D hπm
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h
  simp only [smul_eq_mul] at h
  linear_combination π * h - M.D π * hπm

lemma D_π_mem {m : Fin 17} (hm : ¬ shapeIdx m) (hπm : π * M.x m = 1) : M.D π ∈ Bsub M π := by
  rw [D_π_eq hπm]
  exact neg_mem (sq_D_vel_mem M π hm)

/-- **`π • D` preserves the rescaled coordinate algebra.** -/
theorem Bsub_le_stableSub {m : Fin 17} (hm : ¬ shapeIdx m) (hπm : π * M.x m = 1) :
    Bsub M π ≤ stableSub M π := by
  have hμ := D_π_mem hm hπm
  have hπs : π ∈ stableSub M π := ⟨π_mem M π, mul_mem (π_mem M π) hμ⟩
  refine Algebra.adjoin_le ?_
  rintro _ (⟨k, rfl⟩ | rfl)
  swap
  · exact hπs
  by_cases hk : shapeIdx k
  · have hsk : scaled M π k = M.x k := by simp [scaled, hk]
    rw [hsk]
    rcases shape_cases M hk with ⟨i, h | h⟩ | ⟨e, rfl⟩
    · rw [h]; exact fP1_stable M π i
    · rw [h]; exact fP2_stable M π i
    · refine ⟨x_mem M π hk, ?_⟩
      set r := M.x (jetEdgeRecipIdx e) with hr
      have hZs : M.Z e ∈ stableSub M π := by
        rw [Z_eq_frame]
        exact add_mem
          (mul_mem (sub_mem (fP1_stable M π _) (fP1_stable M π _))
            (sub_mem (fP1_stable M π _) (fP1_stable M π _)))
          (mul_mem (sub_mem (fP2_stable M π _) (fP2_stable M π _))
            (sub_mem (fP2_stable M π _) (fP2_stable M π _)))
      have hZr : M.Z e * (r * r) = 1 := by
        have := M.hZr_inv e
        rwa [M.hr_def, pow_two] at this
      have h := congrArg M.D hZr
      rw [Derivation.leibniz, Derivation.leibniz, Derivation.map_one_eq_zero] at h
      simp only [smul_eq_mul] at h
      have h2 : (2 : M.L)⁻¹ ∈ Bsub M π := by
        have := (Bsub M π).algebraMap_mem (2⁻¹ : ℂ)
        rwa [map_inv₀, map_ofNat] at this
      have key : π * M.D r = -(r ^ 3 * (2⁻¹ * (π * M.D (M.Z e)))) := by
        linear_combination (π * r * 2⁻¹) * h - (π * M.D r) * hZr
      rw [key]
      exact neg_mem (mul_mem (pow_mem (x_mem M π hk) 3) (mul_mem h2 hZs.2))
  · have hsk : scaled M π k = M.x k * π := by simp [scaled, hk]
    rw [hsk]
    refine ⟨xπ_mem M π hk, ?_⟩
    have h : π * M.D (M.x k * π) = M.x k * π * M.D π + π * π * M.D (M.x k) := by
      rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring
    rw [h]
    exact add_mem (mul_mem (xπ_mem M π hk) hμ) (sq_D_vel_mem M π hk)

end Rescaled

/-! ## The abstract Taylor core -/

section Core

variable {κ : Type} [Field κ] [Algebra ℂ κ] [CharZero κ]
  {B : Type*} [CommRing B] [Algebra ℂ B]

/-- If `Y π = μ π` and `ρ π = 0` then the Taylor expansion of `π` along `Y` vanishes. -/
lemma taylorAlgHom_eq_zero_of_eigen (Y : Derivation ℂ B B) (ρ : B →ₐ[ℂ] κ) {π μ : B}
    (hπ : Y π = μ * π) (hρπ : ρ π = 0) : taylorAlgHom Y ρ π = 0 := by
  have hit : ∀ n : ℕ, ∃ c : B, Y^[n] π = c * π := by
    intro n
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c * μ + Y c, ?_⟩
      rw [Function.iterate_succ_apply', hc, Derivation.leibniz, hπ]
      simp only [smul_eq_mul]
      ring
  ext n
  obtain ⟨c, hc⟩ := hit n
  rw [coeff_taylorAlgHom, hc, map_mul, hρπ, mul_zero, mul_zero, map_zero]

/-- **Abstract Taylor core.** A rescaled rotating-frame flow `Y` on a `ℂ`-algebra `B` with a
residue point `ρ` killing the scaling parameter `π`: line-potential rigidity forces all rescaled
velocities to vanish at the residue point. -/
theorem rescaled_velocity_residue_eq_zero [Algebra ℝ κ] (hLP : LinePotentialRigid κ)
    (Y : Derivation ℂ B B) (ρ : B →ₐ[ℂ] κ)
    (p1 p2 u1 u2 a1 a2 : Fin 4 → B) (rr : Fin 6 → B) (π μ w : B) (c0 : ℂ)
    (hp1 : ∀ i, Y (p1 i) = u1 i + w * p2 i) (hp2 : ∀ i, Y (p2 i) = u2 i - w * p1 i)
    (hu1 : ∀ i, Y (u1 i) = μ * u1 i + π * a1 i + w * u2 i)
    (hu2 : ∀ i, Y (u2 i) = μ * u2 i + π * a2 i - w * u1 i)
    (hπ : Y π = μ * π) (hρπ : ρ π = 0)
    (hrZ : ∀ e, rr e ^ 2 *
      ((p1 (sqDistPair e).2 - p1 (sqDistPair e).1) * (p1 (sqDistPair e).2 - p1 (sqDistPair e).1) +
        (p2 (sqDistPair e).2 - p2 (sqDistPair e).1) * (p2 (sqDistPair e).2 - p2 (sqDistPair e).1))
        = 1)
    (hpos : ∀ e, ∃ r0 : ℝ, 0 < r0 ∧ ρ (rr e) = algebraMap ℝ κ r0)
    (hsum : ∑ e, rr e = algebraMap ℂ B c0)
    (hu13 : u1 3 = 0) (hu23 : u2 3 = 0) :
    ∀ i, ρ (u1 i) = 0 ∧ ρ (u2 i) = 0 := by
  set T := taylorAlgHom Y ρ with hT
  have hTπ : T π = 0 := taylorAlgHom_eq_zero_of_eigen Y ρ hπ hρπ
  -- differences along an edge
  let dp1 : Fin 6 → B := fun e => p1 (sqDistPair e).2 - p1 (sqDistPair e).1
  let dp2 : Fin 6 → B := fun e => p2 (sqDistPair e).2 - p2 (sqDistPair e).1
  let du1 : Fin 6 → B := fun e => u1 (sqDistPair e).2 - u1 (sqDistPair e).1
  let du2 : Fin 6 → B := fun e => u2 (sqDistPair e).2 - u2 (sqDistPair e).1
  let da1 : Fin 6 → B := fun e => a1 (sqDistPair e).2 - a1 (sqDistPair e).1
  let da2 : Fin 6 → B := fun e => a2 (sqDistPair e).2 - a2 (sqDistPair e).1
  have hd1 : ∀ e, Y (dp1 e) = du1 e + w * dp2 e := fun e => by
    simp only [dp1, du1, dp2, map_sub, hp1]; ring
  have hd2 : ∀ e, Y (dp2 e) = du2 e - w * dp1 e := fun e => by
    simp only [dp1, du2, dp2, map_sub, hp2]; ring
  have hd3 : ∀ e, Y (du1 e) = μ * du1 e + π * da1 e + w * du2 e := fun e => by
    simp only [du1, du2, da1, map_sub, hu1]; ring
  have hd4 : ∀ e, Y (du2 e) = μ * du2 e + π * da2 e - w * du1 e := fun e => by
    simp only [du1, du2, da2, map_sub, hu2]; ring
  let Zb : Fin 6 → B := fun e => dp1 e * dp1 e + dp2 e * dp2 e
  let b0 : Fin 6 → B := fun e => dp1 e * du1 e + dp2 e * du2 e
  let g : Fin 6 → B := fun e => du1 e * du1 e + du2 e * du2 e
  have hYZ : ∀ e, Y (Zb e) = 2 * b0 e := fun e => by
    simp only [Zb, b0, map_add, Derivation.leibniz, hd1, hd2, smul_eq_mul]; ring
  have hYb : ∀ e, Y (2 * b0 e) =
      2 * g e + μ * (2 * b0 e) + π * (2 * (dp1 e * da1 e + dp2 e * da2 e)) := fun e => by
    rw [two_mul, map_add, ← two_mul]
    simp only [g, b0, map_add, Derivation.leibniz, hd1, hd2, hd3, hd4, smul_eq_mul]; ring
  have hYg : ∀ e, Y (g e) = 2 * μ * g e + π * (2 * (du1 e * da1 e + du2 e * da2 e)) := fun e => by
    simp only [g, map_add, Derivation.leibniz, hd3, hd4, smul_eq_mul]; ring
  have key := hLP (fun e => T (Zb e)) (fun e => T (2 * b0 e)) (fun e => T (g e))
    (fun e => T (rr e)) (T μ) (algebraMap ℂ κ c0)
    (fun e => by rw [hT, derivPS_taylorAlgHom, hYZ])
    (fun e => by
      rw [hT, derivPS_taylorAlgHom, hYb, ← hT, map_add, map_add, map_mul, map_mul, map_mul T π,
        hTπ, zero_mul, add_zero, map_ofNat])
    (fun e => by
      rw [hT, derivPS_taylorAlgHom, hYg, ← hT, map_add, map_mul, map_mul, map_mul T π,
        hTπ, zero_mul, add_zero, map_ofNat])
    (fun e => by rw [← map_pow, ← map_mul]; exact (congrArg T (hrZ e)).trans (map_one T))
    (fun e => by
      obtain ⟨r0, hr0, h⟩ := hpos e
      exact ⟨r0, hr0, by rw [hT, constantCoeff_taylorAlgHom, h]⟩)
    (by rw [← map_sum, hsum, AlgHom.commutes]; exact PowerSeries.algebraMap_apply)
  have hedge : ∀ e, ρ (du1 e) = 0 ∧ ρ (du2 e) = 0 := by
    intro e
    obtain ⟨hβ, hγ⟩ := key e
    rw [hT, constantCoeff_taylorAlgHom] at hβ hγ
    have hb : ρ (dp1 e) * ρ (du1 e) + ρ (dp2 e) * ρ (du2 e) = 0 := by
      have h2 : (2 : κ) * (ρ (dp1 e) * ρ (du1 e) + ρ (dp2 e) * ρ (du2 e)) = 0 := by
        rw [map_mul, map_ofNat] at hβ
        simpa only [b0, map_add, map_mul] using hβ
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hg : ρ (du1 e) * ρ (du1 e) + ρ (du2 e) * ρ (du2 e) = 0 := by simpa [g] using hγ
    have hZ : ρ (rr e) ^ 2 * (ρ (dp1 e) * ρ (dp1 e) + ρ (dp2 e) * ρ (dp2 e)) = 1 := by
      simpa [dp1, dp2] using congrArg ρ (hrZ e)
    have hZne : ρ (dp1 e) * ρ (dp1 e) + ρ (dp2 e) * ρ (dp2 e) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hZ; exact zero_ne_one hZ
    have h1 : (ρ (dp1 e) * ρ (dp1 e) + ρ (dp2 e) * ρ (dp2 e)) * (ρ (du1 e) * ρ (du1 e)) = 0 := by
      linear_combination (ρ (dp1 e) * ρ (du1 e) - ρ (dp2 e) * ρ (du2 e)) * hb +
        ρ (dp2 e) * ρ (dp2 e) * hg
    have hv1 : ρ (du1 e) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hZne
      · exact mul_self_eq_zero.mp h
    refine ⟨hv1, ?_⟩
    rw [hv1, mul_zero, zero_add] at hg
    exact mul_self_eq_zero.mp hg
  have h3 : ρ (u1 3) = 0 ∧ ρ (u2 3) = 0 := by rw [hu13, hu23, map_zero]; exact ⟨rfl, rfl⟩
  have hpair : ∀ e : Fin 6, (sqDistPair e).2 = 3 →
      ρ (u1 (sqDistPair e).1) = 0 ∧ ρ (u2 (sqDistPair e).1) = 0 := by
    intro e he
    obtain ⟨h1, h2⟩ := hedge e
    simp only [du1, du2, he, map_sub, h3.1, h3.2, zero_sub, neg_eq_zero] at h1 h2
    exact ⟨h1, h2⟩
  intro i
  fin_cases i
  · exact hpair 2 rfl
  · exact hpair 4 rfl
  · exact hpair 5 rfl
  · exact h3

end Core

/-! ## The valuation ring -/

/-- **Valuation ring centred at a real point with a velocity pole.** If `x j` is transcendental
over the shape field, there is a valuation ring of `M.L` containing `ℂ` and the shape coordinates,
whose centre on the shape coordinates is the trajectory point at time `t`, and at which `x j` has
a pole. -/
theorem exists_valuationSubring_of_transcendental (M : DimTwoSurfaceModel) (j : Fin 17)
    (htr : Transcendental (shapeField M) (M.x j)) (t : ℝ) (ht : t ∈ Set.Ioo M.a_s M.b_s) :
    ∃ A : ValuationSubring M.L, (∀ c : ℂ, algebraMap ℂ M.L c ∈ A) ∧
      (∀ k, shapeIdx k → M.x k ∈ A) ∧
      (∀ k, shapeIdx k →
        A.valuation (M.x k - algebraMap ℂ M.L (jetCurveCC M.z_s M.w_s t k)) < 1) ∧
      1 < A.valuation (M.x j) := by
  classical
  set K := shapeField M with hK
  let σ := {k : Fin 17 // shapeIdx k}
  have hxj0 : M.x j ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  set y : M.L := (M.x j)⁻¹ with hy
  have hytr : Transcendental K y := fun h => htr (by simpa [hy] using h.inv)
  let fK : MvPolynomial σ ℂ →ₐ[ℂ] K := MvPolynomial.aeval fun k : σ =>
    (⟨M.x k.1, IntermediateField.subset_adjoin ℂ _ ⟨k.1, k.2, rfl⟩⟩ : K)
  have hfK : ∀ q : MvPolynomial σ ℂ,
      algebraMap K M.L (fK q) = MvPolynomial.aeval (fun k : σ => M.x k.1) q := fun q =>
    (MvPolynomial.aeval_algebraMap_apply (B := M.L) _ q).symm
  let f : MvPolynomial σ ℂ →+* M.L := (algebraMap K M.L).comp (fK : MvPolynomial σ ℂ →+* K)
  let φ : Polynomial (MvPolynomial σ ℂ) →+* M.L := Polynomial.eval₂RingHom f y
  let c : σ → ℂ := fun k => jetCurveCC M.z_s M.w_s t k.1
  let ev : Polynomial (MvPolynomial σ ℂ) →+* ℂ :=
    Polynomial.eval₂RingHom (MvPolynomial.eval c) 0
  have hφC : ∀ q : MvPolynomial σ ℂ, φ (Polynomial.C q) =
      MvPolynomial.aeval (fun k : σ => M.x k.1) q := fun q => by
    simp only [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact hfK q
  have hevC : ∀ q : MvPolynomial σ ℂ, ev (Polynomial.C q) = MvPolynomial.eval c q := fun q => by
    simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hker : ∀ G, φ G = 0 → ev G = 0 := by
    intro G hG
    have h1 : Polynomial.aeval y (G.map (fK : MvPolynomial σ ℂ →+* K)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hG
    have h2 : G.map (fK : MvPolynomial σ ℂ →+* K) = 0 := by
      by_contra h
      exact hytr ⟨_, h, h1⟩
    have h3 : fK (G.coeff 0) = 0 := by
      have := congrArg (fun p => Polynomial.coeff p 0) h2
      simpa [Polynomial.coeff_map] using this
    have h4 : MvPolynomial.aeval M.x (MvPolynomial.rename Subtype.val (G.coeff 0)) = 0 := by
      rw [MvPolynomial.aeval_rename]
      have := hfK (G.coeff 0)
      rw [h3, map_zero] at this
      exact this.symm
    have h5 := (M.haeval_zero_iff _).mp h4 t ht
    rw [MvPolynomial.aeval_rename] at h5
    show Polynomial.eval₂ (MvPolynomial.eval c) 0 G = 0
    rw [Polynomial.eval₂_at_zero]
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact h5
  let S : Subring M.L := φ.range
  let I : Ideal S := Ideal.map φ.rangeRestrict (RingHom.ker ev)
  have hIprime : I.IsPrime := by
    have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
    refine Ideal.map_isPrime_of_surjective φ.rangeRestrict_surjective ?_
    intro G hG
    rw [RingHom.mem_ker] at hG ⊢
    exact hker G (congrArg Subtype.val hG)
  obtain ⟨A, hSA, hIA⟩ := Ideal.image_subset_nonunits_valuationSubring I hIprime.ne_top
  have hmem : ∀ G, φ G ∈ A := fun G => hSA ⟨G, rfl⟩
  have hnon : ∀ G, ev G = 0 → A.valuation (φ G) < 1 := fun G hG =>
    A.mem_nonunits_iff.mp
      (hIA ⟨φ.rangeRestrict G, Ideal.mem_map_of_mem _ hG, rfl⟩)
  refine ⟨A, fun c => ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · have := hmem (Polynomial.C (MvPolynomial.C c))
    rwa [hφC, MvPolynomial.aeval_C] at this
  · have := hmem (Polynomial.C (MvPolynomial.X ⟨k, hk⟩))
    rwa [hφC, MvPolynomial.aeval_X] at this
  · have := hnon (Polynomial.C (MvPolynomial.X ⟨k, hk⟩ - MvPolynomial.C (c ⟨k, hk⟩))) (by
      rw [hevC]; simp)
    rwa [hφC, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at this
  · have h := hnon Polynomial.X (by simp [ev])
    have hφX : φ Polynomial.X = y := by simp [φ]
    rw [hφX] at h
    have hy0 : y ≠ 0 := inv_ne_zero hxj0
    have : A.valuation (M.x j) = (A.valuation y)⁻¹ := by rw [hy, map_inv₀, inv_inv]
    rw [this]
    exact (one_lt_inv₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hy0))).mpr h

/-! ## Assembly -/

section Main

/-- `c • D` restricted to a subalgebra which it preserves. -/
noncomputable def subDeriv {L : Type*} [Field L] [Algebra ℂ L] (D : Derivation ℂ L L) (c : L)
    (S : Subalgebra ℂ L) (h : ∀ f ∈ S, c * D f ∈ S) : Derivation ℂ S S where
  toFun f := ⟨c * D f, h f f.2⟩
  map_add' f g := Subtype.ext (by simp [mul_add])
  map_smul' a f := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' f g := Subtype.ext (by simp [Derivation.leibniz]; ring)

/-- On the physical arc the reciprocal-distance coordinates are positive. -/
lemma jetCurveC_recip_pos (M : DimTwoSurfaceModel) {t : ℝ} (ht : t ∈ Set.Ioo M.a_s M.b_s)
    (e : Fin 6) : 0 < jetCurveC M.z_s M.w_s t (jetEdgeRecipIdx e) := by
  have hinj := M.hSol_s.collisionFree t ht
  fin_cases e <;>
    exact inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne (by decide))))

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Velocities are algebraic over the shape field** (given line-potential rigidity). Otherwise
a valuation ring centred at a real shape point with a velocity pole, the rescaled flow `π • D`
and its Taylor map at the residue point would produce a free motion with constant potential and
nonzero velocity. -/
theorem velocity_isAlgebraic_of_linePotentialRigid (M : DimTwoSurfaceModel)
    (hLP : ∀ (κ : Type) [Field κ] [Algebra ℝ κ], LinePotentialRigid κ)
    (j : Fin 17) (hj5 : 5 ≤ j.val) (hj11 : j.val < 11) :
    IsAlgebraic (shapeField M) (M.x j) := by
  classical
  by_contra htr
  have hjv : ¬ shapeIdx j := by unfold shapeIdx; omega
  set t0 : ℝ := (M.a_s + M.b_s) / 2 with ht0def
  have ht0 : t0 ∈ Set.Ioo M.a_s M.b_s := by
    have := M.hab_s
    constructor <;> rw [ht0def] <;> linarith
  obtain ⟨A, hC, hxA, hcen, hpole⟩ := exists_valuationSubring_of_transcendental M j htr t0 ht0
  -- (c) normalisation by the velocity coordinate of largest valuation
  have hjmem : j ∈ univ.filter fun k : Fin 17 => ¬ shapeIdx k := by simp [hjv]
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (univ.filter fun k : Fin 17 => ¬ shapeIdx k)
    (fun k => A.valuation (M.x k)) ⟨j, hjmem⟩
  have hmv : ¬ shapeIdx m := (Finset.mem_filter.mp hm).2
  have hxm : 1 < A.valuation (M.x m) := lt_of_lt_of_le hpole (hmax j hjmem)
  have hxm0 : M.x m ≠ 0 := fun h => by
    rw [h, map_zero] at hxm; exact not_lt_of_ge zero_le hxm
  set π : M.L := (M.x m)⁻¹ with hπdef
  have hπm : π * M.x m = 1 := inv_mul_cancel₀ hxm0
  have hπv : A.valuation π < 1 := by
    rw [hπdef, map_inv₀]; exact inv_lt_one_of_one_lt₀ hxm
  have hBA : ∀ f ∈ Bsub M π, f ∈ A := by
    let Asub : Subalgebra ℂ M.L := { A.toSubring with algebraMap_mem' := hC }
    have hle : Bsub M π ≤ Asub := Algebra.adjoin_le (by
      rintro _ (⟨k, rfl⟩ | rfl)
      · show scaled M π k ∈ A
        by_cases hk : shapeIdx k
        · simpa [scaled, hk] using hxA k hk
        · have hsk : scaled M π k = M.x k / M.x m := by simp [scaled, hk, hπdef, div_eq_mul_inv]
          rw [hsk, ← A.valuation_le_one_iff, map_div₀,
            div_le_one₀ (zero_lt_one.trans hxm)]
          exact hmax k (by simp [hk])
      · exact (A.valuation_le_one_iff _).mp hπv.le)
    exact fun f hf => hle hf
  -- (e) residue point
  letI algA : Algebra ℂ A := (RingHom.codRestrict (algebraMap ℂ M.L) A hC).toAlgebra
  let κ := IsLocalRing.ResidueField A
  letI algR : Algebra ℝ κ := ((algebraMap ℂ κ).comp (algebraMap ℝ ℂ)).toAlgebra
  haveI : CharZero κ := charZero_of_injective_algebraMap (algebraMap ℂ κ).injective
  let Y : Derivation ℂ (Bsub M π) (Bsub M π) := subDeriv M.D π (Bsub M π)
    (fun f hf => (Bsub_le_stableSub hmv hπm hf).2)
  let incl : Bsub M π →ₐ[ℂ] A :=
    { toFun := fun f => ⟨f.1, hBA f.1 f.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let ρ : Bsub M π →ₐ[ℂ] κ := (IsScalarTower.toAlgHom ℂ A κ).comp incl
  have hρ0 : ∀ f : Bsub M π, A.valuation (f : M.L) < 1 → ρ f = 0 := by
    intro f hf
    show IsLocalRing.residue A ⟨f.1, hBA f.1 f.2⟩ = 0
    rw [IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]
    exact hf
  have hρx : ∀ (k : Fin 17) (hk : shapeIdx k), ρ ⟨M.x k, x_mem M π hk⟩ =
      algebraMap ℂ κ (jetCurveCC M.z_s M.w_s t0 k) := by
    intro k hk
    have := hρ0 (⟨M.x k, x_mem M π hk⟩ -
      algebraMap ℂ (Bsub M π) (jetCurveCC M.z_s M.w_s t0 k)) (hcen k hk)
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at this
  -- (f), (g) the Taylor core
  have hcore := rescaled_velocity_residue_eq_zero (hLP κ) Y ρ
    (fun i => ⟨fP1 M i, fP1_mem M π i⟩) (fun i => ⟨fP2 M i, fP2_mem M π i⟩)
    (fun i => ⟨fV1 M i * π, fU1_mem M π i⟩) (fun i => ⟨fV2 M i * π, fU2_mem M π i⟩)
    (fun i => ⟨π * (fAcc1 M i - fAcc1 M 3),
      mul_mem (π_mem M π) (sub_mem (fAcc1_mem M π i) (fAcc1_mem M π 3))⟩)
    (fun i => ⟨π * (fAcc2 M i - fAcc2 M 3),
      mul_mem (π_mem M π) (sub_mem (fAcc2_mem M π i) (fAcc2_mem M π 3))⟩)
    (fun e => ⟨M.x (jetEdgeRecipIdx e), x_mem M π (shapeIdx_jetEdgeRecipIdx e)⟩)
    ⟨π, π_mem M π⟩ ⟨M.D π, D_π_mem hmv hπm⟩ ⟨fOm M * π, fW_mem M π⟩ (M.U0 : ℂ)
    (fun i => Subtype.ext (by
      show π * M.D (fP1 M i) = fV1 M i * π + fOm M * π * fP2 M i
      rw [D_fP1]; ring))
    (fun i => Subtype.ext (by
      show π * M.D (fP2 M i) = fV2 M i * π - fOm M * π * fP1 M i
      rw [D_fP2]; ring))
    (fun i => Subtype.ext (by
      show π * M.D (fV1 M i * π) = M.D π * (fV1 M i * π) + π * (π * (fAcc1 M i - fAcc1 M 3)) +
        fOm M * π * (fV2 M i * π)
      rw [Derivation.leibniz, D_fV1]; simp only [smul_eq_mul]; ring))
    (fun i => Subtype.ext (by
      show π * M.D (fV2 M i * π) = M.D π * (fV2 M i * π) + π * (π * (fAcc2 M i - fAcc2 M 3)) -
        fOm M * π * (fV1 M i * π)
      rw [Derivation.leibniz, D_fV2]; simp only [smul_eq_mul]; ring))
    (Subtype.ext (by show π * M.D π = M.D π * π; ring))
    (hρ0 _ hπv)
    (fun e => Subtype.ext (by
      show M.x (jetEdgeRecipIdx e) ^ 2 *
        ((fP1 M (sqDistPair e).2 - fP1 M (sqDistPair e).1) *
            (fP1 M (sqDistPair e).2 - fP1 M (sqDistPair e).1) +
          (fP2 M (sqDistPair e).2 - fP2 M (sqDistPair e).1) *
            (fP2 M (sqDistPair e).2 - fP2 M (sqDistPair e).1)) = 1
      rw [← Z_eq_frame, ← M.hr_def, mul_comm]; exact M.hZr_inv e))
    (fun e => ⟨jetCurveC M.z_s M.w_s t0 (jetEdgeRecipIdx e), jetCurveC_recip_pos M ht0 e, by
      rw [hρx _ (shapeIdx_jetEdgeRecipIdx e)]; rfl⟩)
    (Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      have h := M.hr_sum
      simp only [M.hr_def] at h
      exact h))
    (Subtype.ext (by show fV1 M 3 * π = 0; simp [fV1]))
    (Subtype.ext (by show fV2 M 3 * π = 0; simp [fV2]))
  -- the normalising velocity has rescaled value `1`
  obtain ⟨i, h | h⟩ := vel_cases M hmv
  · have h1 := (hcore i).1
    have hone : (⟨fV1 M i * π, fU1_mem M π i⟩ : Bsub M π) = 1 :=
      Subtype.ext (by show fV1 M i * π = 1; rw [← h, mul_comm]; exact hπm)
    rw [hone, map_one] at h1
    exact one_ne_zero h1
  · have h1 := (hcore i).2
    have hone : (⟨fV2 M i * π, fU2_mem M π i⟩ : Bsub M π) = 1 :=
      Subtype.ext (by show fV2 M i * π = 1; rw [← h, mul_comm]; exact hπm)
    rw [hone, map_one] at h1
    exact one_ne_zero h1

end Main

end DimTwoTrdeg

end Saari.EqualMass
