import Saari.AlgebraicPillars

/-!
# Top-Level Normalization & Dimension-Stratified Proof Spine (`0 sorry`, `0 axiom`)

This file assembles the complete top-level reduction spine for both main theorems of the
repository (`SaariPlanarFourEqualMass` from `saari_equal_mass.tex` and `SaariPlanarFourBody` from
`manuscript/main.tex`) with **zero `sorry`s and zero custom `axiom`s**:

1. **Unit-Gravity Scaling Reduction (`unit_gravity_reduction`):**
   Absorbs `G > 0` into the positive mass vector `m'ᵢ = G mᵢ`, reducing arbitrary `G > 0` to
   `G = 1` while preserving `centerOfMassC`, `HasConstantMomentOfInertiaC`, and
   `IsRelativeEquilibriumC`.
2. **Dimension-Stratified Equal-Mass Spine (`saari_planar_four_equal_mass_of_positive_dim`):**
   Reduces `SaariPlanarFourEqualMass` in Euclidean `Plane = ℝ²` (for arbitrary `G > 0, m₀ > 0,
   a < b`) to the complex algebraic-geometric exclusion of positive squared-distance closure
   dimensions `d ∈ {1, 2, 3}` on normalized centered `G = 1` trajectories satisfying `K ≥ 54`,
   discharging `d = 0` unconditionally via `relativeEquilibriumC_of_constant_distances`.
3. **Dimension-Stratified All-Positive-Masses Spine (`saari_planar_four_body_of_positive_dim`):**
   Reduces `SaariPlanarFourBody` (`SaariConjecturePlanar 4` for all positive masses `mᵢ > 0`) in
   Euclidean `Plane = ℝ²` to the positive-dimension stratification, discharging:
   - Euclidean `ℝ²` ↔ `ℂ` equivalence via `saariConjecturePlanar_iff_complex`,
   - `G > 0` → `G = 1` and center-of-mass reduction via `unit_gravity_reduction` and
     `center_of_mass_reduction`,
   - `d = 0` unconditionally via `relativeEquilibriumC_of_constant_distances`,
   - `d = 2` unequal-mass exclusion via `surface_divisor_forces_equal_masses`!
-/

namespace Saari

open scoped BigOperators
open Finset
open Set (Ioo)

/-! ## 1. Unit-Gravity Normalization (`G > 0` → `G = 1`) -/

/-- Absorbing `G > 0` into `m'ᵢ = G mᵢ` converts any `IsNewtonianSolutionC G m a b z w` into a
unit-gravity solution `IsNewtonianSolutionC 1 m' a b z w` with identical center of mass, scaled
moment of inertia `G * I`, and identical relative-equilibrium predicate. -/
theorem unit_gravity_reduction {n : ℕ} [NeZero n] {G : ℝ} {m : Fin n → ℝ} {a b : ℝ}
    {z w : ℝ → Fin n → ℂ} (hSol : IsNewtonianSolutionC G m a b z w) :
    let m' : Fin n → ℝ := fun i => G * m i
    IsNewtonianSolutionC 1 m' a b z w ∧
      (∀ f : Fin n → ℂ, centerOfMassC m' f = centerOfMassC m f) ∧
      (∀ f : Fin n → ℂ, momentOfInertiaC m' f = G * momentOfInertiaC m f) ∧
      (HasConstantMomentOfInertiaC m a b z → HasConstantMomentOfInertiaC m' a b z) ∧
      (IsRelativeEquilibriumC m' a b z ↔ IsRelativeEquilibriumC m a b z) := by
  intro m'
  have hGc_ne : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSol.hG.ne'
  have hM_eq : totalMass m' = G * totalMass m := by
    unfold totalMass m'
    rw [← mul_sum]
  have hcm : ∀ f : Fin n → ℂ, centerOfMassC m' f = centerOfMassC m f := by
    intro f
    unfold centerOfMassC
    rw [hM_eq]
    have hsum : (∑ i, (m' i : ℂ) * f i) = (G : ℂ) * ∑ i, (m i : ℂ) * f i := by
      unfold m'
      rw [mul_sum]
      refine sum_congr rfl fun i _ => by push_cast; ring
    rw [hsum, Complex.ofReal_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hGc_ne]
  have hI : ∀ f : Fin n → ℂ, momentOfInertiaC m' f = G * momentOfInertiaC m f := by
    intro f
    unfold momentOfInertiaC
    dsimp only
    rw [hcm f, mul_sum]
    unfold m'
    refine sum_congr rfl fun i _ => by ring
  refine ⟨?_, hcm, hI, ?_, ?_⟩
  · refine ⟨hSol.hab, zero_lt_one, fun i => mul_pos hSol.hG (hSol.hm i),
      hSol.collisionFree, hSol.hasDeriv_pos, ?_⟩
    intro t ht i
    have hd := hSol.hasDeriv_vel t ht i
    rw [newtonianAccelC_unit_gravity G m (z t) i] at hd
    exact hd
  · rintro ⟨I₀, hI₀⟩
    exact ⟨G * I₀, fun t ht => by rw [hI (z t), hI₀ t ht]⟩
  · unfold IsRelativeEquilibriumC
    simp only [hcm]

/-- Mutual distances `‖z t j - z t i‖` are constant on `Ioo a b` (dimension zero). -/
def HasConstantMutualDistancesC {n : ℕ} (a b : ℝ) (z : ℝ → Fin n → ℂ) : Prop :=
  ∃ r : Fin n → Fin n → ℝ, ∀ t ∈ Ioo a b, ∀ i j, ‖z t j - z t i‖ = r i j

private lemma fin4_cases (d : Fin 4) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
  fin_cases d <;> simp

/-! ## 2. Equal-Mass Positive-Dimension Closure Interface & Main Reduction -/

/-- Explicit interface bundling the complex algebraic-geometric squared-distance dimension
classification `d ∈ {0, 1, 2, 3}` and positive-dimension exclusions (`d = 1, 2, 3`) for
normalized centered `G = 1` equal-mass trajectories (`saari_equal_mass.tex`).
Note that the physical lower bound `54 ≤ I(z) U(z)²` for unit masses is supplied automatically by
`equal_mass_K_ge_54`! -/
structure EqualMassPositiveDimClosure where
  /-- Complex Zariski dimension `d ∈ {0, 1, 2, 3}` of the squared-distance orbit image. -/
  dimOf : (a b : ℝ) → (ℝ → Fin 4 → ℂ) → Fin 4
  /-- Dimension `0` means constant mutual distances on `(a, b)`. -/
  dim_zero : ∀ a b z, dimOf a b z = 0 → HasConstantMutualDistancesC a b z
  /-- Exclusion of `d = 1` (`saari_equal_mass.tex` Section `sec:finite-triangle` or
  `manuscript/main.tex` Section `sec:equal-mass-no-orbit-curve`). -/
  no_dim_one : ∀ (m₀ : ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => m₀) a b z w →
    (∀ t, centerOfMassC (fun _ => m₀) (z t) = 0) →
    HasConstantMomentOfInertiaC (fun _ => m₀) a b z →
    (∀ t ∈ Ioo a b, 54 ≤ momentOfInertiaC (fun _ => (1 : ℝ)) (z t) *
      potentialEnergyC 1 (fun _ => (1 : ℝ)) (z t) ^ 2) →
    dimOf a b z = 1 → False
  /-- Exclusion of `d = 2` (`saari_equal_mass.tex` / `dimension_two_proof.tex`). -/
  no_dim_two : ∀ (m₀ : ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => m₀) a b z w →
    (∀ t, centerOfMassC (fun _ => m₀) (z t) = 0) →
    HasConstantMomentOfInertiaC (fun _ => m₀) a b z →
    dimOf a b z = 2 → False
  /-- Exclusion of `d = 3` (`saari_equal_mass.tex` Section `sec:no-dimension-three`). -/
  no_dim_three : ∀ (m₀ : ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => m₀) a b z w →
    (∀ t, centerOfMassC (fun _ => m₀) (z t) = 0) →
    HasConstantMomentOfInertiaC (fun _ => m₀) a b z →
    dimOf a b z = 3 → False

/-- **Top-Level Equal-Mass Reduction Theorem (`0 sorry`):**
Given `EqualMassPositiveDimClosure`, `SaariPlanarFourEqualMass` holds in Euclidean `Plane = ℝ²`
for all `G > 0`, `m₀ > 0`, and `a < b`. -/
theorem saari_planar_four_equal_mass_of_positive_dim
    (H : EqualMassPositiveDimClosure) :
    SaariPlanarFourEqualMass := by
  intro G m₀ a b q v hSol hConst
  -- Step 1: Pass from Euclidean Plane = ℝ² to ℂ
  let Ψ := planeEquivComplex.toContinuousLinearEquiv
  let z : ℝ → Fin 4 → ℂ := fun t i => planeEquivComplex (q t i)
  let w : ℝ → Fin 4 → ℂ := fun t i => planeEquivComplex (v t i)
  have hSolC : IsNewtonianSolutionC G (fun _ => m₀) a b z w := by
    refine ⟨hSol.hab, hSol.hG, hSol.hm, ?_, ?_, ?_⟩
    · intro t ht i j hij
      exact hSol.collisionFree t ht (planeEquivComplex.injective hij)
    · intro t ht i
      exact ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
        (hSol.hasDeriv_pos t ht i)
    · intro t ht i
      have hd := ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
        (hSol.hasDeriv_vel t ht i)
      have hacc : (Ψ : Plane →L[ℝ] ℂ) (newtonianAccel G (fun _ => m₀) (q t) i) =
          newtonianAccelC G (fun _ => m₀) (z t) i :=
        planeEquivComplex_newtonianAccel G (fun _ => m₀) (q t) i
      rw [← hacc]
      exact hd
  have hConstC : HasConstantMomentOfInertiaC (fun _ => m₀) a b z := by
    rcases hConst with ⟨I₀, hI₀⟩
    exact ⟨I₀, fun t ht => by simpa [z, planeEquivComplex_momentOfInertia] using hI₀ t ht⟩
  -- Step 2: Normalize G > 0 to G = 1 and subtract center of mass
  obtain ⟨hSol1, _, _, hConst1, hRE_G⟩ := unit_gravity_reduction hSolC
  obtain ⟨hSol0, hcent0, _, hI0_eq, hRE_cm⟩ := center_of_mass_reduction hSol1
  have hConst0 : HasConstantMomentOfInertiaC (fun _ => G * m₀) a b
      (fun t i => z t i - centerOfMassC (fun _ => G * m₀) (z t)) := by
    rcases hConst1 hConstC with ⟨I₁, hI₁⟩
    exact ⟨I₁, fun t ht => by rw [hI0_eq t, hI₁ t ht]⟩
  let z₀ : ℝ → Fin 4 → ℂ := fun t i => z t i - centerOfMassC (fun _ => G * m₀) (z t)
  let w₀ : ℝ → Fin 4 → ℂ := fun t i => w t i - centerOfMassC (fun _ => G * m₀) (w t)
  have hK54 : ∀ t ∈ Ioo a b,
      54 ≤ momentOfInertiaC (fun _ => (1 : ℝ)) (z₀ t) *
        potentialEnergyC 1 (fun _ => (1 : ℝ)) (z₀ t) ^ 2 :=
    fun t ht => equal_mass_K_ge_54 (z₀ t) (hSol0.collisionFree t ht)
  -- Step 3: Stratify by squared-distance dimension d ∈ {0, 1, 2, 3}
  have hRE0 : IsRelativeEquilibriumC (fun _ => G * m₀) a b z₀ := by
    rcases fin4_cases (H.dimOf a b z₀) with hd0 | hd1 | hd2 | hd3
    · rcases H.dim_zero a b z₀ hd0 with ⟨r, hr⟩
      exact relativeEquilibriumC_of_constant_distances (by decide) hSol0 r hr
    · exact False.elim (H.no_dim_one (G * m₀) a b z₀ w₀ hSol0 hcent0 hConst0 hK54 hd1)
    · exact False.elim (H.no_dim_two (G * m₀) a b z₀ w₀ hSol0 hcent0 hConst0 hd2)
    · exact False.elim (H.no_dim_three (G * m₀) a b z₀ w₀ hSol0 hcent0 hConst0 hd3)
  -- Step 4: Transport relative equilibrium back to Euclidean ℝ²
  have hREC : IsRelativeEquilibriumC (fun _ => m₀) a b z :=
    hRE_G.mp (hRE_cm.mp hRE0)
  rcases hREC with ⟨t₀, ht₀, ω, hrot⟩
  refine ⟨t₀, ht₀, ω, fun t ht i => ?_⟩
  apply planeEquivComplex.injective
  simpa [map_sub, planeEquivComplex_centerOfMass, planeEquivComplex_rot2D, z] using hrot t ht i

/-! ## 3. All-Positive-Masses Positive-Dimension Closure Interface & Main Reduction -/

/-- Explicit interface bundling the positive-dimension algebraic-geometric stages (`d ∈ {1, 2, 3}`)
of `manuscript/main.tex` for normalized centered `G = 1` trajectories:
- `d = 0` is discharged unconditionally by `relativeEquilibriumC_of_constant_distances`;
- `d = 2` for unequal masses is reduced to equal masses inside Lean by combining
  `dim_two_pairing_divisor` with our proved `surface_divisor_forces_equal_masses`! -/
structure FourBodyPositiveDimClosure where
  /-- Complex Zariski dimension `d ∈ {0, 1, 2, 3}` of the squared-distance orbit image. -/
  dimOf : (a b : ℝ) → (ℝ → Fin 4 → ℂ) → Fin 4
  /-- Dimension `0` means constant mutual distances on `(a, b)`. -/
  dim_zero : ∀ a b z, dimOf a b z = 0 → HasConstantMutualDistancesC a b z
  /-- Exclusion of `d = 1` for four equal masses (`sec:equal-mass-no-orbit-curve`). -/
  no_dim_one_equal_mass : ∀ (m₀ : ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => m₀) a b z w →
    (∀ t, centerOfMassC (fun _ => m₀) (z t) = 0) →
    HasConstantMomentOfInertiaC (fun _ => m₀) a b z →
    dimOf a b z = 1 → False
  /-- Exclusion of `d = 1` across the 8 unequal-mass strata (`manuscript/main.tex`). -/
  no_dim_one_unequal_mass : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    ¬ (m 0 = m 1 ∧ m 1 = m 2 ∧ m 2 = m 3) →
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    HasConstantMomentOfInertiaC m a b z →
    dimOf a b z = 1 → False
  /-- Existence of the nonempty conjugation-invariant connected double-pair pairing divisor for any
  `d = 2` orbit surface (`sec:orbit-surface-circular-projections` + `sec:surface-forces-equal-masses`,
  after excluding singletons via `singleton_ind_not_orthogonal`). -/
  dim_two_pairing_divisor : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    HasConstantMomentOfInertiaC m a b z →
    dimOf a b z = 2 →
    ∃ D : Set (Bool × Fin 3), D.Nonempty ∧ (∀ x ∈ D, (!x.1, x.2) ∈ D) ∧
      (∀ x ∈ D, ∀ y ∈ D, Relation.ReflTransGen
        (doubleCoverAdj (fun p q => p ≠ q ∧
          massInner m (massCenteredInd m (doublePairSet p))
            (massCenteredInd m (doublePairSet q)) = 0)) x y)
  /-- Exclusion of `d = 2` at equal masses (`sec:no-equal-mass-orbit-surface`). -/
  no_dim_two_equal_mass : ∀ (m₀ : ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => m₀) a b z w →
    (∀ t, centerOfMassC (fun _ => m₀) (z t) = 0) →
    HasConstantMomentOfInertiaC (fun _ => m₀) a b z →
    dimOf a b z = 2 → False
  /-- Exclusion of `d = 3` for all positive masses (`sec:no-dimension-three`). -/
  no_dim_three : ∀ (m : Fin 4 → ℝ) (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 m a b z w →
    (∀ t, centerOfMassC m (z t) = 0) →
    HasConstantMomentOfInertiaC m a b z →
    dimOf a b z = 3 → False

/-- **Top-Level Planar Four-Body Saari Reduction Theorem (`0 sorry`):**
Given `FourBodyPositiveDimClosure`, `SaariPlanarFourBody` (`SaariConjecturePlanar 4`) holds in
Euclidean `Plane = ℝ²` for all `G > 0`, all positive mass vectors `m : Fin 4 → ℝ`, and all `a < b`. -/
theorem saari_planar_four_body_of_positive_dim
    (H : FourBodyPositiveDimClosure) :
    SaariPlanarFourBody := by
  rw [SaariPlanarFourBody, saariConjecturePlanar_iff_complex 4]
  intro G m a b z w hSol hConst
  -- Normalize G > 0 to G = 1 and pass to center-of-mass frame
  obtain ⟨hSol1, _, _, hConst1, hRE_G⟩ := unit_gravity_reduction hSol
  obtain ⟨hSol0, hcent0, _, hI0_eq, hRE_cm⟩ := center_of_mass_reduction hSol1
  let m' : Fin 4 → ℝ := fun i => G * m i
  let z₀ : ℝ → Fin 4 → ℂ := fun t i => z t i - centerOfMassC m' (z t)
  let w₀ : ℝ → Fin 4 → ℂ := fun t i => w t i - centerOfMassC m' (w t)
  have hSol0' : IsNewtonianSolutionC 1 m' a b z₀ w₀ := hSol0
  have hcent0' : ∀ t, centerOfMassC m' (z₀ t) = 0 := hcent0
  have hConst0 : HasConstantMomentOfInertiaC m' a b z₀ := by
    rcases hConst1 hConst with ⟨I₁, hI₁⟩
    exact ⟨I₁, fun t ht => by rw [hI0_eq t, hI₁ t ht]⟩
  have hRE0 : IsRelativeEquilibriumC m' a b z₀ := by
    rcases fin4_cases (H.dimOf a b z₀) with hd0 | hd1 | hd2 | hd3
    · -- d = 0: Discharged unconditionally by relativeEquilibriumC_of_constant_distances
      rcases H.dim_zero a b z₀ hd0 with ⟨r, hr⟩
      exact relativeEquilibriumC_of_constant_distances (by decide) hSol0' r hr
    · -- d = 1: Equal vs unequal positive masses
      by_cases heq : m' 0 = m' 1 ∧ m' 1 = m' 2 ∧ m' 2 = m' 3
      · have hm_const : m' = fun _ => m' 0 := by
          ext i
          have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
          rcases hi with rfl | rfl | rfl | rfl <;> linarith [heq.1, heq.2.1, heq.2.2]
        rw [hm_const] at hSol0' hcent0' hConst0
        exact False.elim (H.no_dim_one_equal_mass (m' 0) a b z₀ w₀ hSol0' hcent0' hConst0 hd1)
      · exact False.elim (H.no_dim_one_unequal_mass m' a b z₀ w₀ heq hSol0' hcent0' hConst0 hd1)
    · -- d = 2: Pairing divisor forces equal masses via surface_divisor_forces_equal_masses!
      obtain ⟨D, hne, hconj, hconn⟩ :=
        H.dim_two_pairing_divisor m' a b z₀ w₀ hSol0' hcent0' hConst0 hd2
      have heq := surface_divisor_forces_equal_masses hSol0'.hm hne hconj hconn
      have hm_const : m' = fun _ => m' 0 := by
        ext i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl | rfl <;> linarith [heq.1, heq.2.1, heq.2.2]
      rw [hm_const] at hSol0' hcent0' hConst0
      exact False.elim (H.no_dim_two_equal_mass (m' 0) a b z₀ w₀ hSol0' hcent0' hConst0 hd2)
    · -- d = 3: Excluded for all positive masses
      exact False.elim (H.no_dim_three m' a b z₀ w₀ hSol0' hcent0' hConst0 hd3)
  exact hRE_G.mp (hRE_cm.mp hRE0)

end Saari
