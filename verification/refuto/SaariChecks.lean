import Saari.AlgebraicPillars

/-! Supplemental checks for Saari's conjecture for four equal masses in the plane.

    Based on am610/SAARI, commit 0e77c81cfc18ba0264e5f27020336df9182c03c0.
    In the lean directory, build Saari.AlgebraicPillars, then run
    lake env lean /path/to/SaariChecks.lean

    The square construction and the comparisons of definitions only use
    supporting modules. The last implication takes the equal-mass statement
    as a premise so the comparison can be checked before building the full library.
-/

/- A witness for the two premises of the equal-mass theorem.
   This file does not import Saari.EqualMassTheorem. -/
namespace SaariAudit
open Saari

private lemma square_force (G m : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (i : Fin 4) :
    newtonianAccelC G (fun _ => m) (fun j => u * squareConfig j) i =
      -((G * m * squareLambda : ℝ) : ℂ) * (u * squareConfig i) := by
  calc
    _ = (G : ℂ) * ((m : ℂ) * u * newtonianAccelC 1 (fun _ => 1) squareConfig i) := by
      unfold newtonianAccelC
      simp only [Complex.ofReal_one, one_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_sub, norm_mul, hu, one_mul]
      push_cast
      ring
    _ = _ := by rw [square_central_configuration]; push_cast; ring

/-- For any positive constants and any nonempty interval, a rotating unit square
    satisfies the actual planar hypotheses, with inertia equal to four times the mass. -/
theorem square_witness (G m a b : ℝ) (hG : 0 < G) (hm : 0 < m) (hab : a < b) :
    ∃ q v : ℝ → Fin 4 → Plane, IsNewtonianSolution G (fun _ => m) a b q v ∧
      HasConstantMomentOfInertia (fun _ => m) a b q ∧
      ∀ t : ℝ, momentOfInertia (fun _ => m) (q t) = 4 * m := by
  let ω := Real.sqrt (G * m * squareLambda)
  let u := fun t : ℝ => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)
  let z := fun (t : ℝ) (i : Fin 4) => u t * squareConfig i
  let w := fun (t : ℝ) (i : Fin 4) => (ω : ℂ) * Complex.I * z t i
  let q := fun t i => planeEquivComplex.symm (z t i)
  let v := fun t i => planeEquivComplex.symm (w t i)
  let Φ : ℂ →L[ℝ] Plane := planeEquivComplex.symm.toContinuousLinearEquiv
  have hu (t : ℝ) : ‖u t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz (t : ℝ) : (fun i => planeEquivComplex (q t i)) = z t := by
    funext i
    exact planeEquivComplex.apply_symm_apply _
  have hdz (t : ℝ) (i : Fin 4) : HasDerivAt (fun s => z s i) (w t i) t := by
    have h₁ : HasDerivAt (fun s : ℝ => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h₂ : HasDerivAt (fun s : ℝ => ((ω * s : ℝ) : ℂ) * Complex.I)
        ((ω : ℂ) * Complex.I) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h₁).mul_const Complex.I
    convert h₂.cexp.mul_const (squareConfig i) using 1
    unfold w z u
    ring
  have hI (t : ℝ) : momentOfInertia (fun _ => m) (q t) = 4 * m := by
    rw [← planeEquivComplex_momentOfInertia, hz]
    have hc : centerOfMassC (fun _ => m) (z t) = 0 := by
      unfold centerOfMassC
      rw [Fin.sum_univ_four]
      simp [z, squareConfig]
    have hn (i : Fin 4) : ‖z t i‖ = 1 := by
      unfold z
      rw [norm_mul, hu, one_mul]
      fin_cases i <;> simp [squareConfig]
    simp [momentOfInertiaC, hc, hn]
  refine ⟨q, v, ⟨hab, hG, fun _ => hm, ?_, ?_, ?_⟩, ⟨4 * m, fun t _ => hI t⟩, hI⟩
  · intro t _ i j hij
    apply squareConfig_injective
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (planeEquivComplex.symm.injective hij)
  · intro t _ i
    exact Φ.hasFDerivAt.comp_hasDerivAt t (hdz t i)
  · intro t _ i
    have hω : ω ^ 2 = G * m * squareLambda :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg hG.le hm.le) squareLambda_pos.le)
    have hacc : newtonianAccel G (fun _ => m) (q t) i =
        Φ ((ω : ℂ) * Complex.I * w t i) := by
      apply planeEquivComplex.injective
      have hΦ (y : ℂ) : planeEquivComplex (Φ y) = y := planeEquivComplex.apply_symm_apply _
      rw [planeEquivComplex_newtonianAccel, hz, hΦ]
      rw [square_force G m (u t) (hu t) i, ← hω, Complex.ofReal_pow]
      unfold w z
      linear_combination -(ω : ℂ) ^ 2 * u t * squareConfig i * Complex.I_sq
    rw [hacc]
    exact Φ.hasFDerivAt.comp_hasDerivAt t ((hdz t i).const_mul ((ω : ℂ) * Complex.I))

#print axioms square_witness
end SaariAudit

namespace SaariAudit

open Saari

theorem four_equal_masses : (SaariPlanarFourEqualMass) ↔
    (∀ (G m a b : ℝ) (q v : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2)),
      IsNewtonianSolution G (fun _ => m) a b q v →
      (∃ c : ℝ, ∀ t ∈ Set.Ioo a b,
        (∑ i, m * ‖q t i - centerOfMass (fun _ => m) (q t)‖ ^ 2) = c) →
      ∃ s ∈ Set.Ioo a b, ∃ ω : ℝ, ∀ t ∈ Set.Ioo a b, ∀ i,
        q t i - centerOfMass (fun _ => m) (q t) =
          rot2D (ω * (t - s)) (q s i - centerOfMass (fun _ => m) (q s))) := by
  rfl

theorem newton_law (G m a b : ℝ) (q v : ℝ → Fin 4 → Plane) :
    IsNewtonianSolution G (fun _ => m) a b q v ↔
      (0 < G ∧ 0 < m ∧ a < b ∧
       ∀ t ∈ Set.Ioo a b,
        (∀ i j, i ≠ j → q t i ≠ q t j) ∧
        (∀ i, HasDerivAt (fun s => q s i) (v t i) t) ∧
        (∀ i, HasDerivAt (fun s => v s i)
          (∑ j ∈ Finset.univ.erase i, (G * m / ‖q t j - q t i‖ ^ 3) • (q t j - q t i)) t)) := by
  have ha (t : ℝ) (i : Fin 4) :
      newtonianAccel G (fun _ => m) (q t) i =
        ∑ j ∈ Finset.univ.erase i, (G * m / ‖q t j - q t i‖ ^ 3) • (q t j - q t i) := by
    unfold newtonianAccel
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, ← mul_div_assoc]
  constructor
  · intro h
    refine ⟨h.hG, h.hm 0, h.hab, fun t ht =>
      ⟨fun _ _ hij => (h.collisionFree t ht).ne hij, h.hasDeriv_pos t ht, ?_⟩⟩
    intro i
    rw [← ha]
    exact h.hasDeriv_vel t ht i
  · rintro ⟨hg, hm, hab, h⟩
    refine ⟨hab, hg, fun _ => hm, ?_, fun t ht => (h t ht).2.1, ?_⟩
    · intro t ht i j hij
      by_contra hn
      exact (h t ht).1 i j hn hij
    · intro t ht i
      rw [ha]
      exact (h t ht).2.2 i

theorem centroid (m : ℝ) (hm : 0 < m) (x : Fin 4 → Plane) :
    centerOfMass (fun _ => m) x = (4 : ℝ)⁻¹ • ∑ i, x i := by
  unfold centerOfMass totalMass
  rw [← Finset.smul_sum, smul_smul]
  have h : (∑ _i : Fin 4, m)⁻¹ * m = (4 : ℝ)⁻¹ := by
    rw [Fin.sum_univ_four]
    field_simp
    ring
  rw [h]

theorem positive_quarter_turn :
    rot2D (Real.pi / 2) (mkPlane 1 0) = mkPlane 0 1 := by
  simp [rot2D]

theorem collisions_excluded :
    ¬ IsNewtonianSolution 1 (fun _ : Fin 4 => 1) 0 1 (fun _ _ => 0) (fun _ _ => 0) := by
  intro h
  have h₀ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have he : (0 : Fin 4) = 1 := h.collisionFree _ h₀ (show (0 : Plane) = 0 from rfl)
  exact absurd he (by decide)

theorem assumptions_have_instances :
    ∀ (G m a b : ℝ), 0 < G → 0 < m → a < b →
      ∃ q v : ℝ → Fin 4 → Plane, IsNewtonianSolution G (fun _ => m) a b q v ∧
        HasConstantMomentOfInertia (fun _ => m) a b q := by
  intro G m a b hG hm hab
  obtain ⟨q, v, hsol, hI, _⟩ := square_witness G m a b hG hm hab
  exact ⟨q, v, hsol, hI⟩

#print axioms four_equal_masses
#print axioms newton_law
#print axioms centroid
#print axioms positive_quarter_turn
#print axioms collisions_excluded
#print axioms assumptions_have_instances
end SaariAudit

namespace SaariAudit

abbrev Point := EuclideanSpace ℝ (Fin 2)
noncomputable def mean (x : Fin 4 → Point) : Point := (4 : ℝ)⁻¹ • ∑ i, x i
noncomputable def xy (x : Point) : ℂ := ⟨x 0, x 1⟩

/-- An explicit reading of the local claim. Use a single nonzero angular
    velocity and allow uniform drift of the center of mass. -/
def PhysicalReading : Prop :=
  ∀ (G m a b : ℝ) (q v : ℝ → Fin 4 → Point), 0 < G → 0 < m → a < b →
    (∀ t ∈ Set.Ioo a b, ∀ i j, i ≠ j → q t i ≠ q t j) →
    (∀ t ∈ Set.Ioo a b, ∀ i, HasDerivAt (fun s => q s i) (v t i) t) →
    (∀ t ∈ Set.Ioo a b, ∀ i, HasDerivAt (fun s => v s i)
      (∑ j ∈ Finset.univ.erase i, (G * m / ‖q t j - q t i‖ ^ 3) • (q t j - q t i)) t) →
    (∃ c : ℝ, ∀ t ∈ Set.Ioo a b, m * (∑ i, ‖q t i - mean (q t)‖ ^ 2) = c) →
    ∃ s ∈ Set.Ioo a b, ∃ ω : ℝ, ω ≠ 0 ∧ ∀ t ∈ Set.Ioo a b,
      mean (q t) = mean (q s) + (t - s) • mean (v s) ∧
      ∀ i, xy (q t i - mean (q t)) =
        Complex.exp (((ω * (t - s) : ℝ) : ℂ) * Complex.I) * xy (q s i - mean (q s))

open Saari

theorem explicit_of_formal (main : SaariPlanarFourEqualMass) : PhysicalReading := by
  rintro G m a b q v hG hm hab hsep hq hv ⟨c, hc⟩
  have sol := (newton_law G m a b q v).mpr
    ⟨hG, hm, hab, fun t ht => ⟨hsep t ht, hq t ht, hv t ht⟩⟩
  have cm (x : Fin 4 → Point) : centerOfMass (fun _ => m) x = mean x := centroid m hm x
  have hi : HasConstantMomentOfInertia (fun _ => m) a b q := by
    refine ⟨c, fun t ht => ?_⟩
    simpa only [momentOfInertia, cm, Finset.mul_sum] using hc t ht
  obtain ⟨s, hs, ω, hw, drift, spin, _⟩ :=
    relativeEquilibrium_is_central_configuration (by decide : 2 ≤ 4) sol (main G m a b q v sol hi)
  refine ⟨s, hs, ω, hw, fun t ht => ⟨?_, fun i => ?_⟩⟩
  · simpa only [cm] using drift t ht
  · change planeEquivComplex _ = _ * planeEquivComplex _
    simpa only [cm, planeEquivComplex_rot2D] using congrArg planeEquivComplex (spin t ht i)

#print axioms explicit_of_formal
end SaariAudit
