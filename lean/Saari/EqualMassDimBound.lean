import Saari.Spine
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Unconditional Equal-Mass Velocity-Fiber Bound `sqDistZariskiDim ≤ 3` (`0 sorry`, `0 axiom`)

This file proves the field `dim_le_three` of `EqualMassPositiveDimClosure` (`Saari/Spine.lean`)
unconditionally, with **zero `sorry`s and zero custom `axiom`s**, entirely in the definitions of
this suite (`Saari.sqDistVec`, `Saari.sqDistVanishingIdeal`, `Saari.sqDistZariskiDim`,
`Saari.IsNewtonianSolutionC`), under the normalizations of `saari_equal_mass.tex` (L67–81):
`G = 1`, unit masses `m = (1, 1, 1, 1)`, centered positions `c(z) = 0`, unit inertia `I(z) = 1`.

1. **Shared equal-mass base (`namespace Saari.EqualMass`):**
   - `m4`, `distEdge`, the edge-enumeration lemmas `sqDistPair_fst_ne_snd`,
     `sqDistEdgeIdx_sqDistPair`, `sqDistPair_sqDistEdgeIdx`, the unit-mass identities
     `unit4_center_sum_zero`, `unit4_inertia_eq`, `unit4_sum_sqDist_eq_four_inertia`,
     `unit4_potential_eq_sum_inv`, and the bound `unit_inertia_four_equal_U_sq_ge_54`.
2. **Three independent members of the vanishing ideal:**
   - the inertia hyperplane `inertiaSumMvPoly6` (`Σ s_e = 4`),
   - the fraction-free planar Gram cubic `planarGramClearedMvPoly6` (`4 · det Gram`),
   - the potential-clearing polynomial `potentialClearingMvPoly6 U₀`, the norm of
     `U₀ - Σ ρ_e⁻¹` down the 6-level quadratic-extension tower `QuadTower` (`ρ_e² = s_e`).
3. **Dimension count:** on the hyperplane the Gram cubic is monic and irreducible in one variable
   over `ℂ[x₀, …, x₃]` (`irreducible_gramMonicPoly`), so `GramQuotRing` is a domain of Krull
   dimension `≤ 4`; the potential-clearing polynomial is nonzero in it (witness
   `collisionWitnessSq`), which cuts the dimension to `≤ 3`
   (`unit_inertia_four_equal_sqDistZariskiDim_le_three`).
4. **Reduced interface (`namespace Saari`):** `equal_mass_sqDistZariskiDim_le_three`,
   the three-field structure `EqualMassExclusions`, its upgrade
   `EqualMassExclusions.toEqualMassPositiveDimClosure`, and
   `saari_planar_four_equal_mass_of_exclusions` / `saari_planar_four_equal_mass_global_of_exclusions`.
-/

namespace Saari.EqualMass

open scoped BigOperators
open Finset Set

/-- Four unit masses `m = (1, 1, 1, 1)` (`saari_equal_mass.tex` L67–81). -/
abbrev m4 : Fin 4 → ℝ := fun _ => 1

/-! ## 1. `Fin 4` Sums, Edge Enumeration, and `54 ≤ U²` Lower Bound -/

lemma sqDistPair_fst_ne_snd (e : Fin 6) : (sqDistPair e).1 ≠ (sqDistPair e).2 := by
  fin_cases e <;> decide

lemma sqDistEdgeIdx_sqDistPair (e : Fin 6) :
    sqDistEdgeIdx (sqDistPair e).1 (sqDistPair e).2 = e ∧
    sqDistEdgeIdx (sqDistPair e).2 (sqDistPair e).1 = e := by
  fin_cases e <;> decide

lemma sqDistPair_sqDistEdgeIdx {i j : Fin 4} (hne : i ≠ j) :
    (sqDistPair (sqDistEdgeIdx i j) = (i, j)) ∨
    (sqDistPair (sqDistEdgeIdx i j) = (j, i)) := by
  fin_cases i <;> fin_cases j <;> simp_all [sqDistEdgeIdx, sqDistPair, Matrix.cons_val]

/-- Mutual distance `‖z j - z i‖` along the edge `e = (i, j)` of `sqDistPair`. -/
noncomputable def distEdge (z : Fin 4 → ℂ) (e : Fin 6) : ℝ :=
  ‖z (sqDistPair e).2 - z (sqDistPair e).1‖

lemma sqDistVec_apply (z : Fin 4 → ℂ) (e : Fin 6) :
    sqDistVec z e = ((distEdge z e ^ 2 : ℝ) : ℂ) := rfl

/-- Constant moment of inertia forces `0 < I₀`, `U = U₀ > 0`, and `2 T = U₀`
(projection of `constant_inertia_virial_and_bounds`). -/
theorem constant_inertia_virial {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} {a b : ℝ} {z w : ℝ → Fin n → ℂ}
    (hSol : IsNewtonianSolutionC G m a b z w)
    (hcent : ∀ t, centerOfMassC m (z t) = 0)
    {I₀ : ℝ} (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = I₀) :
    0 < I₀ ∧ ∃ U₀ : ℝ, 0 < U₀ ∧
      (∀ t ∈ Ioo a b, potentialEnergyC G m (z t) = U₀) ∧
      (∀ t ∈ Ioo a b, 2 * kineticEnergyC m (w t) = U₀) := by
  obtain ⟨h1, U₀, h2, h3, h4, _⟩ := constant_inertia_virial_and_bounds hn hSol hcent hI
  exact ⟨h1, U₀, h2, h3, h4⟩

/-- **Finite-Root Continuity Rigidity (IVT + `Polynomial.roots`):** a continuous real function on
`(a, b)` all of whose values are roots of one nonzero real polynomial is constant. -/
lemma constant_on_Ioo_of_eval_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b)) {P : Polynomial ℝ} (hP : P ≠ 0)
    (hroot : ∀ t ∈ Ioo a b, Polynomial.eval (f t) P = 0) :
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, f s = f t := by
  intro s hs t ht
  by_contra hne
  have hsub_uIcc : uIcc s t ⊆ Ioo a b := by
    intro u hu; rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have hivt : uIcc (f s) (f t) ⊆ f '' uIcc s t :=
    intermediate_value_uIcc (hf.mono hsub_uIcc)
  have hfin_roots : ((P.roots.toFinset : Finset ℝ) : Set ℝ).Finite :=
    Finset.finite_toSet _
  have himg_sub : f '' uIcc s t ⊆ ((P.roots.toFinset : Finset ℝ) : Set ℝ) := by
    rintro _ ⟨u, hu, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    exact hroot u (hsub_uIcc hu)
  have hfin_uIcc : (uIcc (f s) (f t)).Finite :=
    hfin_roots.subset (Subset.trans hivt himg_sub)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Set.Ioo_infinite hlt)
      (hfin_uIcc.subset (Ioo_subset_Icc_self.trans (by rw [uIcc_of_le hlt.le])))
  · exact (Set.Ioo_infinite hgt)
      (hfin_uIcc.subset (Ioo_subset_Icc_self.trans (by rw [uIcc_of_ge hgt.le])))

lemma unit4_center_sum_zero {z : Fin 4 → ℂ} (hc : centerOfMassC m4 z = 0) :
    z 0 + z 1 + z 2 + z 3 = 0 := by
  unfold centerOfMassC totalMass m4 at hc
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hc
  norm_num at hc
  have h : z 0 + (z 1 + (z 2 + z 3)) = 0 := by simpa [add_assoc] using hc
  linear_combination h

lemma unit4_inertia_eq {z : Fin 4 → ℂ} (hc : centerOfMassC m4 z = 0) :
    momentOfInertiaC m4 z = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 + ‖z 3‖ ^ 2 := by
  unfold momentOfInertiaC
  dsimp only
  rw [hc, Fin.sum_univ_four]
  simp only [m4, sub_zero, one_mul]

lemma unit4_sum_sqDist_eq_four_inertia {z : Fin 4 → ℂ} (hc : centerOfMassC m4 z = 0) :
    (∑ e : Fin 6, (distEdge z e) ^ 2) = 4 * momentOfInertiaC m4 z := by
  have hz := unit4_center_sum_zero hc
  have hz0_re : (z 0).re = -(z 1).re - (z 2).re - (z 3).re := by
    have h := congrArg Complex.re hz; simp at h; linarith
  have hz0_im : (z 0).im = -(z 1).im - (z 2).im - (z 3).im := by
    have h := congrArg Complex.im hz; simp at h; linarith
  rw [unit4_inertia_eq hc, Fin.sum_univ_six]
  dsimp only [distEdge, sqDistPair, Matrix.cons_val]
  simp only [← dotC_self_eq_norm_sq, dotC, Complex.sub_re, Complex.sub_im, hz0_re, hz0_im]
  ring

lemma unit4_potential_eq_sum_inv (z : Fin 4 → ℂ) :
    potentialEnergyC 1 m4 z = ∑ e : Fin 6, (distEdge z e)⁻¹ := by
  unfold potentialEnergyC m4
  rw [Fin.sum_univ_four, Fin.sum_univ_six]
  have h0 : (univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have h1 : (univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have h2 : (univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have h3 : (univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  rw [h0, h1, h2, h3]
  simp [Finset.mem_singleton, distEdge, sqDistPair, Matrix.cons_val]
  rw [norm_sub_rev (z 0) (z 1), norm_sub_rev (z 0) (z 2), norm_sub_rev (z 0) (z 3),
      norm_sub_rev (z 1) (z 2), norm_sub_rev (z 1) (z 3), norm_sub_rev (z 2) (z 3)]
  ring

/-- **Unconditional Unit-Inertia Equal-Mass Potential Bound (`54 ≤ U²`, `0 sorry`):**
For four unit masses at centered unit inertia `I(z) = 1`, `54 ≤ U(z)²`. -/
theorem unit_inertia_four_equal_U_sq_ge_54 {z : Fin 4 → ℂ}
    (hcoll : Function.Injective z) (hc : centerOfMassC m4 z = 0)
    (hI : momentOfInertiaC m4 z = 1) :
    54 ≤ potentialEnergyC 1 m4 z ^ 2 := by
  let r : Fin 6 → ℝ := distEdge z
  have hr_pos : ∀ e : Fin 6, 0 < r e := fun e =>
    norm_pos_iff.mpr (sub_ne_zero.mpr (hcoll.ne (sqDistPair_fst_ne_snd e).symm))
  have hsum_r2 : (∑ e : Fin 6, (r e) ^ 2) = 4 := by
    dsimp [r]; rw [unit4_sum_sqDist_eq_four_inertia hc, hI, mul_one]
  have hU_eq : potentialEnergyC 1 m4 z = ∑ e : Fin 6, (r e)⁻¹ :=
    unit4_potential_eq_sum_inv z
  have hcs1 : (36 : ℝ) ≤ (∑ e : Fin 6, r e) * (∑ e : Fin 6, (r e)⁻¹) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 6))
      (fun e => Real.sqrt (r e)) (fun e => (Real.sqrt (r e))⁻¹)
    have hlhs : (∑ e : Fin 6, Real.sqrt (r e) * (Real.sqrt (r e))⁻¹) = 6 := by
      have h1 : ∀ e : Fin 6, Real.sqrt (r e) * (Real.sqrt (r e))⁻¹ = 1 := fun e =>
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hr_pos e)).ne'
      simp [h1]
    have hrhs1 : (∑ e : Fin 6, (Real.sqrt (r e)) ^ 2) = ∑ e : Fin 6, r e :=
      sum_congr rfl fun e _ => Real.sq_sqrt (hr_pos e).le
    have hrhs2 : (∑ e : Fin 6, ((Real.sqrt (r e))⁻¹) ^ 2) = ∑ e : Fin 6, (r e)⁻¹ :=
      sum_congr rfl fun e _ => by rw [inv_pow, Real.sq_sqrt (hr_pos e).le]
    rw [hlhs, hrhs1, hrhs2] at h
    norm_num at h
    exact h
  have hcs2 : (∑ e : Fin 6, r e) ^ 2 ≤ 24 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 6)) (fun _ => (1 : ℝ)) r
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one, hsum_r2] at h
    linarith
  rw [hU_eq]
  have h1296 : (36 : ℝ) ^ 2 ≤ ((∑ e : Fin 6, r e) * (∑ e : Fin 6, (r e)⁻¹)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hcs1 2
  have h24U2 : ((∑ e : Fin 6, r e) * (∑ e : Fin 6, (r e)⁻¹)) ^ 2 ≤
      24 * (∑ e : Fin 6, (r e)⁻¹) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hcs2 (sq_nonneg _)
  linarith

/-! ## 3. Unconditional Proof of `sqDistZariskiDim a b z ≤ 3` (`dim_le_three`, `0 sorry`) -/

/-- Cleared integer-coefficient planar Gram cubic `4 * det Gram` (`0` fractions!). -/
noncomputable def planarGramClearedMvPoly6 : MvPolynomial (Fin 6) ℂ :=
  let r1sq : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 0
  let b1sq : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 5
  let r2sq : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 1
  let b2sq : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 4
  let r3sq : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 2
  let b3sq : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 3
  let G01 := r1sq + r2sq - b3sq
  let G02 := r1sq + r3sq - b2sq
  let G12 := r2sq + r3sq - b1sq
  r1sq * (4 * r2sq * r3sq - G12 * G12) -
    r3sq * G01 * G01 - r2sq * G02 * G02 + G01 * G02 * G12

lemma aeval_planarGramClearedMvPoly6_sqDistVec (z : Fin 4 → ℂ) :
    MvPolynomial.aeval (sqDistVec z) planarGramClearedMvPoly6 = 0 := by
  let s : Fin 6 → ℝ := fun e => (distEdge z e) ^ 2
  have hs : ∀ e : Fin 6, sqDistVec z e = (s e : ℂ) := fun _ => rfl
  let x1 : ℝ := (z 1 - z 0).re; let y1 : ℝ := (z 1 - z 0).im
  let x2 : ℝ := (z 2 - z 0).re; let y2 : ℝ := (z 2 - z 0).im
  let x3 : ℝ := (z 3 - z 0).re; let y3 : ℝ := (z 3 - z 0).im
  have hs0 : s 0 = x1 ^ 2 + y1 ^ 2 := by
    dsimp [s, distEdge, sqDistPair, Matrix.cons_val, x1, y1]
    simp only [← dotC_self_eq_norm_sq, dotC, Complex.sub_re, Complex.sub_im]; ring
  have hs1 : s 1 = x2 ^ 2 + y2 ^ 2 := by
    dsimp [s, distEdge, sqDistPair, Matrix.cons_val, x2, y2]
    simp only [← dotC_self_eq_norm_sq, dotC, Complex.sub_re, Complex.sub_im]; ring
  have hs2 : s 2 = x3 ^ 2 + y3 ^ 2 := by
    dsimp [s, distEdge, sqDistPair, Matrix.cons_val, x3, y3]
    simp only [← dotC_self_eq_norm_sq, dotC, Complex.sub_re, Complex.sub_im]; ring
  have hg01 : s 0 + s 1 - s 3 = 2 * (x1 * x2 + y1 * y2) := by
    dsimp [s, distEdge, sqDistPair, Matrix.cons_val, x1, y1, x2, y2]
    simp only [← dotC_self_eq_norm_sq, dotC, Complex.sub_re, Complex.sub_im]; ring
  have hg02 : s 0 + s 2 - s 4 = 2 * (x1 * x3 + y1 * y3) := by
    dsimp [s, distEdge, sqDistPair, Matrix.cons_val, x1, y1, x3, y3]
    simp only [← dotC_self_eq_norm_sq, dotC, Complex.sub_re, Complex.sub_im]; ring
  have hg12 : s 1 + s 2 - s 5 = 2 * (x2 * x3 + y2 * y3) := by
    dsimp [s, distEdge, sqDistPair, Matrix.cons_val, x2, y2, x3, y3]
    simp only [← dotC_self_eq_norm_sq, dotC, Complex.sub_re, Complex.sub_im]; ring
  have hreal :
      s 0 * (4 * s 1 * s 2 - (s 1 + s 2 - s 5) * (s 1 + s 2 - s 5)) -
        s 2 * (s 0 + s 1 - s 3) * (s 0 + s 1 - s 3) -
        s 1 * (s 0 + s 2 - s 4) * (s 0 + s 2 - s 4) +
        (s 0 + s 1 - s 3) * (s 0 + s 2 - s 4) * (s 1 + s 2 - s 5) = 0 := by
    rw [hg01, hg02, hg12, hs0, hs1, hs2]
    ring
  have hcast : ((s 0 * (4 * s 1 * s 2 - (s 1 + s 2 - s 5) * (s 1 + s 2 - s 5)) -
        s 2 * (s 0 + s 1 - s 3) * (s 0 + s 1 - s 3) -
        s 1 * (s 0 + s 2 - s 4) * (s 0 + s 2 - s 4) +
        (s 0 + s 1 - s 3) * (s 0 + s 2 - s 4) * (s 1 + s 2 - s 5) : ℝ) : ℂ) = 0 := by
    rw [hreal, Complex.ofReal_zero]
  unfold planarGramClearedMvPoly6
  simp only [map_add, map_sub, map_mul, map_ofNat, MvPolynomial.aeval_X, hs]
  simpa only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using hcast

noncomputable def inertiaSumMvPoly6 : MvPolynomial (Fin 6) ℂ :=
  (∑ e : Fin 6, MvPolynomial.X e) - MvPolynomial.C 4

lemma aeval_inertiaSumMvPoly6_sqDistVec {z : Fin 4 → ℂ}
    (hc : centerOfMassC m4 z = 0) (hI : momentOfInertiaC m4 z = 1) :
    MvPolynomial.aeval (sqDistVec z) inertiaSumMvPoly6 = 0 := by
  unfold inertiaSumMvPoly6
  simp only [map_sub, map_sum, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  have h4 := unit4_sum_sqDist_eq_four_inertia hc
  rw [hI, mul_one] at h4
  have hc4 : (∑ x : Fin 6, sqDistVec z x) = ((∑ e : Fin 6, (distEdge z e) ^ 2 : ℝ) : ℂ) := by
    dsimp [sqDistVec_apply]; push_cast; rfl
  rw [hc4, h4]; simp

/-! ### 6-Level Quadratic-Extension Norm Tower `QuadTower` for `potentialClearingMvPoly6` -/

abbrev QuadTower (A : Type*) (n : ℕ) : Type _ :=
  Nat.rec (motive := fun _ => Type _) A (fun _ T => T × T) n

def zeroQT {A : Type*} [Zero A] : ∀ k, QuadTower A k
  | 0 => 0
  | k + 1 => (zeroQT k, zeroQT k)

def constQT {A : Type*} [Zero A] : ∀ k, A → QuadTower A k
  | 0, a => a
  | k + 1, a => (constQT k a, zeroQT k)

def addQT {A : Type*} [Add A] : ∀ k, QuadTower A k → QuadTower A k → QuadTower A k
  | 0, x, y => x + y
  | k + 1, x, y => (addQT k x.1 y.1, addQT k x.2 y.2)

def subQT {A : Type*} [Sub A] : ∀ k, QuadTower A k → QuadTower A k → QuadTower A k
  | 0, x, y => x - y
  | k + 1, x, y => (subQT k x.1 y.1, subQT k x.2 y.2)

def smulBaseQT {A : Type*} [Mul A] (c : A) : ∀ k, QuadTower A k → QuadTower A k
  | 0, x => c * x
  | k + 1, x => (smulBaseQT c k x.1, smulBaseQT c k x.2)

def mulQT {A : Type*} [CommRing A] (s : ℕ → A) :
    ∀ k, QuadTower A k → QuadTower A k → QuadTower A k
  | 0, x, y => x * y
  | k + 1, x, y =>
    (addQT k (mulQT s k x.1 y.1) (smulBaseQT (s k) k (mulQT s k x.2 y.2)),
     addQT k (mulQT s k x.1 y.2) (mulQT s k x.2 y.1))

def genQT {A : Type*} [CommRing A] : ∀ (n : ℕ), Fin n → QuadTower A n
  | 0, i => Fin.elim0 i
  | k + 1, i =>
    if h : i.1 < k then
      (genQT k ⟨i.1, h⟩, zeroQT k)
    else
      (zeroQT k, constQT k 1)

def normStepQT {A : Type*} [CommRing A] (s : ℕ → A) (k : ℕ)
    (x : QuadTower A (k + 1)) : QuadTower A k :=
  subQT k (mulQT s k x.1 x.1) (smulBaseQT (s k) k (mulQT s k x.2 x.2))

def normAllQT {A : Type*} [CommRing A] (s : ℕ → A) : ∀ k, QuadTower A k → A
  | 0, x => x
  | k + 1, x => normAllQT s k (normStepQT s k x)

def evalQT {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R) (r : ℕ → R) :
    ∀ k, QuadTower A k → R
  | 0, a => φ a
  | k + 1, x => evalQT φ r k x.1 + r k * evalQT φ r k x.2

lemma evalQT_zero {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R) (r : ℕ → R) :
    ∀ k, evalQT φ r k (zeroQT k) = 0
  | 0 => map_zero φ
  | k + 1 => by dsimp [zeroQT, evalQT]; rw [evalQT_zero φ r k]; ring

lemma evalQT_const {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R) (r : ℕ → R) (a : A) :
    ∀ k, evalQT φ r k (constQT k a) = φ a
  | 0 => rfl
  | k + 1 => by dsimp [constQT, evalQT]; rw [evalQT_const φ r a k, evalQT_zero φ r k]; ring

lemma evalQT_add {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R) (r : ℕ → R) :
    ∀ k (x y : QuadTower A k), evalQT φ r k (addQT k x y) = evalQT φ r k x + evalQT φ r k y
  | 0, x, y => map_add φ x y
  | k + 1, x, y => by
    dsimp [addQT, evalQT]; rw [evalQT_add φ r k, evalQT_add φ r k]; ring

lemma evalQT_sub {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R) (r : ℕ → R) :
    ∀ k (x y : QuadTower A k), evalQT φ r k (subQT k x y) = evalQT φ r k x - evalQT φ r k y
  | 0, x, y => map_sub φ x y
  | k + 1, x, y => by
    dsimp [subQT, evalQT]; rw [evalQT_sub φ r k, evalQT_sub φ r k]; ring

lemma evalQT_smulBase {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R) (r : ℕ → R) (c : A) :
    ∀ k (x : QuadTower A k), evalQT φ r k (smulBaseQT c k x) = φ c * evalQT φ r k x
  | 0, x => map_mul φ c x
  | k + 1, x => by
    dsimp [smulBaseQT, evalQT]; rw [evalQT_smulBase φ r c k, evalQT_smulBase φ r c k]; ring

lemma evalQT_mul {A R : Type*} [CommRing A] [CommRing R] (s : ℕ → A) (φ : A →+* R) (r : ℕ → R)
    (hr : ∀ j, (r j) ^ 2 = φ (s j)) :
    ∀ k (x y : QuadTower A k),
      evalQT φ r k (mulQT s k x y) = evalQT φ r k x * evalQT φ r k y
  | 0, x, y => map_mul φ x y
  | k + 1, x, y => by
    dsimp [mulQT, evalQT]
    rw [evalQT_add, evalQT_add, evalQT_smulBase,
        evalQT_mul s φ r hr k, evalQT_mul s φ r hr k,
        evalQT_mul s φ r hr k, evalQT_mul s φ r hr k, ← hr k]
    ring

lemma evalQT_congr_r {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R)
    {r1 r2 : ℕ → R} :
    ∀ k (_h : ∀ j < k, r1 j = r2 j) (x : QuadTower A k),
      evalQT φ r1 k x = evalQT φ r2 k x
  | 0, _, _ => rfl
  | k + 1, h, x => by
    dsimp [evalQT]
    rw [evalQT_congr_r φ k (fun j hj => h j (Nat.lt_succ_of_lt hj)) x.1,
        evalQT_congr_r φ k (fun j hj => h j (Nat.lt_succ_of_lt hj)) x.2,
        h k (Nat.lt_succ_self k)]

lemma evalQT_gen {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R) (r : ℕ → R) :
    ∀ (n : ℕ) (i : Fin n), evalQT φ r n (genQT n i) = r i.1
  | 0, i => Fin.elim0 i
  | k + 1, i => by
    dsimp [genQT]
    split_ifs with h
    · dsimp [evalQT]; rw [evalQT_gen φ r k ⟨i.1, h⟩, evalQT_zero]; ring
    · have hi : i.1 = k := by omega
      dsimp [evalQT]; rw [evalQT_zero, evalQT_const, map_one, hi]; ring

lemma evalQT_normStep {A R : Type*} [CommRing A] [CommRing R] (s : ℕ → A) (φ : A →+* R)
    (r : ℕ → R) (hr : ∀ j, (r j) ^ 2 = φ (s j)) (k : ℕ) (x : QuadTower A (k + 1)) :
    let r_neg : ℕ → R := fun j => if j = k then -r k else r j
    evalQT φ r k (normStepQT s k x) =
      evalQT φ r (k + 1) x * evalQT φ r_neg (k + 1) x := by
  intro r_neg
  dsimp [normStepQT, evalQT]
  have hc1 : evalQT φ r_neg k x.1 = evalQT φ r k x.1 :=
    evalQT_congr_r φ k (fun j hj => by dsimp [r_neg]; simp [Nat.ne_of_lt hj]) x.1
  have hc2 : evalQT φ r_neg k x.2 = evalQT φ r k x.2 :=
    evalQT_congr_r φ k (fun j hj => by dsimp [r_neg]; simp [Nat.ne_of_lt hj]) x.2
  have hrk : r_neg k = -r k := by dsimp [r_neg]; simp
  rw [hc1, hc2, hrk, evalQT_sub, evalQT_smulBase, evalQT_mul s φ r hr k,
      evalQT_mul s φ r hr k, ← hr k]
  ring

lemma normAllQT_eq_zero_iff {A R : Type*} [CommRing A] [CommRing R] [NoZeroDivisors R]
    (s : ℕ → A) (φ : A →+* R) (r : ℕ → R) (hr : ∀ j, (r j) ^ 2 = φ (s j)) :
    ∀ k (x : QuadTower A k),
      φ (normAllQT s k x) = 0 ↔
        ∃ ε : ℕ → Bool, evalQT φ (fun j => if ε j then r j else -r j) k x = 0
  | 0, x => by
    dsimp [normAllQT, evalQT]
    exact ⟨fun h => ⟨fun _ => true, h⟩, fun ⟨_, h⟩ => h⟩
  | k + 1, x => by
    dsimp [normAllQT]
    rw [normAllQT_eq_zero_iff s φ r hr k (normStepQT s k x)]
    constructor
    · rintro ⟨ε, hε⟩
      let rε : ℕ → R := fun j => if ε j then r j else -r j
      have hrε : ∀ j, (rε j) ^ 2 = φ (s j) := fun j => by
        dsimp [rε]; split_ifs <;> simp [hr j]
      rw [evalQT_normStep s φ rε hrε k x] at hε
      rcases mul_eq_zero.mp hε with hpos | hneg
      · exact ⟨ε, hpos⟩
      · refine ⟨fun j => if j = k then !ε k else ε j, ?_⟩
        refine (evalQT_congr_r φ (k + 1) (fun j _ => ?_) x).trans hneg
        by_cases hjk : j = k
        · dsimp [rε]; simp only [hjk, ↓reduceIte]; cases ε k <;> simp
        · dsimp [rε]; simp only [hjk, ↓reduceIte]
    · rintro ⟨ε, hε⟩
      refine ⟨ε, ?_⟩
      let rε : ℕ → R := fun j => if ε j then r j else -r j
      have hrε : ∀ j, (rε j) ^ 2 = φ (s j) := fun j => by
        dsimp [rε]; split_ifs <;> simp [hr j]
      rw [evalQT_normStep s φ rε hrε k x, hε, zero_mul]

noncomputable def potentialVarSeq : ℕ → MvPolynomial (Fin 6) ℂ :=
  fun j => if h : j < 6 then MvPolynomial.X ⟨j, h⟩ else 0

noncomputable def potentialRelQT (U0 : ℝ) : QuadTower (MvPolynomial (Fin 6) ℂ) 6 :=
  let g : Fin 6 → QuadTower (MvPolynomial (Fin 6) ℂ) 6 := genQT 6
  let m := mulQT potentialVarSeq 6
  let all6 := m (g 0) (m (g 1) (m (g 2) (m (g 3) (m (g 4) (g 5)))))
  let p0 := m (g 1) (m (g 2) (m (g 3) (m (g 4) (g 5))))
  let p1 := m (g 0) (m (g 2) (m (g 3) (m (g 4) (g 5))))
  let p2 := m (g 0) (m (g 1) (m (g 3) (m (g 4) (g 5))))
  let p3 := m (g 0) (m (g 1) (m (g 2) (m (g 4) (g 5))))
  let p4 := m (g 0) (m (g 1) (m (g 2) (m (g 3) (g 5))))
  let p5 := m (g 0) (m (g 1) (m (g 2) (m (g 3) (g 4))))
  let sum5 := addQT 6 p0 (addQT 6 p1 (addQT 6 p2 (addQT 6 p3 (addQT 6 p4 p5))))
  subQT 6 (smulBaseQT (MvPolynomial.C (U0 : ℂ)) 6 all6) sum5

noncomputable def potentialClearingMvPoly6 (U0 : ℝ) : MvPolynomial (Fin 6) ℂ :=
  normAllQT potentialVarSeq 6 (potentialRelQT U0)

lemma aeval_potentialClearingMvPoly6_eq_zero_iff (U0 : ℝ) (r : Fin 6 → ℂ) :
    MvPolynomial.aeval (fun e : Fin 6 => (r e) ^ 2) (potentialClearingMvPoly6 U0) = 0 ↔
      ∃ ε : Fin 6 → Bool,
        (let r' : Fin 6 → ℂ := fun e => if ε e then r e else -r e
         (U0 : ℂ) * (r' 0 * (r' 1 * (r' 2 * (r' 3 * (r' 4 * r' 5))))) -
          (r' 1 * (r' 2 * (r' 3 * (r' 4 * r' 5))) +
           (r' 0 * (r' 2 * (r' 3 * (r' 4 * r' 5))) +
            (r' 0 * (r' 1 * (r' 3 * (r' 4 * r' 5))) +
             (r' 0 * (r' 1 * (r' 2 * (r' 4 * r' 5))) +
              (r' 0 * (r' 1 * (r' 2 * (r' 3 * r' 5))) +
               r' 0 * (r' 1 * (r' 2 * (r' 3 * r' 4)))))))) = 0) := by
  let φ : MvPolynomial (Fin 6) ℂ →+* ℂ :=
    (MvPolynomial.aeval (fun e : Fin 6 => (r e) ^ 2)).toRingHom
  let r_nat : ℕ → ℂ := fun j => if h : j < 6 then r ⟨j, h⟩ else 0
  have hr_nat : ∀ j, (r_nat j) ^ 2 = φ (potentialVarSeq j) := by
    intro j; dsimp [r_nat, potentialVarSeq, φ]
    by_cases hj : j < 6 <;> simp [hj]
  unfold potentialClearingMvPoly6
  change φ (normAllQT potentialVarSeq 6 (potentialRelQT U0)) = 0 ↔ _
  rw [normAllQT_eq_zero_iff potentialVarSeq φ r_nat hr_nat 6 (potentialRelQT U0)]
  have hev : ∀ (ε : ℕ → Bool),
      evalQT φ (fun j => if ε j then r_nat j else -r_nat j) 6 (potentialRelQT U0) =
        (let r' : Fin 6 → ℂ := fun e => if ε e.1 then r e else -r e
         (U0 : ℂ) * (r' 0 * (r' 1 * (r' 2 * (r' 3 * (r' 4 * r' 5))))) -
          (r' 1 * (r' 2 * (r' 3 * (r' 4 * r' 5))) +
           (r' 0 * (r' 2 * (r' 3 * (r' 4 * r' 5))) +
            (r' 0 * (r' 1 * (r' 3 * (r' 4 * r' 5))) +
             (r' 0 * (r' 1 * (r' 2 * (r' 4 * r' 5))) +
              (r' 0 * (r' 1 * (r' 2 * (r' 3 * r' 5))) +
               r' 0 * (r' 1 * (r' 2 * (r' 3 * r' 4))))))))) := by
    intro ε
    let rε : ℕ → ℂ := fun j => if ε j then r_nat j else -r_nat j
    let r' : Fin 6 → ℂ := fun e => if ε e.1 then r e else -r e
    have hrε : ∀ j, (rε j) ^ 2 = φ (potentialVarSeq j) := fun j => by
      dsimp [rε]; split_ifs <;> simp [hr_nat j]
    have hg : ∀ e : Fin 6, evalQT φ rε 6 (genQT 6 e) = r' e := fun e => by
      rw [evalQT_gen]; dsimp [rε, r_nat, r']; simp only [e.2, ↓reduceIte]
    change evalQT φ rε 6 (potentialRelQT U0) = _
    unfold potentialRelQT
    dsimp only
    simp only [evalQT_sub, evalQT_smulBase, evalQT_add, evalQT_mul potentialVarSeq φ rε hrε 6, hg]
    have hφU : φ (MvPolynomial.C (U0 : ℂ)) = (U0 : ℂ) := by simp [φ]
    rw [hφU]
  constructor
  · rintro ⟨ε, h0⟩
    refine ⟨fun e => ε e.1, ?_⟩
    have h1 := hev ε
    rw [h0] at h1
    exact h1.symm
  · rintro ⟨ε6, h0⟩
    let ε : ℕ → Bool := fun j => if h : j < 6 then ε6 ⟨j, h⟩ else true
    refine ⟨ε, ?_⟩
    rw [hev ε]
    have h_pt : ∀ e : Fin 6,
        (if ε e.1 then r e else -r e) = (if ε6 e then r e else -r e) := by
      intro e; simp only [ε, e.2, ↓reduceDIte]
    dsimp only at h0 ⊢
    simp only [h_pt]
    exact h0

lemma potentialClearingMvPoly6_mem_vanishingIdeal {a b U0 : ℝ} {z : ℝ → Fin 4 → ℂ}
    (hcoll : ∀ t ∈ Ioo a b, Function.Injective (z t))
    (hU : ∀ t ∈ Ioo a b, potentialEnergyC 1 m4 (z t) = U0) :
    potentialClearingMvPoly6 U0 ∈ sqDistVanishingIdeal a b z := by
  rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
  rintro _ ⟨t, ht, rfl⟩
  dsimp only [Function.comp_apply]
  let r : Fin 6 → ℂ := fun e => (distEdge (z t) e : ℂ)
  have hsq : sqDistVec (z t) = fun e => (r e) ^ 2 := by
    funext e; dsimp [sqDistVec_apply, r]; push_cast; ring
  rw [hsq, aeval_potentialClearingMvPoly6_eq_zero_iff]
  refine ⟨fun _ => true, ?_⟩
  simp only [↓reduceIte]
  have hU_t := hU t ht
  rw [unit4_potential_eq_sum_inv (z t), Fin.sum_univ_six] at hU_t
  have hpos : ∀ e : Fin 6, distEdge (z t) e ≠ 0 := fun e =>
    (norm_pos_iff.mpr (sub_ne_zero.mpr ((hcoll t ht).ne (sqDistPair_fst_ne_snd e).symm))).ne'
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
  have h3 := hpos 3; have h4 := hpos 4; have h5 := hpos 5
  have hclr_r : U0 * (distEdge (z t) 0 * (distEdge (z t) 1 * (distEdge (z t) 2 *
        (distEdge (z t) 3 * (distEdge (z t) 4 * distEdge (z t) 5))))) -
      (distEdge (z t) 1 * (distEdge (z t) 2 * (distEdge (z t) 3 * (distEdge (z t) 4 * distEdge (z t) 5))) +
       (distEdge (z t) 0 * (distEdge (z t) 2 * (distEdge (z t) 3 * (distEdge (z t) 4 * distEdge (z t) 5))) +
        (distEdge (z t) 0 * (distEdge (z t) 1 * (distEdge (z t) 3 * (distEdge (z t) 4 * distEdge (z t) 5))) +
         (distEdge (z t) 0 * (distEdge (z t) 1 * (distEdge (z t) 2 * (distEdge (z t) 4 * distEdge (z t) 5))) +
          (distEdge (z t) 0 * (distEdge (z t) 1 * (distEdge (z t) 2 * (distEdge (z t) 3 * distEdge (z t) 5))) +
           distEdge (z t) 0 * (distEdge (z t) 1 * (distEdge (z t) 2 * (distEdge (z t) 3 * distEdge (z t) 4)))))))) = 0 := by
    rw [← hU_t]
    field_simp [h0, h1, h2, h3, h4, h5]
    ring
  dsimp [r]
  exact_mod_cast hclr_r

noncomputable def collisionWitnessSq : Fin 6 → ℂ
  | 0 => 0
  | 1 => (3 / 4 : ℂ)
  | 2 => (3 / 4 : ℂ)
  | 3 => (3 / 4 : ℂ)
  | 4 => (3 / 4 : ℂ)
  | 5 => 1

lemma aeval_potentialClearingMvPoly6_witness_ne_zero (U0 : ℝ) :
    MvPolynomial.aeval collisionWitnessSq (potentialClearingMvPoly6 U0) ≠ 0 := by
  let c : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  have hc_sq : c ^ 2 = (3 / 4 : ℂ) := by
    dsimp [c]; push_cast
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc ((Real.sqrt 3 : ℂ) / 2) ^ 2 = ((Real.sqrt 3 ^ 2 : ℝ) : ℂ) / 4 := by push_cast; ring
      _ = (3 / 4 : ℂ) := by rw [h3]; norm_num
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0] at hc_sq; norm_num at hc_sq
  let r : Fin 6 → ℂ
    | 0 => 0
    | 1 => c
    | 2 => c
    | 3 => c
    | 4 => c
    | 5 => 1
  have hr_sq : (fun e : Fin 6 => (r e) ^ 2) = collisionWitnessSq := by
    funext e; fin_cases e <;> simp [r, collisionWitnessSq, hc_sq]
  rw [← hr_sq]
  intro hzero
  rw [aeval_potentialClearingMvPoly6_eq_zero_iff] at hzero
  rcases hzero with ⟨ε, hε⟩
  dsimp only at hε
  have hr0 : (if ε 0 then r 0 else -r 0) = 0 := by dsimp [r]; split_ifs <;> simp
  have hne1 : (if ε 1 then r 1 else -r 1) ≠ 0 := by dsimp [r]; split_ifs <;> simp [hc_ne]
  have hne2 : (if ε 2 then r 2 else -r 2) ≠ 0 := by dsimp [r]; split_ifs <;> simp [hc_ne]
  have hne3 : (if ε 3 then r 3 else -r 3) ≠ 0 := by dsimp [r]; split_ifs <;> simp [hc_ne]
  have hne4 : (if ε 4 then r 4 else -r 4) ≠ 0 := by dsimp [r]; split_ifs <;> simp [hc_ne]
  have hne5 : (if ε 5 then r 5 else -r 5) ≠ 0 := by dsimp [r]; split_ifs <;> norm_num
  rw [hr0] at hε
  simp only [zero_mul, mul_zero, add_zero, zero_sub, neg_eq_zero] at hε
  exact mul_ne_zero hne1 (mul_ne_zero hne2 (mul_ne_zero hne3 (mul_ne_zero hne4 hne5))) hε

/-! ### Irreducibility of `gramMonicPoly` over `MvPolynomial (Fin 4) ℂ` -/

private lemma no_poly_root_gramSpec (r : Polynomial ℂ) :
    2 * Polynomial.X * (r - 1) * (r - 4) + r * (r - 2) ^ 2 ≠ 0 := by
  intro h0
  have hev0 := congrArg (Polynomial.eval 0) h0
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one,
    Polynomial.eval_zero, mul_zero, zero_mul, zero_add] at hev0
  have hr0_cases : Polynomial.eval 0 r = 0 ∨ Polynomial.eval 0 r = 2 := by
    rcases mul_eq_zero.mp hev0 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp h))
  by_cases hd0 : r.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at h0 hr0_cases
    simp only [Polynomial.eval_C] at hr0_cases
    have hev1 := congrArg (Polynomial.eval 1) h0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat,
      Polynomial.eval_one, Polynomial.eval_zero] at hev1
    rcases hr0_cases with hc0 | hc2
    · rw [hc0] at hev1; norm_num at hev1
    · rw [hc2] at hev1; norm_num at hev1
  · have hr_ne : r ≠ 0 := fun hz => by simp [hz] at hd0
    have hdeg_sub : ∀ c : ℂ, (r - Polynomial.C c).natDegree = r.natDegree := fun c =>
      Polynomial.natDegree_sub_C
    have hsub_ne : ∀ c : ℂ, r - Polynomial.C c ≠ 0 := fun c hc_eq => by
      have h := hdeg_sub c; rw [hc_eq, Polynomial.natDegree_zero] at h; exact hd0 h.symm
    have h1_eq : (1 : Polynomial ℂ) = Polynomial.C 1 := rfl
    have h2_eq : (2 : Polynomial ℂ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
    have h4_eq : (4 : Polynomial ℂ) = Polynomial.C 4 := (map_ofNat Polynomial.C 4).symm
    have h2X_ne : (2 * Polynomial.X : Polynomial ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) Polynomial.X_ne_zero
    have heq_neg : 2 * Polynomial.X * (r - 1) * (r - 4) = -(r * (r - 2) ^ 2) :=
      eq_neg_of_add_eq_zero_left h0
    have hdeg_lhs : (2 * Polynomial.X * (r - 1) * (r - 4)).natDegree = 2 * r.natDegree + 1 := by
      have hdeg2X : (2 * Polynomial.X : Polynomial ℂ).natDegree = 1 := by
        rw [h2_eq, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
      rw [Polynomial.natDegree_mul (mul_ne_zero h2X_ne (h1_eq ▸ hsub_ne 1)) (h4_eq ▸ hsub_ne 4),
          Polynomial.natDegree_mul h2X_ne (h1_eq ▸ hsub_ne 1),
          hdeg2X, h1_eq, h4_eq, hdeg_sub 1, hdeg_sub 4]
      omega
    have hdeg_rhs : (-(r * (r - 2) ^ 2)).natDegree = 3 * r.natDegree := by
      rw [Polynomial.natDegree_neg,
          Polynomial.natDegree_mul hr_ne (pow_ne_zero 2 (h2_eq ▸ hsub_ne 2)),
          Polynomial.natDegree_pow, h2_eq, hdeg_sub 2]
      omega
    have hd1 : r.natDegree = 1 := by
      have h := congrArg Polynomial.natDegree heq_neg
      rw [hdeg_lhs, hdeg_rhs] at h; omega
    let a : ℂ := r.coeff 1
    let b : ℂ := r.coeff 0
    have hr_lin : r = Polynomial.C a * Polynomial.X + Polynomial.C b :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hd1.le
    rw [hr_lin] at h0 hr0_cases hd1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, zero_add] at hr0_cases
    have ha_ne : a ≠ 0 := by
      intro ha0
      rw [ha0, Polynomial.C_0, zero_mul, zero_add, Polynomial.natDegree_C] at hd1
      omega
    have hev_p1 := congrArg (Polynomial.eval 1) h0
    have hev_m1 := congrArg (Polynomial.eval (-1)) h0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_zero] at hev_p1 hev_m1
    rcases hr0_cases with hb0 | hb2
    · rw [hb0] at hev_p1 hev_m1
      have hsum : a * (2 * a + 5) = 0 := by linear_combination -(1 / 4 : ℂ) * (hev_p1 + hev_m1)
      have ha_val : a = -(5 / 2 : ℂ) := by
        have h2a := (mul_eq_zero.mp hsum).resolve_left ha_ne
        linear_combination (1 / 2 : ℂ) * h2a
      rw [ha_val] at hev_p1
      norm_num at hev_p1
    · rw [hb2] at hev_p1 hev_m1
      have hsum : a * (a - 1) = 0 := by linear_combination (1 / 4 : ℂ) * (hev_p1 + hev_m1)
      have ha1 : a = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left ha_ne)
      rw [ha1] at hev_p1
      norm_num at hev_p1

noncomputable def gramCoeff2 : MvPolynomial (Fin 4) ℂ :=
  let y1 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0
  let y2 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1
  let y3 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 2
  let y4 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 3
  2 * y1 + 4 * y2 + 4 * y3 + 6 * y4 - 8

noncomputable def gramCoeff1 : MvPolynomial (Fin 4) ℂ :=
  let y1 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0
  let y2 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1
  let y3 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 2
  let y4 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 3
  y1 ^ 2 + 3 * y1 * y2 + 4 * y1 * y3 - y1 * y4 - 8 * y1 +
    3 * y2 ^ 2 + 9 * y2 * y3 + 6 * y2 * y4 - 16 * y2 +
    4 * y3 ^ 2 + 3 * y3 * y4 - 16 * y3 - 8 * y4 + 16

noncomputable def gramCoeff0 : MvPolynomial (Fin 4) ℂ :=
  let y1 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0
  let y2 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1
  let y3 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 2
  let y4 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 3
  (-(y1 ^ 2 * y2) + 2 * y1 ^ 2 * y4 - y1 * y2 ^ 2 - y1 * y2 * y3 - y1 * y2 * y4 + 4 * y1 * y2 -
    y1 * y3 * y4 + 2 * y1 * y4 ^ 2 - 4 * y1 * y4 + 2 * y2 ^ 2 * y3 + 2 * y2 * y3 ^ 2 -
    y2 * y3 * y4 - 4 * y2 * y3 - y3 ^ 2 * y4 - y3 * y4 ^ 2 + 4 * y3 * y4)

noncomputable def gramMonicPoly : Polynomial (MvPolynomial (Fin 4) ℂ) :=
  Polynomial.X ^ 3 + Polynomial.C gramCoeff2 * Polynomial.X ^ 2 +
    Polynomial.C gramCoeff1 * Polynomial.X + Polynomial.C gramCoeff0

lemma gramMonicPoly_monic : gramMonicPoly.Monic := by
  unfold gramMonicPoly
  have hd2 : (Polynomial.C gramCoeff2 * Polynomial.X ^ 2 +
      Polynomial.C gramCoeff1 * Polynomial.X + Polynomial.C gramCoeff0).degree <
      (3 : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 gramCoeff2) (by decide)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le gramCoeff1) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  rw [add_assoc, add_assoc]
  exact Polynomial.monic_X_pow_add (by simpa [add_assoc] using hd2)

lemma gramMonicPoly_natDegree : gramMonicPoly.natDegree = 3 := by
  have hd2 : (Polynomial.C gramCoeff2 * Polynomial.X ^ 2 +
      Polynomial.C gramCoeff1 * Polynomial.X + Polynomial.C gramCoeff0).degree <
      (3 : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 gramCoeff2) (by decide)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le gramCoeff1) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hdeg : gramMonicPoly.degree = 3 := by
    unfold gramMonicPoly
    rw [add_assoc, add_assoc, Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow 3
    · rw [Polynomial.degree_X_pow 3]; simpa [add_assoc] using hd2
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

lemma gramMonicPoly_eval_ne_zero (r : MvPolynomial (Fin 4) ℂ) :
    Polynomial.eval r gramMonicPoly ≠ 0 := by
  intro h0
  let v : Fin 4 → Polynomial ℂ
    | 0 => 2
    | 1 => 2 * Polynomial.X
    | 2 => 0
    | 3 => -Polynomial.X
  let ψ : MvPolynomial (Fin 4) ℂ →+* Polynomial ℂ := (MvPolynomial.aeval v).toRingHom
  have hψ := congrArg ψ h0
  rw [map_zero] at hψ
  unfold gramMonicPoly at hψ
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, map_add, map_mul, map_pow] at hψ
  have hc2 : ψ gramCoeff2 = 2 * Polynomial.X - 4 := by
    dsimp [ψ, gramCoeff2]; simp [v]; ring
  have hc1 : ψ gramCoeff1 = 4 - 10 * Polynomial.X := by
    dsimp [ψ, gramCoeff1]; simp [v]; ring
  have hc0 : ψ gramCoeff0 = 8 * Polynomial.X := by
    dsimp [ψ, gramCoeff0]; simp [v]; ring
  rw [hc2, hc1, hc0] at hψ
  have hspec : 2 * Polynomial.X * (ψ r - 1) * (ψ r - 4) + ψ r * (ψ r - 2) ^ 2 = 0 := by
    linear_combination hψ
  exact no_poly_root_gramSpec (ψ r) hspec

lemma irreducible_gramMonicPoly : Irreducible gramMonicPoly := by
  rw [gramMonicPoly_monic.irreducible_iff_natDegree]
  refine ⟨?_, ?_⟩
  · intro h1
    have hd := congrArg Polynomial.natDegree h1
    rw [gramMonicPoly_natDegree, Polynomial.natDegree_one] at hd
    omega
  · intro f g hf hg hfg
    have hdeg_sum : f.natDegree + g.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hf.ne_zero hg.ne_zero, hfg, gramMonicPoly_natDegree]
    by_contra hnot
    have hf_pos : 0 < f.natDegree := Nat.pos_of_ne_zero fun h => hnot (Or.inl h)
    have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h => hnot (Or.inr h)
    have h1 : f.natDegree = 1 ∨ g.natDegree = 1 := by omega
    rcases h1 with hf1 | hg1
    · let c0 := f.coeff 0
      have hflin : f = Polynomial.X + Polynomial.C c0 := by
        have h := Polynomial.eq_X_add_C_of_natDegree_le_one hf1.le
        have hc1 : f.coeff 1 = 1 := by rw [← hf1]; exact hf.leadingCoeff
        rw [hc1, map_one, one_mul] at h; exact h
      have hev : Polynomial.eval (-c0) gramMonicPoly = 0 := by
        rw [← hfg, hflin, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_mul]
      exact gramMonicPoly_eval_ne_zero (-c0) hev
    · let c0 := g.coeff 0
      have hglin : g = Polynomial.X + Polynomial.C c0 := by
        have h := Polynomial.eq_X_add_C_of_natDegree_le_one hg1.le
        have hc1 : g.coeff 1 = 1 := by rw [← hg1]; exact hg.leadingCoeff
        rw [hc1, map_one, one_mul] at h; exact h
      have hev : Polynomial.eval (-c0) gramMonicPoly = 0 := by
        rw [← hfg, hglin, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, mul_zero]
      exact gramMonicPoly_eval_ne_zero (-c0) hev

/-! ### Projection Chain `Polynomial (MvPolynomial (Fin 4) ℂ) ↠ MvPolynomial (Fin 6) ℂ ⧸ I_Zar` -/

noncomputable def hyperplaneSubstMap :
    Fin 6 → Polynomial (MvPolynomial (Fin 4) ℂ)
  | 0 => Polynomial.X
  | 1 => -Polynomial.X + Polynomial.C (MvPolynomial.X 0)
  | 2 => Polynomial.X + Polynomial.C (MvPolynomial.X 1)
  | 3 => Polynomial.C (MvPolynomial.X 2)
  | 4 => Polynomial.C (MvPolynomial.X 3)
  | 5 => Polynomial.C (4 - MvPolynomial.X 0 - MvPolynomial.X 1 -
            MvPolynomial.X 2 - MvPolynomial.X 3) - Polynomial.X

noncomputable def hyperplaneProjHom :
    MvPolynomial (Fin 6) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin 4) ℂ) :=
  MvPolynomial.aeval hyperplaneSubstMap

lemma hyperplaneProjHom_neg_planarGramCleared :
    hyperplaneProjHom (-planarGramClearedMvPoly6) = gramMonicPoly := by
  unfold hyperplaneProjHom planarGramClearedMvPoly6 gramMonicPoly
    gramCoeff2 gramCoeff1 gramCoeff0
  simp only [map_neg, map_add, map_sub, map_mul, map_ofNat,
    MvPolynomial.aeval_X, hyperplaneSubstMap, Polynomial.C_pow]
  ring

/-- Evaluation at the binary-collision witness `(Y₀ = 0, Y₁ = Y₂ = Y₃ = Y₄ = 3/4)` vanishes on
`gramMonicPoly` and sends `hyperplaneProjHom f` to `aeval collisionWitnessSq f`! -/
private noncomputable def witnessEvalPolyHom :
    Polynomial (MvPolynomial (Fin 4) ℂ) →+* ℂ :=
  Polynomial.eval₂RingHom
    (MvPolynomial.aeval (fun _ : Fin 4 => (3 / 4 : ℂ))).toRingHom 0

private lemma witnessEvalPolyHom_gramMonicPoly :
    witnessEvalPolyHom gramMonicPoly = 0 := by
  unfold gramMonicPoly gramCoeff2 gramCoeff1 gramCoeff0
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  unfold witnessEvalPolyHom
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
  norm_num

private lemma witnessEvalPolyHom_comp_hyperplaneProjHom (f : MvPolynomial (Fin 6) ℂ) :
    witnessEvalPolyHom (hyperplaneProjHom f) = MvPolynomial.aeval collisionWitnessSq f := by
  let α1 : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] ℂ :=
    { witnessEvalPolyHom.comp hyperplaneProjHom.toRingHom with
      commutes' c := by
        change witnessEvalPolyHom (hyperplaneProjHom (MvPolynomial.C c)) = c
        unfold hyperplaneProjHom
        rw [MvPolynomial.aeval_C, Polynomial.algebraMap_apply]
        change Polynomial.eval₂ (MvPolynomial.aeval (fun _ : Fin 4 => (3 / 4 : ℂ))).toRingHom 0
          (Polynomial.C _) = c
        rw [Polynomial.eval₂_C]
        exact (MvPolynomial.aeval (fun _ : Fin 4 => (3 / 4 : ℂ))).commutes c }
  have h_eq : α1 = MvPolynomial.aeval collisionWitnessSq := by
    apply MvPolynomial.algHom_ext; intro e
    have hevX : ∀ k : Fin 6,
        α1 (MvPolynomial.X k) = witnessEvalPolyHom (hyperplaneSubstMap k) := fun k => by
      change witnessEvalPolyHom (hyperplaneProjHom (MvPolynomial.X k)) = _
      unfold hyperplaneProjHom
      rw [MvPolynomial.aeval_X]
    rw [hevX e, MvPolynomial.aeval_X]
    fin_cases e <;>
      (unfold witnessEvalPolyHom hyperplaneSubstMap collisionWitnessSq;
       simp; try norm_num)
  exact DFunLike.congr_fun h_eq f

/-- Top-level wrapper around `Polynomial (MvPolynomial (Fin 4) ℂ) ⧸ Ideal.span {gramMonicPoly}`
so nested `Ideal.Quotient` on `GramQuotRing` has a unique `CommRing` instance with zero diamond. -/
def GramQuotRing : Type :=
  Polynomial (MvPolynomial (Fin 4) ℂ) ⧸ Ideal.span {gramMonicPoly}

noncomputable instance : CommRing GramQuotRing :=
  Ideal.Quotient.commRing (Ideal.span {gramMonicPoly})

noncomputable def mkGramQuot : Polynomial (MvPolynomial (Fin 4) ℂ) →+* GramQuotRing :=
  Ideal.Quotient.mk (Ideal.span {gramMonicPoly})

noncomputable def liftGramQuot {S : Type*} [Semiring S]
    (φ : Polynomial (MvPolynomial (Fin 4) ℂ) →+* S)
    (h : ∀ x ∈ Ideal.span {gramMonicPoly}, φ x = 0) : GramQuotRing →+* S :=
  Ideal.Quotient.lift (Ideal.span {gramMonicPoly}) φ h

lemma liftGramQuot_mk (S : Type*) [Semiring S]
    (φ : Polynomial (MvPolynomial (Fin 4) ℂ) →+* S)
    (h : ∀ x ∈ Ideal.span {gramMonicPoly}, φ x = 0)
    (p : Polynomial (MvPolynomial (Fin 4) ℂ)) :
    liftGramQuot φ h (mkGramQuot p) = φ p :=
  rfl

lemma mkGramQuot_surjective : Function.Surjective mkGramQuot :=
  Ideal.Quotient.mk_surjective

instance : IsDomain GramQuotRing := by
  delta GramQuotRing
  have hprime_el : Prime gramMonicPoly :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_gramMonicPoly
  have hp_ne : gramMonicPoly ≠ 0 := gramMonicPoly_monic.ne_zero
  have : (Ideal.span {gramMonicPoly}).IsPrime :=
    (Ideal.span_singleton_prime hp_ne).mpr hprime_el
  exact Ideal.Quotient.isDomain (Ideal.span {gramMonicPoly})

lemma ringKrullDim_GramQuotRing_le_four : ringKrullDim GramQuotRing ≤ 4 := by
  delta GramQuotRing
  have hdim_R5 : ringKrullDim (Polynomial (MvPolynomial (Fin 4) ℂ)) = 5 := by
    rw [← ringKrullDim_eq_of_ringEquiv (MvPolynomial.finSuccEquiv ℂ 4).toRingEquiv,
        MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℂ]
    simp
  have hp_ne : gramMonicPoly ≠ 0 := gramMonicPoly_monic.ne_zero
  have hsucc := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hp_ne)
  change ringKrullDim (Polynomial (MvPolynomial (Fin 4) ℂ) ⧸ Ideal.span {gramMonicPoly}) + 1 ≤
    ringKrullDim (Polynomial (MvPolynomial (Fin 4) ℂ)) at hsucc
  rw [hdim_R5] at hsucc
  revert hsucc
  generalize ringKrullDim (Polynomial (MvPolynomial (Fin 4) ℂ) ⧸ Ideal.span {gramMonicPoly}) = d
  intro hsucc
  cases d with
  | bot => exact bot_le
  | coe x =>
    cases x with
    | top => exfalso; exact absurd hsucc (by decide)
    | coe n =>
      change (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((5 : ℕ) : ℕ∞) : WithBot ℕ∞) at hsucc
      have hn : n + 1 ≤ 5 := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hsucc)
      change (((n : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((4 : ℕ) : ℕ∞) : WithBot ℕ∞)
      exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (by omega))

/-- **Unconditional Zariski Dimension Upper Bound (`dim_le_three`, `0 sorry`):**
For any centered unit-inertia unit-mass `Fin 4` Newtonian solution `z` on `(a, b)`,
`sqDistZariskiDim a b z ≤ 3`. -/
theorem unit_inertia_four_equal_sqDistZariskiDim_le_three
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1) :
    sqDistZariskiDim a b z ≤ 3 := by
  obtain ⟨_, U0, _, hU_const, _⟩ :=
    constant_inertia_virial (by decide : 2 ≤ 4) hSol hcent hI
  let IZ := sqDistVanishingIdeal a b z
  have hF1_mem : inertiaSumMvPoly6 ∈ IZ := by
    dsimp only [IZ]
    rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨t, ht, rfl⟩
    exact aeval_inertiaSumMvPoly6_sqDistVec (hcent t) (hI t ht)
  have hF2_mem : -planarGramClearedMvPoly6 ∈ IZ := by
    apply IZ.neg_mem
    dsimp only [IZ]
    rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨t, _, rfl⟩
    exact aeval_planarGramClearedMvPoly6_sqDistVec (z t)
  have hF3_mem : potentialClearingMvPoly6 U0 ∈ IZ :=
    potentialClearingMvPoly6_mem_vanishingIdeal hSol.collisionFree hU_const
  -- f3_bar ≠ 0 in the 4-dimensional integral domain GramQuotRing, cutting Krull dimension to ≤ 3!
  let f3_bar : GramQuotRing := mkGramQuot (hyperplaneProjHom (potentialClearingMvPoly6 U0))
  have hf3_bar_ne : f3_bar ≠ 0 := by
    let ev4 : GramQuotRing →+* ℂ :=
      liftGramQuot witnessEvalPolyHom (fun x hx => by
        rw [Ideal.mem_span_singleton] at hx
        rcases hx with ⟨q, rfl⟩
        rw [map_mul, witnessEvalPolyHom_gramMonicPoly, zero_mul])
    intro h0
    have hev0 := congrArg ev4 h0
    rw [map_zero, liftGramQuot_mk, witnessEvalPolyHom_comp_hyperplaneProjHom] at hev0
    exact aeval_potentialClearingMvPoly6_witness_ne_zero U0 hev0
  have hdim_R3 : ringKrullDim (GramQuotRing ⧸ Ideal.span {f3_bar}) ≤ 3 := by
    have hsucc := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hf3_bar_ne)
    have hle4 := hsucc.trans ringKrullDim_GramQuotRing_le_four
    revert hle4
    generalize ringKrullDim (GramQuotRing ⧸ Ideal.span {f3_bar}) = d
    intro hle4
    cases d with
    | bot => exact bot_le
    | coe x =>
      cases x with
      | top => exfalso; exact absurd hle4 (by decide)
      | coe n =>
        change (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((4 : ℕ) : ℕ∞) : WithBot ℕ∞) at hle4
        have hn : n + 1 ≤ 4 := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hle4)
        change (((n : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((3 : ℕ) : ℕ∞) : WithBot ℕ∞)
        exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (by omega))
  -- Construct surjective ring hom Θ2 : (GramQuotRing ⧸ Ideal.span {f3_bar}) ↠ MvPolynomial (Fin 6) ℂ ⧸ IZ!
  let mkZ : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] (MvPolynomial (Fin 6) ℂ ⧸ IZ) :=
    Ideal.Quotient.mkₐ ℂ IZ
  let invY : Fin 4 → (MvPolynomial (Fin 6) ℂ ⧸ IZ)
    | 0 => mkZ (MvPolynomial.X 1 + MvPolynomial.X 0)
    | 1 => mkZ (MvPolynomial.X 2 - MvPolynomial.X 0)
    | 2 => mkZ (MvPolynomial.X 3)
    | 3 => mkZ (MvPolynomial.X 4)
  let Θ_base : MvPolynomial (Fin 4) ℂ →+* (MvPolynomial (Fin 6) ℂ ⧸ IZ) :=
    (MvPolynomial.aeval invY).toRingHom
  let Θ0 : Polynomial (MvPolynomial (Fin 4) ℂ) →+* (MvPolynomial (Fin 6) ℂ ⧸ IZ) :=
    Polynomial.eval₂RingHom Θ_base (mkZ (MvPolynomial.X 0))
  have hΘ0_comp : ∀ f : MvPolynomial (Fin 6) ℂ,
      Θ0 (hyperplaneProjHom f) = mkZ f := by
    let α_comp : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] (MvPolynomial (Fin 6) ℂ ⧸ IZ) :=
      { Θ0.comp hyperplaneProjHom.toRingHom with
        commutes' c := by
          change Θ0 (hyperplaneProjHom (MvPolynomial.C c)) = algebraMap ℂ _ c
          unfold hyperplaneProjHom
          rw [MvPolynomial.aeval_C, Polynomial.algebraMap_apply]
          change Polynomial.eval₂ Θ_base (mkZ (MvPolynomial.X 0)) (Polynomial.C _) = _
          rw [Polynomial.eval₂_C]
          exact (MvPolynomial.aeval invY).commutes c }
    have h_alg : α_comp = mkZ := by
      apply MvPolynomial.algHom_ext; intro e
      have hevX : ∀ k : Fin 6,
          α_comp (MvPolynomial.X k) = Θ0 (hyperplaneSubstMap k) := fun k => by
        change Θ0 (hyperplaneProjHom (MvPolynomial.X k)) = _
        unfold hyperplaneProjHom
        rw [MvPolynomial.aeval_X]
      rw [hevX e]
      have hΘ0_X : Θ0 Polynomial.X = mkZ (MvPolynomial.X 0) := by
        change Polynomial.eval₂ Θ_base (mkZ (MvPolynomial.X 0)) Polynomial.X = _
        exact Polynomial.eval₂_X Θ_base (mkZ (MvPolynomial.X 0))
      have hΘ0_CY : ∀ j : Fin 4, Θ0 (Polynomial.C (MvPolynomial.X j)) = invY j := fun j => by
        change Polynomial.eval₂ Θ_base (mkZ (MvPolynomial.X 0))
          (Polynomial.C (MvPolynomial.X j)) = invY j
        rw [Polynomial.eval₂_C]
        exact MvPolynomial.aeval_X invY j
      fin_cases e
      · dsimp [hyperplaneSubstMap]; exact hΘ0_X
      · dsimp [hyperplaneSubstMap]
        rw [map_add, map_neg, hΘ0_X, hΘ0_CY 0]; dsimp [invY]; rw [map_add]; ring
      · dsimp [hyperplaneSubstMap]
        rw [map_add, hΘ0_X, hΘ0_CY 1]; dsimp [invY]; rw [map_sub]; ring
      · dsimp [hyperplaneSubstMap]; rw [hΘ0_CY 2]
      · dsimp [hyperplaneSubstMap]; rw [hΘ0_CY 3]
      · dsimp [hyperplaneSubstMap]
        simp only [map_sub, map_ofNat, hΘ0_X, hΘ0_CY 0, hΘ0_CY 1, hΘ0_CY 2, hΘ0_CY 3]
        dsimp [invY]
        simp only [map_add, map_sub]
        have hsum0 : mkZ inertiaSumMvPoly6 = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hF1_mem
        unfold inertiaSumMvPoly6 at hsum0
        have hc4 : MvPolynomial.C (4 : ℂ) = (4 : MvPolynomial (Fin 6) ℂ) :=
          map_ofNat MvPolynomial.C 4
        rw [hc4] at hsum0
        simp only [map_sub, Fin.sum_univ_six, map_add, map_ofNat] at hsum0
        linear_combination -hsum0
    exact DFunLike.congr_fun h_alg
  have hΘ0_gram : Θ0 gramMonicPoly = 0 := by
    rw [← hyperplaneProjHom_neg_planarGramCleared, hΘ0_comp]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hF2_mem
  let Θ1 : GramQuotRing →+* (MvPolynomial (Fin 6) ℂ ⧸ IZ) :=
    liftGramQuot Θ0 (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨q, rfl⟩
      rw [map_mul, hΘ0_gram, zero_mul])
  have hΘ1_f3 : Θ1 f3_bar = 0 := by
    change liftGramQuot Θ0 _ (mkGramQuot (hyperplaneProjHom (potentialClearingMvPoly6 U0))) = 0
    rw [liftGramQuot_mk, hΘ0_comp]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hF3_mem
  let Θ2 : (GramQuotRing ⧸ Ideal.span {f3_bar}) →+* (MvPolynomial (Fin 6) ℂ ⧸ IZ) :=
    Ideal.Quotient.lift (Ideal.span {f3_bar}) Θ1 (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨q, rfl⟩
      rw [map_mul, hΘ1_f3, zero_mul])
  have hΘ2_surj : Function.Surjective Θ2 := by
    intro y
    rcases Ideal.Quotient.mk_surjective y with ⟨f, rfl⟩
    refine ⟨Ideal.Quotient.mk (Ideal.span {f3_bar})
      (mkGramQuot (hyperplaneProjHom f)), ?_⟩
    change Θ1 (mkGramQuot (hyperplaneProjHom f)) = mkZ f
    rw [show Θ1 (mkGramQuot (hyperplaneProjHom f)) = Θ0 (hyperplaneProjHom f) from rfl]
    exact hΘ0_comp f
  have hequiv := RingHom.quotientKerEquivOfSurjective hΘ2_surj
  rw [sqDistZariskiDim, ← ringKrullDim_eq_of_ringEquiv hequiv]
  exact (ringKrullDim_quotient_le (RingHom.ker Θ2)).trans hdim_R3

end Saari.EqualMass

namespace Saari

open Set (Ioo)

/-! ## 4. Reduced Three-Field Equal-Mass Closure (`dim_le_three` Eliminated) -/

/-- **Unconditional Velocity-Fiber Bound (`dim_le_three`, `0 sorry`):** exactly the field
`EqualMassPositiveDimClosure.dim_le_three` (`manuscript/main.tex` Section `sec:zariski-closure`,
`saari_equal_mass.tex` Section `sec:d3-exclusion`) under `G = 1`, `m = (1, 1, 1, 1)`, `c(z) = 0`,
`I(z) = 1`. -/
theorem equal_mass_sqDistZariskiDim_le_three :
    ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    sqDistZariskiDim a b z ≤ 3 :=
  fun _ _ _ _ hSol hcent hI =>
    EqualMass.unit_inertia_four_equal_sqDistZariskiDim_le_three hSol hcent hI

/-- The three positive-dimension exclusions `d ∈ {1, 2, 3}` of `EqualMassPositiveDimClosure`, i.e.
that structure without its field `dim_le_three`, which is now the theorem
`equal_mass_sqDistZariskiDim_le_three`. The three fields are verbatim the fields `no_dim_one`,
`no_dim_two`, `no_dim_three` of `EqualMassPositiveDimClosure`. -/
structure EqualMassExclusions : Prop where
  /-- Exclusion of `d = 1` (`saari_equal_mass.tex` Section `sec:cubic-root-finite-triangle` /
  `sec:d1-exclusion-all-degrees` and `manuscript/main.tex` Section `sec:equal-mass-no-orbit-curve`)
  under `G = 1`, `m = (1, 1, 1, 1)`, `c(z) = 0`, `I(z) = 1`, receiving `54 ≤ U(z)²` automatically. -/
  no_dim_one : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    (∀ t ∈ Ioo a b, 54 ≤ potentialEnergyC 1 (fun _ => (1 : ℝ)) (z t) ^ 2) →
    sqDistZariskiDim a b z = 1 → False
  /-- Exclusion of `d = 2` (`manuscript/main.tex` Section `sec:no-equal-mass-orbit-surface`,
  `saari_equal_mass.tex`) under `G = 1`, `m = (1, 1, 1, 1)`, `c(z) = 0`, `I(z) = 1`. -/
  no_dim_two : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    sqDistZariskiDim a b z = 2 → False
  /-- Exclusion of `d = 3` (`manuscript/main.tex` Section `sec:no-dimension-three`,
  `saari_equal_mass.tex` Section `sec:d3-exclusion`) under `G = 1`, `m = (1, 1, 1, 1)`, `c(z) = 0`,
  `I(z) = 1`. -/
  no_dim_three : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    sqDistZariskiDim a b z = 3 → False

/-- The three exclusions alone give the full four-field `EqualMassPositiveDimClosure`. -/
theorem EqualMassExclusions.toEqualMassPositiveDimClosure (H : EqualMassExclusions) :
    EqualMassPositiveDimClosure where
  dim_le_three := equal_mass_sqDistZariskiDim_le_three
  no_dim_one := H.no_dim_one
  no_dim_two := H.no_dim_two
  no_dim_three := H.no_dim_three

/-- `EqualMassPositiveDimClosure` is equivalent to its three exclusion fields. -/
theorem equalMassPositiveDimClosure_iff_exclusions :
    EqualMassPositiveDimClosure ↔ EqualMassExclusions :=
  ⟨fun H => ⟨H.no_dim_one, H.no_dim_two, H.no_dim_three⟩,
    EqualMassExclusions.toEqualMassPositiveDimClosure⟩

/-- **Top-Level Equal-Mass Reduction to the Three Exclusions (`0 sorry`):**
`SaariPlanarFourEqualMass` follows from the exclusions `d ∈ {1, 2, 3}` alone. -/
theorem saari_planar_four_equal_mass_of_exclusions (H : EqualMassExclusions) :
    SaariPlanarFourEqualMass :=
  saari_planar_four_equal_mass_of_positive_dim H.toEqualMassPositiveDimClosure

/-- Global (`t ∈ ℝ`) form of `saari_planar_four_equal_mass_of_exclusions`. -/
theorem saari_planar_four_equal_mass_global_of_exclusions (H : EqualMassExclusions) :
    SaariPlanarFourEqualMassGlobal :=
  saari_planar_four_equal_mass_global_of_positive_dim H.toEqualMassPositiveDimClosure

end Saari
