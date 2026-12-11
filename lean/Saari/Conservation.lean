import Saari.Definitions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Conservation Laws, Lagrange–Jacobi Identity, Bounds, and `J = K` Rigidity (`0 sorry`)

This file proves the foundational analytical mechanics and first-integral identities used in
Section 1 of both `manuscript/main.tex` and `saari_equal_mass.tex`, with zero `sorry`s:

1. **Pairwise force antisymmetry & Galilean center-of-mass / unit-gravity reduction:**
   Any `IsNewtonianSolutionC G m a b z w` reduces to a centered (`∑ mᵢ zᵢ = 0`, `∑ mᵢ wᵢ = 0`),
   unit-gravity (`G = 1`) Newtonian solution with preserved inertia and relative-equilibrium class.
2. **Conservation of Angular Momentum:** `dL/dt = 0`, hence `L(t) = L₀` on `(a, b)`.
3. **Euler Homogeneity & Conservation of Energy:** `∑ mᵢ ⟨zᵢ, Fᵢ⟩ = -U(z)` and `d(T - U)/dt = 0`.
4. **Lagrange–Jacobi Identity & Constant-Inertia Virial Theorem:**
   `I''(t) = 4 T(t) - 2 U(t)`; thus constant `I(t) = I₀` forces `2 T(t) = U(t) = U₀ > 0`,
   `I₀ > 0` (for `n ≥ 2`), and uniform collision lower bounds `‖zⱼ - zᵢ‖ ≥ G mᵢ mⱼ / U₀`.
5. **Sundman–Cauchy–Schwarz Inequality & `J = K` Relative-Equilibrium Theorem:**
   `L² ≤ 2 I T` (`J = U L² ≤ I U² = K`), and equality `J = K` on a constant-inertia orbit
   forces uniform `SO(2)` rigid rotation (`IsRelativeEquilibriumC`).
6. **Lower bound for four unit masses.** `K = I U² ≥ 54` with `G = 1` (`saari_equal_mass.tex`
   L254, L4393, L4665).
7. **Higher Potential Derivatives (`I''' = 2 U'`, `I⁽⁴⁾ = 2 U''`) & Global-Time (`t ∈ ℝ`) Gluing:**
   Genuine `HasDerivAt` differentiation of `U'(t)` and `U''(t)` proving `U' = U'' = 0` along any
   constant-inertia orbit, plus uniform linear center-of-mass motion, `ω ≠ 0`, and global `ℝ`
   gluing (`saariConjecturePlanar_imp_global`).
-/

namespace Saari

open scoped BigOperators
open Finset
open Set (Ioo)

/-! ## Bilinear Planar Pairings on `ℂ` -/

/-- Real Euclidean inner product on `ℂ`: `⟨u, v⟩ = Re u Re v + Im u Im v`. -/
def dotC (u v : ℂ) : ℝ :=
  u.re * v.re + u.im * v.im

/-- Signed planar wedge product on `ℂ`: `u ∧ v = Re u Im v - Im u Re v = ⟨i u, v⟩`. -/
def wedgeC (u v : ℂ) : ℝ :=
  u.re * v.im - u.im * v.re

lemma dotC_comm (u v : ℂ) : dotC u v = dotC v u := by
  unfold dotC; ring

lemma dotC_self_eq_norm_sq (u : ℂ) : dotC u u = ‖u‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold dotC; ring

lemma dotC_I_mul_self (u : ℂ) : dotC (Complex.I * u) (Complex.I * u) = dotC u u := by
  unfold dotC; simp; ring

lemma dotC_I_mul_left (u v : ℂ) : dotC (Complex.I * u) v = wedgeC u v := by
  unfold dotC wedgeC; simp; ring

lemma dotC_sub_self (u v : ℂ) :
    dotC (u - v) (u - v) = dotC u u - 2 * dotC u v + dotC v v := by
  unfold dotC; simp; ring

lemma wedgeC_self (u : ℂ) : wedgeC u u = 0 := by
  unfold wedgeC; ring

lemma wedgeC_add_swap (u v : ℂ) :
    wedgeC u (v - u) + wedgeC v (u - v) = 0 := by
  unfold wedgeC; simp; ring

lemma dotC_add_swap (u v : ℂ) :
    dotC u (v - u) + dotC v (u - v) = -‖v - u‖ ^ 2 := by
  rw [← dotC_self_eq_norm_sq]
  unfold dotC; simp; ring

lemma dotC_sum_real_mul {ι : Type*} (s : Finset ι) (u : ℂ) (c : ι → ℝ) (v : ι → ℂ) :
    dotC u (∑ j ∈ s, (c j : ℂ) * v j) = ∑ j ∈ s, c j * dotC u (v j) := by
  unfold dotC
  rw [Complex.re_sum, Complex.im_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma wedgeC_sum_real_mul {ι : Type*} (s : Finset ι) (u : ℂ) (c : ι → ℝ) (v : ι → ℂ) :
    wedgeC u (∑ j ∈ s, (c j : ℂ) * v j) = ∑ j ∈ s, c j * wedgeC u (v j) := by
  unfold wedgeC
  rw [Complex.re_sum, Complex.im_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma newtonianAccelC_eq_sum {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (z : Fin n → ℂ) (i : Fin n) :
    newtonianAccelC G m z i =
      ∑ j ∈ univ.erase i, ((G * m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i) := by
  unfold newtonianAccelC
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  push_cast; ring

/-! ## Derivative Lemmas for `ℂ`-Valued Curves -/

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

lemma hasDerivAt_dotC {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => dotC (f s) (g s)) (dotC f' (g t) + dotC (f t) g') t := by
  have h1 := (hasDerivAt_re hf).mul (hasDerivAt_re hg)
  have h2 := (hasDerivAt_im hf).mul (hasDerivAt_im hg)
  have h12 : HasDerivAt (fun s => dotC (f s) (g s))
      ((f'.re * (g t).re + (f t).re * g'.re) + (f'.im * (g t).im + (f t).im * g'.im)) t :=
    h1.add h2
  have hd : (f'.re * (g t).re + (f t).re * g'.re) + (f'.im * (g t).im + (f t).im * g'.im) =
      dotC f' (g t) + dotC (f t) g' := by
    unfold dotC; ring
  rw [hd] at h12
  exact h12

lemma hasDerivAt_wedgeC {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => wedgeC (f s) (g s)) (wedgeC f' (g t) + wedgeC (f t) g') t := by
  have h1 := (hasDerivAt_re hf).mul (hasDerivAt_im hg)
  have h2 := (hasDerivAt_im hf).mul (hasDerivAt_re hg)
  have h12 : HasDerivAt (fun s => wedgeC (f s) (g s))
      ((f'.re * (g t).im + (f t).re * g'.im) - (f'.im * (g t).re + (f t).im * g'.re)) t :=
    h1.sub h2
  have hd : (f'.re * (g t).im + (f t).re * g'.im) - (f'.im * (g t).re + (f t).im * g'.re) =
      wedgeC f' (g t) + wedgeC (f t) g' := by
    unfold wedgeC; ring
  rw [hd] at h12
  exact h12

lemma hasDerivAt_norm_inv {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hne : f t ≠ 0) :
    HasDerivAt (fun s => (‖f s‖)⁻¹) (-dotC (f t) f' / ‖f t‖ ^ 3) t := by
  have hsq : HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * dotC (f t) f') t := by
    have hd : HasDerivAt (fun s => dotC (f s) (f s)) (dotC f' (f t) + dotC (f t) f') t :=
      hasDerivAt_dotC hf hf
    have hfn : (fun s => dotC (f s) (f s)) = fun s => ‖f s‖ ^ 2 :=
      funext fun s => dotC_self_eq_norm_sq (f s)
    have hdv : dotC f' (f t) + dotC (f t) f' = 2 * dotC (f t) f' := by
      rw [dotC_comm f' (f t)]; ring
    rw [hfn, hdv] at hd
    exact hd
  have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr hne
  have hpos2 : 0 < ‖f t‖ ^ 2 := sq_pos_of_pos hpos
  have hsqrt : HasDerivAt (fun s => Real.sqrt (‖f s‖ ^ 2))
      ((2 * dotC (f t) f') / (2 * Real.sqrt (‖f t‖ ^ 2))) t :=
    hsq.sqrt hpos2.ne'
  have hnorm : HasDerivAt (fun s => ‖f s‖) (dotC (f t) f' / ‖f t‖) t := by
    have hnorm_eq : (fun s => Real.sqrt (‖f s‖ ^ 2)) = fun s => ‖f s‖ :=
      funext fun s => Real.sqrt_sq (norm_nonneg _)
    have hdv : (2 * dotC (f t) f') / (2 * Real.sqrt (‖f t‖ ^ 2)) = dotC (f t) f' / ‖f t‖ := by
      rw [Real.sqrt_sq (norm_nonneg (f t))]
      field_simp [hpos.ne']
    rw [hnorm_eq, hdv] at hsqrt
    exact hsqrt
  have hinv := hnorm.inv hpos.ne'
  have hdv_inv : -(dotC (f t) f' / ‖f t‖) / ‖f t‖ ^ 2 = -dotC (f t) f' / ‖f t‖ ^ 3 := by
    field_simp [hpos.ne']
  rw [hdv_inv] at hinv
  exact hinv

lemma is_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ → E} (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) :
    f t₁ = f t₂ := by
  have hdiff : DifferentiableOn ℝ f (Ioo a b) := fun t ht =>
    (hderiv t ht).differentiableAt.differentiableWithinAt
  exact Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo a b) hdiff
    (fun t ht => by
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt ht) (hderiv t ht).differentiableAt]
      exact ContinuousLinearMap.ext_ring (hderiv t ht).deriv) ht₁ ht₂

/-! ## Mechanical Energies & Angular Momentum in `ℂ` -/

/-- Kinetic energy `T(w) = (1/2) ∑ᵢ mᵢ ‖wᵢ‖²`. -/
noncomputable def kineticEnergyC {n : ℕ} (m : Fin n → ℝ) (w : Fin n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, m i * ‖w i‖ ^ 2

/-- Newtonian gravitational potential `U(z) = (1/2) ∑ᵢ ∑_{j ≠ i} G mᵢ mⱼ / ‖zⱼ - zᵢ‖`. -/
noncomputable def potentialEnergyC {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (z : Fin n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j ∈ univ.erase i, G * m i * m j * (‖z j - z i‖)⁻¹

/-- Total mechanical energy `H = T - U`. -/
noncomputable def totalEnergyC {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (z w : Fin n → ℂ) : ℝ :=
  kineticEnergyC m w - potentialEnergyC G m z

/-- Signed planar angular momentum `L = ∑ᵢ mᵢ (zᵢ ∧ wᵢ)`. -/
def angularMomentumC {n : ℕ} (m : Fin n → ℝ) (z w : Fin n → ℂ) : ℝ :=
  ∑ i, m i * wedgeC (z i) (w i)

/-! ## Pairwise Sum Symmetrization Helper -/

lemma sum_erase_swap {n : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin n → Fin n → M) :
    (∑ i : Fin n, ∑ j ∈ univ.erase i, F i j) =
      ∑ i : Fin n, ∑ j ∈ univ.erase i, F j i := by
  have herase : ∀ (i : Fin n) (g : Fin n → M),
      (∑ j ∈ univ.erase i, g j) = ∑ j : Fin n, if j = i then 0 else g j := by
    intro i g
    rw [← sum_erase_add univ (fun j => if j = i then 0 else g j) (mem_univ i)]
    simp only [↓reduceIte, add_zero]
    exact sum_congr rfl fun j hj => (ite_eq_right (ne_of_mem_erase hj)).symm
  simp_rw [herase]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Double sum over `i` and `j ∈ univ.erase i` vanishes whenever `F i j + F j i = 0`. -/
lemma sum_erase_eq_zero_of_antisymm {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (F : Fin n → Fin n → M) (hanti : ∀ i j, i ≠ j → F i j + F j i = 0) :
    (∑ i : Fin n, ∑ j ∈ univ.erase i, F i j) = 0 := by
  have hswap := sum_erase_swap F
  have h2 : (2 : ℚ) • (∑ i : Fin n, ∑ j ∈ univ.erase i, F i j) = 0 := by
    rw [two_smul]
    nth_rw 2 [hswap]
    rw [← sum_add_distrib]
    apply sum_eq_zero; intro i _
    rw [← sum_add_distrib]
    apply sum_eq_zero; intro j hj
    exact hanti i j (ne_of_mem_erase hj).symm
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Double sum identity: `∑ᵢ ∑_{j ≠ i} F i j = (1/2) ∑ᵢ ∑_{j ≠ i} (F i j + F j i)`. -/
lemma sum_erase_symmetrize {n : ℕ} (F : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ univ.erase i, F i j) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ univ.erase i, (F i j + F j i) := by
  have hswap := sum_erase_swap F
  have hsum : (∑ i : Fin n, ∑ j ∈ univ.erase i, (F i j + F j i)) =
      (∑ i : Fin n, ∑ j ∈ univ.erase i, F i j) +
      (∑ i : Fin n, ∑ j ∈ univ.erase i, F j i) := by
    simp only [sum_add_distrib]
  rw [hsum, ← hswap]
  ring

/-! ## 1. Force Antisymmetry, Center-of-Mass Frame & `G = 1` Reduction -/

/-- Total internal Newtonian force vanishes identically (`∑ᵢ mᵢ Fᵢ = 0`). -/
theorem sum_mass_mul_newtonianAccelC {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (z : Fin n → ℂ) :
    (∑ i, (m i : ℂ) * newtonianAccelC G m z i) = 0 := by
  unfold newtonianAccelC
  have h : (∑ i, (m i : ℂ) * ((G : ℂ) * ∑ j ∈ univ.erase i,
      ((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i))) =
      ∑ i, ∑ j ∈ univ.erase i,
        (G : ℂ) * (m i : ℂ) * (m j : ℂ) * ((‖z j - z i‖ ^ 3 : ℝ) : ℂ)⁻¹ * (z j - z i) := by
    apply sum_congr rfl; intro i _
    rw [← mul_assoc, mul_sum]
    apply sum_congr rfl; intro j _
    push_cast; ring
  rw [h]
  apply sum_erase_eq_zero_of_antisymm
  intro i j _
  have hnorm : ‖z i - z j‖ = ‖z j - z i‖ := norm_sub_rev (z i) (z j)
  rw [hnorm]
  ring

/-- Absorbing `G > 0` into the masses `m' i = G * m i` reduces `G` to `1` identically. -/
lemma newtonianAccelC_unit_gravity {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (z : Fin n → ℂ) (i : Fin n) :
    newtonianAccelC G m z i = newtonianAccelC 1 (fun j => G * m j) z i := by
  unfold newtonianAccelC
  rw [Complex.ofReal_one, one_mul, mul_sum]
  apply sum_congr rfl; intro j _
  push_cast; ring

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

/-- Subtracting `centerOfMassC` produces a centered Newtonian solution with `∑ mᵢ z̃ᵢ = 0` and
`∑ mᵢ w̃ᵢ = 0` while preserving `momentOfInertiaC` and `IsRelativeEquilibriumC`. -/
theorem center_of_mass_reduction {n : ℕ} [NeZero n] {G : ℝ} {m : Fin n → ℝ} {a b : ℝ}
    {z w : ℝ → Fin n → ℂ} (hSol : IsNewtonianSolutionC G m a b z w) :
    let z₀ : ℝ → Fin n → ℂ := fun t i => z t i - centerOfMassC m (z t)
    let w₀ : ℝ → Fin n → ℂ := fun t i => w t i - centerOfMassC m (w t)
    IsNewtonianSolutionC G m a b z₀ w₀ ∧
      (∀ t, centerOfMassC m (z₀ t) = 0) ∧
      (∀ t, centerOfMassC m (w₀ t) = 0) ∧
      (∀ t, momentOfInertiaC m (z₀ t) = momentOfInertiaC m (z t)) ∧
      (IsRelativeEquilibriumC m a b z₀ ↔ IsRelativeEquilibriumC m a b z) := by
  intro z₀ w₀
  have hM : totalMass m ≠ 0 := (totalMass_pos hSol.hm).ne'
  have hM_c : (totalMass m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have hcm_zero : ∀ f : Fin n → ℂ, centerOfMassC m (fun i => f i - centerOfMassC m f) = 0 := by
    intro f
    dsimp only [centerOfMassC]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum]
    have htm : (∑ i, m i) = totalMass m := rfl
    rw [htm, mul_inv_cancel_left₀ hM_c, sub_self]
  have hcm_pos_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => centerOfMassC m (z s)) (centerOfMassC m (w t)) t := by
    intro t ht
    unfold centerOfMassC
    have hs : HasDerivAt (fun s => ∑ i, (m i : ℂ) * z s i) (∑ i, (m i : ℂ) * w t i) t := by
      have h1 := HasDerivAt.sum fun i (_ : i ∈ univ) =>
        (hSol.hasDeriv_pos t ht i).const_mul (m i : ℂ)
      have hfn : (∑ i ∈ univ, fun s => (m i : ℂ) * z s i) =
          fun s => ∑ i, (m i : ℂ) * z s i := funext fun s => sum_apply s univ _
      rw [hfn] at h1
      exact h1
    exact hs.const_mul (totalMass m : ℂ)⁻¹
  have hcm_vel_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => centerOfMassC m (w s)) 0 t := by
    intro t ht
    unfold centerOfMassC
    have hs : HasDerivAt (fun s => ∑ i, (m i : ℂ) * w s i)
        (∑ i, (m i : ℂ) * newtonianAccelC G m (z t) i) t := by
      have h1 := HasDerivAt.sum fun i (_ : i ∈ univ) =>
        (hSol.hasDeriv_vel t ht i).const_mul (m i : ℂ)
      have hfn : (∑ i ∈ univ, fun s => (m i : ℂ) * w s i) =
          fun s => ∑ i, (m i : ℂ) * w s i := funext fun s => sum_apply s univ _
      rw [hfn] at h1
      exact h1
    have hd := hs.const_mul (totalMass m : ℂ)⁻¹
    rw [sum_mass_mul_newtonianAccelC, mul_zero] at hd
    exact hd
  have hacc_eq : ∀ t i, newtonianAccelC G m (z₀ t) i = newtonianAccelC G m (z t) i := by
    intro t i
    unfold newtonianAccelC z₀
    congr 1; apply sum_congr rfl; intro j _
    have hdiff : z t j - centerOfMassC m (z t) - (z t i - centerOfMassC m (z t)) = z t j - z t i := by
      ring
    rw [hdiff]
  refine ⟨?_, fun t => hcm_zero (z t), fun t => hcm_zero (w t), ?_, ?_⟩
  · refine ⟨hSol.hab, hSol.hG, hSol.hm, ?_, ?_, ?_⟩
    · intro t ht i j hij
      exact hSol.collisionFree t ht (sub_left_inj.mp hij)
    · intro t ht i
      exact (hSol.hasDeriv_pos t ht i).sub (hcm_pos_deriv t ht)
    · intro t ht i
      have hd := (hSol.hasDeriv_vel t ht i).sub (hcm_vel_deriv t ht)
      rw [sub_zero, ← hacc_eq t i] at hd
      exact hd
  · intro t
    change (∑ i, m i * ‖z t i - centerOfMassC m (z t) -
        centerOfMassC m (fun j => z t j - centerOfMassC m (z t))‖ ^ 2) =
      ∑ i, m i * ‖z t i - centerOfMassC m (z t)‖ ^ 2
    rw [hcm_zero (z t)]
    refine sum_congr rfl fun i _ => ?_
    rw [sub_zero]
  · unfold IsRelativeEquilibriumC
    dsimp only [z₀]
    simp only [hcm_zero, sub_zero]

/-! ## 2. Conservation of Angular Momentum -/

theorem hasDerivAt_angularMomentumC_zero {n : ℕ} {G : ℝ} {m : Fin n → ℝ} {a b : ℝ}
    {z w : ℝ → Fin n → ℂ} (hSol : IsNewtonianSolutionC G m a b z w)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => angularMomentumC m (z s) (w s)) 0 t := by
  have hd := HasDerivAt.sum fun i (_ : i ∈ univ) =>
    (hasDerivAt_wedgeC (hSol.hasDeriv_pos t ht i) (hSol.hasDeriv_vel t ht i)).const_mul (m i)
  have hfn : (∑ i ∈ univ, fun s => m i * wedgeC (z s i) (w s i)) =
      fun s => angularMomentumC m (z s) (w s) :=
    funext fun s => sum_apply s univ _
  have hdv : (∑ i, m i * (wedgeC (w t i) (w t i) +
      wedgeC (z t i) (newtonianAccelC G m (z t) i))) = 0 := by
    simp only [wedgeC_self, zero_add]
    have hexp : ∀ i, m i * wedgeC (z t i) (newtonianAccelC G m (z t) i) =
        ∑ j ∈ univ.erase i, G * m i * m j / ‖z t j - z t i‖ ^ 3 *
          wedgeC (z t i) (z t j - z t i) := by
      intro i
      rw [newtonianAccelC_eq_sum, wedgeC_sum_real_mul, mul_sum]
      refine sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    apply sum_erase_eq_zero_of_antisymm
    intro i j _
    have hnorm : ‖z t i - z t j‖ = ‖z t j - z t i‖ := norm_sub_rev _ _
    rw [hnorm]
    calc G * m i * m j / ‖z t j - z t i‖ ^ 3 * wedgeC (z t i) (z t j - z t i) +
         G * m j * m i / ‖z t j - z t i‖ ^ 3 * wedgeC (z t j) (z t i - z t j)
      _ = G * m i * m j / ‖z t j - z t i‖ ^ 3 *
          (wedgeC (z t i) (z t j - z t i) + wedgeC (z t j) (z t i - z t j)) := by ring
      _ = 0 := by rw [wedgeC_add_swap, mul_zero]
  rw [hfn, hdv] at hd
  exact hd

theorem angularMomentumC_const {n : ℕ} {G : ℝ} {m : Fin n → ℝ} {a b : ℝ}
    {z w : ℝ → Fin n → ℂ} (hSol : IsNewtonianSolutionC G m a b z w) :
    ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b,
      angularMomentumC m (z t₁) (w t₁) = angularMomentumC m (z t₂) (w t₂) :=
  fun _ ht₁ _ ht₂ =>
    is_const_of_hasDerivAt_zero (fun _ ht => hasDerivAt_angularMomentumC_zero hSol ht) ht₁ ht₂

/-! ## 3. Euler Homogeneity & Conservation of Energy -/

/-- Euler homogeneity of degree `-1` of the Newtonian potential:
`∑ᵢ mᵢ ⟨zᵢ, Fᵢ(z)⟩ = -U(z)`. -/
theorem euler_virial_pairing {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (z : Fin n → ℂ)
    (hcoll : Function.Injective z) :
    (∑ i, m i * dotC (z i) (newtonianAccelC G m z i)) = -potentialEnergyC G m z := by
  have hexp : ∀ i, m i * dotC (z i) (newtonianAccelC G m z i) =
      ∑ j ∈ univ.erase i, G * m i * m j / ‖z j - z i‖ ^ 3 * dotC (z i) (z j - z i) := by
    intro i
    rw [newtonianAccelC_eq_sum, dotC_sum_real_mul, mul_sum]
    refine sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [sum_erase_symmetrize]
  unfold potentialEnergyC
  rw [← neg_mul]
  have hneg : -(1 / 2 : ℝ) * ∑ i, ∑ j ∈ univ.erase i, G * m i * m j * (‖z j - z i‖)⁻¹ =
      (1 / 2 : ℝ) * ∑ i, ∑ j ∈ univ.erase i, -(G * m i * m j * (‖z j - z i‖)⁻¹) := by
    simp only [sum_neg_distrib]; ring
  rw [hneg]
  congr 1
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j hj
  have hij : j ≠ i := ne_of_mem_erase hj
  have hpos : 0 < ‖z j - z i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hcoll.ne hij))
  have hnorm : ‖z i - z j‖ = ‖z j - z i‖ := norm_sub_rev _ _
  rw [hnorm]
  calc G * m i * m j / ‖z j - z i‖ ^ 3 * dotC (z i) (z j - z i) +
       G * m j * m i / ‖z j - z i‖ ^ 3 * dotC (z j) (z i - z j)
    _ = G * m i * m j / ‖z j - z i‖ ^ 3 *
        (dotC (z i) (z j - z i) + dotC (z j) (z i - z j)) := by ring
    _ = G * m i * m j / ‖z j - z i‖ ^ 3 * (-‖z j - z i‖ ^ 2) := by rw [dotC_add_swap]
    _ = -(G * m i * m j * (‖z j - z i‖)⁻¹) := by field_simp [hpos.ne']

theorem hasDerivAt_kineticEnergyC {n : ℕ} {G : ℝ} {m : Fin n → ℝ} {a b : ℝ}
    {z w : ℝ → Fin n → ℂ} (hSol : IsNewtonianSolutionC G m a b z w)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => kineticEnergyC m (w s))
      (∑ i, m i * dotC (w t i) (newtonianAccelC G m (z t) i)) t := by
  have hs := (HasDerivAt.sum fun i (_ : i ∈ univ) =>
    (hasDerivAt_dotC (hSol.hasDeriv_vel t ht i) (hSol.hasDeriv_vel t ht i)).const_mul
      (m i)).const_mul (1 / 2 : ℝ)
  have hfn : (fun s => (1 / 2 : ℝ) * (∑ i ∈ univ, fun y => m i * dotC (w y i) (w y i)) s) =
      fun s => kineticEnergyC m (w s) := by
    ext s; unfold kineticEnergyC
    rw [Finset.sum_apply]
    simp only [dotC_self_eq_norm_sq]
  have hdv : (1 / 2 : ℝ) * ∑ i, m i *
      (dotC (newtonianAccelC G m (z t) i) (w t i) +
        dotC (w t i) (newtonianAccelC G m (z t) i)) =
      ∑ i, m i * dotC (w t i) (newtonianAccelC G m (z t) i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [dotC_comm (newtonianAccelC G m (z t) i) (w t i)]
    ring
  rw [hfn, hdv] at hs
  exact hs

theorem hasDerivAt_potentialEnergyC {n : ℕ} {G : ℝ} {m : Fin n → ℝ} {a b : ℝ}
    {z w : ℝ → Fin n → ℂ} (hSol : IsNewtonianSolutionC G m a b z w)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => potentialEnergyC G m (z s))
      (∑ i, m i * dotC (w t i) (newtonianAccelC G m (z t) i)) t := by
  have hd := (HasDerivAt.sum fun i (_ : i ∈ univ) =>
    HasDerivAt.sum fun j (hj : j ∈ univ.erase i) =>
      (hasDerivAt_norm_inv
        ((hSol.hasDeriv_pos t ht j).sub (hSol.hasDeriv_pos t ht i))
        (sub_ne_zero.mpr ((hSol.collisionFree t ht).ne (ne_of_mem_erase hj)))).const_mul
        (G * m i * m j)).const_mul (1 / 2 : ℝ)
  have hfn : (fun s => (1 / 2 : ℝ) * (∑ i ∈ univ, ∑ j ∈ univ.erase i,
      fun y => G * m i * m j * (‖((fun u => z u j) - fun u => z u i) y‖)⁻¹) s) =
      fun s => potentialEnergyC G m (z s) := by
    ext s; unfold potentialEnergyC
    rw [Finset.sum_apply]
    congr 1; refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_apply]; rfl
  have hdv : (1 / 2 : ℝ) * ∑ i, ∑ j ∈ univ.erase i,
      G * m i * m j * (-dotC (z t j - z t i) (w t j - w t i) / ‖z t j - z t i‖ ^ 3) =
      ∑ i, m i * dotC (w t i) (newtonianAccelC G m (z t) i) := by
    have hexp : ∀ i, m i * dotC (w t i) (newtonianAccelC G m (z t) i) =
        ∑ j ∈ univ.erase i, G * m i * m j / ‖z t j - z t i‖ ^ 3 * dotC (w t i) (z t j - z t i) := by
      intro i
      rw [newtonianAccelC_eq_sum, dotC_sum_real_mul, mul_sum]
      refine sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    rw [sum_erase_symmetrize (fun i j =>
      G * m i * m j / ‖z t j - z t i‖ ^ 3 * dotC (w t i) (z t j - z t i))]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hnorm : ‖z t i - z t j‖ = ‖z t j - z t i‖ := norm_sub_rev _ _
    rw [hnorm]
    unfold dotC
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  change HasDerivAt _ ((1 / 2 : ℝ) * ∑ i, ∑ j ∈ univ.erase i,
    G * m i * m j * (-dotC (z t j - z t i) (w t j - w t i) / ‖z t j - z t i‖ ^ 3)) t at hd
  rw [hfn, hdv] at hd
  exact hd

theorem totalEnergyC_const {n : ℕ} {G : ℝ} {m : Fin n → ℝ} {a b : ℝ}
    {z w : ℝ → Fin n → ℂ} (hSol : IsNewtonianSolutionC G m a b z w) :
    ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b,
      totalEnergyC G m (z t₁) (w t₁) = totalEnergyC G m (z t₂) (w t₂) := by
  intro t₁ ht₁ t₂ ht₂
  refine is_const_of_hasDerivAt_zero (f := fun s => totalEnergyC G m (z s) (w s))
    (fun t ht => ?_) ht₁ ht₂
  have hd := (hasDerivAt_kineticEnergyC hSol ht).sub (hasDerivAt_potentialEnergyC hSol ht)
  rw [sub_self] at hd
  exact hd

/-! ## 4. Lagrange–Jacobi Identity & Constant-Inertia Virial Consequences -/

/-- Along a centered Newtonian solution (`centerOfMassC m (z t) = 0`),
`I'(t) = 2 ∑ mᵢ ⟨zᵢ, wᵢ⟩` and `I''(t) = 4 T(t) - 2 U(t)` (Lagrange–Jacobi identity). -/
theorem lagrange_jacobi {n : ℕ} {G : ℝ} {m : Fin n → ℝ} {a b : ℝ}
    {z w : ℝ → Fin n → ℂ} (hSol : IsNewtonianSolutionC G m a b z w)
    (hcent : ∀ t, centerOfMassC m (z t) = 0) :
    (∀ t ∈ Ioo a b, HasDerivAt (fun s => momentOfInertiaC m (z s))
      (2 * ∑ i, m i * dotC (z t i) (w t i)) t) ∧
    (∀ t ∈ Ioo a b, HasDerivAt (fun s => 2 * ∑ i, m i * dotC (z s i) (w s i))
      (4 * kineticEnergyC m (w t) - 2 * potentialEnergyC G m (z t)) t) := by
  constructor
  · intro t ht
    have hd := HasDerivAt.sum fun i (_ : i ∈ univ) =>
      (hasDerivAt_dotC (hSol.hasDeriv_pos t ht i) (hSol.hasDeriv_pos t ht i)).const_mul (m i)
    have hfn : (∑ i ∈ univ, fun s => m i * dotC (z s i) (z s i)) =
        fun s => momentOfInertiaC m (z s) := by
      ext s; unfold momentOfInertiaC
      rw [Finset.sum_apply, hcent s]
      simp only [sub_zero, dotC_self_eq_norm_sq]
    have hdv : (∑ i, m i * (dotC (w t i) (z t i) + dotC (z t i) (w t i))) =
        2 * ∑ i, m i * dotC (z t i) (w t i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [dotC_comm (w t i) (z t i)]; ring
    rw [hfn, hdv] at hd
    exact hd
  · intro t ht
    have hd := (HasDerivAt.sum fun i (_ : i ∈ univ) =>
      (hasDerivAt_dotC (hSol.hasDeriv_pos t ht i) (hSol.hasDeriv_vel t ht i)).const_mul
        (m i)).const_mul 2
    have hfn : (fun s => (2 : ℝ) * (∑ i ∈ univ, fun y => m i * dotC (z y i) (w y i)) s) =
        fun s => 2 * ∑ i, m i * dotC (z s i) (w s i) := by
      ext s; rw [Finset.sum_apply]
    have hdv : (2 : ℝ) * ∑ i, m i * (dotC (w t i) (w t i) +
        dotC (z t i) (newtonianAccelC G m (z t) i)) =
        4 * kineticEnergyC m (w t) - 2 * potentialEnergyC G m (z t) := by
      have heuler := euler_virial_pairing G m (z t) (hSol.collisionFree t ht)
      unfold kineticEnergyC
      simp only [← dotC_self_eq_norm_sq]
      have hsplit : (2 : ℝ) * ∑ i, m i * (dotC (w t i) (w t i) +
          dotC (z t i) (newtonianAccelC G m (z t) i)) =
          2 * (∑ i, m i * dotC (w t i) (w t i)) +
          2 * (∑ i, m i * dotC (z t i) (newtonianAccelC G m (z t) i)) := by
        simp only [mul_add, sum_add_distrib]
      rw [hsplit, heuler]
      ring
    rw [hfn, hdv] at hd
    exact hd

/-- Constant moment of inertia on `(a, b)` forces `2 T(t) = U(t)`, constancy of `U(t) = U₀`,
strict positivity `0 < I₀` and `0 < U₀` (when `n ≥ 2`), and uniform pairwise collision lower bounds
`‖z t j - z t i‖ ≥ G * m i * m j / U₀`. -/
theorem constant_inertia_virial_and_bounds {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} {a b : ℝ} {z w : ℝ → Fin n → ℂ}
    (hSol : IsNewtonianSolutionC G m a b z w)
    (hcent : ∀ t, centerOfMassC m (z t) = 0)
    {I₀ : ℝ} (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = I₀) :
    0 < I₀ ∧ ∃ U₀ : ℝ, 0 < U₀ ∧
      (∀ t ∈ Ioo a b, potentialEnergyC G m (z t) = U₀) ∧
      (∀ t ∈ Ioo a b, 2 * kineticEnergyC m (w t) = U₀) ∧
      (∀ t ∈ Ioo a b, ∀ i j, i ≠ j → G * m i * m j / U₀ ≤ ‖z t j - z t i‖) := by
  have : NeZero n := ⟨by omega⟩
  rcases exists_between hSol.hab with ⟨t₀, ht₀⟩
  rcases lagrange_jacobi hSol hcent with ⟨hI', hI''⟩
  have h_radial_zero : ∀ t ∈ Ioo a b, 2 * ∑ i, m i * dotC (z t i) (w t i) = 0 := by
    intro t ht
    have hconst : HasDerivAt (fun _ => I₀) 0 t := hasDerivAt_const t I₀
    have heq : (fun s => momentOfInertiaC m (z s)) =ᶠ[nhds t] fun _ => I₀ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, hI⟩
    exact (hI' t ht).unique (hconst.congr_of_eventuallyEq heq)
  have h_virial : ∀ t ∈ Ioo a b, 2 * kineticEnergyC m (w t) = potentialEnergyC G m (z t) := by
    intro t ht
    have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
    have heq : (fun s => 2 * ∑ i, m i * dotC (z s i) (w s i)) =ᶠ[nhds t] fun _ => 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, h_radial_zero⟩
    have h0 := (hI'' t ht).unique (hconst.congr_of_eventuallyEq heq)
    linarith
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hI₀_pos : 0 < I₀ := by
    rw [← hI t₀ ht₀]
    unfold momentOfInertiaC
    rw [hcent t₀]
    simp only [sub_zero]
    have hnotall0 : ∃ i, z t₀ i ≠ 0 := by
      by_contra hall
      simp only [not_exists, Decidable.not_not] at hall
      exact hi₀₁ (hSol.collisionFree t₀ ht₀ (by rw [hall i₀, hall i₁]))
    rcases hnotall0 with ⟨k, hk⟩
    exact sum_pos' (fun i _ => mul_nonneg (hSol.hm i).le (sq_nonneg _))
      ⟨k, mem_univ k, mul_pos (hSol.hm k) (sq_pos_of_pos (norm_pos_iff.mpr hk))⟩
  let U₀ := potentialEnergyC G m (z t₀)
  have hU_const : ∀ t ∈ Ioo a b, potentialEnergyC G m (z t) = U₀ := by
    intro t ht
    have hE := totalEnergyC_const hSol t ht t₀ ht₀
    unfold totalEnergyC at hE
    have hv1 := h_virial t ht
    have hv0 := h_virial t₀ ht₀
    linarith
  have hterm_le : ∀ t ∈ Ioo a b, ∀ i j, i ≠ j →
      G * m i * m j * (‖z t j - z t i‖)⁻¹ ≤ potentialEnergyC G m (z t) := by
    intro t ht i j hij
    unfold potentialEnergyC
    have hnonneg : ∀ a ∈ univ, ∀ b ∈ univ.erase a,
        0 ≤ G * m a * m b * (‖z t b - z t a‖)⁻¹ := fun a _ b _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hSol.hG.le (hSol.hm a).le) (hSol.hm b).le)
        (inv_nonneg.mpr (norm_nonneg _))
    have hji : i ∈ univ.erase j := mem_erase.mpr ⟨hij, mem_univ i⟩
    have hij' : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
    have h1 : G * m i * m j * (‖z t j - z t i‖)⁻¹ ≤
        ∑ b ∈ univ.erase i, G * m i * m b * (‖z t b - z t i‖)⁻¹ :=
      single_le_sum (hnonneg i (mem_univ i)) hij'
    have h2 : G * m j * m i * (‖z t i - z t j‖)⁻¹ ≤
        ∑ b ∈ univ.erase j, G * m j * m b * (‖z t b - z t j‖)⁻¹ :=
      single_le_sum (hnonneg j (mem_univ j)) hji
    have hpair : (∑ b ∈ univ.erase i, G * m i * m b * (‖z t b - z t i‖)⁻¹) +
        (∑ b ∈ univ.erase j, G * m j * m b * (‖z t b - z t j‖)⁻¹) ≤
        ∑ a, ∑ b ∈ univ.erase a, G * m a * m b * (‖z t b - z t a‖)⁻¹ :=
      add_le_sum (fun a _ => sum_nonneg (hnonneg a (mem_univ a))) (mem_univ i) (mem_univ j) hij
    have hnorm : ‖z t i - z t j‖ = ‖z t j - z t i‖ := norm_sub_rev _ _
    rw [hnorm] at h2
    linarith
  have hU₀_pos : 0 < U₀ := by
    have hpos_dist : 0 < ‖z t₀ i₁ - z t₀ i₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr ((hSol.collisionFree t₀ ht₀).ne hi₀₁.symm))
    have hpos_term : 0 < G * m i₀ * m i₁ * (‖z t₀ i₁ - z t₀ i₀‖)⁻¹ :=
      mul_pos (mul_pos (mul_pos hSol.hG (hSol.hm i₀)) (hSol.hm i₁)) (inv_pos.mpr hpos_dist)
    exact lt_of_lt_of_le hpos_term (hterm_le t₀ ht₀ i₀ i₁ hi₀₁)
  refine ⟨hI₀_pos, U₀, hU₀_pos, hU_const, ?_, ?_⟩
  · intro t ht; rw [h_virial t ht, hU_const t ht]
  · intro t ht i j hij
    have hle := hterm_le t ht i j hij
    rw [hU_const t ht] at hle
    have hd_pos : 0 < ‖z t j - z t i‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr ((hSol.collisionFree t ht).ne hij.symm))
    rw [div_le_iff₀ hU₀_pos]
    have hmul := mul_le_mul_of_nonneg_right hle hd_pos.le
    calc G * m i * m j = G * m i * m j * (‖z t j - z t i‖)⁻¹ * ‖z t j - z t i‖ := by
          field_simp [hd_pos.ne']
      _ ≤ U₀ * ‖z t j - z t i‖ := hmul
      _ = ‖z t j - z t i‖ * U₀ := mul_comm _ _

/-! ## 5. Sundman Inequality `L² ≤ 2 I T` (`J ≤ K`) & Rigidity at `J = K` -/

/-- Exact rotational kinetic decomposition for centered states (`c(z) = 0`):
`∑ᵢ mᵢ ‖wᵢ - ω i zᵢ‖² = 2 T - 2 ω L + ω² I`. -/
theorem rotational_kinetic_identity {n : ℕ} (m : Fin n → ℝ) (z w : Fin n → ℂ)
    (hcent : centerOfMassC m z = 0) (ω : ℝ) :
    (∑ i, m i * ‖w i - (ω : ℂ) * Complex.I * z i‖ ^ 2) =
      2 * kineticEnergyC m w - 2 * ω * angularMomentumC m z w +
        ω ^ 2 * momentOfInertiaC m z := by
  unfold kineticEnergyC angularMomentumC momentOfInertiaC
  rw [hcent]
  simp only [sub_zero, ← dotC_self_eq_norm_sq]
  have hterm : ∀ i, dotC (w i - (ω : ℂ) * Complex.I * z i) (w i - (ω : ℂ) * Complex.I * z i) =
      dotC (w i) (w i) - 2 * ω * wedgeC (z i) (w i) + ω ^ 2 * dotC (z i) (z i) := by
    intro i
    unfold dotC wedgeC
    simp
    ring
  simp_rw [hterm]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  have hsumL : (∑ x, m x * (2 * ω * wedgeC (z x) (w x))) =
      2 * ω * ∑ x, m x * wedgeC (z x) (w x) := by
    rw [mul_sum]; apply sum_congr rfl; intro x _; ring
  have hsumI : (∑ x, m x * (ω ^ 2 * dotC (z x) (z x))) =
      ω ^ 2 * ∑ x, m x * dotC (z x) (z x) := by
    rw [mul_sum]; apply sum_congr rfl; intro x _; ring
  rw [hsumL, hsumI]
  ring

/-- **Sundman–Cauchy–Schwarz Inequality:** On any centered state (`c(z) = 0`) with `0 ≤ mᵢ`,
`L(z, w)² ≤ 2 I(z) T(w)`. -/
theorem sundman_inequality {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 ≤ m i)
    (z w : Fin n → ℂ) (hcent : centerOfMassC m z = 0) :
    angularMomentumC m z w ^ 2 ≤ 2 * momentOfInertiaC m z * kineticEnergyC m w := by
  by_cases hI : momentOfInertiaC m z = 0
  · have hz0 : ∀ i, m i * ‖z i‖ ^ 2 = 0 := by
      have hsum : ∑ i, m i * ‖z i‖ ^ 2 = 0 := by
        unfold momentOfInertiaC at hI; simpa [hcent] using hI
      intro i
      exact (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hm j) (sq_nonneg _))).mp
        hsum i (mem_univ i)
    have hL0 : angularMomentumC m z w = 0 := by
      unfold angularMomentumC
      apply sum_eq_zero; intro i _
      rcases mul_eq_zero.mp (hz0 i) with hmi | hzi
      · simp [hmi]
      · have hz_eq : z i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzi)
        simp [hz_eq, wedgeC]
    simp [hL0, hI]
  · have hI_pos : 0 < momentOfInertiaC m z := lt_of_le_of_ne
      (by unfold momentOfInertiaC; rw [hcent]; exact sum_nonneg fun i _ =>
        mul_nonneg (hm i) (sq_nonneg _)) (Ne.symm hI)
    let ω := angularMomentumC m z w / momentOfInertiaC m z
    have hnonneg : 0 ≤ ∑ i, m i * ‖w i - (ω : ℂ) * Complex.I * z i‖ ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)
    rw [rotational_kinetic_identity m z w hcent ω] at hnonneg
    have hmul := mul_le_mul_of_nonneg_left hnonneg hI_pos.le
    have hcalc : momentOfInertiaC m z *
        (2 * kineticEnergyC m w - 2 * ω * angularMomentumC m z w +
          ω ^ 2 * momentOfInertiaC m z) =
        2 * momentOfInertiaC m z * kineticEnergyC m w - angularMomentumC m z w ^ 2 := by
      dsimp [ω]
      field_simp [hI]
      ring
    linarith

/-- **`J = K` Rigidity Theorem (`saari_equal_mass.tex` L83–87):**
If a collision-free centered constant-inertia orbit (`n ≥ 2`) satisfies `U₀ * L₀² = I₀ * U₀²`
(`J = K`), then it is a uniform `SO(2)` relative equilibrium. -/
theorem relativeEquilibrium_of_J_eq_K {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} {a b : ℝ} {z w : ℝ → Fin n → ℂ}
    (hSol : IsNewtonianSolutionC G m a b z w)
    (hcent : ∀ t, centerOfMassC m (z t) = 0)
    {I₀ : ℝ} (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = I₀)
    (hJK : ∀ t ∈ Ioo a b,
      potentialEnergyC G m (z t) * angularMomentumC m (z t) (w t) ^ 2 =
        I₀ * potentialEnergyC G m (z t) ^ 2) :
    IsRelativeEquilibriumC m a b z := by
  rcases exists_between hSol.hab with ⟨t₀, ht₀⟩
  rcases constant_inertia_virial_and_bounds hn hSol hcent hI with
    ⟨hI₀_pos, U₀, hU₀_pos, hU_const, h2T_const, _⟩
  let L₀ := angularMomentumC m (z t₀) (w t₀)
  let ω := L₀ / I₀
  have hL_const : ∀ t ∈ Ioo a b, angularMomentumC m (z t) (w t) = L₀ :=
    fun t ht => angularMomentumC_const hSol t ht t₀ ht₀
  have hvel_eq : ∀ t ∈ Ioo a b, ∀ i, w t i = (ω : ℂ) * Complex.I * z t i := by
    intro t ht i
    have hJK_t := hJK t ht
    rw [hU_const t ht, hL_const t ht] at hJK_t
    have hL2 : L₀ ^ 2 = I₀ * U₀ := mul_left_cancel₀ hU₀_pos.ne' (by linarith)
    have hrot := rotational_kinetic_identity m (z t) (w t) (hcent t) ω
    rw [h2T_const t ht, hL_const t ht, hI t ht] at hrot
    have hrhs0 : U₀ - 2 * ω * L₀ + ω ^ 2 * I₀ = 0 := by
      dsimp [ω]
      field_simp [hI₀_pos.ne']
      linarith
    rw [hrhs0] at hrot
    have h_each := (sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hSol.hm j).le (sq_nonneg _)).mp hrot i (mem_univ i)
    have hnorm0 : ‖w t i - (ω : ℂ) * Complex.I * z t i‖ ^ 2 = 0 :=
      (mul_eq_zero.mp h_each).resolve_left (hSol.hm i).ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  refine ⟨t₀, ht₀, ω, fun t ht i => ?_⟩
  rw [hcent t, hcent t₀, sub_zero, sub_zero]
  let g : ℝ → ℂ := fun s => Complex.exp (((-ω * (s - t₀) : ℝ) : ℂ) * Complex.I) * z s i
  have hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun u : ℝ => -ω * (u - t₀)) (-ω) s := by
      have hd := ((hasDerivAt_id s).sub_const t₀).const_mul (-ω)
      rw [mul_one] at hd
      exact hd
    have h2 : HasDerivAt (fun u : ℝ => ((-ω * (u - t₀) : ℝ) : ℂ)) ((-ω : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun u : ℝ => ((-ω * (u - t₀) : ℝ) : ℂ) * Complex.I)
        (((-ω : ℝ) : ℂ) * Complex.I) s :=
      h2.mul_const Complex.I
    have hexp := h3.cexp
    have hprod : HasDerivAt g
        (Complex.exp (((-ω * (s - t₀) : ℝ) : ℂ) * Complex.I) * (((-ω : ℝ) : ℂ) * Complex.I) * z s i +
          Complex.exp (((-ω * (s - t₀) : ℝ) : ℂ) * Complex.I) * w s i) s :=
      hexp.mul (hSol.hasDeriv_pos s hs i)
    have hdv0 : Complex.exp (((-ω * (s - t₀) : ℝ) : ℂ) * Complex.I) *
          (((-ω : ℝ) : ℂ) * Complex.I) * z s i +
        Complex.exp (((-ω * (s - t₀) : ℝ) : ℂ) * Complex.I) * w s i = 0 := by
      rw [hvel_eq s hs i]
      push_cast; ring
    rw [hdv0] at hprod
    exact hprod
  have hg_eq : g t = g t₀ := is_const_of_hasDerivAt_zero hg_deriv ht ht₀
  have hg_t0 : g t₀ = z t₀ i := by simp [g]
  rw [hg_t0] at hg_eq
  calc z t i
    _ = Complex.exp (((ω * (t - t₀) : ℝ) : ℂ) * Complex.I) * g t := by
        dsimp [g]
        rw [← mul_assoc, ← Complex.exp_add]
        have hexp0 : (((ω * (t - t₀) : ℝ) : ℂ) * Complex.I +
            ((-ω * (t - t₀) : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
        rw [hexp0, Complex.exp_zero, one_mul]
    _ = Complex.exp (((ω * (t - t₀) : ℝ) : ℂ) * Complex.I) * z t₀ i := by rw [hg_eq]

/-! ## 6. Unit-mass lower bound `K = I U² ≥ 54` -/

/-- Lagrange identity for unit masses: `∑ᵢ ∑_{j ≠ i} ‖zⱼ - zᵢ‖² = 2 n I(z)` when `c(z) = 0`. -/
lemma sum_pair_sq_eq_inertia_unit_mass {n : ℕ} (z : Fin n → ℂ)
    (hsum : ∑ i, z i = 0) :
    (∑ i : Fin n, ∑ j ∈ univ.erase i, ‖z j - z i‖ ^ 2) =
      2 * (n : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  have hfull : (∑ i : Fin n, ∑ j : Fin n, ‖z j - z i‖ ^ 2) =
      (∑ i : Fin n, ∑ j ∈ univ.erase i, ‖z j - z i‖ ^ 2) := by
    apply sum_congr rfl; intro i _
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp
  rw [← hfull]
  simp only [← dotC_self_eq_norm_sq, dotC_sub_self, sum_add_distrib, sum_sub_distrib]
  have hcross : (∑ x : Fin n, ∑ y : Fin n, 2 * dotC (z y) (z x)) = 0 := by
    have h0re : ∑ y : Fin n, (z y).re = 0 := by
      have := congrArg Complex.re hsum; simpa using this
    have h0im : ∑ y : Fin n, (z y).im = 0 := by
      have := congrArg Complex.im hsum; simpa using this
    unfold dotC
    have h1 : ∀ x : Fin n, (∑ y : Fin n, 2 * ((z y).re * (z x).re + (z y).im * (z x).im)) =
        2 * (z x).re * (∑ y : Fin n, (z y).re) + 2 * (z x).im * (∑ y : Fin n, (z y).im) := by
      intro x
      simp only [mul_add, sum_add_distrib, ← mul_sum, ← sum_mul]
      ring
    simp_rw [h1, h0re, h0im]
    simp
  rw [hcross, sub_zero]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

/-- **Equal-Mass Physical Bound (`saari_equal_mass.tex` L254, L4393, L4665):**
For four unit masses (`mᵢ = 1`, `G = 1`) at any collision-free configuration `z : Fin 4 → ℂ`,
the scale-invariant quantity `K = I(z) * U(z)²` satisfies `54 ≤ K`. -/
theorem equal_mass_K_ge_54 (z : Fin 4 → ℂ) (hcoll : Function.Injective z) :
    54 ≤ momentOfInertiaC (fun _ => (1 : ℝ)) z *
      potentialEnergyC 1 (fun _ => (1 : ℝ)) z ^ 2 := by
  let c := centerOfMassC (fun _ => (1 : ℝ)) z
  let z₀ : Fin 4 → ℂ := fun i => z i - c
  have hsum0 : ∑ i : Fin 4, z₀ i = 0 := by
    unfold z₀ c centerOfMassC totalMass
    simp [sum_sub_distrib]
  have hI_eq : momentOfInertiaC (fun _ => (1 : ℝ)) z = ∑ i : Fin 4, ‖z₀ i‖ ^ 2 := by
    unfold momentOfInertiaC z₀ c; simp
  have hU_eq : potentialEnergyC 1 (fun _ => (1 : ℝ)) z =
      (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j ∈ univ.erase i, (‖z₀ j - z₀ i‖)⁻¹ := by
    unfold potentialEnergyC z₀
    congr 1; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    have hd : z j - c - (z i - c) = z j - z i := by ring
    rw [hd]; ring
  let U := potentialEnergyC 1 (fun _ => (1 : ℝ)) z
  have hU_pos : 0 < U := by
    change 0 < potentialEnergyC 1 (fun _ => (1 : ℝ)) z
    rw [hU_eq]
    apply mul_pos (by norm_num)
    apply sum_pos _ univ_nonempty; intro i _
    have hcard : (univ.erase i).Nonempty := by
      refine ⟨if i = 0 then 1 else 0, mem_erase.mpr ⟨?_, mem_univ _⟩⟩
      split_ifs with h
      · subst h; decide
      · exact Ne.symm h
    apply sum_pos _ hcard; intro j hj
    exact inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (by
      intro heq; apply (ne_of_mem_erase hj); exact hcoll (sub_left_inj.mp heq))))
  have hlag := sum_pair_sq_eq_inertia_unit_mass z₀ hsum0
  -- Elementary AM-GM polynomial inequality on each of the 12 ordered edges:
  -- For r > 0 and U > 0: 0 ≤ (U*r - 6)^2 * (U*r + 12) / (U^3 * r) = r^2 + 432 / (U^3 * r) - 108 / U^2
  have hedge : ∀ i : Fin 4, ∀ j ∈ univ.erase i,
      108 / U ^ 2 ≤ ‖z₀ j - z₀ i‖ ^ 2 + 432 / U ^ 3 * (‖z₀ j - z₀ i‖)⁻¹ := by
    intro i j hj
    set r := ‖z₀ j - z₀ i‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (by
      intro heq; apply (ne_of_mem_erase hj); exact hcoll (sub_left_inj.mp heq)))
    have hnn : 0 ≤ (U * r - 6) ^ 2 * (U * r + 12) / (U ^ 3 * r) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by positivity)
    have hid : ‖z₀ j - z₀ i‖ ^ 2 + 432 / U ^ 3 * (‖z₀ j - z₀ i‖)⁻¹ - 108 / U ^ 2 =
        (U * r - 6) ^ 2 * (U * r + 12) / (U ^ 3 * r) := by
      change r ^ 2 + 432 / U ^ 3 * r⁻¹ - 108 / U ^ 2 = _
      field_simp [hU_pos.ne', hr.ne']
      ring
    linarith
  have hsum_ineq : (∑ i : Fin 4, ∑ j ∈ univ.erase i, (108 / U ^ 2 : ℝ)) ≤
      ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        (‖z₀ j - z₀ i‖ ^ 2 + 432 / U ^ 3 * (‖z₀ j - z₀ i‖)⁻¹) :=
    sum_le_sum fun i _ => sum_le_sum fun j hj => hedge i j hj
  have h12 : (∑ i : Fin 4, ∑ j ∈ univ.erase i, (108 / U ^ 2 : ℝ)) = 12 * (108 / U ^ 2) := by
    have hc : ∀ i : Fin 4, (univ.erase i).card = 3 := fun i => by simp
    simp [sum_const, hc]
    ring
  have hrhs : (∑ i : Fin 4, ∑ j ∈ univ.erase i,
      (‖z₀ j - z₀ i‖ ^ 2 + 432 / U ^ 3 * (‖z₀ j - z₀ i‖)⁻¹)) =
      8 * momentOfInertiaC (fun _ => (1 : ℝ)) z + 864 / U ^ 2 := by
    simp only [sum_add_distrib, ← mul_sum]
    rw [hlag, ← hI_eq]
    have hU2 : (∑ x : Fin 4, ∑ x_1 ∈ univ.erase x, (‖z₀ x_1 - z₀ x‖)⁻¹) = 2 * U := by
      dsimp [U]; rw [hU_eq]; ring
    rw [hU2]
    norm_num
    field_simp [hU_pos.ne']
    ring
  rw [h12, hrhs] at hsum_ineq
  have hmul := mul_le_mul_of_nonneg_right hsum_ineq (sq_nonneg U)
  have hsimp1 : 12 * (108 / U ^ 2) * U ^ 2 = 1296 := by field_simp [hU_pos.ne']; ring
  have hsimp2 : (8 * momentOfInertiaC (fun _ => (1 : ℝ)) z + 864 / U ^ 2) * U ^ 2 =
      8 * (momentOfInertiaC (fun _ => (1 : ℝ)) z * U ^ 2) + 864 := by
    field_simp [hU_pos.ne']
  rw [hsimp1, hsimp2] at hmul
  linarith

/-! ## 7. First and Second Potential Derivatives (`I''' = 2 U'`, `I⁽⁴⁾ = 2 U''`) -/

/-- Pairwise formula for `U'(t)` (`manuscript/main.tex` L225, `verification/square_pilot.py` L46):
`U'(z, w) = (1/2) ∑ᵢ ∑_{j ≠ i} G mᵢ mⱼ (-⟨zⱼ - zᵢ, wⱼ - wᵢ⟩ / ‖zⱼ - zᵢ‖³)`. -/
noncomputable def potentialDeriv1C {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (z w : Fin n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j ∈ univ.erase i,
    G * m i * m j * (-dotC (z j - z i) (w j - w i) / ‖z j - z i‖ ^ 3)

/-- Pairwise formula for `U''(t)` (`manuscript/main.tex` L232–237, `verification/square_pilot.py`
L47–50):
`U''(z, w) = (1/2) ∑ᵢ ∑_{j ≠ i} G mᵢ mⱼ (3 ⟨s, u⟩² / r⁵ - (‖u‖² + ⟨s, α⟩) / r³)`. -/
noncomputable def potentialDeriv2C {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (z w : Fin n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j ∈ univ.erase i,
    G * m i * m j *
      (3 * dotC (z j - z i) (w j - w i) ^ 2 / ‖z j - z i‖ ^ 5 -
        (dotC (w j - w i) (w j - w i) +
          dotC (z j - z i) (newtonianAccelC G m z j - newtonianAccelC G m z i)) /
          ‖z j - z i‖ ^ 3)

private lemma hasDerivAt_pair_dU {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hne : f t ≠ 0) :
    HasDerivAt (fun s => -dotC (f s) (g s) / ‖f s‖ ^ 3)
      (3 * dotC (f t) f' * dotC (f t) (g t) / ‖f t‖ ^ 5 -
        (dotC f' (g t) + dotC (f t) g') / ‖f t‖ ^ 3) t := by
  have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr hne
  have hnum : HasDerivAt (fun s => -dotC (f s) (g s)) (-(dotC f' (g t) + dotC (f t) g')) t :=
    (hasDerivAt_dotC hf hg).neg
  have hinv : HasDerivAt (fun s => ((‖f s‖)⁻¹) ^ 3)
      ((3 : ℕ) * ((‖f t‖)⁻¹) ^ (3 - 1) * (-dotC (f t) f' / ‖f t‖ ^ 3)) t :=
    (hasDerivAt_norm_inv hf hne).pow 3
  have hprod := hnum.mul hinv
  have hfn : (fun s => -dotC (f s) (g s) * ((‖f s‖)⁻¹) ^ 3) =
      fun s => -dotC (f s) (g s) / ‖f s‖ ^ 3 := by
    ext s; rw [inv_pow, div_eq_mul_inv]
  have hdv : -(dotC f' (g t) + dotC (f t) g') * ((‖f t‖)⁻¹) ^ 3 +
      -dotC (f t) (g t) * ((3 : ℕ) * ((‖f t‖)⁻¹) ^ (3 - 1) * (-dotC (f t) f' / ‖f t‖ ^ 3)) =
      3 * dotC (f t) f' * dotC (f t) (g t) / ‖f t‖ ^ 5 -
        (dotC f' (g t) + dotC (f t) g') / ‖f t‖ ^ 3 := by
    push_cast
    field_simp [hpos.ne']
    ring
  change HasDerivAt (fun s => -dotC (f s) (g s) * ((‖f s‖)⁻¹) ^ 3) _ t at hprod
  rw [hfn, hdv] at hprod
  exact hprod

/-- Genuine `HasDerivAt` link for `U'(t) = potentialDeriv1C`. -/
theorem hasDerivAt_potentialEnergyC_eq_dU {n : ℕ} {G : ℝ} {m : Fin n → ℝ} {a b : ℝ}
    {z w : ℝ → Fin n → ℂ} (hSol : IsNewtonianSolutionC G m a b z w)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => potentialEnergyC G m (z s)) (potentialDeriv1C G m (z t) (w t)) t := by
  have hd := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.sum fun j (hj : j ∈ Finset.univ.erase i) =>
      (hasDerivAt_norm_inv
        ((hSol.hasDeriv_pos t ht j).sub (hSol.hasDeriv_pos t ht i))
        (sub_ne_zero.mpr ((hSol.collisionFree t ht).ne (ne_of_mem_erase hj)))).const_mul
        (G * m i * m j)).const_mul (1 / 2 : ℝ)
  have hfn : (fun s => (1 / 2 : ℝ) * (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ.erase i,
      fun y => G * m i * m j * (‖((fun u => z u j) - fun u => z u i) y‖)⁻¹) s) =
      fun s => potentialEnergyC G m (z s) := by
    ext s; unfold potentialEnergyC
    rw [Finset.sum_apply]; congr 1; refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_apply]; rfl
  change HasDerivAt _ (potentialDeriv1C G m (z t) (w t)) t at hd
  rw [hfn] at hd
  exact hd

/-- Genuine `HasDerivAt` link for `U''(t) = potentialDeriv2C`. -/
theorem hasDerivAt_potentialDeriv1C {n : ℕ} {G : ℝ} {m : Fin n → ℝ} {a b : ℝ}
    {z w : ℝ → Fin n → ℂ} (hSol : IsNewtonianSolutionC G m a b z w)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => potentialDeriv1C G m (z s) (w s))
      (potentialDeriv2C G m (z t) (w t)) t := by
  have hd := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.sum fun j (hj : j ∈ Finset.univ.erase i) =>
      (hasDerivAt_pair_dU
        ((hSol.hasDeriv_pos t ht j).sub (hSol.hasDeriv_pos t ht i))
        ((hSol.hasDeriv_vel t ht j).sub (hSol.hasDeriv_vel t ht i))
        (sub_ne_zero.mpr ((hSol.collisionFree t ht).ne (ne_of_mem_erase hj)))).const_mul
        (G * m i * m j)).const_mul (1 / 2 : ℝ)
  have hfn : (fun s => (1 / 2 : ℝ) * (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ.erase i,
      fun y => G * m i * m j *
        (-dotC (((fun u => z u j) - fun u => z u i) y)
               (((fun u => w u j) - fun u => w u i) y) /
          ‖((fun u => z u j) - fun u => z u i) y‖ ^ 3)) s) =
      fun s => potentialDeriv1C G m (z s) (w s) := by
    ext s; unfold potentialDeriv1C
    rw [Finset.sum_apply]; congr 1; refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_apply]; rfl
  have hdv : (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
      G * m i * m j *
        (3 * dotC (z t j - z t i) (w t j - w t i) * dotC (z t j - z t i) (w t j - w t i) /
          ‖z t j - z t i‖ ^ 5 -
          (dotC (w t j - w t i) (w t j - w t i) +
            dotC (z t j - z t i) (newtonianAccelC G m (z t) j - newtonianAccelC G m (z t) i)) /
            ‖z t j - z t i‖ ^ 3) =
      potentialDeriv2C G m (z t) (w t) := by
    unfold potentialDeriv2C
    congr 1; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [hfn] at hd
  have hd' : HasDerivAt (fun s => potentialDeriv1C G m (z s) (w s))
      ((1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        G * m i * m j *
          (3 * dotC (z t j - z t i) (w t j - w t i) * dotC (z t j - z t i) (w t j - w t i) /
            ‖z t j - z t i‖ ^ 5 -
            (dotC (w t j - w t i) (w t j - w t i) +
              dotC (z t j - z t i) (newtonianAccelC G m (z t) j - newtonianAccelC G m (z t) i)) /
              ‖z t j - z t i‖ ^ 3)) t := hd
  rw [hdv] at hd'
  exact hd'

/-- Along any centered constant-inertia Newtonian trajectory (`n ≥ 2`), both `U'(t) = 0`
(`I''' = 2 U' = 0`) and `U''(t) = 0` (`I⁽⁴⁾ = 2 U'' = 0`) vanish identically on `Ioo a b`. -/
theorem constant_inertia_potential_derivs_zero {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} {a b : ℝ} {z w : ℝ → Fin n → ℂ}
    (hSol : IsNewtonianSolutionC G m a b z w)
    (hcent : ∀ t, centerOfMassC m (z t) = 0)
    {I₀ : ℝ} (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = I₀) :
    (∀ t ∈ Ioo a b, potentialDeriv1C G m (z t) (w t) = 0) ∧
    (∀ t ∈ Ioo a b, potentialDeriv2C G m (z t) (w t) = 0) := by
  rcases constant_inertia_virial_and_bounds hn hSol hcent hI with
    ⟨_, U₀, _, hU_const, _, _⟩
  have hdU_zero : ∀ t ∈ Ioo a b, potentialDeriv1C G m (z t) (w t) = 0 := by
    intro t ht
    have hconst : HasDerivAt (fun _ : ℝ => U₀) 0 t := hasDerivAt_const t U₀
    have heq : (fun s => potentialEnergyC G m (z s)) =ᶠ[nhds t] fun _ => U₀ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, hU_const⟩
    exact (hasDerivAt_potentialEnergyC_eq_dU hSol ht).unique (hconst.congr_of_eventuallyEq heq)
  refine ⟨hdU_zero, fun t ht => ?_⟩
  have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have heq : (fun s => potentialDeriv1C G m (z s) (w s)) =ᶠ[nhds t] fun _ => 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, hdU_zero⟩
  exact (hasDerivAt_potentialDeriv1C hSol ht).unique (hconst.congr_of_eventuallyEq heq)

/-! ## 8. Linear Center-of-Mass Motion, Nonzero `ω`, and Global (`t ∈ ℝ`) Gluing -/

/-- Along any Newtonian solution on `(a, b)`, the center of mass translates at constant velocity:
`c(z t) = c(z t₀) + (t - t₀) c(w t₀)`. -/
theorem centerOfMassC_linear_motion {n : ℕ} [NeZero n] {G : ℝ} {m : Fin n → ℝ} {a b : ℝ}
    {z w : ℝ → Fin n → ℂ} (hSol : IsNewtonianSolutionC G m a b z w)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) :
    ∀ t ∈ Ioo a b,
      centerOfMassC m (z t) = centerOfMassC m (z t₀) + ((t - t₀ : ℝ) : ℂ) * centerOfMassC m (w t₀) := by
  have hcm_pos_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => centerOfMassC m (z s)) (centerOfMassC m (w t)) t := by
    intro t ht
    unfold centerOfMassC
    have hs : HasDerivAt (fun s => ∑ i, (m i : ℂ) * z s i) (∑ i, (m i : ℂ) * w t i) t := by
      have h1 := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
        (hSol.hasDeriv_pos t ht i).const_mul (m i : ℂ)
      have hfn : (∑ i ∈ Finset.univ, fun s => (m i : ℂ) * z s i) =
          fun s => ∑ i, (m i : ℂ) * z s i := funext fun s => sum_apply s Finset.univ _
      rw [hfn] at h1
      exact h1
    exact hs.const_mul (totalMass m : ℂ)⁻¹
  have hcm_vel_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => centerOfMassC m (w s)) 0 t := by
    intro t ht
    unfold centerOfMassC
    have hs : HasDerivAt (fun s => ∑ i, (m i : ℂ) * w s i)
        (∑ i, (m i : ℂ) * newtonianAccelC G m (z t) i) t := by
      have h1 := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
        (hSol.hasDeriv_vel t ht i).const_mul (m i : ℂ)
      have hfn : (∑ i ∈ Finset.univ, fun s => (m i : ℂ) * w s i) =
          fun s => ∑ i, (m i : ℂ) * w s i := funext fun s => sum_apply s Finset.univ _
      rw [hfn] at h1
      exact h1
    have hd := hs.const_mul (totalMass m : ℂ)⁻¹
    rw [sum_mass_mul_newtonianAccelC, mul_zero] at hd
    exact hd
  have hvc_const : ∀ t ∈ Ioo a b, centerOfMassC m (w t) = centerOfMassC m (w t₀) :=
    fun t ht => is_const_of_hasDerivAt_zero hcm_vel_deriv ht ht₀
  intro t ht
  let g : ℝ → ℂ := fun s =>
    centerOfMassC m (z s) - (centerOfMassC m (z t₀) + ((s - t₀ : ℝ) : ℂ) * centerOfMassC m (w t₀))
  have hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := by
    intro s hs
    have hlin : HasDerivAt (fun u : ℝ => ((u - t₀ : ℝ) : ℂ) * centerOfMassC m (w t₀))
        ((1 : ℂ) * centerOfMassC m (w t₀)) s := by
      have h1 : HasDerivAt (fun u : ℝ => u - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const _
    rw [one_mul] at hlin
    have hlin2 : HasDerivAt
        (fun u : ℝ => centerOfMassC m (z t₀) + ((u - t₀ : ℝ) : ℂ) * centerOfMassC m (w t₀))
        (centerOfMassC m (w t₀)) s :=
      hlin.const_add (centerOfMassC m (z t₀))
    have hd := (hcm_pos_deriv s hs).sub hlin2
    rw [hvc_const s hs, sub_self] at hd
    exact hd
  have hgt0 : g t = g t₀ := is_const_of_hasDerivAt_zero hg_deriv ht ht₀
  have hg0 : g t₀ = 0 := by simp [g]
  rw [hg0] at hgt0
  exact sub_eq_zero.mp hgt0

private lemma hasDerivAt_exp_rot (ω : ℝ) (z₀ : ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I) * z₀)
      ((ω : ℂ) * Complex.I * Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) * z₀) s := by
  have h1 : HasDerivAt (fun u : ℝ => ω * u) ω s := by
    simpa using (hasDerivAt_id s).const_mul ω
  have h2 : HasDerivAt (fun u : ℝ => ((ω * u : ℝ) : ℂ) * Complex.I)
      ((ω : ℂ) * Complex.I) s :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const Complex.I
  have hexp := h2.cexp.mul_const z₀
  have hd_eq : (Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) * ((ω : ℂ) * Complex.I)) * z₀ =
      (ω : ℂ) * Complex.I * Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) * z₀ := by ring
  rw [hd_eq] at hexp
  exact hexp

/-- **Fixed-Mass Bounded-Interval to Global-`ℝ` Gluing Theorem (`0 sorry`):**
For any `n ≥ 2` and any fixed `(G, m)`, if every bounded-interval Newtonian trajectory `(q', v')`
for `(G, m)` with constant moment of inertia is a relative equilibrium, then every global-`ℝ`
constant-inertia trajectory `(q, v)` for `(G, m)` is a global `SO(2)` relative equilibrium with
strictly nonzero angular speed `ω ≠ 0` and uniform linear center-of-mass motion. -/
theorem saari_fixed_mass_imp_global {n : ℕ} (hn : 2 ≤ n) {G : ℝ} {m : Fin n → ℝ}
    (hLocal : ∀ (a b : ℝ) (q' v' : ℝ → Fin n → Plane),
      IsNewtonianSolution G m a b q' v' →
      HasConstantMomentOfInertia m a b q' →
      IsRelativeEquilibrium m a b q')
    {q v : ℝ → Fin n → Plane}
    (hSolG : IsNewtonianSolutionGlobal G m q v)
    (hConstG : HasConstantMomentOfInertiaGlobal m q) :
    IsRelativeEquilibriumGlobal m q v := by
  have : NeZero n := ⟨by omega⟩
  have hSaariC : ∀ (a b : ℝ) (z' w' : ℝ → Fin n → ℂ),
      IsNewtonianSolutionC G m a b z' w' →
      HasConstantMomentOfInertiaC m a b z' →
      IsRelativeEquilibriumC m a b z' := by
    intro a b z' w' hSolC hConstC
    let Φ := planeEquivComplex.symm.toContinuousLinearEquiv
    let q' : ℝ → Fin n → Plane := fun t i => planeEquivComplex.symm (z' t i)
    let v' : ℝ → Fin n → Plane := fun t i => planeEquivComplex.symm (w' t i)
    have hq_to_z : ∀ t, (fun i => planeEquivComplex (q' t i)) = z' t := by
      intro t; ext i; exact planeEquivComplex.apply_symm_apply (z' t i)
    have hSolP : IsNewtonianSolution G m a b q' v' := by
      refine ⟨hSolC.hab, hSolC.hG, hSolC.hm, ?_, ?_, ?_⟩
      · intro t ht i j hij
        exact hSolC.collisionFree t ht (planeEquivComplex.symm.injective.eq_iff.mp hij)
      · intro t ht i
        exact ContinuousLinearMap.hasFDerivAt (Φ : ℂ →L[ℝ] Plane) |>.comp_hasDerivAt t
          (hSolC.hasDeriv_pos t ht i)
      · intro t ht i
        have hd := ContinuousLinearMap.hasFDerivAt (Φ : ℂ →L[ℝ] Plane) |>.comp_hasDerivAt t
          (hSolC.hasDeriv_vel t ht i)
        have hacc : (Φ : ℂ →L[ℝ] Plane) (newtonianAccelC G m (z' t) i) =
            newtonianAccel G m (q' t) i := by
          apply planeEquivComplex.injective
          rw [planeEquivComplex_newtonianAccel, hq_to_z]
          exact planeEquivComplex.apply_symm_apply _
        rw [← hacc]
        exact hd
    have hConstP : HasConstantMomentOfInertia m a b q' := by
      rcases hConstC with ⟨I₀, hI₀⟩
      exact ⟨I₀, fun t ht => by rw [← planeEquivComplex_momentOfInertia, hq_to_z]; exact hI₀ t ht⟩
    rcases hLocal a b q' v' hSolP hConstP with ⟨t₀, ht₀, ω, hRE⟩
    refine ⟨t₀, ht₀, ω, fun t ht i => ?_⟩
    have hstep := congrArg planeEquivComplex (hRE t ht i)
    simpa [map_sub, planeEquivComplex_centerOfMass, planeEquivComplex_rot2D, hq_to_z, q'] using hstep
  let Ψ := planeEquivComplex.toContinuousLinearEquiv
  let z : ℝ → Fin n → ℂ := fun t i => planeEquivComplex (q t i)
  let w : ℝ → Fin n → ℂ := fun t i => planeEquivComplex (v t i)
  have hSol_on : ∀ a b : ℝ, a < b → IsNewtonianSolutionC G m a b z w := by
    intro a b hab
    refine ⟨hab, hSolG.hG, hSolG.hm, ?_, ?_, ?_⟩
    · intro t _ i j hij
      exact hSolG.collisionFree t (planeEquivComplex.injective hij)
    · intro t _ i
      exact ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
        (hSolG.hasDeriv_pos t i)
    · intro t _ i
      have hd := ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
        (hSolG.hasDeriv_vel t i)
      have hacc : (Ψ : Plane →L[ℝ] ℂ) (newtonianAccel G m (q t) i) =
          newtonianAccelC G m (z t) i :=
        planeEquivComplex_newtonianAccel G m (q t) i
      rw [← hacc]
      exact hd
  rcases hConstG with ⟨I₀, hI₀⟩
  have hConst_on : ∀ a b : ℝ, HasConstantMomentOfInertiaC m a b z := fun a b =>
    ⟨I₀, fun t _ => by simpa [z, planeEquivComplex_momentOfInertia] using hI₀ t⟩
  -- Part 1: Global linear center-of-mass motion
  have hcm_lin : ∀ t : ℝ,
      centerOfMass m (q t) = centerOfMass m (q 0) + t • centerOfMass m (v 0) := by
    intro t
    let R : ℝ := |t| + 1
    have hR : -R < R := by dsimp [R]; linarith [abs_nonneg t]
    have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := by dsimp [R]; constructor <;> linarith [abs_nonneg t]
    have ht_mem : t ∈ Ioo (-R) R := by
      dsimp [R]; constructor <;> linarith [neg_abs_le t, le_abs_self t]
    have hcmC := centerOfMassC_linear_motion (hSol_on (-R) R hR) h0_mem t ht_mem
    apply planeEquivComplex.injective
    rw [map_add, planeEquivComplex_smul_eq_mul, planeEquivComplex_centerOfMass,
        planeEquivComplex_centerOfMass, planeEquivComplex_centerOfMass]
    simpa [z, w] using hcmC
  -- Part 2: Extract canonical ω₁ on Ioo (-1) 1 and glue across Ioo (-R) R for arbitrary t : ℝ
  let z₀ : ℝ → Fin n → ℂ := fun s i => z s i - centerOfMassC m (z s)
  let w₀ : ℝ → Fin n → ℂ := fun s i => w s i - centerOfMassC m (w s)
  have hSol1 := hSol_on (-1) 1 (by norm_num)
  obtain ⟨hSol1_0, hcent0, _, hI1_eq, _⟩ := center_of_mass_reduction hSol1
  have h0_in1 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  rcases hSaariC (-1) 1 z w hSol1 (hConst_on (-1) 1) with ⟨t₁, ht₁, ω₁, hRE1⟩
  have hz₀_on1 : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ i,
      z₀ s i = Complex.exp (((ω₁ * s : ℝ) : ℂ) * Complex.I) * z₀ 0 i := by
    intro s hs i
    have hs_eq : z₀ s i = Complex.exp (((ω₁ * (s - t₁) : ℝ) : ℂ) * Complex.I) * z₀ t₁ i :=
      hRE1 s hs i
    have h0_eq : z₀ 0 i = Complex.exp (((ω₁ * (0 - t₁) : ℝ) : ℂ) * Complex.I) * z₀ t₁ i :=
      hRE1 0 h0_in1 i
    rw [hs_eq, h0_eq, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hw₀_at0 : ∀ i, w₀ 0 i = (ω₁ : ℂ) * Complex.I * z₀ 0 i := by
    intro i
    have hd_lhs : HasDerivAt (fun s => z₀ s i) (w₀ 0 i) 0 := hSol1_0.hasDeriv_pos 0 h0_in1 i
    have hd_rhs := hasDerivAt_exp_rot ω₁ (z₀ 0 i) 0
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hd_rhs
    have heq : (fun s => z₀ s i) =ᶠ[nhds (0 : ℝ)]
        fun s => Complex.exp (((ω₁ * s : ℝ) : ℂ) * Complex.I) * z₀ 0 i :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo (-1) 1, isOpen_Ioo.mem_nhds h0_in1,
        fun s hs => hz₀_on1 s hs i⟩
    exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq)
  -- Show ω₁ ≠ 0 from 2 T = U₀ > 0
  have hI0_on1 : ∀ s ∈ Ioo (-1 : ℝ) 1, momentOfInertiaC m (z₀ s) = I₀ := by
    intro s hs
    rw [hI1_eq s]
    simpa [z, planeEquivComplex_momentOfInertia] using hI₀ s
  rcases constant_inertia_virial_and_bounds hn hSol1_0 hcent0 hI0_on1 with
    ⟨_, U₀, hU₀_pos, _, h2T_eq, _⟩
  have hω₁_ne : ω₁ ≠ 0 := by
    intro h0
    have hw_zero : w₀ 0 = fun _ => 0 := by
      ext i; simp [hw₀_at0 i, h0]
    have h2T0 : 2 * kineticEnergyC m (w₀ 0) = 0 := by
      rw [hw_zero]; unfold kineticEnergyC; simp
    have hU0_eq := h2T_eq 0 h0_in1
    linarith
  -- Find a body k₀ with z₀ 0 k₀ ≠ 0 (since n ≥ 2 and z₀ 0 is injective)
  let p₀ : Fin n := ⟨0, by omega⟩
  let p₁ : Fin n := ⟨1, by omega⟩
  have hp₀₁ : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  have hex_nz : ∃ k₀, z₀ 0 k₀ ≠ 0 := by
    by_contra hall
    simp only [not_exists, Decidable.not_not] at hall
    exact hp₀₁ (hSol1_0.collisionFree 0 h0_in1 (by
      change z₀ 0 p₀ = z₀ 0 p₁
      rw [hall p₀, hall p₁]))
  rcases hex_nz with ⟨k₀, hk₀_ne⟩
  refine ⟨hcm_lin, ω₁, hω₁_ne, fun t i => ?_⟩
  let R : ℝ := |t| + 1
  have hR : -R < R := by dsimp [R]; linarith [abs_nonneg t]
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := by dsimp [R]; constructor <;> linarith [abs_nonneg t]
  have ht_mem : t ∈ Ioo (-R) R := by
    dsimp [R]; constructor <;> linarith [neg_abs_le t, le_abs_self t]
  have hSolR := hSol_on (-R) R hR
  obtain ⟨hSolR_0, _, _, _, _⟩ := center_of_mass_reduction hSolR
  rcases hSaariC (-R) R z w hSolR (hConst_on (-R) R) with ⟨t₂, ht₂, ω_R, hRER⟩
  have hz₀_onR : ∀ s ∈ Ioo (-R) R, ∀ j,
      z₀ s j = Complex.exp (((ω_R * s : ℝ) : ℂ) * Complex.I) * z₀ 0 j := by
    intro s hs j
    have hs_eq : z₀ s j = Complex.exp (((ω_R * (s - t₂) : ℝ) : ℂ) * Complex.I) * z₀ t₂ j :=
      hRER s hs j
    have h0_eq : z₀ 0 j = Complex.exp (((ω_R * (0 - t₂) : ℝ) : ℂ) * Complex.I) * z₀ t₂ j :=
      hRER 0 h0_mem j
    rw [hs_eq, h0_eq, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hw₀_at0_R : w₀ 0 k₀ = (ω_R : ℂ) * Complex.I * z₀ 0 k₀ := by
    have hd_lhs : HasDerivAt (fun s => z₀ s k₀) (w₀ 0 k₀) 0 := hSolR_0.hasDeriv_pos 0 h0_mem k₀
    have hd_rhs := hasDerivAt_exp_rot ω_R (z₀ 0 k₀) 0
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hd_rhs
    have heq : (fun s => z₀ s k₀) =ᶠ[nhds (0 : ℝ)]
        fun s => Complex.exp (((ω_R * s : ℝ) : ℂ) * Complex.I) * z₀ 0 k₀ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo (-R) R, isOpen_Ioo.mem_nhds h0_mem,
        fun s hs => hz₀_onR s hs k₀⟩
    exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq)
  have hω_eq : ω_R = ω₁ := by
    have heq_w : (ω_R : ℂ) * Complex.I * z₀ 0 k₀ = (ω₁ : ℂ) * Complex.I * z₀ 0 k₀ := by
      rw [← hw₀_at0_R, hw₀_at0 k₀]
    have hIz_ne : Complex.I * z₀ 0 k₀ ≠ 0 := mul_ne_zero Complex.I_ne_zero hk₀_ne
    have hmul : (ω_R : ℂ) * (Complex.I * z₀ 0 k₀) = (ω₁ : ℂ) * (Complex.I * z₀ 0 k₀) := by
      linear_combination heq_w
    exact Complex.ofReal_injective (mul_right_cancel₀ hIz_ne hmul)
  have hzt := hz₀_onR t ht_mem i
  rw [hω_eq] at hzt
  apply planeEquivComplex.injective
  simpa [z₀, z, map_sub, planeEquivComplex_centerOfMass, planeEquivComplex_rot2D] using hzt

/-- **Bounded-Interval to Global-`ℝ` Gluing Theorem (`0 sorry`):**
For any `n ≥ 2`, `SaariConjecturePlanar n` (on bounded open intervals `Ioo a b`) implies
`SaariConjecturePlanarGlobal n` on all of `ℝ`, with strictly nonzero angular velocity `ω ≠ 0` and
explicit uniform linear center-of-mass motion. -/
theorem saariConjecturePlanar_imp_global {n : ℕ} (hn : 2 ≤ n)
    (hSaari : SaariConjecturePlanar n) :
    SaariConjecturePlanarGlobal n :=
  fun G m _ _ hSolG hConstG =>
    saari_fixed_mass_imp_global hn (hSaari G m) hSolG hConstG

/-- Equal-mass bounded-interval to global-`ℝ` gluing theorem (`saari_equal_mass.tex` L78–87). -/
theorem saariPlanarFourEqualMass_imp_global
    (hEqual : SaariPlanarFourEqualMass) :
    SaariPlanarFourEqualMassGlobal :=
  fun G m₀ _ _ hSolG hConstG =>
    saari_fixed_mass_imp_global (by decide) (hEqual G m₀) hSolG hConstG

/-! ## 9. Phase Compactness Bounds, Central Configuration Property & Similarity Scaling -/

/-- Along any centered constant-inertia Newtonian trajectory (`n ≥ 2`), individual body positions
and velocities remain uniformly bounded (`mᵢ ‖zᵢ(t)‖² ≤ I₀` and `mᵢ ‖wᵢ(t)‖² ≤ U₀`,
`saari_equal_mass.tex` L78–80). -/
theorem constant_inertia_phase_bounds {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} {a b : ℝ} {z w : ℝ → Fin n → ℂ}
    (hSol : IsNewtonianSolutionC G m a b z w)
    (hcent : ∀ t, centerOfMassC m (z t) = 0)
    {I₀ : ℝ} (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = I₀) :
    0 < I₀ ∧ ∃ U₀ : ℝ, 0 < U₀ ∧
      (∀ t ∈ Ioo a b, potentialEnergyC G m (z t) = U₀) ∧
      (∀ t ∈ Ioo a b, 2 * kineticEnergyC m (w t) = U₀) ∧
      (∀ t ∈ Ioo a b, ∀ i, m i * ‖z t i‖ ^ 2 ≤ I₀) ∧
      (∀ t ∈ Ioo a b, ∀ i, m i * ‖w t i‖ ^ 2 ≤ U₀) := by
  rcases constant_inertia_virial_and_bounds hn hSol hcent hI with
    ⟨hI₀_pos, U₀, hU₀_pos, hU_const, h2T_const, _⟩
  refine ⟨hI₀_pos, U₀, hU₀_pos, hU_const, h2T_const, ?_, ?_⟩
  · intro t ht i
    have hsum : ∑ j, m j * ‖z t j‖ ^ 2 = I₀ := by
      have hIt := hI t ht
      unfold momentOfInertiaC at hIt
      simpa [hcent t] using hIt
    rw [← hsum]
    exact single_le_sum (fun j _ => mul_nonneg (hSol.hm j).le (sq_nonneg ‖z t j‖)) (mem_univ i)
  · intro t ht i
    have hsum : ∑ j, m j * ‖w t j‖ ^ 2 = U₀ := by
      have hTt := h2T_const t ht
      unfold kineticEnergyC at hTt
      linarith
    rw [← hsum]
    exact single_le_sum (fun j _ => mul_nonneg (hSol.hm j).le (sq_nonneg ‖w t j‖)) (mem_univ i)

/-- **Central Configuration Theorem for Complex Relative Equilibria (`0 sorry`):**
Every collision-free planar Newtonian solution `(z, w)` (`n ≥ 2`) on `(a, b)` that satisfies
`IsRelativeEquilibriumC` automatically has uniform linear center-of-mass motion, nonzero angular
speed `ω ≠ 0`, rigid velocity `w(t, i) - c(w(t)) = i ω (z(t, i) - c(z(t)))`, and satisfies the
central-configuration equation `Fᵢ(z(t)) = -ω² (z(t, i) - c(z(t)))` at every `t ∈ (a, b)`. -/
theorem relativeEquilibriumC_is_central_configuration {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} {a b : ℝ} {z w : ℝ → Fin n → ℂ}
    (hSol : IsNewtonianSolutionC G m a b z w)
    (hRE : IsRelativeEquilibriumC m a b z) :
    ∃ t₀ ∈ Ioo a b, ∃ ω : ℝ, ω ≠ 0 ∧
      (∀ t ∈ Ioo a b,
        centerOfMassC m (z t) = centerOfMassC m (z t₀) + ((t - t₀ : ℝ) : ℂ) * centerOfMassC m (w t₀)) ∧
      (∀ t ∈ Ioo a b, ∀ i,
        z t i - centerOfMassC m (z t) =
          Complex.exp (((ω * (t - t₀) : ℝ) : ℂ) * Complex.I) * (z t₀ i - centerOfMassC m (z t₀))) ∧
      (∀ t ∈ Ioo a b, ∀ i,
        w t i - centerOfMassC m (w t) =
          (ω : ℂ) * Complex.I * (z t i - centerOfMassC m (z t))) ∧
      (∀ t ∈ Ioo a b, ∀ i,
        newtonianAccelC G m (z t) i =
          -((ω ^ 2 : ℝ) : ℂ) * (z t i - centerOfMassC m (z t))) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hSol₀, hcent₀, _, _, hRE_cm⟩ := center_of_mass_reduction hSol
  let z₀ : ℝ → Fin n → ℂ := fun t i => z t i - centerOfMassC m (z t)
  let w₀ : ℝ → Fin n → ℂ := fun t i => w t i - centerOfMassC m (w t)
  rcases hRE_cm.mpr hRE with ⟨t₀, ht₀, ω, hrot₀⟩
  have hrot : ∀ t ∈ Ioo a b, ∀ i,
      z₀ t i = Complex.exp (((ω * (t - t₀) : ℝ) : ℂ) * Complex.I) * z₀ t₀ i := by
    intro t ht i
    have h := hrot₀ t ht i
    simpa [z₀, hcent₀ t, hcent₀ t₀] using h
  -- Constant moment of inertia follows from isometric rotation
  let I₀ : ℝ := momentOfInertiaC m (z₀ t₀)
  have hI_const : ∀ t ∈ Ioo a b, momentOfInertiaC m (z₀ t) = I₀ := by
    intro t ht
    dsimp only [momentOfInertiaC, I₀]
    rw [hcent₀ t, hcent₀ t₀]
    simp only [sub_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [hrot t ht i, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- Differentiate z₀ once to get w₀ t i = i ω z₀ t i
  have hw₀_eq : ∀ t ∈ Ioo a b, ∀ i, w₀ t i = (ω : ℂ) * Complex.I * z₀ t i := by
    intro t ht i
    have hd_lhs : HasDerivAt (fun s => z₀ s i) (w₀ t i) t := hSol₀.hasDeriv_pos t ht i
    let base : ℂ := Complex.exp (((-ω * t₀ : ℝ) : ℂ) * Complex.I) * z₀ t₀ i
    have hd_rhs := hasDerivAt_exp_rot ω base t
    have heq : (fun s => z₀ s i) =ᶠ[nhds t]
        fun s => Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) * base := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, fun s hs => ?_⟩
      dsimp only
      rw [hrot s hs i]
      dsimp only [base]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    have hw_val := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq)
    rw [hw_val]
    have h_back : Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * base = z₀ t i := by
      rw [hrot t ht i]
      dsimp only [base]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    calc (ω : ℂ) * Complex.I * Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * base
      _ = (ω : ℂ) * Complex.I * (Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * base) := by ring
      _ = (ω : ℂ) * Complex.I * z₀ t i := by rw [h_back]
  -- Nonvanishing ω ≠ 0 from 2 T = U₀ > 0
  rcases constant_inertia_virial_and_bounds hn hSol₀ hcent₀ hI_const with
    ⟨_, U₀, hU₀_pos, _, h2T_eq, _⟩
  have hω_ne : ω ≠ 0 := by
    intro h0
    have hw_zero : w₀ t₀ = fun _ => 0 := by
      ext i; simp [hw₀_eq t₀ ht₀ i, h0]
    have h2T0 : 2 * kineticEnergyC m (w₀ t₀) = 0 := by
      rw [hw_zero]; unfold kineticEnergyC; simp
    have hU0_eq := h2T_eq t₀ ht₀
    linarith
  -- Differentiate w₀ once more to get newtonianAccelC = -ω² z₀
  have hacc_eq : ∀ t ∈ Ioo a b, ∀ i,
      newtonianAccelC G m (z t) i = -((ω ^ 2 : ℝ) : ℂ) * z₀ t i := by
    intro t ht i
    have hacc₀ : newtonianAccelC G m (z₀ t) i = newtonianAccelC G m (z t) i := by
      unfold newtonianAccelC z₀
      congr 1; apply sum_congr rfl; intro j _
      have hd : z t j - centerOfMassC m (z t) - (z t i - centerOfMassC m (z t)) = z t j - z t i := by
        ring
      rw [hd]
    have hd_lhs : HasDerivAt (fun s => w₀ s i) (newtonianAccelC G m (z₀ t) i) t :=
      hSol₀.hasDeriv_vel t ht i
    have hd_rhs : HasDerivAt (fun s => (ω : ℂ) * Complex.I * z₀ s i)
        ((ω : ℂ) * Complex.I * w₀ t i) t :=
      (hSol₀.hasDeriv_pos t ht i).const_mul ((ω : ℂ) * Complex.I)
    have heq : (fun s => w₀ s i) =ᶠ[nhds t] fun s => (ω : ℂ) * Complex.I * z₀ s i :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht,
        fun s hs => hw₀_eq s hs i⟩
    have hval := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq)
    rw [← hacc₀, hval, hw₀_eq t ht i]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    dsimp only [z₀]
    push_cast
    linear_combination (ω : ℂ) ^ 2 * (z t i - centerOfMassC m (z t)) * hI2
  exact ⟨t₀, ht₀, ω, hω_ne, centerOfMassC_linear_motion hSol ht₀, hrot, hw₀_eq, hacc_eq⟩

/-- **Central Configuration Theorem for Euclidean `Plane = ℝ²` Relative Equilibria (`0 sorry`):**
Every collision-free planar Newtonian solution `(q, v)` (`n ≥ 2`) on `(a, b)` satisfying
`IsRelativeEquilibrium` has uniform linear center-of-mass motion, nonzero angular speed `ω ≠ 0`,
and satisfies the central-configuration force equation
`newtonianAccel G m (q t) i = -(ω ^ 2) • (q t i - centerOfMass m (q t))` for all `t ∈ (a, b)`. -/
theorem relativeEquilibrium_is_central_configuration {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} {a b : ℝ} {q v : ℝ → Fin n → Plane}
    (hSol : IsNewtonianSolution G m a b q v)
    (hRE : IsRelativeEquilibrium m a b q) :
    ∃ t₀ ∈ Ioo a b, ∃ ω : ℝ, ω ≠ 0 ∧
      (∀ t ∈ Ioo a b,
        centerOfMass m (q t) = centerOfMass m (q t₀) + (t - t₀) • centerOfMass m (v t₀)) ∧
      (∀ t ∈ Ioo a b, ∀ i,
        q t i - centerOfMass m (q t) = rot2D (ω * (t - t₀)) (q t₀ i - centerOfMass m (q t₀))) ∧
      (∀ t ∈ Ioo a b, ∀ i,
        newtonianAccel G m (q t) i = -(ω ^ 2) • (q t i - centerOfMass m (q t))) := by
  let Ψ := planeEquivComplex.toContinuousLinearEquiv
  let z : ℝ → Fin n → ℂ := fun t i => planeEquivComplex (q t i)
  let w : ℝ → Fin n → ℂ := fun t i => planeEquivComplex (v t i)
  have hSolC : IsNewtonianSolutionC G m a b z w := by
    refine ⟨hSol.hab, hSol.hG, hSol.hm, ?_, ?_, ?_⟩
    · intro t ht i j hij
      exact hSol.collisionFree t ht (planeEquivComplex.injective hij)
    · intro t ht i
      exact ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
        (hSol.hasDeriv_pos t ht i)
    · intro t ht i
      have hd := ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
        (hSol.hasDeriv_vel t ht i)
      have hacc : (Ψ : Plane →L[ℝ] ℂ) (newtonianAccel G m (q t) i) =
          newtonianAccelC G m (z t) i :=
        planeEquivComplex_newtonianAccel G m (q t) i
      rw [← hacc]
      exact hd
  have hREC : IsRelativeEquilibriumC m a b z := by
    rcases hRE with ⟨t₀, ht₀, ω, hrot⟩
    refine ⟨t₀, ht₀, ω, fun t ht i => ?_⟩
    have hstep := congrArg planeEquivComplex (hrot t ht i)
    simpa [z, map_sub, planeEquivComplex_centerOfMass, planeEquivComplex_rot2D] using hstep
  rcases relativeEquilibriumC_is_central_configuration hn hSolC hREC with
    ⟨t₀, ht₀, ω, hω_ne, hcmC, hrotC, _, haccC⟩
  refine ⟨t₀, ht₀, ω, hω_ne, ?_, ?_, ?_⟩
  · intro t ht
    apply planeEquivComplex.injective
    rw [map_add, planeEquivComplex_smul_eq_mul, planeEquivComplex_centerOfMass,
        planeEquivComplex_centerOfMass, planeEquivComplex_centerOfMass]
    simpa [z, w] using hcmC t ht
  · intro t ht i
    apply planeEquivComplex.injective
    simpa [z, map_sub, planeEquivComplex_centerOfMass, planeEquivComplex_rot2D] using hrotC t ht i
  · intro t ht i
    apply planeEquivComplex.injective
    rw [planeEquivComplex_newtonianAccel, planeEquivComplex_smul_eq_mul, map_sub,
        planeEquivComplex_centerOfMass]
    simpa [z] using haccC t ht i

/-- **Newtonian Spatiotemporal & Mass Similarity Reduction (`0 sorry`, `saari_equal_mass.tex` L67–81):**
Given any centered collision-free Newtonian solution `(z, w)` on `(a, b)` and positive scaling
factors `μ > 0` (mass scale) and `r > 0` (length scale), setting `α = √(G / (μ r³))` and defining
`m'ᵢ = μ mᵢ`, `Z(τ, i) = r⁻¹ z(τ / α, i)`, `W(τ, i) = α⁻¹ r⁻¹ w(τ / α, i)` on `(a α, b α)` produces
a centered unit-gravity (`G = 1`) Newtonian solution `(Z, W)` satisfying
`momentOfInertiaC m' (Z τ) = (μ / r²) momentOfInertiaC m (z (τ / α))` and preserving relative
equilibria (`IsRelativeEquilibriumC m' (a * α) (b * α) Z ↔ IsRelativeEquilibriumC m a b z`). -/
theorem similarity_reduction {n : ℕ} [NeZero n] {G : ℝ} {m : Fin n → ℝ} {a b : ℝ}
    {z w : ℝ → Fin n → ℂ} (hSol : IsNewtonianSolutionC G m a b z w)
    (hcent : ∀ t, centerOfMassC m (z t) = 0)
    {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    let α : ℝ := Real.sqrt (G / (μ * r ^ 3))
    let m' : Fin n → ℝ := fun i => μ * m i
    let Z : ℝ → Fin n → ℂ := fun τ i => ((r : ℂ)⁻¹) * z (τ / α) i
    let W : ℝ → Fin n → ℂ := fun τ i => ((α : ℂ)⁻¹) * ((r : ℂ)⁻¹) * w (τ / α) i
    0 < α ∧
      IsNewtonianSolutionC 1 m' (a * α) (b * α) Z W ∧
      (∀ τ, centerOfMassC m' (Z τ) = 0) ∧
      (∀ τ, momentOfInertiaC m' (Z τ) = (μ / r ^ 2) * momentOfInertiaC m (z (τ / α))) ∧
      (IsRelativeEquilibriumC m' (a * α) (b * α) Z ↔ IsRelativeEquilibriumC m a b z) := by
  intro α m' Z W
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have harg_pos : 0 < G / (μ * r ^ 3) := div_pos hSol.hG (mul_pos hμ hr3)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr harg_pos
  have hα_sq : α ^ 2 = G / (μ * r ^ 3) := Real.sq_sqrt harg_pos.le
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrc_inv_ne : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero hrc_ne
  have hμc_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hM_pos : 0 < totalMass m := totalMass_pos hSol.hm
  have hM_ne : totalMass m ≠ 0 := hM_pos.ne'
  have htime_mem : ∀ τ ∈ Ioo (a * α) (b * α), τ / α ∈ Ioo a b := by
    intro τ hτ
    exact ⟨(lt_div_iff₀ hα_pos).mpr hτ.1, (div_lt_iff₀ hα_pos).mpr hτ.2⟩
  have htime_deriv : ∀ τ : ℝ, HasDerivAt (fun s => s / α) (α⁻¹) τ := fun τ => by
    have hd : HasDerivAt (fun s => s * α⁻¹) (1 * α⁻¹) τ := (hasDerivAt_id τ).mul_const α⁻¹
    simpa [div_eq_mul_inv] using hd
  have hcentZ : ∀ τ, centerOfMassC m' (Z τ) = 0 := by
    intro τ
    have hsum0 : (∑ i, (m i : ℂ) * z (τ / α) i) = 0 := by
      have hc := hcent (τ / α)
      unfold centerOfMassC at hc
      exact (mul_eq_zero.mp hc).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr hM_ne))
    unfold centerOfMassC Z m'
    have hfac : (∑ i, ((μ * m i : ℝ) : ℂ) * ((r : ℂ)⁻¹ * z (τ / α) i)) =
        (μ : ℂ) * (r : ℂ)⁻¹ * ∑ i, (m i : ℂ) * z (τ / α) i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => by push_cast; ring
    rw [hfac, hsum0, mul_zero, mul_zero]
  have hIZ : ∀ τ, momentOfInertiaC m' (Z τ) = (μ / r ^ 2) * momentOfInertiaC m (z (τ / α)) := by
    intro τ
    dsimp only [momentOfInertiaC]
    rw [hcentZ τ, hcent (τ / α)]
    simp only [sub_zero]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [Z, m']
    have hnorm : ‖(r : ℂ)⁻¹ * z (τ / α) i‖ = r⁻¹ * ‖z (τ / α) i‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [hnorm]
    field_simp [hr.ne']
  refine ⟨hα_pos, ?_, hcentZ, hIZ, ?_⟩
  · refine ⟨mul_lt_mul_of_pos_right hSol.hab hα_pos, zero_lt_one,
      fun i => mul_pos hμ (hSol.hm i), ?_, ?_, ?_⟩
    · intro τ hτ i j hij
      exact hSol.collisionFree (τ / α) (htime_mem τ hτ) (mul_left_cancel₀ hrc_inv_ne hij)
    · intro τ hτ i
      have hd := ((hSol.hasDeriv_pos (τ / α) (htime_mem τ hτ) i).scomp τ
        (htime_deriv τ)).const_mul ((r : ℂ)⁻¹)
      have hfn : (fun x => (r : ℂ)⁻¹ * ((fun s => z s i) ∘ fun s => s / α) x) = fun s => Z s i := rfl
      have hdv : (r : ℂ)⁻¹ * (α⁻¹ • w (τ / α) i) = W τ i := by
        dsimp only [W]
        rw [Complex.real_smul, Complex.ofReal_inv]
        ring
      rw [hfn, hdv] at hd
      exact hd
    · intro τ hτ i
      have hd := ((hSol.hasDeriv_vel (τ / α) (htime_mem τ hτ) i).scomp τ
        (htime_deriv τ)).const_mul (((α : ℂ)⁻¹) * ((r : ℂ)⁻¹))
      have hfn : (fun x => (α : ℂ)⁻¹ * (r : ℂ)⁻¹ * ((fun s => w s i) ∘ fun s => s / α) x) =
          fun s => W s i := rfl
      have hsmul : (α : ℂ)⁻¹ * (r : ℂ)⁻¹ * (α⁻¹ • newtonianAccelC G m (z (τ / α)) i) =
          (α : ℂ)⁻¹ * (r : ℂ)⁻¹ * (α : ℂ)⁻¹ * newtonianAccelC G m (z (τ / α)) i := by
        rw [Complex.real_smul, Complex.ofReal_inv]
        ring
      have hacc : (α : ℂ)⁻¹ * (r : ℂ)⁻¹ * (α : ℂ)⁻¹ * newtonianAccelC G m (z (τ / α)) i =
          newtonianAccelC 1 m' (Z τ) i := by
        unfold newtonianAccelC Z m'
        simp only [Complex.ofReal_one, one_mul, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hdiff : (r : ℂ)⁻¹ * z (τ / α) j - (r : ℂ)⁻¹ * z (τ / α) i =
            (r : ℂ)⁻¹ * (z (τ / α) j - z (τ / α) i) := by ring
        have hnorm : ‖(r : ℂ)⁻¹ * (z (τ / α) j - z (τ / α) i)‖ =
            r⁻¹ * ‖z (τ / α) j - z (τ / α) i‖ := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
        rw [hdiff, hnorm]
        set d := ‖z (τ / α) j - z (τ / α) i‖
        have hd_ne : d ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq =>
          (ne_of_mem_erase hj) (hSol.collisionFree (τ / α) (htime_mem τ hτ) heq))
        have hα2_inv : α⁻¹ * α⁻¹ = μ * r ^ 3 / G := by
          have h1 : (α ^ 2)⁻¹ = (G / (μ * r ^ 3))⁻¹ := congrArg Inv.inv hα_sq
          rw [inv_div] at h1
          calc α⁻¹ * α⁻¹ = (α ^ 2)⁻¹ := by ring
            _ = μ * r ^ 3 / G := h1
        have hscale_re : α⁻¹ * α⁻¹ * G * (m j / d ^ 3) = (μ * m j) / (r⁻¹ * d) ^ 3 := by
          calc α⁻¹ * α⁻¹ * G * (m j / d ^ 3)
            _ = (μ * r ^ 3 / G) * G * (m j / d ^ 3) := by rw [hα2_inv]
            _ = (μ * m j) / (r⁻¹ * d) ^ 3 := by field_simp [hSol.hG.ne', hr.ne', hd_ne]
        have hscale_c : (α : ℂ)⁻¹ * (α : ℂ)⁻¹ * (G : ℂ) * ((m j / d ^ 3 : ℝ) : ℂ) =
            (((μ * m j) / (r⁻¹ * d) ^ 3 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_inv]
          calc ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * (G : ℂ) * ((m j / d ^ 3 : ℝ) : ℂ)
            _ = (((α⁻¹ * α⁻¹ * G * (m j / d ^ 3) : ℝ)) : ℂ) := by push_cast; ring
            _ = (((μ * m j) / (r⁻¹ * d) ^ 3 : ℝ) : ℂ) := by rw [hscale_re]
        calc (α : ℂ)⁻¹ * (r : ℂ)⁻¹ * (α : ℂ)⁻¹ * ((G : ℂ) * (((m j / d ^ 3 : ℝ) : ℂ) *
              (z (τ / α) j - z (τ / α) i)))
          _ = ((α : ℂ)⁻¹ * (α : ℂ)⁻¹ * (G : ℂ) * ((m j / d ^ 3 : ℝ) : ℂ)) *
              ((r : ℂ)⁻¹ * (z (τ / α) j - z (τ / α) i)) := by ring
          _ = (((μ * m j) / (r⁻¹ * d) ^ 3 : ℝ) : ℂ) *
              ((r : ℂ)⁻¹ * (z (τ / α) j - z (τ / α) i)) := by rw [hscale_c]
      rw [hfn, hsmul, hacc] at hd
      exact hd
  · constructor
    · rintro ⟨τ₀, hτ₀, ω', hrotZ⟩
      refine ⟨τ₀ / α, htime_mem τ₀ hτ₀, ω' * α, fun t ht i => ?_⟩
      rw [hcent t, hcent (τ₀ / α), sub_zero, sub_zero]
      have htα : t * α ∈ Ioo (a * α) (b * α) :=
        ⟨mul_lt_mul_of_pos_right ht.1 hα_pos, mul_lt_mul_of_pos_right ht.2 hα_pos⟩
      have hZ_eq := hrotZ (t * α) htα i
      rw [hcentZ (t * α), hcentZ τ₀, sub_zero, sub_zero] at hZ_eq
      dsimp only [Z] at hZ_eq
      have hdiv : t * α / α = t := mul_div_cancel_right₀ t hα_pos.ne'
      rw [hdiv] at hZ_eq
      have hmul := congrArg (fun x => (r : ℂ) * x) hZ_eq
      change (r : ℂ) * ((r : ℂ)⁻¹ * z t i) = _ at hmul
      rw [mul_inv_cancel_left₀ hrc_ne] at hmul
      rw [hmul]
      have hexp : ω' * (t * α - τ₀) = ω' * α * (t - τ₀ / α) := by
        field_simp [hα_pos.ne']
      rw [hexp]
      calc (r : ℂ) * (Complex.exp ((((ω' * α * (t - τ₀ / α)) : ℝ) : ℂ) * Complex.I) *
            ((r : ℂ)⁻¹ * z (τ₀ / α) i))
        _ = Complex.exp ((((ω' * α * (t - τ₀ / α)) : ℝ) : ℂ) * Complex.I) *
            ((r : ℂ) * ((r : ℂ)⁻¹ * z (τ₀ / α) i)) := by ring
        _ = Complex.exp ((((ω' * α * (t - τ₀ / α)) : ℝ) : ℂ) * Complex.I) * z (τ₀ / α) i := by
            rw [mul_inv_cancel_left₀ hrc_ne]
    · rintro ⟨t₀, ht₀, ω, hrotz⟩
      have ht₀α : t₀ * α ∈ Ioo (a * α) (b * α) :=
        ⟨mul_lt_mul_of_pos_right ht₀.1 hα_pos, mul_lt_mul_of_pos_right ht₀.2 hα_pos⟩
      refine ⟨t₀ * α, ht₀α, ω / α, fun τ hτ i => ?_⟩
      rw [hcentZ τ, hcentZ (t₀ * α), sub_zero, sub_zero]
      dsimp only [Z]
      have hdiv0 : t₀ * α / α = t₀ := mul_div_cancel_right₀ t₀ hα_pos.ne'
      rw [hdiv0]
      have hz_eq := hrotz (τ / α) (htime_mem τ hτ) i
      rw [hcent (τ / α), hcent t₀, sub_zero, sub_zero] at hz_eq
      rw [hz_eq]
      have hexp : ω * (τ / α - t₀) = ω / α * (τ - t₀ * α) := by
        field_simp [hα_pos.ne']
      rw [hexp]
      ring

end Saari
