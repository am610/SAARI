import Saari.DimensionZero
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unconditional Collinear Saari Rigidity Theorem (`0 sorry`)

This file proves in full generality (`0 sorry`, arbitrary `n ≥ 2` and arbitrary positive masses
`mᵢ > 0`) the persistent-collinearity case of Saari's conjecture
(Diacu, Pérez-Chavela & Santoprete, *Trans. Amer. Math. Soc.* 357 (2005), 4281–4299;
`manuscript/main.tex` Section `sec:persistent-symmetry` Section `sec:persistent-symmetry`;
`saari_equal_mass.tex`):

- **`saari_collinear_globalC` & `saari_collinear_global`:**
  Every complete collision-free planar `n`-body Newtonian trajectory (`n ≥ 2`, `G > 0`, `mᵢ > 0`)
  with constant center-of-mass moment of inertia that remains collinear at all times `t ∈ ℝ` is a
  global uniform `SO(2)` relative equilibrium (`IsRelativeEquilibriumGlobal m q v`, with `ω ≠ 0`
  and uniform linear center-of-mass motion).

The proof is completely free of inverse trigonometric branch cuts:
1. Using the non-vanishing unit vector `u(t) = (z₁(t) - z₀(t)) / ‖z₁(t) - z₀(t)‖` in centered
   complex coordinates, collinearity decomposes every body as `zᵢ(t) = xᵢ(t) u(t)` with real
   signed coordinate `xᵢ(t) = ⟨u(t), zᵢ(t)⟩`.
2. Differentiating `‖u(t)‖² = 1` gives `u'(t) = i ω(t) u(t)`, and angular momentum conservation
   `L₀ = ω(t) I₀` (`I₀ > 0`) forces `ω(t) = ω₀` to be constant.
3. Differentiating a second time and taking `wedgeC (u(t))` against the collinear Newtonian force
   yields `2 ω₀ xᵢ'(t) = 0` for all `t ∈ ℝ` and all `i`.
4. If `ω₀ ≠ 0`, `xᵢ'(t) = 0`, so `wᵢ(t) = i ω₀ zᵢ(t)` (`J = K`), giving a relative equilibrium.
5. If `ω₀ = 0`, `u(t) = u(0)` is fixed; the rightmost body `i_max` stays strictly rightmost for all
   `t ∈ ℝ` by collision-freeness and the Intermediate Value Theorem, experiencing a uniformly
   negative gravitational acceleration `x''_{i_max}(t) ≤ -c < 0` that contradicts boundedness
   `|x_{i_max}(t)| ≤ √(I₀ / m_{i_max})` as `t → +∞`.
-/

namespace Saari

open scoped BigOperators
open Finset Set

/-- A planar `n`-body configuration `q : Fin n → Plane` is collinear if every triple of bodies
`(q i, q j, q k)` lies on a common line (`(q j - q i) ∧ (q k - q i) = 0`). -/
def IsCollinearPlane {n : ℕ} (q : Fin n → Plane) : Prop :=
  ∀ i j k : Fin n,
    (q j 0 - q i 0) * (q k 1 - q i 1) - (q j 1 - q i 1) * (q k 0 - q i 0) = 0

/-- Complex counterpart of `IsCollinearPlane`: every triple `(z i, z j, z k)` satisfies
`wedgeC (z j - z i) (z k - z i) = 0`. -/
def IsCollinearComplex {n : ℕ} (z : Fin n → ℂ) : Prop :=
  ∀ i j k : Fin n, wedgeC (z j - z i) (z k - z i) = 0

lemma isCollinearPlane_iff_complex {n : ℕ} (q : Fin n → Plane) :
    IsCollinearPlane q ↔ IsCollinearComplex (fun i => planeEquivComplex (q i)) := by
  unfold IsCollinearPlane IsCollinearComplex wedgeC planeEquivComplex planeLinearEquivComplex
  rfl

/-- One-dimensional differential upper-bound lemma on `[0, T]`: if `HasDerivAt f (f' s) s` and
`HasDerivAt B (B' s) s` everywhere on `ℝ` with `f 0 ≤ B 0` and `f' s ≤ B' s` for `s ∈ [0, T)`,
then `f T ≤ B T`. -/
private lemma le_at_right_of_hasDerivAt_le {f f' B B' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hB : ∀ s : ℝ, HasDerivAt B (B' s) s)
    (h0 : f 0 ≤ B 0)
    (hbound : ∀ s ∈ Ico 0 T, f' s ≤ B' s) :
    f T ≤ B T :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun s _ => (hf s).continuousAt.continuousWithinAt)
    (fun s _ => (hf s).hasDerivWithinAt)
    h0
    (fun s _ => (hB s).continuousAt.continuousWithinAt)
    (fun s _ => (hB s).hasDerivWithinAt)
    hbound
    ⟨hT, le_rfl⟩

/-- **Unconditional Global Collinear Saari Theorem in `ℂ` (`0 sorry`):**
Every complete collision-free planar `n`-body Newtonian solution (`n ≥ 2`) in `ℂ` on `ℝ` with
constant center-of-mass moment of inertia that remains collinear at all times satisfies `J = K` on
every bounded interval `(a, b)` and hence is a relative equilibrium on every `(a, b)`. -/
theorem saari_collinear_local_of_globalC {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} {z w : ℝ → Fin n → ℂ}
    (hG : 0 < G) (hm : ∀ i, 0 < m i)
    (hcollFree : ∀ t : ℝ, Function.Injective (z t))
    (hd_pos : ∀ (t : ℝ) (i : Fin n), HasDerivAt (fun s => z s i) (w t i) t)
    (hd_vel : ∀ (t : ℝ) (i : Fin n), HasDerivAt (fun s => w s i) (newtonianAccelC G m (z t) i) t)
    {I₀ : ℝ} (hI : ∀ t : ℝ, momentOfInertiaC m (z t) = I₀)
    (hCollinear : ∀ t : ℝ, IsCollinearComplex (z t))
    (a b : ℝ) (hab : a < b) :
    IsRelativeEquilibriumC m a b z := by
  have : NeZero n := ⟨by omega⟩
  have hM_pos : 0 < totalMass m := totalMass_pos hm
  have hM_ne : totalMass m ≠ 0 := hM_pos.ne'
  have hSol_on : ∀ c d : ℝ, c < d → IsNewtonianSolutionC G m c d z w := fun c d hcd =>
    ⟨hcd, hG, hm, fun t _ => hcollFree t, fun t _ => hd_pos t, fun t _ => hd_vel t⟩
  -- Pass to globally centered coordinates (z₀, w₀)
  let z₀ : ℝ → Fin n → ℂ := fun t i => z t i - centerOfMassC m (z t)
  let w₀ : ℝ → Fin n → ℂ := fun t i => w t i - centerOfMassC m (w t)
  have hSol0_on : ∀ c d : ℝ, c < d → IsNewtonianSolutionC G m c d z₀ w₀ := fun c d hcd =>
    (center_of_mass_reduction (hSol_on c d hcd)).1
  have hcent0 : ∀ t : ℝ, centerOfMassC m (z₀ t) = 0 :=
    (center_of_mass_reduction (hSol_on (-1) 1 (by norm_num))).2.1
  have hcentw0 : ∀ t : ℝ, centerOfMassC m (w₀ t) = 0 :=
    (center_of_mass_reduction (hSol_on (-1) 1 (by norm_num))).2.2.1
  have hI0_eq : ∀ t : ℝ, momentOfInertiaC m (z₀ t) = I₀ := fun t => by
    rw [(center_of_mass_reduction (hSol_on (-1) 1 (by norm_num))).2.2.2.1 t, hI t]
  have hd_z₀ : ∀ (t : ℝ) (i : Fin n), HasDerivAt (fun s => z₀ s i) (w₀ t i) t := fun t i =>
    (hSol0_on (t - 1) (t + 1) (by linarith)).hasDeriv_pos t ⟨by linarith, by linarith⟩ i
  have hd_w₀ : ∀ (t : ℝ) (i : Fin n),
      HasDerivAt (fun s => w₀ s i) (newtonianAccelC G m (z₀ t) i) t := fun t i =>
    (hSol0_on (t - 1) (t + 1) (by linarith)).hasDeriv_vel t ⟨by linarith, by linarith⟩ i
  have hcoll0 : ∀ t : ℝ, Function.Injective (z₀ t) := fun t i j hij =>
    hcollFree t (sub_left_inj.mp hij)
  -- Global conservation of I₀ > 0, U₀ > 0, L₀, and uniform position bounds
  rcases constant_inertia_phase_bounds hn (hSol0_on (-1) 1 (by norm_num)) hcent0
      (fun t _ => hI0_eq t) with ⟨hI₀_pos, _, _, _, _, _⟩
  have hpos_bound : ∀ (t : ℝ) (i : Fin n), m i * ‖z₀ t i‖ ^ 2 ≤ I₀ := by
    intro t i
    let R : ℝ := |t| + 1
    have hR : -R < R := by dsimp [R]; linarith [abs_nonneg t]
    have htR : t ∈ Ioo (-R) R := by
      dsimp [R]; exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    rcases constant_inertia_phase_bounds hn (hSol0_on (-R) R hR) hcent0 (fun s _ => hI0_eq s) with
      ⟨_, _, _, _, _, hb, _⟩
    exact hb t htR i
  let L₀ : ℝ := angularMomentumC m (z₀ 0) (w₀ 0)
  have hL_const : ∀ t : ℝ, angularMomentumC m (z₀ t) (w₀ t) = L₀ := by
    intro t
    let R : ℝ := |t| + 1
    have hR : -R < R := by dsimp [R]; linarith [abs_nonneg t]
    have h0R : (0 : ℝ) ∈ Ioo (-R) R := by dsimp [R]; constructor <;> linarith [abs_nonneg t]
    have htR : t ∈ Ioo (-R) R := by
      dsimp [R]; exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    exact angularMomentumC_const (hSol0_on (-R) R hR) t htR 0 h0R
  -- Step 1: Smooth unit axis u(t) = (z₀(t, p₁) - z₀(t, p₀)) / ‖z₀(t, p₁) - z₀(t, p₀)‖
  let p₀ : Fin n := ⟨0, by omega⟩
  let p₁ : Fin n := ⟨1, by omega⟩
  have hp₀₁ : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  let δ : ℝ → ℂ := fun t => z₀ t p₁ - z₀ t p₀
  let δ' : ℝ → ℂ := fun t => w₀ t p₁ - w₀ t p₀
  have hδ_ne : ∀ t : ℝ, δ t ≠ 0 := fun t =>
    sub_ne_zero.mpr (hcoll0 t |>.ne hp₀₁.symm)
  have hδ_pos : ∀ t : ℝ, 0 < ‖δ t‖ := fun t => norm_pos_iff.mpr (hδ_ne t)
  have hd_δ : ∀ t : ℝ, HasDerivAt δ (δ' t) t := fun t =>
    (hd_z₀ t p₁).sub (hd_z₀ t p₀)
  let u : ℝ → ℂ := fun t => (((‖δ t‖)⁻¹ : ℝ) : ℂ) * δ t
  let u' : ℝ → ℂ := fun t =>
    (((-dotC (δ t) (δ' t) / ‖δ t‖ ^ 3 : ℝ)) : ℂ) * δ t + (((‖δ t‖)⁻¹ : ℝ) : ℂ) * δ' t
  have hd_u : ∀ t : ℝ, HasDerivAt u (u' t) t := by
    intro t
    have hinv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_norm_inv (hd_δ t) (hδ_ne t))
    exact hinv.mul (hd_δ t)
  have hu_norm : ∀ t : ℝ, ‖u t‖ = 1 := by
    intro t
    dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hδ_pos t).ne']
  have hu_dot_self : ∀ t : ℝ, dotC (u t) (u t) = 1 := by
    intro t; rw [dotC_self_eq_norm_sq, hu_norm t, one_pow]
  have hu_dot_deriv : ∀ t : ℝ, dotC (u t) (u' t) = 0 := by
    intro t
    have hd1 := hasDerivAt_dotC (hd_u t) (hd_u t)
    have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have hfn : (fun s => dotC (u s) (u s)) = fun _ => (1 : ℝ) := funext hu_dot_self
    rw [hfn] at hd1
    have hsum := hd1.unique hconst
    rw [dotC_comm (u' t) (u t)] at hsum
    linarith
  let ω_fn : ℝ → ℝ := fun t => wedgeC (u t) (u' t)
  have hu'_eq : ∀ t : ℝ, u' t = (ω_fn t : ℂ) * Complex.I * u t := by
    intro t
    have hdec := complex_decomp (u t) (u' t)
    rw [hu_dot_self t, Complex.ofReal_one, one_mul, hu_dot_deriv t, Complex.ofReal_zero,
        zero_mul, zero_add] at hdec
    rw [hdec]; ring
  -- Step 2: Collinearity gives wedgeC (u t) (z₀ t i) = 0 and z₀ t i = (x t i : ℂ) * u t
  have hwedge_δ : ∀ (t : ℝ) (i : Fin n), wedgeC (δ t) (z₀ t i) = 0 := by
    intro t i
    have hsum0 := sum_mass_mul_eq_zero_of_centerOfMassC_zero hM_ne (hcent0 t)
    have h1 : totalMass m * wedgeC (δ t) (z₀ t i) =
        ∑ k : Fin n, m k * wedgeC (δ t) (z₀ t i - z₀ t k) := by
      have hsub : ∀ k, wedgeC (δ t) (z₀ t i - z₀ t k) =
          wedgeC (δ t) (z₀ t i) - wedgeC (δ t) (z₀ t k) := fun k => by
        unfold wedgeC; simp; ring
      simp_rw [hsub, mul_sub, sum_sub_distrib, ← sum_mul]
      have htm : (∑ k : Fin n, m k) = totalMass m := rfl
      have hwk : (∑ k : Fin n, m k * wedgeC (δ t) (z₀ t k)) = 0 := by
        rw [← wedgeC_sum_real_mul, hsum0]
        unfold wedgeC; simp
      rw [htm, hwk, sub_zero]
    have hdiff_zero : ∀ k : Fin n, wedgeC (δ t) (z₀ t i - z₀ t k) = 0 := by
      intro k
      have hc1 := hCollinear t p₀ p₁ i
      have hc2 := hCollinear t p₀ p₁ k
      have hδ_eq : δ t = z t p₁ - z t p₀ := by dsimp [δ, z₀]; ring
      have hik_eq : z₀ t i - z₀ t k = (z t i - z t p₀) - (z t k - z t p₀) := by dsimp [z₀]; ring
      rw [hδ_eq, hik_eq]
      have hsub : wedgeC (z t p₁ - z t p₀) ((z t i - z t p₀) - (z t k - z t p₀)) =
          wedgeC (z t p₁ - z t p₀) (z t i - z t p₀) -
            wedgeC (z t p₁ - z t p₀) (z t k - z t p₀) := by
        unfold wedgeC; simp; ring
      rw [hsub, hc1, hc2, sub_self]
    simp_rw [hdiff_zero, mul_zero, sum_const_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hM_ne
  have hwedge_u : ∀ (t : ℝ) (i : Fin n), wedgeC (u t) (z₀ t i) = 0 := by
    intro t i
    dsimp [u]
    have h := wedgeC_real_mul_both ((‖δ t‖)⁻¹) 1 (δ t) (z₀ t i)
    simp only [Complex.ofReal_one, one_mul, mul_one] at h
    rw [h, hwedge_δ t i, mul_zero]
  let x : ℝ → Fin n → ℝ := fun t i => dotC (u t) (z₀ t i)
  have hz₀_decomp : ∀ (t : ℝ) (i : Fin n), z₀ t i = (x t i : ℂ) * u t := by
    intro t i
    have hdec := complex_decomp (u t) (z₀ t i)
    rw [hu_dot_self t, Complex.ofReal_one, one_mul, hwedge_u t i, Complex.ofReal_zero,
        zero_mul, add_zero] at hdec
    exact hdec
  -- Step 3: First derivative x'(t, i) = dotC (u t) (w₀ t i) and constancy of ω_fn(t) = ω₀
  let x' : ℝ → Fin n → ℝ := fun t i => dotC (u t) (w₀ t i)
  have hd_x : ∀ (t : ℝ) (i : Fin n), HasDerivAt (fun s => x s i) (x' t i) t := by
    intro t i
    have hd := hasDerivAt_dotC (hd_u t) (hd_z₀ t i)
    have hzero : dotC (u' t) (z₀ t i) = 0 := by
      rw [hu'_eq t, hz₀_decomp t i]
      unfold dotC; simp; ring
    rw [hzero, zero_add] at hd
    exact hd
  have hw₀_decomp : ∀ (t : ℝ) (i : Fin n),
      w₀ t i = (x' t i : ℂ) * u t + ((ω_fn t * x t i : ℝ) : ℂ) * Complex.I * u t := by
    intro t i
    have hd1 : HasDerivAt (fun s => (x s i : ℂ) * u s)
        ((x' t i : ℂ) * u t + (x t i : ℂ) * u' t) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd_x t i)).mul (hd_u t)
    have hfn : (fun s => (x s i : ℂ) * u s) = fun s => z₀ s i :=
      funext fun s => (hz₀_decomp s i).symm
    rw [hfn] at hd1
    have heq := (hd_z₀ t i).unique hd1
    rw [heq, hu'_eq t]
    push_cast; ring
  have hI_sum_x : ∀ t : ℝ, ∑ i : Fin n, m i * (x t i) ^ 2 = I₀ := by
    intro t
    rw [← hI0_eq t]
    unfold momentOfInertiaC
    rw [hcent0 t]
    simp only [sub_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [hz₀_decomp t i, norm_mul, hu_norm t, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let ω₀ : ℝ := L₀ / I₀
  have hω_const : ∀ t : ℝ, ω_fn t = ω₀ := by
    intro t
    have hLt := hL_const t
    unfold angularMomentumC at hLt
    have hterm : ∀ i : Fin n, wedgeC (z₀ t i) (w₀ t i) = ω_fn t * (x t i) ^ 2 := by
      intro i
      rw [hz₀_decomp t i, hw₀_decomp t i]
      have hu2 := hu_dot_self t
      unfold dotC at hu2
      unfold wedgeC
      simp
      linear_combination ω_fn t * (x t i) ^ 2 * hu2
    simp_rw [hterm] at hLt
    have hfac : (∑ i : Fin n, m i * (ω_fn t * (x t i) ^ 2)) =
        ω_fn t * ∑ i : Fin n, m i * (x t i) ^ 2 := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    rw [hfac, hI_sum_x t] at hLt
    dsimp [ω₀]
    rw [← hLt]
    field_simp [hI₀_pos.ne']
  -- Step 4: Second derivative yields 2 * ω₀ * x'(t, i) = 0 for all t and i
  have hd_u_const : ∀ t : ℝ, HasDerivAt u ((ω₀ : ℂ) * Complex.I * u t) t := by
    intro t
    have hd := hd_u t
    rw [hu'_eq t, hω_const t] at hd
    exact hd
  let x'' : ℝ → Fin n → ℝ := fun t i =>
    dotC ((ω₀ : ℂ) * Complex.I * u t) (w₀ t i) + dotC (u t) (newtonianAccelC G m (z₀ t) i)
  have hd_x' : ∀ (t : ℝ) (i : Fin n), HasDerivAt (fun s => x' s i) (x'' t i) t := fun t i =>
    hasDerivAt_dotC (hd_u_const t) (hd_w₀ t i)
  have hw₀_decomp0 : ∀ (t : ℝ) (i : Fin n),
      w₀ t i = (x' t i : ℂ) * u t + ((ω₀ * x t i : ℝ) : ℂ) * Complex.I * u t := by
    intro t i; rw [hw₀_decomp t i, hω_const t]
  have hacc_wedge_zero : ∀ (t : ℝ) (i : Fin n),
      wedgeC (u t) (newtonianAccelC G m (z₀ t) i) = 0 := by
    intro t i
    rw [newtonianAccelC_eq_sum, wedgeC_sum_real_mul]
    apply sum_eq_zero; intro j _
    rw [hz₀_decomp t j, hz₀_decomp t i]
    have hsub : (x t j : ℂ) * u t - (x t i : ℂ) * u t = ((x t j - x t i : ℝ) : ℂ) * u t := by
      push_cast; ring
    rw [hsub]
    have hw := wedgeC_real_mul_both 1 (x t j - x t i) (u t) (u t)
    simp only [Complex.ofReal_one, one_mul, wedgeC_self, mul_zero] at hw
    rw [hw, mul_zero]
  have hcoriolis_zero : ∀ (t : ℝ) (i : Fin n), 2 * ω₀ * x' t i = 0 := by
    intro t i
    have hd1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd_x' t i)).mul (hd_u_const t)
    have hd2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hd_x t i).const_mul ω₀)).mul_const Complex.I).mul (hd_u_const t)
    have hd_sum := hd1.add hd2
    have hd_sum' : HasDerivAt (fun s => w₀ s i) _ t :=
      hd_sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hw₀_decomp0 s i)
    have hacc_eq := (hd_w₀ t i).unique hd_sum'
    have hw := hacc_wedge_zero t i
    rw [hacc_eq] at hw
    have hu2 := hu_dot_self t
    unfold dotC at hu2
    unfold wedgeC at hw
    simp at hw
    linear_combination hw - 2 * ω₀ * x' t i * hu2
  -- Step 5: Split on ω₀ ≠ 0 vs ω₀ = 0
  by_cases hω₀ : ω₀ ≠ 0
  · -- Case 1: ω₀ ≠ 0 forces x' ≡ 0, hence w₀ = i ω₀ z₀ and J = K on (a, b)
    have hx'_zero : ∀ (t : ℝ) (i : Fin n), x' t i = 0 := fun t i =>
      (mul_eq_zero.mp (hcoriolis_zero t i)).resolve_left (mul_ne_zero two_ne_zero hω₀)
    have hw_rot : ∀ (t : ℝ) (i : Fin n), w₀ t i = (ω₀ : ℂ) * Complex.I * z₀ t i := by
      intro t i
      rw [hw₀_decomp0 t i, hx'_zero t i, hz₀_decomp t i]
      push_cast; ring
    have hRE_iff := (center_of_mass_reduction (hSol_on a b hab)).2.2.2.2
    refine hRE_iff.mp ?_
    have hSol_ab := hSol0_on a b hab
    rcases constant_inertia_virial_and_bounds hn hSol_ab hcent0 (fun t _ => hI0_eq t) with
      ⟨_, U₀, _, hU_ab, h2T_ab, _⟩
    refine relativeEquilibrium_of_J_eq_K hn hSol_ab hcent0 (fun t _ => hI0_eq t) (fun t ht => ?_)
    have hI_exp : I₀ = ∑ k, m k * ‖z₀ t k‖ ^ 2 := by
      rw [← hI0_eq t]; unfold momentOfInertiaC; simp [hcent0 t]
    have hL_eq : angularMomentumC m (z₀ t) (w₀ t) = ω₀ * I₀ := by
      unfold angularMomentumC
      simp_rw [hw_rot t, wedgeC_real_I_mul_right]
      rw [hI_exp, mul_sum]; refine sum_congr rfl fun k _ => by ring
    have h2T_eq : 2 * kineticEnergyC m (w₀ t) = ω₀ ^ 2 * I₀ := by
      unfold kineticEnergyC
      simp_rw [hw_rot t, norm_sq_real_I_mul]
      rw [hI_exp]
      have hsum : (∑ k, m k * (ω₀ ^ 2 * ‖z₀ t k‖ ^ 2)) =
          ω₀ ^ 2 * ∑ k, m k * ‖z₀ t k‖ ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
      rw [hsum]; ring
    have hU_val : U₀ = ω₀ ^ 2 * I₀ := by rw [← h2T_ab t ht, h2T_eq]
    rw [hU_ab t ht, hL_eq, hU_val]
    ring
  · -- Case 2: ω₀ = 0 contradicts boundedness of the rightmost body as t → +∞
    exfalso
    rw [Classical.not_not] at hω₀
    have hd_u0 : ∀ t : ℝ, HasDerivAt u 0 t := by
      intro t; simpa [hω₀] using hd_u_const t
    have hu_const : ∀ t : ℝ, u t = u 0 := by
      intro t
      let R : ℝ := |t| + 1
      have hR : -R < R := by dsimp [R]; linarith [abs_nonneg t]
      have h0R : (0 : ℝ) ∈ Ioo (-R) R := by dsimp [R]; constructor <;> linarith [abs_nonneg t]
      have htR : t ∈ Ioo (-R) R := by
        dsimp [R]; exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      exact is_const_of_hasDerivAt_zero (fun s _ => hd_u0 s) htR h0R
    -- Select rightmost body i_max at t = 0
    obtain ⟨i_max, _, hi_max0⟩ := exists_max_image univ (fun i => x 0 i) univ_nonempty
    have hx_ne : ∀ (t : ℝ) {i j : Fin n}, i ≠ j → x t i ≠ x t j := by
      intro t i j hij heq
      apply hij
      apply hcoll0 t
      rw [hz₀_decomp t i, hz₀_decomp t j, heq]
    have hx_gt_all : ∀ (t : ℝ) {j : Fin n}, j ≠ i_max → x t j < x t i_max := by
      intro t j hj
      have h0 : 0 < x 0 i_max - x 0 j :=
        sub_pos.mpr (lt_of_le_of_ne (hi_max0 j (mem_univ j)) (hx_ne 0 hj))
      by_contra hle_t
      have hneg : x t i_max - x t j ≤ 0 := by linarith
      let diff : ℝ → ℝ := fun s => x s i_max - x s j
      have hcont : Continuous diff :=
        continuous_iff_continuousAt.mpr fun s =>
          ((hd_x s i_max).sub (hd_x s j)).continuousAt
      have hmem0 : (0 : ℝ) ∈ Icc (diff t) (diff 0) := ⟨hneg, h0.le⟩
      rcases intermediate_value_uIcc hcont.continuousOn (by
          rw [uIcc_of_ge (hneg.trans h0.le)]; exact hmem0) with ⟨s₀, _, hs₀⟩
      exact hx_ne s₀ hj.symm (sub_eq_zero.mp hs₀)
    -- Bound |x t k| ≤ √(I₀ / m k)
    have hx_abs_le : ∀ (t : ℝ) (k : Fin n), |x t k| ≤ Real.sqrt (I₀ / m k) := by
      intro t k
      have h1 := hpos_bound t k
      have hnorm_eq : ‖z₀ t k‖ = |x t k| := by
        rw [hz₀_decomp t k, norm_mul, hu_norm t, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_eq] at h1
      have hdiv : |x t k| ^ 2 ≤ I₀ / m k := (le_div_iff₀ (hm k)).mpr (by linarith)
      rw [← Real.sqrt_sq (abs_nonneg (x t k))]
      exact Real.sqrt_le_sqrt hdiv
    -- Pick a distinct companion j₀ ≠ i_max to get a strict negative acceleration bound -c < 0
    let j₀ : Fin n := if i_max = p₀ then p₁ else p₀
    have hj₀_ne : j₀ ≠ i_max := by
      dsimp [j₀]
      split_ifs with h
      · subst h; exact hp₀₁.symm
      · exact Ne.symm h
    let B_max : ℝ := Real.sqrt (I₀ / m i_max)
    let B_j₀ : ℝ := Real.sqrt (I₀ / m j₀)
    let R_sep : ℝ := B_max + B_j₀ + 1
    have hB_max_nn : 0 ≤ B_max := Real.sqrt_nonneg _
    have hB_j₀_nn : 0 ≤ B_j₀ := Real.sqrt_nonneg _
    have hR_pos : 0 < R_sep := by dsimp [R_sep]; linarith
    let c : ℝ := G * m j₀ / R_sep ^ 2
    have hc_pos : 0 < c := div_pos (mul_pos hG (hm j₀)) (sq_pos_of_pos hR_pos)
    have hx''_le : ∀ t : ℝ, x'' t i_max ≤ -c := by
      intro t
      have hx''_eq : x'' t i_max = dotC (u t) (newtonianAccelC G m (z₀ t) i_max) := by
        dsimp [x'']; simp [hω₀, dotC]
      rw [hx''_eq, newtonianAccelC_eq_sum, dotC_sum_real_mul]
      have hterm_eq : ∀ j ∈ univ.erase i_max,
          G * m j / ‖z₀ t j - z₀ t i_max‖ ^ 3 * dotC (u t) (z₀ t j - z₀ t i_max) =
          -(G * m j / (x t i_max - x t j) ^ 2) := by
        intro j hj
        have hj_ne : j ≠ i_max := ne_of_mem_erase hj
        have hpos_ij : 0 < x t i_max - x t j := sub_pos.mpr (hx_gt_all t hj_ne)
        have hdiff : z₀ t j - z₀ t i_max = ((x t j - x t i_max : ℝ) : ℂ) * u t := by
          rw [hz₀_decomp t j, hz₀_decomp t i_max]; push_cast; ring
        have hnorm : ‖z₀ t j - z₀ t i_max‖ = x t i_max - x t j := by
          rw [hdiff, norm_mul, hu_norm t, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_sub_comm, abs_of_pos hpos_ij]
        have hdot : dotC (u t) (z₀ t j - z₀ t i_max) = -(x t i_max - x t j) := by
          rw [hdiff]
          have hu2 := hu_dot_self t
          unfold dotC at hu2 ⊢
          simp
          linear_combination -(x t i_max - x t j) * hu2
        rw [hnorm, hdot]
        field_simp [hpos_ij.ne']
      have hterm_nonpos : ∀ j ∈ univ.erase i_max,
          G * m j / ‖z₀ t j - z₀ t i_max‖ ^ 3 * dotC (u t) (z₀ t j - z₀ t i_max) ≤ 0 := by
        intro j hj
        rw [hterm_eq j hj]
        have hpos_ij : 0 < x t i_max - x t j := sub_pos.mpr (hx_gt_all t (ne_of_mem_erase hj))
        have hnn : 0 ≤ G * m j / (x t i_max - x t j) ^ 2 :=
          div_nonneg (mul_nonneg hG.le (hm j).le) (sq_nonneg _)
        linarith
      have hj₀_mem : j₀ ∈ univ.erase i_max := mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩
      have hsum_le : (∑ j ∈ univ.erase i_max,
          G * m j / ‖z₀ t j - z₀ t i_max‖ ^ 3 * dotC (u t) (z₀ t j - z₀ t i_max)) ≤
          G * m j₀ / ‖z₀ t j₀ - z₀ t i_max‖ ^ 3 * dotC (u t) (z₀ t j₀ - z₀ t i_max) := by
        rw [← sum_erase_add _ _ hj₀_mem]
        have hrest : (∑ j ∈ (univ.erase i_max).erase j₀,
            G * m j / ‖z₀ t j - z₀ t i_max‖ ^ 3 * dotC (u t) (z₀ t j - z₀ t i_max)) ≤ 0 :=
          sum_nonpos fun j hj => hterm_nonpos j (mem_of_mem_erase hj)
        linarith
      rw [hterm_eq j₀ hj₀_mem] at hsum_le
      have hsep_pos : 0 < x t i_max - x t j₀ := sub_pos.mpr (hx_gt_all t hj₀_ne)
      have hsep_le : x t i_max - x t j₀ ≤ R_sep := by
        have h1 := le_abs_self (x t i_max)
        have h2 := neg_abs_le (x t j₀)
        have hb1 := hx_abs_le t i_max
        have hb2 := hx_abs_le t j₀
        dsimp [R_sep, B_max, B_j₀]
        linarith
      have hsq_le : (x t i_max - x t j₀) ^ 2 ≤ R_sep ^ 2 :=
        pow_le_pow_left₀ hsep_pos.le hsep_le 2
      have hdiv_ge : c ≤ G * m j₀ / (x t i_max - x t j₀) ^ 2 := by
        dsimp [c]
        exact div_le_div_of_nonneg_left (mul_nonneg hG.le (hm j₀).le)
          (sq_pos_of_pos hsep_pos) hsq_le
      linarith
    -- Integrate x'' ≤ -c twice on [0, T] for large T to contradict -B_max ≤ x T i_max
    have hx'_upper : ∀ t : ℝ, 0 ≤ t → x' t i_max ≤ x' 0 i_max - c * t := by
      intro t ht
      refine le_at_right_of_hasDerivAt_le (B := fun s => x' 0 i_max - c * s) (B' := fun _ => -c)
        ht (fun s => hd_x' s i_max) (fun s => ?_) ?_ (fun s _ => ?_)
      · have hd : HasDerivAt (fun u : ℝ => x' 0 i_max - c * u) (0 - c * 1) s :=
          (hasDerivAt_const s (x' 0 i_max)).sub ((hasDerivAt_id s).const_mul c)
        exact hd.congr_deriv (by ring)
      · simp
      · linarith [hx''_le s]
    have hx_upper : ∀ T : ℝ, 0 ≤ T →
        x T i_max ≤ x 0 i_max + x' 0 i_max * T - (c / 2) * T ^ 2 := by
      intro T hT
      refine le_at_right_of_hasDerivAt_le
        (B := fun s => x 0 i_max + x' 0 i_max * s - (c / 2) * s ^ 2)
        (B' := fun s => x' 0 i_max - c * s)
        hT (fun s => hd_x s i_max) (fun s => ?_) ?_ (fun s hs => ?_)
      · have hlin : HasDerivAt (fun u : ℝ => x 0 i_max + x' 0 i_max * u)
            (0 + x' 0 i_max * 1) s :=
          (hasDerivAt_const s (x 0 i_max)).add ((hasDerivAt_id s).const_mul (x' 0 i_max))
        have hquad : HasDerivAt (fun u : ℝ => (c / 2) * u ^ 2)
            ((c / 2) * (↑(2 : ℕ) * s ^ (2 - 1) * 1)) s :=
          ((hasDerivAt_id s).pow 2).const_mul (c / 2)
        exact (hlin.sub hquad).congr_deriv (by push_cast; ring)
      · simp
      · exact hx'_upper s hs.1
    let T_big : ℝ := 2 * (|x' 0 i_max| + B_max + 1) / c + 2
    have hT_ge2 : 2 ≤ T_big := by
      dsimp [T_big]
      have hnn : 0 ≤ 2 * (|x' 0 i_max| + B_max + 1) / c :=
        div_nonneg (by positivity) hc_pos.le
      linarith
    have hT_nn : 0 ≤ T_big := by linarith
    have hcT : 2 * (|x' 0 i_max| + B_max + 1) ≤ c * T_big := by
      dsimp [T_big]
      have h1 : c * (2 * (|x' 0 i_max| + B_max + 1) / c + 2) =
          2 * (|x' 0 i_max| + B_max + 1) + 2 * c := by
        field_simp [hc_pos.ne']
      linarith
    have hxT_up := hx_upper T_big hT_nn
    have hx0_le : x 0 i_max ≤ B_max := (le_abs_self _).trans (hx_abs_le 0 i_max)
    have hxT_ge : -B_max ≤ x T_big i_max :=
      (neg_le_neg (hx_abs_le T_big i_max)).trans (neg_abs_le _)
    have hv0_le : x' 0 i_max ≤ |x' 0 i_max| := le_abs_self _
    have hfactor : x' 0 i_max * T_big - (c / 2) * T_big ^ 2 ≤ -(2 * B_max + 2) := by
      have hinner : x' 0 i_max - c * T_big / 2 ≤ -(B_max + 1) := by linarith
      have hmul : T_big * (x' 0 i_max - c * T_big / 2) ≤ T_big * (-(B_max + 1)) :=
        mul_le_mul_of_nonneg_left hinner hT_nn
      have hmul2 : T_big * (-(B_max + 1)) ≤ 2 * (-(B_max + 1)) := by
        nlinarith [hB_max_nn, hT_ge2]
      nlinarith
    linarith

/-- **Unconditional Global Collinear Saari Theorem in Euclidean `Plane = ℝ²` (`0 sorry`,
Diacu–Pérez-Chavela–Santoprete 2005; `manuscript/main.tex` Section `sec:persistent-symmetry`):**
For every `n ≥ 2` and every choice of positive masses `m : Fin n → ℝ`, every complete
collision-free planar Newtonian solution `(q, v)` on `ℝ` with constant center-of-mass moment of
inertia that remains collinear at all times `t ∈ ℝ` is a global uniform `SO(2)` relative
equilibrium (`ω ≠ 0`, linear center-of-mass motion). -/
theorem saari_collinear_global {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} {q v : ℝ → Fin n → Plane}
    (hSolG : IsNewtonianSolutionGlobal G m q v)
    (hConstG : HasConstantMomentOfInertiaGlobal m q)
    (hCollinear : ∀ t : ℝ, IsCollinearPlane (q t)) :
    IsRelativeEquilibriumGlobal m q v := by
  let Ψ := planeEquivComplex.toContinuousLinearEquiv
  let z : ℝ → Fin n → ℂ := fun t i => planeEquivComplex (q t i)
  let w : ℝ → Fin n → ℂ := fun t i => planeEquivComplex (v t i)
  have hcollFreeC : ∀ t : ℝ, Function.Injective (z t) := fun t _ _ hij =>
    hSolG.collisionFree t (planeEquivComplex.injective hij)
  have hd_posC : ∀ (t : ℝ) (i : Fin n), HasDerivAt (fun s => z s i) (w t i) t := fun t i =>
    ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
      (hSolG.hasDeriv_pos t i)
  have hd_velC : ∀ (t : ℝ) (i : Fin n),
      HasDerivAt (fun s => w s i) (newtonianAccelC G m (z t) i) t := by
    intro t i
    have hd := ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
      (hSolG.hasDeriv_vel t i)
    have hacc : (Ψ : Plane →L[ℝ] ℂ) (newtonianAccel G m (q t) i) =
        newtonianAccelC G m (z t) i :=
      planeEquivComplex_newtonianAccel G m (q t) i
    rw [← hacc]
    exact hd
  rcases hConstG with ⟨I₀, hI₀⟩
  have hIC : ∀ t : ℝ, momentOfInertiaC m (z t) = I₀ := fun t => by
    simpa [z, planeEquivComplex_momentOfInertia] using hI₀ t
  have hCollC : ∀ t : ℝ, IsCollinearComplex (z t) := fun t =>
    (isCollinearPlane_iff_complex (q t)).mp (hCollinear t)
  -- Glue local relative equilibria on (-R, R) via saari_fixed_mass_imp_global's pattern
  have : NeZero n := ⟨by omega⟩
  have hcm_lin : ∀ t : ℝ,
      centerOfMass m (q t) = centerOfMass m (q 0) + t • centerOfMass m (v 0) := by
    intro t
    let R : ℝ := |t| + 1
    have hR : -R < R := by dsimp [R]; linarith [abs_nonneg t]
    have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := by dsimp [R]; constructor <;> linarith [abs_nonneg t]
    have ht_mem : t ∈ Ioo (-R) R := by
      dsimp [R]; exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have hSolR : IsNewtonianSolutionC G m (-R) R z w :=
      ⟨hR, hSolG.hG, hSolG.hm, fun s _ => hcollFreeC s, fun s _ => hd_posC s, fun s _ => hd_velC s⟩
    have hcmC := centerOfMassC_linear_motion hSolR h0_mem t ht_mem
    apply planeEquivComplex.injective
    rw [map_add, planeEquivComplex_smul_eq_mul, planeEquivComplex_centerOfMass,
        planeEquivComplex_centerOfMass, planeEquivComplex_centerOfMass]
    simpa [z, w] using hcmC
  let z₀ : ℝ → Fin n → ℂ := fun s i => z s i - centerOfMassC m (z s)
  let w₀ : ℝ → Fin n → ℂ := fun s i => w s i - centerOfMassC m (w s)
  have hSol1 : IsNewtonianSolutionC G m (-1) 1 z w :=
    ⟨by norm_num, hSolG.hG, hSolG.hm, fun s _ => hcollFreeC s, fun s _ => hd_posC s,
      fun s _ => hd_velC s⟩
  obtain ⟨hSol1_0, hcent0, _, hI1_eq, _⟩ := center_of_mass_reduction hSol1
  have h0_in1 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  rcases saari_collinear_local_of_globalC hn hSolG.hG hSolG.hm hcollFreeC hd_posC hd_velC hIC
      hCollC (-1) 1 (by norm_num) with ⟨t₁, _, ω₁, hRE1⟩
  have hz₀_on1 : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ i,
      z₀ s i = Complex.exp (((ω₁ * s : ℝ) : ℂ) * Complex.I) * z₀ 0 i := by
    intro s hs i
    have hs_eq := hRE1 s hs i
    have h0_eq := hRE1 0 h0_in1 i
    dsimp only [z₀]
    rw [hs_eq, h0_eq, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hw₀_at0 : ∀ i, w₀ 0 i = (ω₁ : ℂ) * Complex.I * z₀ 0 i := by
    intro i
    have hd_lhs : HasDerivAt (fun s => z₀ s i) (w₀ 0 i) 0 := hSol1_0.hasDeriv_pos 0 h0_in1 i
    have h0 : HasDerivAt (fun u : ℝ => ω₁ * u) ω₁ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω₁
    have h1 : HasDerivAt (fun u : ℝ => ((ω₁ * u : ℝ) : ℂ) * Complex.I)
        ((ω₁ : ℂ) * Complex.I) 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h0).mul_const Complex.I
    have hd_rhs := h1.cexp.mul_const (z₀ 0 i)
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hd_rhs
    have heq : (fun s => z₀ s i) =ᶠ[nhds (0 : ℝ)]
        fun s => Complex.exp (((ω₁ * s : ℝ) : ℂ) * Complex.I) * z₀ 0 i :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo (-1) 1, isOpen_Ioo.mem_nhds h0_in1,
        fun s hs => hz₀_on1 s hs i⟩
    have hv := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq)
    simpa [mul_assoc] using hv
  have hI0_on1 : ∀ s ∈ Ioo (-1 : ℝ) 1, momentOfInertiaC m (z₀ s) = I₀ := fun s _ => by
    rw [hI1_eq s, hIC s]
  rcases constant_inertia_virial_and_bounds hn hSol1_0 hcent0 hI0_on1 with
    ⟨_, U₀, hU₀_pos, _, h2T_eq, _⟩
  have hω₁_ne : ω₁ ≠ 0 := by
    intro h0
    have hw_zero : w₀ 0 = fun _ => 0 := by ext i; simp [hw₀_at0 i, h0]
    have h2T0 : 2 * kineticEnergyC m (w₀ 0) = 0 := by rw [hw_zero]; unfold kineticEnergyC; simp
    linarith [h2T_eq 0 h0_in1]
  let p₀ : Fin n := ⟨0, by omega⟩
  let p₁ : Fin n := ⟨1, by omega⟩
  have hp₀₁ : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  have hex_nz : ∃ k₀, z₀ 0 k₀ ≠ 0 := by
    by_contra hall
    simp only [not_exists, Decidable.not_not] at hall
    exact hp₀₁ (hSol1_0.collisionFree 0 h0_in1 (by
      change z₀ 0 p₀ = z₀ 0 p₁; rw [hall p₀, hall p₁]))
  rcases hex_nz with ⟨k₀, hk₀_ne⟩
  refine ⟨hcm_lin, ω₁, hω₁_ne, fun t i => ?_⟩
  let R : ℝ := |t| + 1
  have hR : -R < R := by dsimp [R]; linarith [abs_nonneg t]
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := by dsimp [R]; constructor <;> linarith [abs_nonneg t]
  have ht_mem : t ∈ Ioo (-R) R := by
    dsimp [R]; exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hSolR : IsNewtonianSolutionC G m (-R) R z w :=
    ⟨hR, hSolG.hG, hSolG.hm, fun s _ => hcollFreeC s, fun s _ => hd_posC s, fun s _ => hd_velC s⟩
  obtain ⟨hSolR_0, _, _, _, _⟩ := center_of_mass_reduction hSolR
  rcases saari_collinear_local_of_globalC hn hSolG.hG hSolG.hm hcollFreeC hd_posC hd_velC hIC
      hCollC (-R) R hR with ⟨t₂, _, ω_R, hRER⟩
  have hz₀_onR : ∀ s ∈ Ioo (-R) R, ∀ j,
      z₀ s j = Complex.exp (((ω_R * s : ℝ) : ℂ) * Complex.I) * z₀ 0 j := by
    intro s hs j
    have hs_eq := hRER s hs j
    have h0_eq := hRER 0 h0_mem j
    dsimp only [z₀]
    rw [hs_eq, h0_eq, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hw₀_at0_R : w₀ 0 k₀ = (ω_R : ℂ) * Complex.I * z₀ 0 k₀ := by
    have hd_lhs : HasDerivAt (fun s => z₀ s k₀) (w₀ 0 k₀) 0 := hSolR_0.hasDeriv_pos 0 h0_mem k₀
    have h0 : HasDerivAt (fun u : ℝ => ω_R * u) ω_R 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω_R
    have h1 : HasDerivAt (fun u : ℝ => ((ω_R * u : ℝ) : ℂ) * Complex.I)
        ((ω_R : ℂ) * Complex.I) 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h0).mul_const Complex.I
    have hd_rhs := h1.cexp.mul_const (z₀ 0 k₀)
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hd_rhs
    have heq : (fun s => z₀ s k₀) =ᶠ[nhds (0 : ℝ)]
        fun s => Complex.exp (((ω_R * s : ℝ) : ℂ) * Complex.I) * z₀ 0 k₀ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo (-R) R, isOpen_Ioo.mem_nhds h0_mem,
        fun s hs => hz₀_onR s hs k₀⟩
    have hv := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq)
    simpa [mul_assoc] using hv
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

end Saari
