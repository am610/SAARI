import Saari.Conservation

/-!
# Dimension-Zero Mutual-Distance Rigidity (`0 sorry`)

This file proves the dimension-zero theorem (`d = 0`) of both `manuscript/main.tex` (Section 2)
and `saari_equal_mass.tex` (Section 2) in full generality for **any** `n ≥ 2` and **any** positive
masses `mᵢ > 0`, completely free of `sorry`s and inverse trigonometric branch cuts:

1. **Weighted Single-Body & Pairwise Lagrange Identities:**
   For centered states (`centerOfMassC m z = 0`),
   - `∑ⱼ mⱼ ‖zⱼ - zᵢ‖² = I(z) + M ‖zᵢ‖²`
   - `∑ᵢ ∑ⱼ mᵢ mⱼ ‖zⱼ - zᵢ‖² = 2 M I(z)`.
2. **Constant Mutual Distances Force Relative Equilibrium (`relativeEquilibriumC_of_constant_distances`
   and Euclidean `relativeEquilibrium_of_constant_distances`):**
   Every collision-free planar Newtonian solution whose pairwise mutual distances `‖zⱼ(t) - zᵢ(t)‖`
   are constant on `(a, b)` has constant `I(t) = I₀`, constant center-of-mass inner products
   `⟨zᵢ(t), zⱼ(t)⟩`, uniform instantaneous angular velocity `wᵢ(t) = ω(t) i zᵢ(t)` (both in the
   non-collinear case and in the collinear case), hence `J = U L² = I U² = K`, and therefore is a
   uniform `SO(2)` relative equilibrium by `relativeEquilibrium_of_J_eq_K`.
-/

namespace Saari

open scoped BigOperators
open Finset
open Set (Ioo)

/-! ## 1. Weighted Lagrange Identities -/

lemma sum_mass_mul_eq_zero_of_centerOfMassC_zero {n : ℕ} {m : Fin n → ℝ} {z : Fin n → ℂ}
    (hM : totalMass m ≠ 0) (hc : centerOfMassC m z = 0) :
    (∑ i, (m i : ℂ) * z i) = 0 := by
  unfold centerOfMassC at hc
  have hMc : (totalMass m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  exact (mul_eq_zero.mp hc).resolve_left (inv_ne_zero hMc)

lemma sum_mass_mul_dotC_eq_zero {n : ℕ} {m : Fin n → ℝ} {z : Fin n → ℂ}
    (hM : totalMass m ≠ 0) (hc : centerOfMassC m z = 0) (u : ℂ) :
    (∑ j, m j * dotC (z j) u) = 0 := by
  have hsum := sum_mass_mul_eq_zero_of_centerOfMassC_zero hM hc
  have hre : ∑ j, m j * (z j).re = 0 := by
    have h := congrArg Complex.re hsum
    simpa [Complex.re_sum] using h
  have him : ∑ j, m j * (z j).im = 0 := by
    have h := congrArg Complex.im hsum
    simpa [Complex.im_sum] using h
  have hexp : ∀ j, m j * dotC (z j) u =
      u.re * (m j * (z j).re) + u.im * (m j * (z j).im) := fun _ => by
    unfold dotC; ring
  simp_rw [hexp]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hre, him, mul_zero, mul_zero, add_zero]

/-- Single-body weighted Lagrange identity in the center-of-mass frame (`c(z) = 0`):
`∑ⱼ mⱼ ‖zⱼ - zᵢ‖² = I(z) + M ‖zᵢ‖²`. -/
theorem weighted_distance_sum_from_body {n : ℕ} {m : Fin n → ℝ} {z : Fin n → ℂ}
    (hM : totalMass m ≠ 0) (hc : centerOfMassC m z = 0) (i : Fin n) :
    (∑ j : Fin n, m j * ‖z j - z i‖ ^ 2) = momentOfInertiaC m z + totalMass m * ‖z i‖ ^ 2 := by
  have hI : momentOfInertiaC m z = ∑ j, m j * dotC (z j) (z j) := by
    unfold momentOfInertiaC
    dsimp only
    rw [hc]
    simp only [sub_zero, dotC_self_eq_norm_sq]
  have hcross := sum_mass_mul_dotC_eq_zero hM hc (z i)
  simp only [← dotC_self_eq_norm_sq, dotC_sub_self]
  have hsplit : ∀ j, m j * (dotC (z j) (z j) - 2 * dotC (z j) (z i) + dotC (z i) (z i)) =
      m j * dotC (z j) (z j) - 2 * (m j * dotC (z j) (z i)) + m j * dotC (z i) (z i) :=
    fun _ => by ring
  simp_rw [hsplit]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hcross, ← hI]
  have htm : (∑ x, m x) = totalMass m := rfl
  rw [htm]
  ring

/-- Pairwise weighted Lagrange identity in the center-of-mass frame (`c(z) = 0`):
`∑ᵢ ∑ⱼ mᵢ mⱼ ‖zⱼ - zᵢ‖² = 2 M I(z)`. -/
theorem weighted_lagrange_identity {n : ℕ} {m : Fin n → ℝ} {z : Fin n → ℂ}
    (hM : totalMass m ≠ 0) (hc : centerOfMassC m z = 0) :
    (∑ i : Fin n, ∑ j : Fin n, m i * m j * ‖z j - z i‖ ^ 2) =
      2 * totalMass m * momentOfInertiaC m z := by
  have hrow : ∀ i : Fin n, (∑ j : Fin n, m i * m j * ‖z j - z i‖ ^ 2) =
      m i * (momentOfInertiaC m z + totalMass m * ‖z i‖ ^ 2) := by
    intro i
    rw [← weighted_distance_sum_from_body hM hc i, mul_sum]
    refine sum_congr rfl fun j _ => by ring
  simp_rw [hrow, mul_add]
  rw [sum_add_distrib, ← sum_mul]
  have hI : (∑ x : Fin n, m x * (totalMass m * ‖z x‖ ^ 2)) =
      totalMass m * momentOfInertiaC m z := by
    unfold momentOfInertiaC
    dsimp only
    rw [hc]
    simp only [sub_zero]
    rw [mul_sum]
    refine sum_congr rfl fun _ _ => by ring
  have htm : (∑ x : Fin n, m x) = totalMass m := rfl
  rw [htm, hI]
  ring

/-! ## 2. Planar Orthogonal Decomposition & Non-Collinearity Lemmas in `ℂ` -/

lemma complex_decomp (u v : ℂ) :
    (dotC u u : ℂ) * v = (dotC u v : ℂ) * u + (wedgeC u v : ℂ) * (Complex.I * u) := by
  apply Complex.ext <;> simp [dotC, wedgeC] <;> ring

lemma dotC_sq_add_wedgeC_sq (u v : ℂ) :
    dotC u v ^ 2 + wedgeC u v ^ 2 = dotC u u * dotC v v := by
  unfold dotC wedgeC; ring

lemma wedgeC_anticomm (u v : ℂ) : wedgeC u v = -wedgeC v u := by
  unfold wedgeC; ring

lemma wedgeC_real_mul_both (r s : ℝ) (u v : ℂ) :
    wedgeC ((r : ℂ) * u) ((s : ℂ) * v) = r * s * wedgeC u v := by
  unfold wedgeC; simp; ring

lemma dotC_real_I_mul_left (ω : ℝ) (u v : ℂ) :
    dotC ((ω : ℂ) * Complex.I * u) v = ω * wedgeC u v := by
  unfold dotC wedgeC; simp; ring

lemma dotC_real_I_mul_right (ω : ℝ) (u v : ℂ) :
    dotC u ((ω : ℂ) * Complex.I * v) = -ω * wedgeC u v := by
  unfold dotC wedgeC; simp; ring

lemma wedgeC_real_I_mul_right (ω : ℝ) (u : ℂ) :
    wedgeC u ((ω : ℂ) * Complex.I * u) = ω * ‖u‖ ^ 2 := by
  rw [← dotC_self_eq_norm_sq]; unfold dotC wedgeC; simp; ring

lemma norm_sq_real_I_mul (ω : ℝ) (u : ℂ) :
    ‖(ω : ℂ) * Complex.I * u‖ ^ 2 = ω ^ 2 * ‖u‖ ^ 2 := by
  rw [← dotC_self_eq_norm_sq, ← dotC_self_eq_norm_sq]; unfold dotC; simp; ring

lemma wedgeC_ne_zero_left_or_right {u v k : ℂ} (huv : wedgeC u v ≠ 0) (hk : k ≠ 0) :
    wedgeC u k ≠ 0 ∨ wedgeC v k ≠ 0 := by
  by_contra h
  rw [not_or, Decidable.not_not, Decidable.not_not] at h
  rcases h with ⟨huk, hvk⟩
  have hku : wedgeC k u = 0 := by rw [wedgeC_anticomm, huk, neg_zero]
  have hkv : wedgeC k v = 0 := by rw [wedgeC_anticomm, hvk, neg_zero]
  have hdu := complex_decomp k u
  rw [hku, Complex.ofReal_zero, zero_mul, add_zero] at hdu
  have hdv := complex_decomp k v
  rw [hkv, Complex.ofReal_zero, zero_mul, add_zero] at hdv
  have hw : wedgeC ((dotC k k : ℂ) * u) ((dotC k k : ℂ) * v) =
      wedgeC ((dotC k u : ℂ) * k) ((dotC k v : ℂ) * k) := by
    rw [hdu, hdv]
  rw [wedgeC_real_mul_both, wedgeC_real_mul_both, wedgeC_self, mul_zero] at hw
  have hkk_pos : 0 < dotC k k := by
    rw [dotC_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hk)
  have hkk2_ne : dotC k k * dotC k k ≠ 0 := mul_ne_zero hkk_pos.ne' hkk_pos.ne'
  exact huv ((mul_eq_zero.mp hw).resolve_left hkk2_ne)

/-! ## 3. Dimension-Zero Mutual-Distance Rigidity Theorem -/

/-- **Centered Dimension-Zero Rigidity (`ℂ`):**
Any centered collision-free planar `n`-body Newtonian solution (`n ≥ 2`) with constant pairwise
distances on `(a, b)` is a relative equilibrium. -/
theorem relativeEquilibriumC_of_constant_distances_centered {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} {a b : ℝ} {z w : ℝ → Fin n → ℂ}
    (hSol : IsNewtonianSolutionC G m a b z w)
    (hcent : ∀ t, centerOfMassC m (z t) = 0)
    (r : Fin n → Fin n → ℝ)
    (hdist : ∀ t ∈ Ioo a b, ∀ i j, ‖z t j - z t i‖ = r i j) :
    IsRelativeEquilibriumC m a b z := by
  have : NeZero n := ⟨by omega⟩
  have hM_pos : 0 < totalMass m := totalMass_pos hSol.hm
  have hM_ne : totalMass m ≠ 0 := hM_pos.ne'
  rcases exists_between hSol.hab with ⟨t₀, ht₀⟩
  let I₀ := momentOfInertiaC m (z t₀)
  -- Step 1: Constant moment of inertia I(t) = I₀
  have hI_const : ∀ t ∈ Ioo a b, momentOfInertiaC m (z t) = I₀ := by
    intro t ht
    have h1 := weighted_lagrange_identity hM_ne (hcent t)
    have h0 := weighted_lagrange_identity hM_ne (hcent t₀)
    have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, m i * m j * ‖z t j - z t i‖ ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, m i * m j * ‖z t₀ j - z t₀ i‖ ^ 2 := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hdist t ht i j, hdist t₀ ht₀ i j]
    rw [hsum_eq, h0] at h1
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hM_ne) h1.symm
  -- Step 2: Constant individual radii ‖z t i‖² and inner products dotC (z t i) (z t j)
  have hnorm_sq_const : ∀ t ∈ Ioo a b, ∀ i, ‖z t i‖ ^ 2 = ‖z t₀ i‖ ^ 2 := by
    intro t ht i
    have h1 := weighted_distance_sum_from_body hM_ne (hcent t) i
    have h0 := weighted_distance_sum_from_body hM_ne (hcent t₀) i
    have hsum_eq : (∑ j : Fin n, m j * ‖z t j - z t i‖ ^ 2) =
        ∑ j : Fin n, m j * ‖z t₀ j - z t₀ i‖ ^ 2 := by
      refine sum_congr rfl fun j _ => ?_
      rw [hdist t ht i j, hdist t₀ ht₀ i j]
    rw [hsum_eq, h0, hI_const t ht] at h1
    exact mul_left_cancel₀ hM_ne (by linarith)
  have hdot_const : ∀ t ∈ Ioo a b, ∀ i j, dotC (z t i) (z t j) = dotC (z t₀ i) (z t₀ j) := by
    intro t ht i j
    have hpol : ∀ s, 2 * dotC (z s i) (z s j) =
        ‖z s i‖ ^ 2 + ‖z s j‖ ^ 2 - ‖z s j - z s i‖ ^ 2 := by
      intro s
      simp only [← dotC_self_eq_norm_sq, dotC_sub_self]
      rw [dotC_comm (z s j) (z s i)]
      ring
    have h_t := hpol t
    have h_0 := hpol t₀
    rw [hnorm_sq_const t ht i, hnorm_sq_const t ht j, hdist t ht i j] at h_t
    rw [hdist t₀ ht₀ i j] at h_0
    linarith
  -- Step 3: Differentiate constant inner products to get dotC (w t i) (z t j) + dotC (z t i) (w t j) = 0
  have hdot_deriv : ∀ t ∈ Ioo a b, ∀ i j,
      dotC (w t i) (z t j) + dotC (z t i) (w t j) = 0 := by
    intro t ht i j
    have hd := hasDerivAt_dotC (hSol.hasDeriv_pos t ht i) (hSol.hasDeriv_pos t ht j)
    have hconst : HasDerivAt (fun _ : ℝ => dotC (z t₀ i) (z t₀ j)) 0 t :=
      hasDerivAt_const t _
    have heq : (fun s => dotC (z s i) (z s j)) =ᶠ[nhds t] fun _ => dotC (z t₀ i) (z t₀ j) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht,
        fun s hs => hdot_const s hs i j⟩
    exact hd.unique (hconst.congr_of_eventuallyEq heq)
  have hdot_self : ∀ t ∈ Ioo a b, ∀ i, dotC (z t i) (w t i) = 0 := by
    intro t ht i
    have h := hdot_deriv t ht i i
    rw [dotC_comm (w t i) (z t i)] at h
    linarith
  -- Helper: individual angular velocity formula when z t i ≠ 0, and w t i = 0 when z t i = 0
  have hvel_single : ∀ t ∈ Ioo a b, ∀ i, z t i ≠ 0 →
      w t i = ((wedgeC (z t i) (w t i) / ‖z t i‖ ^ 2 : ℝ) : ℂ) * Complex.I * z t i := by
    intro t ht i hzi
    have hdec := complex_decomp (z t i) (w t i)
    rw [hdot_self t ht i, Complex.ofReal_zero, zero_mul, zero_add,
        dotC_self_eq_norm_sq] at hdec
    have hpos : 0 < ‖z t i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzi)
    have hc_ne : ((‖z t i‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    apply mul_left_cancel₀ hc_ne
    rw [hdec, Complex.ofReal_div]
    field_simp [hc_ne]
  have hvel_zero : ∀ t ∈ Ioo a b, ∀ i, z t i = 0 → w t i = 0 := by
    intro t ht i hzi
    have hall0 : ∀ s ∈ Ioo a b, z s i = 0 := by
      intro s hs
      have hsq : ‖z s i‖ ^ 2 = 0 := by
        rw [hnorm_sq_const s hs i, ← hnorm_sq_const t ht i, hzi, norm_zero, sq, mul_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hconst : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 t := hasDerivAt_const t 0
    have heq : (fun s => z s i) =ᶠ[nhds t] fun _ => 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, hall0⟩
    exact (hSol.hasDeriv_pos t ht i).unique (hconst.congr_of_eventuallyEq heq)
  -- Step 4: At every t ∈ (a, b), there is a single ω_t with w t k = ω_t * I * z t k for all k
  have huniform_vel : ∀ t ∈ Ioo a b, ∃ ω_t : ℝ, ∀ k,
      w t k = (ω_t : ℂ) * Complex.I * z t k := by
    intro t ht
    let ω_of : Fin n → ℝ := fun i => wedgeC (z t i) (w t i) / ‖z t i‖ ^ 2
    have hpair_omega : ∀ p q, z t p ≠ 0 → z t q ≠ 0 →
        (ω_of p - ω_of q) * wedgeC (z t p) (z t q) = 0 := by
      intro p q hp hq
      have hd := hdot_deriv t ht p q
      rw [hvel_single t ht p hp, hvel_single t ht q hq,
          dotC_real_I_mul_left, dotC_real_I_mul_right] at hd
      dsimp only [ω_of]
      linarith
    by_cases hnoncoll : ∃ i₀ j₀, wedgeC (z t i₀) (z t j₀) ≠ 0
    · -- Non-collinear case
      rcases hnoncoll with ⟨i₀, j₀, hw_ne⟩
      have hi₀_ne : z t i₀ ≠ 0 := fun h0 => hw_ne (by simp [h0, wedgeC])
      have hj₀_ne : z t j₀ ≠ 0 := fun h0 => hw_ne (by simp [h0, wedgeC])
      have hω_ij : ω_of i₀ = ω_of j₀ :=
        sub_eq_zero.mp ((mul_eq_zero.mp (hpair_omega i₀ j₀ hi₀_ne hj₀_ne)).resolve_right hw_ne)
      refine ⟨ω_of i₀, fun k => ?_⟩
      by_cases hzk : z t k = 0
      · rw [hvel_zero t ht k hzk, hzk, mul_zero]
      · have hω_k : ω_of k = ω_of i₀ := by
          rcases wedgeC_ne_zero_left_or_right hw_ne hzk with hik | hjk
          · exact (sub_eq_zero.mp
              ((mul_eq_zero.mp (hpair_omega i₀ k hi₀_ne hzk)).resolve_right hik)).symm
          · have hjk_eq := sub_eq_zero.mp
              ((mul_eq_zero.mp (hpair_omega j₀ k hj₀_ne hzk)).resolve_right hjk)
            linarith
        rw [hvel_single t ht k hzk]
        change ((ω_of k : ℂ) * Complex.I * z t k) = _
        rw [hω_k]
    · -- Collinear case: ∀ i j, wedgeC (z t i) (z t j) = 0
      simp only [not_exists, Decidable.not_not] at hnoncoll
      let p₀ : Fin n := ⟨0, by omega⟩
      let p₁ : Fin n := ⟨1, by omega⟩
      have hp₀₁ : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
      have hex_nz : ∃ i₀, z t i₀ ≠ 0 := by
        by_contra hall
        simp only [not_exists, Decidable.not_not] at hall
        exact hp₀₁ (hSol.collisionFree t ht (by rw [hall p₀, hall p₁]))
      rcases hex_nz with ⟨i₀, hi₀_ne⟩
      refine ⟨ω_of i₀, fun k => ?_⟩
      let c₀ : ℝ := dotC (z t₀ i₀) (z t₀ i₀)
      let ck : ℝ := dotC (z t₀ i₀) (z t₀ k)
      have hc₀_pos : 0 < c₀ := by
        change 0 < dotC (z t₀ i₀) (z t₀ i₀)
        rw [← hdot_const t ht i₀ i₀, dotC_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr hi₀_ne)
      have hc₀_c_ne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀_pos.ne'
      -- Show wedgeC (z s i₀) (z s k) = 0 for all s ∈ (a, b) via Lagrange's 2D identity
      have hw_all_zero : ∀ s ∈ Ioo a b, wedgeC (z s i₀) (z s k) = 0 := by
        intro s hs
        have hsq_s := dotC_sq_add_wedgeC_sq (z s i₀) (z s k)
        have hsq_t := dotC_sq_add_wedgeC_sq (z t i₀) (z t k)
        rw [hdot_const s hs i₀ k, hdot_const s hs i₀ i₀, hdot_const s hs k k] at hsq_s
        rw [hdot_const t ht i₀ k, hdot_const t ht i₀ i₀, hdot_const t ht k k,
            hnoncoll i₀ k] at hsq_t
        have hw2 : wedgeC (z s i₀) (z s k) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hw2
      -- Hence (c₀ : ℂ) * z s k = (ck : ℂ) * z s i₀ for all s ∈ (a, b)
      have hprop_pos : ∀ s ∈ Ioo a b, (c₀ : ℂ) * z s k = (ck : ℂ) * z s i₀ := by
        intro s hs
        have hdec := complex_decomp (z s i₀) (z s k)
        rw [hw_all_zero s hs, Complex.ofReal_zero, zero_mul, add_zero,
            hdot_const s hs i₀ i₀, hdot_const s hs i₀ k] at hdec
        exact hdec
      -- Differentiate at t to get (c₀ : ℂ) * w t k = (ck : ℂ) * w t i₀
      have hprop_vel : (c₀ : ℂ) * w t k = (ck : ℂ) * w t i₀ := by
        have hd_lhs := (hSol.hasDeriv_pos t ht k).const_mul (c₀ : ℂ)
        have hd_rhs := (hSol.hasDeriv_pos t ht i₀).const_mul (ck : ℂ)
        have heq : (fun s => (c₀ : ℂ) * z s k) =ᶠ[nhds t] fun s => (ck : ℂ) * z s i₀ :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, hprop_pos⟩
        exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq)
      apply mul_left_cancel₀ hc₀_c_ne
      rw [hprop_vel, hvel_single t ht i₀ hi₀_ne]
      change (ck : ℂ) * ((ω_of i₀ : ℂ) * Complex.I * z t i₀) =
        (c₀ : ℂ) * ((ω_of i₀ : ℂ) * Complex.I * z t k)
      calc (ck : ℂ) * ((ω_of i₀ : ℂ) * Complex.I * z t i₀)
        _ = (ω_of i₀ : ℂ) * Complex.I * ((ck : ℂ) * z t i₀) := by ring
        _ = (ω_of i₀ : ℂ) * Complex.I * ((c₀ : ℂ) * z t k) := by rw [← hprop_pos t ht]
        _ = (c₀ : ℂ) * ((ω_of i₀ : ℂ) * Complex.I * z t k) := by ring
  -- Step 5: Conclude J = K and invoke relativeEquilibrium_of_J_eq_K
  rcases constant_inertia_virial_and_bounds hn hSol hcent hI_const with
    ⟨_, U₀, _, hU_const, h2T_const, _⟩
  refine relativeEquilibrium_of_J_eq_K hn hSol hcent hI_const (fun t ht => ?_)
  rcases huniform_vel t ht with ⟨ω_t, hω_t⟩
  have hI_expand : I₀ = ∑ k, m k * ‖z t k‖ ^ 2 := by
    rw [← hI_const t ht]
    unfold momentOfInertiaC
    dsimp only
    rw [hcent t]
    simp only [sub_zero]
  have hL_eq : angularMomentumC m (z t) (w t) = ω_t * I₀ := by
    unfold angularMomentumC
    simp_rw [hω_t, wedgeC_real_I_mul_right]
    rw [hI_expand, mul_sum]
    refine sum_congr rfl fun k _ => by ring
  have h2T_eq : 2 * kineticEnergyC m (w t) = ω_t ^ 2 * I₀ := by
    unfold kineticEnergyC
    simp_rw [hω_t, norm_sq_real_I_mul]
    rw [hI_expand]
    calc 2 * ((1 / 2 : ℝ) * ∑ x, m x * (ω_t ^ 2 * ‖z t x‖ ^ 2))
      _ = ∑ x, ω_t ^ 2 * (m x * ‖z t x‖ ^ 2) := by
          have hsum : (∑ x, m x * (ω_t ^ 2 * ‖z t x‖ ^ 2)) =
              ∑ x, ω_t ^ 2 * (m x * ‖z t x‖ ^ 2) := sum_congr rfl fun _ _ => by ring
          rw [hsum]; ring
      _ = ω_t ^ 2 * ∑ k, m k * ‖z t k‖ ^ 2 := (mul_sum _ _ _).symm
  rw [hU_const t ht, hL_eq]
  have hU_val : U₀ = ω_t ^ 2 * I₀ := by
    rw [← h2T_const t ht, h2T_eq]
  rw [hU_val]
  ring

/-- **Dimension-Zero Mutual-Distance Rigidity Theorem in `ℂ` (`0 sorry`):**
Every collision-free planar `n`-body Newtonian solution (`n ≥ 2`, arbitrary positive masses `mᵢ > 0`)
whose pairwise mutual distances `‖z t j - z t i‖` are constant on `(a, b)` is a uniform `SO(2)`
relative equilibrium. -/
theorem relativeEquilibriumC_of_constant_distances {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} {a b : ℝ} {z w : ℝ → Fin n → ℂ}
    (hSol : IsNewtonianSolutionC G m a b z w)
    (r : Fin n → Fin n → ℝ)
    (hdist : ∀ t ∈ Ioo a b, ∀ i j, ‖z t j - z t i‖ = r i j) :
    IsRelativeEquilibriumC m a b z := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hSol₀, hcent₀, _, _, hRE_iff⟩ := center_of_mass_reduction hSol
  refine hRE_iff.mp (relativeEquilibriumC_of_constant_distances_centered hn hSol₀ hcent₀ r ?_)
  intro t ht i j
  have hdiff : z t j - centerOfMassC m (z t) - (z t i - centerOfMassC m (z t)) =
      z t j - z t i := by ring
  rw [hdiff]
  exact hdist t ht i j

/-- **Dimension-Zero Mutual-Distance Rigidity Theorem in Euclidean `Plane = ℝ²` (`0 sorry`):**
Every collision-free planar `n`-body Newtonian solution (`n ≥ 2`, arbitrary positive masses `mᵢ > 0`)
whose pairwise mutual distances `‖q t j - q t i‖` are constant on `(a, b)` is a uniform `SO(2)`
relative equilibrium. -/
theorem relativeEquilibrium_of_constant_distances {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} {a b : ℝ} {q v : ℝ → Fin n → Plane}
    (hSol : IsNewtonianSolution G m a b q v)
    (r : Fin n → Fin n → ℝ)
    (hdist : ∀ t ∈ Ioo a b, ∀ i j, ‖q t j - q t i‖ = r i j) :
    IsRelativeEquilibrium m a b q := by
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
  have hdistC : ∀ t ∈ Ioo a b, ∀ i j, ‖z t j - z t i‖ = r i j := by
    intro t ht i j
    dsimp only [z]
    rw [← map_sub, planeEquivComplex.norm_map]
    exact hdist t ht i j
  rcases relativeEquilibriumC_of_constant_distances hn hSolC r hdistC with ⟨t₀, ht₀, ω, hREC⟩
  refine ⟨t₀, ht₀, ω, fun t ht i => ?_⟩
  apply planeEquivComplex.injective
  simpa [map_sub, planeEquivComplex_centerOfMass, planeEquivComplex_rot2D, z] using hREC t ht i

end Saari
