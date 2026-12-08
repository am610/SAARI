import SaariVerification.ConstantDistances
import SaariVerification.FixedAxis
import SaariVerification.PlanarRotation

/-!
In a centered collinear trajectory, each body's angular momentum is
conserved. A body with nonzero angular momentum supplies a nonvanishing
reference vector and the individual angular momenta fix the scale ratios.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators Topology
open Filter

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- All affine triangles of positions have zero signed doubled area. -/
def IsCollinear : Prop :=
  ∀ t ∈ times, ∀ i j k,
    (q.x t i - q.x t k) * (q.y t j - q.y t k) -
      (q.y t i - q.y t k) * (q.x t j - q.x t k) = 0

theorem centered_shape_collinear_cross_zero [Nontrivial ι] (x y : ι → ℝ)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hcol : ∀ i j k, (x i - x k) * (y j - y k) - (y i - y k) * (x j - x k) = 0) (i j : ι) :
    x i * y j - y i * x j = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (mul_eq_zero.mp ?_).resolve_left hcard
  calc
    _ = (∑ k, ((x i - x k) * (y j - y k) - (y i - y k) * (x j - x k))) := by
      have he (k : ι) :
          (x i - x k) * (y j - y k) - (y i - y k) * (x j - x k) =
          (x i * y j - y i * x j) + (x j - x i) * y k + (y i - y j) * x k := by ring
      simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hx, hy, mul_zero, add_zero]
    _ = 0 := Finset.sum_eq_zero (fun k _ => hcol i j k)

theorem centered_collinear_cross_zero [Nontrivial ι] (hcenter : q.IsCentered)
    (hcol : q.IsCollinear) {t : ℝ} (ht : t ∈ times) (i j : ι) :
    q.x t i * q.y t j - q.y t i * q.x t j = 0 :=
  centered_shape_collinear_cross_zero (q.x t) (q.y t) (hcenter t ht).1 (hcenter t ht).2 (hcol t ht) i j

private def bodyAngular (i : ι) (t : ℝ) : ℝ :=
  q.x t i * q.vy t i - q.y t i * q.vx t i

private theorem bodyAngular_constant [Nontrivial ι] (ho : IsOpen times)
    (hc : IsPreconnected times) (hcenter : q.IsCentered) (hcol : q.IsCollinear)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ times) (ht : t ∈ times) (i : ι) :
    q.bodyAngular i t = q.bodyAngular i t₀ := by
  have hDeriv (τ : ℝ) (hτ : τ ∈ times) : HasDerivAt (q.bodyAngular i) 0 τ := by
    convert ((q.dx τ hτ i).mul (q.dvy τ hτ i)).sub
      ((q.dy τ hτ i).mul (q.dvx τ hτ i)) using 1
    simp only [newtonAcceleration, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hz : (∑ j, (q.x τ i * ((q.y τ j - q.y τ i) /
        newtonDistance (q.x τ) (q.y τ) i j ^ 3) -
        q.y τ i * ((q.x τ j - q.x τ i) / newtonDistance (q.x τ) (q.y τ) i j ^ 3))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
      have h := q.centered_collinear_cross_zero hcenter hcol hτ i j
      have he : q.x τ i * (q.y τ j - q.y τ i) -
          q.y τ i * (q.x τ j - q.x τ i) = 0 := by linear_combination h
      rw [he, zero_div]
    rw [Finset.sum_sub_distrib] at hz
    linear_combination -hz
  exact ho.is_const_of_deriv_eq_zero hc
    (fun τ hτ => (hDeriv τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hDeriv τ hτ).deriv) ht ht₀

private theorem rigid_of_collinear_of_bodyAngular_ne_zero [Nontrivial ι] (ho : IsOpen times)
    (hc : IsPreconnected times) (hcenter : q.IsCentered) (hcol : q.IsCollinear)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (k : ι) (hk : q.bodyAngular k t₀ ≠ 0) : q.IsRigidRotation := by
  have hk_ne (t : ℝ) (ht : t ∈ times) : q.bodyAngular k t ≠ 0 :=
    (q.bodyAngular_constant ho hc hcenter hcol ht₀ ht k).trans_ne hk
  let n (t : ℝ) := (q.x t k) ^ 2 + (q.y t k) ^ 2
  have hn (t : ℝ) (ht : t ∈ times) : n t ≠ 0 := by
    intro h
    dsimp only [n] at h
    have hx : q.x t k = 0 := by nlinarith [sq_nonneg (q.y t k)]
    have hy : q.y t k = 0 := by nlinarith [sq_nonneg (q.x t k)]
    exact hk_ne t ht (by simp [bodyAngular, hx, hy])
  let a (i : ι) (t : ℝ) := (q.x t i * q.x t k + q.y t i * q.y t k) / n t
  have hshape (t : ℝ) (ht : t ∈ times) (i : ι) :
      q.x t i = a i t * q.x t k ∧ q.y t i = a i t * q.y t k := by
    have hz := q.centered_collinear_cross_zero hcenter hcol ht i k
    constructor <;> dsimp only [a] <;> field_simp [hn t ht] <;> dsimp only [n]
    · linear_combination q.y t k * hz
    · linear_combination -q.x t k * hz
  have ha (t : ℝ) (ht : t ∈ times) (i : ι) : DifferentiableAt ℝ (a i) t := by
    exact (((q.dx t ht i).differentiableAt.mul (q.dx t ht k).differentiableAt).add
      ((q.dy t ht i).differentiableAt.mul (q.dy t ht k).differentiableAt)).div
        (((q.dx t ht k).differentiableAt.pow 2).add
          ((q.dy t ht k).differentiableAt.pow 2)) (hn t ht)
  have hbody (t : ℝ) (ht : t ∈ times) (i : ι) :
      q.bodyAngular i t = (a i t) ^ 2 * q.bodyAngular k t := by
    have dx := (q.dx t ht i).unique (((ha t ht i).hasDerivAt.mul (q.dx t ht k)).congr_of_eventuallyEq
      (by filter_upwards [ho.mem_nhds ht] with τ hτ using (hshape τ hτ i).1))
    have dy := (q.dy t ht i).unique (((ha t ht i).hasDerivAt.mul (q.dy t ht k)).congr_of_eventuallyEq
      (by filter_upwards [ho.mem_nhds ht] with τ hτ using (hshape τ hτ i).2))
    unfold bodyAngular
    conv_lhs => rw [(hshape t ht i).1, (hshape t ht i).2, dx, dy]
    ring
  have hscale (t : ℝ) (ht : t ∈ times) (i : ι) : a i t = a i t₀ := by
    apply const_of_sq ho hc ht₀ (fun τ hτ => ha τ hτ i) _ t ht
    intro τ hτ
    refine mul_right_cancel₀ hk ?_
    rw [← q.bodyAngular_constant ho hc hcenter hcol ht₀ hτ k, ← hbody τ hτ i,
      q.bodyAngular_constant ho hc hcenter hcol ht₀ hτ k, ← hbody t₀ ht₀ i]
    exact q.bodyAngular_constant ho hc hcenter hcol ht₀ hτ i
  have hmoment (t : ℝ) (ht : t ∈ times) :
      q.moment t = (∑ i, (a i t₀) ^ 2) * n t := by
    unfold moment inertia
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(hshape t ht i).1, (hshape t ht i).2, hscale t ht i]
    dsimp only [n]
    ring
  have hn_const (t : ℝ) (ht : t ∈ times) : n t = n t₀ := by
    have he := hI t ht
    rw [hmoment t ht, hmoment t₀ ht₀] at he
    have hcoef : (∑ i, (a i t₀) ^ 2) ≠ 0 := by
      intro hz
      have h := hmoment t₀ ht₀
      rw [hz, zero_mul] at h
      exact (q.moment_positive ht₀).ne' h
    exact mul_left_cancel₀ hcoef he
  apply q.rigid_of_constant_distances ho hc hcenter ht₀
  intro t ht i j
  simp only [newtonDistance_sq, squaredDistance]
  have hD (τ : ℝ) (hτ : τ ∈ times) :
      (q.x τ i - q.x τ j) ^ 2 + (q.y τ i - q.y τ j) ^ 2 =
        (a i t₀ - a j t₀) ^ 2 * n τ := by
    rw [(hshape τ hτ i).1, (hshape τ hτ i).2, (hshape τ hτ j).1, (hshape τ hτ j).2,
      hscale τ hτ i, hscale τ hτ j]
    dsimp only [n]
    ring
  rw [hD t ht, hD t₀ ht₀, hn_const t ht]

/-- A centered persistently collinear constant-inertia trajectory with
    nonzero angular momentum is rigid. -/
theorem rigid_of_collinear_of_angular_ne_zero [Nontrivial ι] (ho : IsOpen times)
    (hc : IsPreconnected times) (hcenter : q.IsCentered) (hcol : q.IsCollinear)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hL : q.angular t₀ ≠ 0) : q.IsRigidRotation := by
  obtain ⟨k, hk⟩ : ∃ k, q.bodyAngular k t₀ ≠ 0 := by
    by_contra! hz
    exact hL (Finset.sum_eq_zero (fun i _ => hz i))
  exact q.rigid_of_collinear_of_bodyAngular_ne_zero ho hc hcenter hcol ht₀ hI k hk

private theorem false_of_collinear_bodyAngular_zero [Nontrivial ι] (ho : IsOpen times)
    (hcenter : q.IsCentered) (hcol : q.IsCollinear) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hbody : ∀ t ∈ times, ∀ i, q.bodyAngular i t = 0) : False := by
  obtain ⟨k, hk⟩ : ∃ k, 0 < (q.x t₀ k) ^ 2 + (q.y t₀ k) ^ 2 := by
    by_contra! hz
    have he : q.moment t₀ ≤ 0 := by
      unfold moment inertia
      exact Finset.sum_nonpos (fun i _ => hz i)
    exact (q.moment_positive ht₀).not_le he
  let R := Real.sqrt ((q.x t₀ k) ^ 2 + (q.y t₀ k) ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr hk
  let c := q.x t₀ k / R
  let s := q.y t₀ k / R
  have hR₂ : R ^ 2 = (q.x t₀ k) ^ 2 + (q.y t₀ k) ^ 2 := Real.sq_sqrt hk.le
  have hunit : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    field_simp [hR.ne']
    try linear_combination -hR₂
  let r := q.rotate c s hunit
  have hx₀ : r.x t₀ k = R := by
    dsimp only [r, rotate, c, s]
    field_simp [hR.ne']
    linear_combination -hR₂
  have hy₀ : r.y t₀ k = 0 := by dsimp only [r, rotate, c, s]; ring
  have hcross (t : ℝ) (ht : t ∈ times) (i : ι) :
      r.x t i * r.y t k - r.y t i * r.x t k = 0 := by
    calc
      _ = (c ^ 2 + s ^ 2) * (q.x t i * q.y t k - q.y t i * q.x t k) := by
        dsimp only [r, rotate]
        ring
      _ = 0 := by rw [q.centered_collinear_cross_zero hcenter hcol ht i k, mul_zero]
  have hrotAngular (t : ℝ) (ht : t ∈ times) : r.bodyAngular k t = 0 := by
    calc
      _ = (c ^ 2 + s ^ 2) * q.bodyAngular k t := by dsimp only [bodyAngular, r, rotate]; ring
      _ = 0 := by rw [hbody t ht k, mul_zero]
  have hcont := (r.dx t₀ ht₀ k).continuousAt
  have hnear : {t | t ∈ times ∧ 0 < r.x t k} ∈ 𝓝 t₀ := by
    have hp : 0 < r.x t₀ k := hx₀.symm ▸ hR
    filter_upwards [ho.mem_nhds ht₀, hcont.eventually (lt_mem_nhds hp)] with t ht hpos
    exact ⟨ht, hpos⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let u := Metric.ball t₀ ε
  have hsub : u ⊆ times := fun t ht => (hball ht).1
  have h₀ : t₀ ∈ u := Metric.mem_ball_self hε
  have hu : IsOpen u := Metric.isOpen_ball
  have hc : IsPreconnected u := (convex_ball _ _).isPreconnected
  have hratio (t : ℝ) (ht : t ∈ u) :
      HasDerivAt (fun τ => r.y τ k / r.x τ k) 0 t := by
    refine ((r.dy t (hsub ht) k).div (r.dx t (hsub ht) k) (hball ht).2.ne').congr_deriv ?_
    rw [mul_comm (r.vy t k), show r.x t k * r.vy t k - r.y t k * r.vx t k = 0
      from hrotAngular t (hsub ht), zero_div]
  have hyk (t : ℝ) (ht : t ∈ u) : r.y t k = 0 := by
    have he := hu.is_const_of_deriv_eq_zero hc
      (fun t ht => (hratio t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hratio t ht).deriv) ht h₀
    change r.y t k / r.x t k = r.y t₀ k / r.x t₀ k at he
    rw [hy₀, zero_div, div_eq_zero_iff] at he
    exact he.resolve_right (hball ht).2.ne'
  have hy (t : ℝ) (ht : t ∈ u) (i : ι) : r.y t i = 0 := by
    have he := hcross t (hsub ht) i
    rw [hyk t ht, mul_zero, zero_sub, neg_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (hball ht).2.ne'
  exact (r.restrict hsub).false_of_horizontal_constant_inertia hu hc h₀ hy (fun t ht => by
    change r.moment t = r.moment t₀
    rw [q.rotate_moment, q.rotate_moment]
    exact hI t (hsub ht))

/-- Persistent collinearity forces rigid rotation for a centered
    collision-free constant-inertia trajectory. -/
theorem rigid_of_collinear [Nontrivial ι] (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) (hcol : q.IsCollinear) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) : q.IsRigidRotation := by
  by_contra hn
  refine q.false_of_collinear_bodyAngular_zero ho hcenter hcol ht₀ hI (fun t ht i => ?_)
  by_contra he
  exact hn (q.rigid_of_collinear_of_bodyAngular_ne_zero ho hc hcenter hcol ht
    (fun τ hτ => (hI τ hτ).trans (hI t ht).symm) i he)

end
end SaariVerification.NewtonianTrajectory
