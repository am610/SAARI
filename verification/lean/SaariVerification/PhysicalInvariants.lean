import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SaariVerification.Gram

/-!
Two real inequalities used in the equal-mass article. The proofs use
explicit sums of nonnegative terms.
-/
namespace SaariVerification

open scoped BigOperators

/-- Six positive distances with squared sum four times the inertia give
    the physical invariant bound I U² ≥ 54. -/
theorem physical_K_bound (r : Fin 6 → ℝ) (I : ℝ)
    (hpos : ∀ j, 0 < r j) (hI : ∑ j, (r j) ^ 2 = 4 * I) :
    54 ≤ I * (∑ j, (r j)⁻¹) ^ 2 := by
  have hsum : 0 < ∑ j, (r j) ^ 2 := by
    exact Finset.sum_pos (fun j _ => sq_pos_of_pos (hpos j)) Finset.univ_nonempty
  let R := Real.sqrt ((∑ j, (r j) ^ 2) / 6)
  let U := ∑ j, (r j)⁻¹
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hRR : R ^ 2 = (∑ j, (r j) ^ 2) / 6 := Real.sq_sqrt (by positivity)
  have hU : 0 < U := Finset.sum_pos (fun j _ => inv_pos.mpr (hpos j)) Finset.univ_nonempty
  have htangent (j : Fin 6) : 3 * R ^ 2 ≤ (r j) ^ 2 + 2 * R ^ 3 * (r j)⁻¹ := by
    have hid : (r j) ^ 2 + 2 * R ^ 3 * (r j)⁻¹ - 3 * R ^ 2 =
        (r j - R) ^ 2 * (r j + 2 * R) * (r j)⁻¹ := by
      field_simp [(hpos j).ne']
      ring
    have hnn : 0 ≤ (r j - R) ^ 2 * (r j + 2 * R) * (r j)⁻¹ :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hpos j])) (inv_nonneg.mpr (hpos j).le)
    linarith only [hid, hnn]
  have htotal := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => htangent j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] at htotal
  change 6 * (3 * R ^ 2) ≤ (∑ j, (r j) ^ 2) + 2 * R ^ 3 * U at htotal
  have hprod : 6 ≤ R * U := by
    by_contra h
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge h) (show 0 < 2 * R ^ 2 by positivity)
    nlinarith only [htotal, hRR, hh]
  have hsq : 36 ≤ (R * U) ^ 2 := by
    nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hprod)
      (show 0 ≤ R * U + 6 by positivity)]
  rw [mul_pow, hRR, hI] at hsq
  change 54 ≤ I * U ^ 2
  nlinarith only [hsq]

section AngularMomentum

variable {ι : Type*} [Fintype ι]

/-- Sum of the squared lengths of the position vectors. -/
def inertia (x y : ι → ℝ) : ℝ := ∑ j, ((x j) ^ 2 + (y j) ^ 2)

/-- Sum of the squared speeds, equal to twice the kinetic energy. -/
def speedSquared (u v : ι → ℝ) : ℝ := ∑ j, ((u j) ^ 2 + (v j) ^ 2)

/-- The signed planar angular momentum for unit masses. -/
def angularMomentum (x y u v : ι → ℝ) : ℝ := ∑ j, (x j * v j - y j * u j)

/-- The Lagrange identity in the velocity frame rotating with angular speed ω. -/
theorem rotating_velocity_identity (x y u v : ι → ℝ) (ω : ℝ) :
    (∑ j, ((u j + ω * y j) ^ 2 + (v j - ω * x j) ^ 2)) =
      speedSquared u v - 2 * ω * angularMomentum x y u v + ω ^ 2 * inertia x y := by
  unfold speedSquared angularMomentum inertia
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The angular momentum bound from a sum of squares in the rotating frame. -/
theorem angular_bound (x y u v : ι → ℝ) (hI : 0 < inertia x y) :
    angularMomentum x y u v ^ 2 ≤ inertia x y * speedSquared u v := by
  let L := angularMomentum x y u v
  let I := inertia x y
  let ω := L / I
  have hsum : 0 ≤ ∑ j, ((u j + ω * y j) ^ 2 + (v j - ω * x j) ^ 2) :=
    Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [rotating_velocity_identity] at hsum
  change 0 ≤ speedSquared u v - 2 * ω * L + ω ^ 2 * I at hsum
  have hframe : speedSquared u v - 2 * ω * L + ω ^ 2 * I =
      speedSquared u v - L ^ 2 / I := by
    dsimp only [ω]
    field_simp [hI.ne']
    ring
  rw [hframe, sub_nonneg] at hsum
  simpa only [mul_comm] using (div_le_iff₀ hI).mp hsum

/-- In the virial normalization 2T = U, angular equality forces every
    velocity to be the same signed quarter-turn multiple of its position. -/
theorem angular_equality (x y u v : ι → ℝ) (U : ℝ) (hI : 0 < inertia x y)
    (hU : speedSquared u v = U) (heq : angularMomentum x y u v ^ 2 = inertia x y * U) :
    ∀ j, u j = -(angularMomentum x y u v / inertia x y) * y j ∧
      v j = (angularMomentum x y u v / inertia x y) * x j := by
  let ω := angularMomentum x y u v / inertia x y
  have hsum := rotating_velocity_identity x y u v ω
  rw [hU] at hsum
  have hright : U - 2 * ω * angularMomentum x y u v + ω ^ 2 * inertia x y = 0 := by
    dsimp only [ω]
    field_simp [hI.ne']
    nlinarith only [heq, congrArg (fun a => a * inertia x y) heq]
  rw [hright] at hsum
  intro j
  have hzero := Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => add_nonneg (sq_nonneg (u i + ω * y i))
      (sq_nonneg (v i - ω * x i))) |>.mp hsum j (Finset.mem_univ j)
  have hu : u j + ω * y j = 0 := by
    by_contra h
    nlinarith only [hzero, sq_pos_of_ne_zero h, sq_nonneg (v j - ω * x j)]
  have hv : v j - ω * x j = 0 := by
    by_contra h
    nlinarith only [hzero, sq_nonneg (u j + ω * y j), sq_pos_of_ne_zero h]
  change u j = -ω * y j ∧ v j = ω * x j
  constructor <;> linarith only [hu, hv]

/-- A fixed signed quarter-turn speed integrates to rigid rotation on an open
    connected time interval. -/
theorem constant_speed_rotation_on {times : Set ℝ} (ho : IsOpen times)
    (hc : IsPreconnected times) (x y : ℝ → ℝ) (ω : ℝ)
    (hx : ∀ t ∈ times, HasDerivAt x (-ω * y t) t)
    (hy : ∀ t ∈ times, HasDerivAt y (ω * x t) t) {t₀ t : ℝ}
    (h₀ : t₀ ∈ times) (ht : t ∈ times) :
    x t = Real.cos (ω * (t - t₀)) * x t₀ - Real.sin (ω * (t - t₀)) * y t₀ ∧
    y t = Real.sin (ω * (t - t₀)) * x t₀ + Real.cos (ω * (t - t₀)) * y t₀ := by
  let c (t : ℝ) := Real.cos (ω * (t - t₀))
  let s (t : ℝ) := Real.sin (ω * (t - t₀))
  have dω (t : ℝ) : HasDerivAt (fun τ : ℝ => ω * (τ - t₀)) ω t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).sub_const t₀).const_mul ω
  have dc (t : ℝ) : HasDerivAt c (-s t * ω) t := by
    simpa only [c, s, Function.comp_def] using
      (Real.hasDerivAt_cos (ω * (t - t₀))).comp t (dω t)
  have ds (t : ℝ) : HasDerivAt s (c t * ω) t := by
    simpa only [c, s, Function.comp_def] using
      (Real.hasDerivAt_sin (ω * (t - t₀))).comp t (dω t)
  let a (t : ℝ) := c t * x t + s t * y t
  let b (t : ℝ) := c t * y t - s t * x t
  have da (τ : ℝ) (hτ : τ ∈ times) : HasDerivAt a 0 τ := by
    convert ((dc τ).mul (hx τ hτ)).add ((ds τ).mul (hy τ hτ)) using 1
    ring
  have db (τ : ℝ) (hτ : τ ∈ times) : HasDerivAt b 0 τ := by
    convert ((dc τ).mul (hy τ hτ)).sub ((ds τ).mul (hx τ hτ)) using 1
    ring
  have ha : c t * x t + s t * y t = x t₀ := by
    simpa [a, c, s] using ho.is_const_of_deriv_eq_zero hc
      (fun τ hτ => (da τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (da τ hτ).deriv) ht h₀
  have hb : c t * y t - s t * x t = y t₀ := by
    simpa [b, c, s] using ho.is_const_of_deriv_eq_zero hc
      (fun τ hτ => (db τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (db τ hτ).deriv) ht h₀
  have hcs : c t ^ 2 + s t ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω * (t - t₀))
  change x t = c t * x t₀ - s t * y t₀ ∧ y t = s t * x t₀ + c t * y t₀
  constructor
  · linear_combination c t * ha - s t * hb - x t * hcs
  · linear_combination s t * ha + c t * hb - y t * hcs

/-- A fixed signed quarter-turn speed integrates to rigid rotation on ℝ. -/
theorem constant_speed_rotation (x y : ℝ → ℝ) (ω : ℝ)
    (hx : ∀ t, HasDerivAt x (-ω * y t) t)
    (hy : ∀ t, HasDerivAt y (ω * x t) t) (t : ℝ) :
    x t = Real.cos (ω * t) * x 0 - Real.sin (ω * t) * y 0 ∧
    y t = Real.sin (ω * t) * x 0 + Real.cos (ω * t) * y 0 := by
  simpa only [sub_zero] using constant_speed_rotation_on isOpen_univ isPreconnected_univ
    x y ω (fun τ _ => hx τ) (fun τ _ => hy τ) (t₀ := 0) (t := t) trivial trivial

/-- The equality case of the physical angular bound is rigid rotation
    along a globally defined virial trajectory. -/
theorem angular_equality_rigid_rotation (x y u v : ℝ → ι → ℝ) (I L U : ℝ)
    (hI : 0 < I) (hIU : L ^ 2 = I * U)
    (hi : ∀ t, inertia (x t) (y t) = I)
    (hl : ∀ t, angularMomentum (x t) (y t) (u t) (v t) = L)
    (hu : ∀ t, speedSquared (u t) (v t) = U)
    (dx : ∀ t j, HasDerivAt (fun τ => x τ j) (u t j) t)
    (dy : ∀ t j, HasDerivAt (fun τ => y τ j) (v t j) t) (t : ℝ) (j : ι) :
    x t j = Real.cos (L / I * t) * x 0 j - Real.sin (L / I * t) * y 0 j ∧
    y t j = Real.sin (L / I * t) * x 0 j + Real.cos (L / I * t) * y 0 j := by
  have hrotation (τ : ℝ) :
      u τ j = -(L / I) * y τ j ∧ v τ j = (L / I) * x τ j := by
    have h := angular_equality (x τ) (y τ) (u τ) (v τ) U
      (by rw [hi]; exact hI) (hu τ) (by rw [hl, hi]; exact hIU) j
    simpa only [hl, hi] using h
  exact constant_speed_rotation (fun τ => x τ j) (fun τ => y τ j) (L / I)
    (fun τ => (hrotation τ).1 ▸ dx τ j) (fun τ => (hrotation τ).2 ▸ dy τ j) t

end AngularMomentum

/-- For four centered unit masses the sum over the six squared distances
    equals four times the inertia. -/
theorem centered_squared_distances (a b c d : ℝ × ℝ)
    (hx : a.1 + b.1 + c.1 + d.1 = 0) (hy : a.2 + b.2 + c.2 + d.2 = 0) :
    squaredDistance a b + squaredDistance a c + squaredDistance a d +
      squaredDistance b c + squaredDistance b d + squaredDistance c d =
      4 * ((a.1 ^ 2 + a.2 ^ 2) + (b.1 ^ 2 + b.2 ^ 2) +
        (c.1 ^ 2 + c.2 ^ 2) + (d.1 ^ 2 + d.2 ^ 2)) := by
  unfold squaredDistance
  linear_combination -(a.1 + b.1 + c.1 + d.1) * hx -
    (a.2 + b.2 + c.2 + d.2) * hy

end SaariVerification
