import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Notation
import SaariVerification.PhysicalInvariants

/-!
Real planar Newtonian dynamics with unit masses and gravitational constant.
The identities in this file apply to any finite set of bodies. The conjecture
statement at the end specializes the dynamics to four centered bodies.
-/
namespace SaariVerification

open scoped BigOperators
open Filter

noncomputable section

variable {ι : Type*}

/-- The Euclidean distance between two positions in Cartesian coordinates. -/
def newtonDistance (x y : ι → ℝ) (i j : ι) : ℝ :=
  Real.sqrt (squaredDistance (x i, y i) (x j, y j))

theorem newtonDistance_comm (x y : ι → ℝ) (i j : ι) :
    newtonDistance x y i j = newtonDistance x y j i := by
  unfold newtonDistance squaredDistance
  congr 1
  ring

@[simp] theorem newtonDistance_self (x y : ι → ℝ) (i : ι) :
    newtonDistance x y i i = 0 := by
  simp [newtonDistance, squaredDistance]

theorem newtonDistance_sq (x y : ι → ℝ) (i j : ι) :
    newtonDistance x y i j ^ 2 = squaredDistance (x i, y i) (x j, y j) :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem newtonDistance_pos (x y : ι → ℝ) (i j : ι)
    (h : (x i, y i) ≠ (x j, y j)) : 0 < newtonDistance x y i j := by
  apply Real.sqrt_pos.mpr
  simp only [squaredDistance]
  by_contra hn
  have hx : x i = x j := by
    by_contra hne
    linarith only [le_of_not_gt hn, sq_pos_of_ne_zero (sub_ne_zero.mpr hne),
      sq_nonneg (y i - y j)]
  have hy : y i = y j := by
    by_contra hne
    linarith only [le_of_not_gt hn, sq_nonneg (x i - x j),
      sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  exact h (Prod.ext hx hy)

variable [Fintype ι]

/-- The positive Newtonian potential. The ordered sum counts each off-diagonal
    pair twice. Diagonal terms vanish under Lean's convention for inversion. -/
def newtonPotential (x y : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, (newtonDistance x y i j)⁻¹) / 2

/-- One Cartesian component of the Newtonian acceleration. -/
def newtonAcceleration (x y coordinate : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, (coordinate j - coordinate i) / newtonDistance x y i j ^ 3

/-- Dot product of two pairwise differences. -/
def pairDot (x y u v : ι → ℝ) (i j : ι) : ℝ :=
  (x i - x j) * (u i - u j) + (y i - y j) * (v i - v j)

private theorem double_sum_symmetrize (f : ι → ι → ℝ) :
    (∑ i, ∑ j, f i j) = (∑ i, ∑ j, (f i j + f j i)) / 2 := by
  have h : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib, h]
  ring

private theorem force_pairing (x y u v : ι → ℝ) :
    (∑ i, (u i * newtonAcceleration x y x i + v i * newtonAcceleration x y y i)) =
      -(∑ i, ∑ j, pairDot x y u v i j / newtonDistance x y i j ^ 3) / 2 := by
  simp only [newtonAcceleration, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [double_sum_symmetrize (fun i j =>
    u i * ((x j - x i) / newtonDistance x y i j ^ 3) +
      v i * ((y j - y i) / newtonDistance x y i j ^ 3))]
  simp only [← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [newtonDistance_comm x y j i]
  unfold pairDot
  ring

private theorem torque_zero (x y : ι → ℝ) :
    (∑ i, (x i * newtonAcceleration x y y i - y i * newtonAcceleration x y x i)) = 0 := by
  simp only [newtonAcceleration, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [double_sum_symmetrize (fun i j =>
    x i * ((y j - y i) / newtonDistance x y i j ^ 3) -
      y i * ((x j - x i) / newtonDistance x y i j ^ 3))]
  have h (i j : ι) :
      x i * ((y j - y i) / newtonDistance x y i j ^ 3) -
          y i * ((x j - x i) / newtonDistance x y i j ^ 3) +
        (x j * ((y i - y j) / newtonDistance x y j i ^ 3) -
          y j * ((x i - x j) / newtonDistance x y j i ^ 3)) = 0 := by
    rw [newtonDistance_comm x y j i]
    ring
  simp [h]

/-- Pairwise force cancellation gives the Newtonian virial force term. -/
theorem newton_virial_force (x y : ι → ℝ) :
    (∑ i, (x i * newtonAcceleration x y x i + y i * newtonAcceleration x y y i)) =
      -newtonPotential x y := by
  rw [force_pairing]
  have h (i j : ι) :
      pairDot x y x y i j / newtonDistance x y i j ^ 3 = (newtonDistance x y i j)⁻¹ := by
    have hd : pairDot x y x y i j = newtonDistance x y i j ^ 2 := by
      rw [newtonDistance_sq]
      unfold pairDot squaredDistance
      ring
    rw [hd]
    by_cases hz : newtonDistance x y i j = 0
    · simp [hz]
    · field_simp [hz]
      ring
  simp only [h, newtonPotential, neg_div]

omit [Fintype ι] in
/-- The reciprocal-distance derivative along any differentiable
Cartesian curve at a collision-free point. -/
theorem hasDerivAt_invDistance_along (x y : ℝ → ι → ℝ) (u v : ι → ℝ) (t : ℝ)
    (hDistinct : ∀ i j, i ≠ j → (x t i, y t i) ≠ (x t j, y t j))
    (hx : ∀ i, HasDerivAt (fun τ => x τ i) (u i) t)
    (hy : ∀ i, HasDerivAt (fun τ => y τ i) (v i) t) (i j : ι) :
    HasDerivAt (fun τ => (newtonDistance (x τ) (y τ) i j)⁻¹)
      (-(pairDot (x t) (y t) u v i j / newtonDistance (x t) (y t) i j ^ 3)) t := by
  by_cases hij : i = j
  · subst j
    simpa [pairDot] using (hasDerivAt_const t (0 : ℝ))
  have hr := newtonDistance_pos _ _ _ _ (hDistinct i j hij)
  have hs : squaredDistance (x t i, y t i) (x t j, y t j) ≠ 0 := by
    rw [← newtonDistance_sq]
    positivity
  have hd : HasDerivAt (fun τ => squaredDistance (x τ i, y τ i) (x τ j, y τ j))
      (2 * pairDot (x t) (y t) u v i j) t := by
    unfold squaredDistance pairDot
    apply ((((hx i).sub (hx j)).pow 2).add
      (((hy i).sub (hy j)).pow 2)).congr_deriv
    ring
  apply ((hd.sqrt hs).inv hr.ne').congr_deriv
  change -(2 * _ / (2 * newtonDistance (x t) (y t) i j)) /
    newtonDistance (x t) (y t) i j ^ 2 = _
  field_simp [hr.ne']
  ring

/-- The potential derivative is the pairing of the direction with the
Newtonian force. The curve needs only first derivatives at the point. -/
theorem hasDerivAt_newtonPotential_along (x y : ℝ → ι → ℝ) (u v : ι → ℝ) (t : ℝ)
    (hDistinct : ∀ i j, i ≠ j → (x t i, y t i) ≠ (x t j, y t j))
    (hx : ∀ i, HasDerivAt (fun τ => x τ i) (u i) t)
    (hy : ∀ i, HasDerivAt (fun τ => y τ i) (v i) t) :
    HasDerivAt (fun τ => newtonPotential (x τ) (y τ))
      (∑ i, (u i * newtonAcceleration (x t) (y t) (x t) i +
        v i * newtonAcceleration (x t) (y t) (y t) i)) t := by
  rw [force_pairing]
  unfold newtonPotential
  have h := HasDerivAt.sum (u := Finset.univ) (fun i _ => HasDerivAt.sum (u := Finset.univ) (fun j _ =>
    hasDerivAt_invDistance_along x y u v t hDistinct hx hy i j))
  apply (h.div_const 2).congr_deriv
  simp only [Finset.sum_neg_distrib]

/-- A collision-free trajectory on a time set with its Newtonian equations of
    motion. Positions and velocities have ordinary derivatives at every time
    in the set. -/
structure NewtonianTrajectory (ι : Type*) [Fintype ι] (times : Set ℝ) where
  x : ℝ → ι → ℝ
  y : ℝ → ι → ℝ
  vx : ℝ → ι → ℝ
  vy : ℝ → ι → ℝ
  distinct : ∀ t ∈ times, ∀ i j, i ≠ j → (x t i, y t i) ≠ (x t j, y t j)
  dx : ∀ t ∈ times, ∀ i, HasDerivAt (fun τ => x τ i) (vx t i) t
  dy : ∀ t ∈ times, ∀ i, HasDerivAt (fun τ => y τ i) (vy t i) t
  dvx : ∀ t ∈ times, ∀ i,
    HasDerivAt (fun τ => vx τ i) (newtonAcceleration (x t) (y t) (x t) i) t
  dvy : ∀ t ∈ times, ∀ i,
    HasDerivAt (fun τ => vy τ i) (newtonAcceleration (x t) (y t) (y t) i) t

namespace NewtonianTrajectory

variable {times : Set ℝ} (q : NewtonianTrajectory ι times)

def moment (t : ℝ) : ℝ := inertia (q.x t) (q.y t)
def twiceKinetic (t : ℝ) : ℝ := speedSquared (q.vx t) (q.vy t)
def potential (t : ℝ) : ℝ := newtonPotential (q.x t) (q.y t)
def energy (t : ℝ) : ℝ := q.twiceKinetic t / 2 - q.potential t
def angular (t : ℝ) : ℝ := angularMomentum (q.x t) (q.y t) (q.vx t) (q.vy t)

private def radialVelocity (t : ℝ) : ℝ :=
  ∑ i, (q.x t i * q.vx t i + q.y t i * q.vy t i)

private def power (t : ℝ) : ℝ :=
  ∑ i, (q.vx t i * newtonAcceleration (q.x t) (q.y t) (q.x t) i +
    q.vy t i * newtonAcceleration (q.x t) (q.y t) (q.y t) i)

private theorem hasDerivAt_sum_univ {f : ι → ℝ → ℝ} {a : ι → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (f i) (a i) t) :
    HasDerivAt (fun τ => ∑ i, f i τ) (∑ i, a i) t :=
  HasDerivAt.sum (u := Finset.univ) (fun i _ => h i)

/-- The first inertia derivative is twice the position–velocity pairing. -/
theorem hasDerivAt_moment {t : ℝ} (ht : t ∈ times) :
    HasDerivAt q.moment (2 * q.radialVelocity t) t := by
  unfold moment inertia radialVelocity
  rw [Finset.mul_sum]
  apply hasDerivAt_sum_univ
  intro i
  apply (((q.dx t ht i).pow 2).add ((q.dy t ht i).pow 2)).congr_deriv
  ring

private theorem hasDerivAt_radialVelocity {t : ℝ} (ht : t ∈ times) :
    HasDerivAt q.radialVelocity (q.twiceKinetic t - q.potential t) t := by
  have hforce := newton_virial_force (q.x t) (q.y t)
  change _ = -q.potential t at hforce
  unfold twiceKinetic speedSquared
  rw [sub_eq_add_neg, ← hforce, ← Finset.sum_add_distrib]
  unfold radialVelocity
  apply hasDerivAt_sum_univ
  intro i
  apply (((q.dx t ht i).mul (q.dvx t ht i)).add
    ((q.dy t ht i).mul (q.dvy t ht i))).congr_deriv
  ring

/-- The Lagrange–Jacobi identity I″ = 4T − 2U on an open time set. -/
theorem hasDerivAt_deriv_moment (ho : IsOpen times) {t : ℝ} (ht : t ∈ times) :
    HasDerivAt (deriv q.moment) (2 * (q.twiceKinetic t - q.potential t)) t := by
  apply ((q.hasDerivAt_radialVelocity ht).const_mul 2).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds ht] with τ hτ
  exact (q.hasDerivAt_moment hτ).deriv

private theorem hasDerivAt_twiceKinetic {t : ℝ} (ht : t ∈ times) :
    HasDerivAt q.twiceKinetic (2 * q.power t) t := by
  unfold twiceKinetic speedSquared power
  rw [Finset.mul_sum]
  apply hasDerivAt_sum_univ
  intro i
  apply (((q.dvx t ht i).pow 2).add ((q.dvy t ht i).pow 2)).congr_deriv
  ring

/-- Time derivative of the reciprocal distance on the physical branch. -/
theorem hasDerivAt_invDistance {t : ℝ} (ht : t ∈ times) (i j : ι) :
    HasDerivAt (fun τ => (newtonDistance (q.x τ) (q.y τ) i j)⁻¹)
      (-(pairDot (q.x t) (q.y t) (q.vx t) (q.vy t) i j /
        newtonDistance (q.x t) (q.y t) i j ^ 3)) t :=
  hasDerivAt_invDistance_along q.x q.y (q.vx t) (q.vy t) t (q.distinct t ht) (q.dx t ht) (q.dy t ht) i j

private theorem hasDerivAt_potential {t : ℝ} (ht : t ∈ times) :
    HasDerivAt q.potential (q.power t) t :=
  hasDerivAt_newtonPotential_along q.x q.y (q.vx t) (q.vy t) t (q.distinct t ht) (q.dx t ht) (q.dy t ht)

/-- The energy T − U has zero derivative along a collision-free trajectory. -/
theorem hasDerivAt_energy {t : ℝ} (ht : t ∈ times) : HasDerivAt q.energy 0 t := by
  unfold energy
  apply (((q.hasDerivAt_twiceKinetic ht).div_const 2).sub
    (q.hasDerivAt_potential ht)).congr_deriv
  ring

/-- The net torque vanishes, so signed angular momentum has zero derivative. -/
theorem hasDerivAt_angular {t : ℝ} (ht : t ∈ times) : HasDerivAt q.angular 0 t := by
  rw [← torque_zero (q.x t) (q.y t)]
  unfold angular angularMomentum
  apply hasDerivAt_sum_univ
  intro i
  apply (((q.dx t ht i).mul (q.dvy t ht i)).sub
    ((q.dy t ht i).mul (q.dvx t ht i))).congr_deriv
  ring

/-- Constant inertia forces the pointwise virial relation 2T = U. -/
theorem virial_of_constant_inertia (ho : IsOpen times) {t₀ t : ℝ} (ht : t ∈ times)
    (hI : ∀ τ ∈ times, q.moment τ = q.moment t₀) : q.twiceKinetic t = q.potential t := by
  have hm (τ : ℝ) (hτ : τ ∈ times) : deriv q.moment τ = 0 := by
    have hh := hasDerivAt_const τ (q.moment t₀)
    apply (hh.congr_of_eventuallyEq ?_).deriv
    filter_upwards [ho.mem_nhds hτ] with σ hσ
    exact hI σ hσ
  have hzero : HasDerivAt (deriv q.moment) 0 t := by
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds ht] with τ hτ
    exact hm τ hτ
  have he := (q.hasDerivAt_deriv_moment ho ht).unique hzero
  linarith only [he]

/-- Energy and signed angular momentum are constant on an open connected
    time interval. -/
theorem conserved (ho : IsOpen times) (hc : IsPreconnected times) {t₀ t : ℝ}
    (h₀ : t₀ ∈ times) (ht : t ∈ times) :
    q.energy t = q.energy t₀ ∧ q.angular t = q.angular t₀ := by
  exact ⟨ho.is_const_of_deriv_eq_zero hc
      (fun τ hτ => (q.hasDerivAt_energy hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (q.hasDerivAt_energy hτ).deriv) ht h₀,
    ho.is_const_of_deriv_eq_zero hc
      (fun τ hτ => (q.hasDerivAt_angular hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (q.hasDerivAt_angular hτ).deriv) ht h₀⟩

/-- The Newtonian equations and constant inertia force constant U and 2T. -/
theorem potential_of_constant_inertia (ho : IsOpen times) (hc : IsPreconnected times)
    {t₀ t : ℝ} (h₀ : t₀ ∈ times) (ht : t ∈ times)
    (hI : ∀ τ ∈ times, q.moment τ = q.moment t₀) :
    q.potential t = q.potential t₀ ∧ q.twiceKinetic t = q.twiceKinetic t₀ := by
  have he := (q.conserved ho hc h₀ ht).1
  unfold energy at he
  have hv := q.virial_of_constant_inertia ho ht hI
  have hv₀ := q.virial_of_constant_inertia ho h₀ hI
  constructor <;> linarith only [he, hv, hv₀]

def IsCentered : Prop :=
  ∀ t ∈ times, (∑ i, q.x t i) = 0 ∧ (∑ i, q.y t i) = 0

def IsRigidRotation : Prop :=
  ∃ ω : ℝ, ∀ t₀ ∈ times, ∀ t ∈ times, ∀ i,
    q.x t i = Real.cos (ω * (t - t₀)) * q.x t₀ i - Real.sin (ω * (t - t₀)) * q.y t₀ i ∧
    q.y t i = Real.sin (ω * (t - t₀)) * q.x t₀ i + Real.cos (ω * (t - t₀)) * q.y t₀ i

/-- Two distinct positions suffice for strictly positive inertia. -/
theorem moment_positive [Nontrivial ι] {t : ℝ} (ht : t ∈ times) : 0 < q.moment t := by
  unfold moment inertia
  have hnonneg (i : ι) (_ : i ∈ Finset.univ) :
      0 ≤ (q.x t i) ^ 2 + (q.y t i) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_contra h
  have hsum := le_antisymm (le_of_not_gt h) (Finset.sum_nonneg hnonneg)
  have hall (i : ι) : (q.x t i, q.y t i) = (0, 0) := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    apply Prod.ext
    · change q.x t i = 0
      by_contra hn
      linarith only [hi, sq_pos_of_ne_zero hn, sq_nonneg (q.y t i)]
    · change q.y t i = 0
      by_contra hn
      linarith only [hi, sq_nonneg (q.x t i), sq_pos_of_ne_zero hn]
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact q.distinct t ht i j hij ((hall i).trans (hall j).symm)

theorem potential_positive [Nontrivial ι] {t : ℝ} (ht : t ∈ times) : 0 < q.potential t := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hterm : 0 < (newtonDistance (q.x t) (q.y t) i j)⁻¹ :=
    inv_pos.mpr (newtonDistance_pos _ _ _ _ (q.distinct t ht i j hij))
  have hnonneg (k l : ι) : 0 ≤ (newtonDistance (q.x t) (q.y t) k l)⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hrow : 0 < ∑ l, (newtonDistance (q.x t) (q.y t) i l)⁻¹ :=
    hterm.trans_le (Finset.single_le_sum (fun l _ => hnonneg i l) (Finset.mem_univ j))
  have hsum : 0 < ∑ k, ∑ l, (newtonDistance (q.x t) (q.y t) k l)⁻¹ :=
    hrow.trans_le (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => hnonneg k l))
      (Finset.mem_univ i))
  exact div_pos hsum (by norm_num)

/-- Equality L² = IU at one time forces a uniform rotation throughout
    a constant-inertia solution's open connected time interval. -/
theorem rigid_of_angular_equality [Nontrivial ι] (ho : IsOpen times) (hc : IsPreconnected times)
    {t₀ : ℝ} (h₀ : t₀ ∈ times) (hI : ∀ τ ∈ times, q.moment τ = q.moment t₀)
    (heq : q.angular t₀ ^ 2 = q.moment t₀ * q.potential t₀) : q.IsRigidRotation := by
  let ω := q.angular t₀ / q.moment t₀
  have hvel (τ : ℝ) (hτ : τ ∈ times) (i : ι) :
      q.vx τ i = -ω * q.y τ i ∧ q.vy τ i = ω * q.x τ i := by
    have hpot := (q.potential_of_constant_inertia ho hc h₀ hτ hI).1
    have hL := (q.conserved ho hc h₀ hτ).2
    have hpos : 0 < inertia (q.x τ) (q.y τ) := q.moment_positive hτ
    have huv : speedSquared (q.vx τ) (q.vy τ) = q.potential τ :=
      q.virial_of_constant_inertia ho hτ hI
    have he : q.angular τ ^ 2 = q.moment τ * q.potential τ := by rwa [hL, hI τ hτ, hpot]
    have hr := angular_equality (q.x τ) (q.y τ) (q.vx τ) (q.vy τ) (q.potential τ)
      hpos huv he i
    change q.vx τ i = -(q.angular τ / q.moment τ) * q.y τ i ∧
      q.vy τ i = (q.angular τ / q.moment τ) * q.x τ i at hr
    simpa only [hL, hI τ hτ] using hr
  refine ⟨ω, fun t₁ h₁ t ht i => ?_⟩
  exact constant_speed_rotation_on ho hc (fun τ => q.x τ i) (fun τ => q.y τ i) ω
    (fun τ hτ => (hvel τ hτ i).1 ▸ q.dx τ hτ i)
    (fun τ hτ => (hvel τ hτ i).2 ▸ q.dy τ hτ i) h₁ ht

/-- The physical conserved quantities J = UL² and K = IU² satisfy
    0 ≤ J < K along a nonrigid constant-inertia trajectory. -/
theorem nonrigid_invariant_range [Nontrivial ι] (ho : IsOpen times) (hc : IsPreconnected times)
    {t : ℝ} (ht : t ∈ times) (hI : ∀ τ ∈ times, q.moment τ = q.moment t)
    (hn : ¬ q.IsRigidRotation) :
    0 ≤ q.potential t * q.angular t ^ 2 ∧
      q.potential t * q.angular t ^ 2 < q.moment t * q.potential t ^ 2 := by
  have hU := q.potential_positive ht
  have hb : q.angular t ^ 2 ≤ q.moment t * q.twiceKinetic t :=
    angular_bound _ _ _ _ (q.moment_positive ht)
  rw [q.virial_of_constant_inertia ho ht hI] at hb
  have hneq : q.angular t ^ 2 ≠ q.moment t * q.potential t :=
    fun heq => hn (q.rigid_of_angular_equality ho hc ht hI heq)
  have hstrict := mul_lt_mul_of_pos_left (lt_of_le_of_ne hb hneq) hU
  exact ⟨mul_nonneg hU.le (sq_nonneg _), by nlinarith only [hstrict]⟩

end NewtonianTrajectory

/-- The six distinct edges, in the order used by the Gram determinant. -/
def fourPairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

namespace NewtonianTrajectory

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)

/-- The six lengths, each counted once. -/
def fourDistance (t : ℝ) (e : Fin 6) : ℝ :=
  newtonDistance (q.x t) (q.y t) (fourPairs e).1 (fourPairs e).2

theorem fourDistance_pos {t : ℝ} (ht : t ∈ times) (e : Fin 6) :
    0 < q.fourDistance t e := by
  apply newtonDistance_pos
  apply q.distinct t ht
  fin_cases e <;> decide

private theorem sum_fourDistance (t : ℝ) (f : ℝ → ℝ) :
    (∑ e, f (q.fourDistance t e)) =
      f (newtonDistance (q.x t) (q.y t) 0 1) + f (newtonDistance (q.x t) (q.y t) 0 2) +
      f (newtonDistance (q.x t) (q.y t) 0 3) + f (newtonDistance (q.x t) (q.y t) 1 2) +
      f (newtonDistance (q.x t) (q.y t) 1 3) + f (newtonDistance (q.x t) (q.y t) 2 3) := by
  simp [Fin.sum_univ_succ, fourDistance, fourPairs, add_assoc]

theorem sum_fourDistance_sq (hc : q.IsCentered) {t : ℝ} (ht : t ∈ times) :
    (∑ e, (q.fourDistance t e) ^ 2) = 4 * q.moment t := by
  rw [q.sum_fourDistance t (· ^ 2)]
  simp only [newtonDistance_sq, moment, inertia, Fin.sum_univ_four]
  have hx := (hc t ht).1
  have hy := (hc t ht).2
  simp only [Fin.sum_univ_four] at hx hy
  exact centered_squared_distances (q.x t 0, q.y t 0) (q.x t 1, q.y t 1)
    (q.x t 2, q.y t 2) (q.x t 3, q.y t 3) hx hy

theorem sum_fourDistance_inv (t : ℝ) : (∑ e, (q.fourDistance t e)⁻¹) = q.potential t := by
  rw [q.sum_fourDistance t Inv.inv]
  unfold potential newtonPotential
  simp only [Fin.sum_univ_four, newtonDistance_self, inv_zero]
  have hcomm := newtonDistance_comm (q.x t) (q.y t)
  rw [hcomm 1 0, hcomm 2 0, hcomm 3 0, hcomm 2 1, hcomm 3 1, hcomm 3 2]
  ring

/-- For four centered bodies, the geometric bound K = IU² ≥ 54 holds
    at every collision-free time. -/
theorem four_body_invariant_bound
    (hc : q.IsCentered) {t : ℝ} (ht : t ∈ times) :
    54 ≤ q.moment t * q.potential t ^ 2 := by
  simpa only [q.sum_fourDistance_inv t] using
    physical_K_bound (q.fourDistance t) (q.moment t) (q.fourDistance_pos ht)
      (q.sum_fourDistance_sq hc ht)

end NewtonianTrajectory

/-- The equal-mass planar four-body Saari statement in unit-mass,
    unit-gravitational-constant, center-of-mass coordinates. -/
def PlanarFourBodySaari : Prop :=
  ∀ {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times),
    IsOpen times → IsPreconnected times → q.IsCentered →
      (∃ I : ℝ, ∀ t ∈ times, q.moment t = I) → q.IsRigidRotation

end
end SaariVerification
