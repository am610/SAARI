import SaariVerification.Newtonian

/-!
A fixed change of orthonormal coordinates preserves the Newtonian
equations and the moment of inertia.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- Regard a solution as a trajectory on a smaller time set. -/
def restrict {u : Set ℝ} (hu : u ⊆ times) : NewtonianTrajectory ι u where
  x := q.x
  y := q.y
  vx := q.vx
  vy := q.vy
  distinct t ht := q.distinct t (hu ht)
  dx t ht := q.dx t (hu ht)
  dy t ht := q.dy t (hu ht)
  dvx t ht := q.dvx t (hu ht)
  dvy t ht := q.dvy t (hu ht)

omit [Fintype ι] in
/-- A change of orthonormal coordinates preserves each pair distance. -/
theorem rotate_distance (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1)
    (x y : ι → ℝ) (i j : ι) :
    newtonDistance (fun k => c * x k + s * y k) (fun k => c * y k - s * x k) i j =
      newtonDistance x y i j := by
  unfold newtonDistance
  congr 1
  unfold squaredDistance
  dsimp only
  linear_combination ((x i - x j) ^ 2 + (y i - y j) ^ 2) * h

theorem rotate_acceleration (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1)
    (u v : ℝ) (x y a b : ι → ℝ) (i : ι) :
    newtonAcceleration (fun k => c * x k + s * y k) (fun k => c * y k - s * x k)
      (fun k => u * a k + v * b k) i =
      u * newtonAcceleration x y a i + v * newtonAcceleration x y b i := by
  simp only [newtonAcceleration, rotate_distance c s h, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Rotate the coordinate axes by the unit complex number `c + i s`. -/
def rotate (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : NewtonianTrajectory ι times where
  x t i := c * q.x t i + s * q.y t i
  y t i := c * q.y t i - s * q.x t i
  vx t i := c * q.vx t i + s * q.vy t i
  vy t i := c * q.vy t i - s * q.vx t i
  distinct t ht i j hij he := by
    have hd := newtonDistance_pos (q.x t) (q.y t) i j (q.distinct t ht i j hij)
    rw [← rotate_distance c s h] at hd
    unfold newtonDistance at hd
    rw [he] at hd
    simp [squaredDistance] at hd
  dx t ht i := ((q.dx t ht i).const_mul c).add ((q.dy t ht i).const_mul s)
  dy t ht i := ((q.dy t ht i).const_mul c).sub ((q.dx t ht i).const_mul s)
  dvx t ht i :=
    (((q.dvx t ht i).const_mul c).add ((q.dvy t ht i).const_mul s)).congr_deriv
      (rotate_acceleration c s h c s _ _ _ _ i).symm
  dvy t ht i :=
    (((q.dvy t ht i).const_mul c).sub ((q.dvx t ht i).const_mul s)).congr_deriv (by
      simpa [sub_eq_add_neg, neg_mul] using (rotate_acceleration c s h c (-s) _ _ _ _ i).symm)

theorem rotate_moment (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (t : ℝ) :
    (q.rotate c s h).moment t = q.moment t := by
  unfold moment inertia
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [rotate]
  linear_combination ((q.x t i) ^ 2 + (q.y t i) ^ 2) * h

theorem rotate_centered (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1)
    (hc : q.IsCentered) : (q.rotate c s h).IsCentered := by
  intro t ht
  rcases hc t ht with ⟨hx, hy⟩
  constructor <;>
    simp [rotate, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, hy]

end
end SaariVerification.NewtonianTrajectory
