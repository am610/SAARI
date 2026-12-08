import SaariVerification.CentralKiteForceEquation
import SaariVerification.PotentialMinimum
import SaariVerification.RectangleAtFixedInertia
import SaariVerification.Relabel

namespace SaariVerification

open scoped BigOperators

private theorem scaledAcceleration (r : ℝ) (hr : 0 < r) (x y z : Fin 4 → ℝ) (i : Fin 4) :
    newtonAcceleration (fun k => r * x k) (fun k => r * y k) (fun k => r * z k) i =
      newtonAcceleration x y z i / r ^ 2 := by
  rw [newtonAcceleration, newtonAcceleration, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [newtonDistance_coordinate_scale x y r hr.le, mul_pow]
  simp only [div_eq_mul_inv, mul_inv]
  have hh : r * (r ^ 3)⁻¹ = (r ^ 2)⁻¹ := by field_simp [hr.ne']; ring
  calc
    _ = (r * (r ^ 3)⁻¹) * ((z j - z i) * (newtonDistance x y i j ^ 3)⁻¹) := by ring
    _ = _ := by rw [hh]; ring

theorem newtonDistance_reflect_vertical (x y : Fin 4 → ℝ) (i j : Fin 4) :
    newtonDistance x (-y) i j = newtonDistance x y i j := by
  unfold newtonDistance
  congr 1
  unfold squaredDistance
  simp only [Pi.neg_apply]
  ring

theorem newtonAcceleration_reflect_vertical (x y v : Fin 4 → ℝ) (i : Fin 4) :
    newtonAcceleration x (-y) v i = newtonAcceleration x y v i := by
  simp only [newtonAcceleration, newtonDistance_reflect_vertical]

theorem newtonAcceleration_neg_direction (x y v : Fin 4 → ℝ) (i : Fin 4) :
    newtonAcceleration x y (-v) i = -newtonAcceleration x y v i := by
  simp only [newtonAcceleration, ← Finset.sum_neg_distrib, Pi.neg_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem centeredKite_abs_coordinates (z t : ℝ) :
    (centeredKiteCoordinates |z| t).1 = (centeredKiteCoordinates z t).1 ∧
      ((centeredKiteCoordinates |z| t).2 = (centeredKiteCoordinates z t).2 ∨
        (centeredKiteCoordinates |z| t).2 = -(centeredKiteCoordinates z t).2) := by
  refine ⟨rfl, ?_⟩
  rcases le_or_gt 0 z with hz | hz
  · left
    rw [abs_of_nonneg hz]
  · right
    rw [abs_of_neg hz]
    funext i
    fin_cases i <;>
      simp [centeredKiteCoordinates, Matrix.cons_val_two, Matrix.cons_val_three, neg_div]

/-- Squared distances of the kite after its inertia is normalized. -/
noncomputable def centeredKiteUnitProfile (z t : ℝ) (i j : Fin 4) : ℝ :=
  let p := centeredKiteCoordinates z t
  newtonDistance p.1 p.2 i j ^ 2 / inertia p.1 p.2

/-- A central reflected pair can be put into positive-separation kite
coordinates by rotation, a possible reflection, and positive scaling. -/
theorem central_unit_reflected_pair_coordinates (x y : Fin 4 → ℝ) (lam : ℝ)
    (hShape : (x, y) ∈ centeredUnitShapeSet (Fin 4))
    (hAx : ∀ i, newtonAcceleration x y x i = -lam * x i)
    (hAy : ∀ i, newtonAcceleration x y y i = -lam * y i)
    (h02 : newtonDistance x y 0 2 = newtonDistance x y 0 3)
    (h12 : newtonDistance x y 1 2 = newtonDistance x y 1 3) :
    ∃ c s r z t : ℝ, c ^ 2 + s ^ 2 = 1 ∧ 0 < r ∧ 0 < z ∧
      let p := centeredKiteCoordinates z t
      (fun i => c * x i + s * y i) = (fun i => r * p.1 i) ∧
      ((fun i => c * y i - s * x i) = (fun i => r * p.2 i) ∨
        (fun i => c * y i - s * x i) = (fun i => -(r * p.2 i))) ∧
      (∀ i, newtonAcceleration p.1 p.2 p.1 i = -(lam * r ^ 3) * p.1 i) ∧
      (∀ i, newtonAcceleration p.1 p.2 p.2 i = -(lam * r ^ 3) * p.2 i) := by
  obtain ⟨hx, hy, _, hDistinct⟩ := hShape
  obtain ⟨c, s, r, z, t, hcs, hr, hz, hxR, hyR⟩ :=
    centeredKite_coordinates_of_reflected_pair x y hx hy
      (hDistinct 0 1 (by decide)) (hDistinct 2 3 (by decide)) h02 h12
  let a := (centeredKiteCoordinates z t).1
  let b := (centeredKiteCoordinates z t).2
  have hxR' : (fun i => c * x i + s * y i) = (fun i => r * a i) := hxR
  have hyR' : (fun i => c * y i - s * x i) = (fun i => r * b i) := hyR
  have hAX (i : Fin 4) : newtonAcceleration a b a i = -(lam * r ^ 3) * a i := by
    have h := NewtonianTrajectory.rotate_acceleration c s hcs c s x y x y i
    rw [hxR', hyR', scaledAcceleration r hr, hAx, hAy] at h
    have hh : c * x i + s * y i = r * a i := congrFun hxR' i
    calc
      _ = (newtonAcceleration a b a i / r ^ 2) * r ^ 2 :=
        (div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')).symm
      _ = (-lam * (c * x i + s * y i)) * r ^ 2 := by congr 1; linear_combination h
      _ = _ := by rw [hh]; ring
  have hAY (i : Fin 4) : newtonAcceleration a b b i = -(lam * r ^ 3) * b i := by
    have h := NewtonianTrajectory.rotate_acceleration c s hcs (-s) c x y x y i
    simp only [neg_mul, ← sub_eq_neg_add] at h
    rw [hxR', hyR', scaledAcceleration r hr, hAx, hAy] at h
    have hh : c * y i - s * x i = r * b i := congrFun hyR' i
    calc
      _ = (newtonAcceleration a b b i / r ^ 2) * r ^ 2 :=
        (div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')).symm
      _ = (-lam * (c * y i - s * x i)) * r ^ 2 := by congr 1; linear_combination h
      _ = _ := by rw [hh]; ring
  let A := (centeredKiteCoordinates |z| t).1
  let B := (centeredKiteCoordinates |z| t).2
  obtain ⟨hA, hB⟩ : A = a ∧ (B = b ∨ B = -b) := centeredKite_abs_coordinates z t
  refine ⟨c, s, r, |z|, t, hcs, hr, abs_pos.mpr hz, ?_, ?_, ?_, ?_⟩
  · change (fun i => c * x i + s * y i) = (fun i => r * A i)
    rwa [hA]
  · change (fun i => c * y i - s * x i) = (fun i => r * B i) ∨
      (fun i => c * y i - s * x i) = (fun i => -(r * B i))
    rcases hB with hB | hB
    · left
      exact hB.symm ▸ hyR'
    · right
      rw [hB]
      simpa only [Pi.neg_apply, mul_neg, neg_neg] using hyR'
  · change ∀ i, newtonAcceleration A B A i = -(lam * r ^ 3) * A i
    rw [hA]
    rcases hB with hB | hB
    · rwa [hB]
    · simpa only [hB, newtonAcceleration_reflect_vertical] using hAX
  · change ∀ i, newtonAcceleration A B B i = -(lam * r ^ 3) * B i
    rw [hA]
    rcases hB with hB | hB
    · rwa [hB]
    · intro i
      rw [hB, newtonAcceleration_reflect_vertical, newtonAcceleration_neg_direction, Pi.neg_apply, hAY]
      ring

/-- A central unit-inertia shape with a reflected pair has the distance
profile of a solution of the two kite equations. -/
theorem central_unit_profile_of_reflected_pair (x y : Fin 4 → ℝ) (lam : ℝ)
    (hShape : (x, y) ∈ centeredUnitShapeSet (Fin 4))
    (hAx : ∀ i, newtonAcceleration x y x i = -lam * x i)
    (hAy : ∀ i, newtonAcceleration x y y i = -lam * y i)
    (h02 : newtonDistance x y 0 2 = newtonDistance x y 0 3)
    (h12 : newtonDistance x y 1 2 = newtonDistance x y 1 3) :
    ∃ z t : ℝ, 0 < z ∧ centralKiteEquation z t = 0 ∧ centralKiteEquation z (-t) = 0 ∧
      ∀ i j, newtonDistance x y i j ^ 2 = centeredKiteUnitProfile z t i j := by
  obtain ⟨c, s, r, z, t, hcs, hr, hz, hxR, hyR, hAX, hAY⟩ :=
    central_unit_reflected_pair_coordinates x y lam hShape hAx hAy h02 h12
  let A := (centeredKiteCoordinates z t).1
  let B := (centeredKiteCoordinates z t).2
  have hEq := centralKite_equations_of_centeredKite z t hz (lam * r ^ 3) hAX hAY
  refine ⟨z, t, hz, hEq.1, hEq.2, ?_⟩
  have hI : inertia x y = 1 := hShape.2.2.1
  have hRotInertia : inertia (fun i => c * x i + s * y i) (fun i => c * y i - s * x i) = 1 := by
    refine Eq.trans ?_ hI
    unfold inertia
    apply Finset.sum_congr rfl
    intro i _
    linear_combination (x i ^ 2 + y i ^ 2) * hcs
  have hRE : r ^ 2 * inertia A B = 1 := by
    rw [hxR] at hRotInertia
    rcases hyR with hyR | hyR
    · rw [hyR, inertia_coordinate_scale] at hRotInertia
      exact hRotInertia
    · rw [hyR, show (fun i => -(r * B i)) = (fun i => r * (-B) i) by
        funext i; simp only [Pi.neg_apply, mul_neg], inertia_coordinate_scale] at hRotInertia
      simpa only [inertia, Pi.neg_apply, neg_sq] using hRotInertia
  have hInv : r ^ 2 = 1 / inertia A B := (eq_div_iff (by
    intro h
    rw [h, mul_zero] at hRE
    norm_num at hRE)).mpr hRE
  have hDist (i j : Fin 4) : newtonDistance x y i j = r * newtonDistance A B i j := by
    have h := NewtonianTrajectory.rotate_distance c s hcs x y i j
    rw [hxR] at h
    rcases hyR with hyR | hyR
    · rw [hyR, newtonDistance_coordinate_scale A B r hr.le] at h
      exact h.symm
    · rw [hyR, show (fun i => -(r * B i)) = (fun i => r * (-B) i) by
        funext i; simp only [Pi.neg_apply, mul_neg],
        newtonDistance_coordinate_scale A (-B) r hr.le, newtonDistance_reflect_vertical] at h
      exact h.symm
  intro i j
  change newtonDistance x y i j ^ 2 = newtonDistance A B i j ^ 2 / inertia A B
  rw [hDist, mul_pow, hInv]
  ring

end SaariVerification
