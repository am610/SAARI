import Mathlib.Analysis.Calculus.LocalExtr.Basic
import SaariVerification.PotentialMinimum

namespace SaariVerification

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

theorem sum_newtonAcceleration_zero (x y z : ι → ℝ) :
    ∑ i, newtonAcceleration x y z i = 0 := by
  let f (i j : ι) := (z j - z i) / newtonDistance x y i j ^ 3
  have hSym : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  have hOpp (i j : ι) : f i j + f j i = 0 := by
    dsimp only [f]
    rw [newtonDistance_comm x y j i, ← add_div]
    rw [show z j - z i + (z i - z j) = 0 by ring, zero_div]
  change (∑ i, ∑ j, f i j) = 0
  have h := calc
    2 * (∑ i, ∑ j, f i j) = (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) := by rw [hSym, two_mul]
    _ = 0 := by rw [← Finset.sum_add_distrib]; simp only [← Finset.sum_add_distrib, hOpp, Finset.sum_const_zero]
  linarith only [h]

set_option maxHeartbeats 400000 in
/-- A normalized variation along the tangential Newtonian force has
potential derivative equal to the squared size of that force. -/
private theorem centeredUnit_forceVariation_data (x y : ι → ℝ) (hs : (x, y) ∈ centeredUnitShapeSet ι) :
    ∃ X Y : ℝ → ι → ℝ, X 0 = x ∧ Y 0 = y ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (X t, Y t) ∈ centeredUnitShapeSet ι) ∧
      (∀ i, DifferentiableAt ℝ (fun t => X t i) 0) ∧ (∀ i, DifferentiableAt ℝ (fun t => Y t i) 0) ∧
      HasDerivAt (fun t => newtonPotential (X t) (Y t))
        (speedSquared (fun i => newtonAcceleration x y x i + newtonPotential x y * x i)
          (fun i => newtonAcceleration x y y i + newtonPotential x y * y i)) 0 ∧
      Continuous (fun t => (X t, Y t)) ∧
      (∀ t, (∑ i, X t i) = 0 ∧ (∑ i, Y t i) = 0 ∧ inertia (X t) (Y t) = 1) := by
  obtain ⟨hx, hy, hI, hDistinct⟩ := hs
  dsimp only at hx hy hI hDistinct
  let U := newtonPotential x y
  let u (i : ι) := newtonAcceleration x y x i + U * x i
  let v (i : ι) := newtonAcceleration x y y i + U * y i
  let K := speedSquared u v
  have hK₀ : 0 ≤ K := by unfold K speedSquared; positivity
  have hu : ∑ i, u i = 0 := by simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, hx,
    sum_newtonAcceleration_zero, mul_zero, add_zero]
  have hv : ∑ i, v i = 0 := by simp only [v, Finset.sum_add_distrib, ← Finset.mul_sum, hy,
    sum_newtonAcceleration_zero, mul_zero, add_zero]
  have hR : (∑ i, (x i * u i + y i * v i)) = 0 := by
    have he : (∑ i, (x i * u i + y i * v i)) =
        (∑ i, (x i * newtonAcceleration x y x i + y i * newtonAcceleration x y y i)) + U * inertia x y := by
      rw [inertia, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [u, v]
      ring
    rw [he, newton_virial_force, hI, mul_one, show newtonPotential x y = U from rfl, neg_add_cancel]
  let ρ (t : ℝ) := Real.sqrt (1 + t ^ 2 * K)
  let X (t : ℝ) (i : ι) := (x i + t * u i) / ρ t
  let Y (t : ℝ) (i : ι) := (y i + t * v i) / ρ t
  have hρ (t : ℝ) : 0 < ρ t := Real.sqrt_pos.mpr (by positivity)
  have hρ₀ : ρ 0 = 1 := by simp [ρ]
  have hX₀ (i : ι) : X 0 i = x i := by simp [X, hρ₀]
  have hY₀ (i : ι) : Y 0 i = y i := by simp [Y, hρ₀]
  have hρ' : HasDerivAt ρ 0 0 := by
    have h : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * K) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const K).const_add 1
    simpa [ρ] using h.sqrt (by norm_num : (1 + (0 : ℝ) ^ 2 * K) ≠ 0)
  have hX' (i : ι) : HasDerivAt (fun t => X t i) (u i) 0 := by
    simpa [X, hρ₀] using (((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (x i)).div hρ' (hρ 0).ne'
  have hY' (i : ι) : HasDerivAt (fun t => Y t i) (v i) 0 := by
    simpa [Y, hρ₀] using (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (y i)).div hρ' (hρ 0).ne'
  have hXcenter (t : ℝ) : ∑ i, X t i = 0 := by
    simp only [X, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hu, mul_zero, add_zero, zero_div]
  have hYcenter (t : ℝ) : ∑ i, Y t i = 0 := by
    simp only [Y, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hy, hv, mul_zero, add_zero, zero_div]
  have hUnit (t : ℝ) : inertia (X t) (Y t) = 1 := by
    have he : inertia (fun i => x i + t * u i) (fun i => y i + t * v i) =
        inertia x y + 2 * t * (∑ i, (x i * u i + y i * v i)) + t ^ 2 * K := by
      simp only [inertia, K, speedSquared, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hI, hR, mul_zero, add_zero] at he
    change (∑ i, (((x i + t * u i) / ρ t) ^ 2 + ((y i + t * v i) / ρ t) ^ 2)) = 1
    simp only [div_pow, ← add_div, ← Finset.sum_div]
    change inertia (fun i => x i + t * u i) (fun i => y i + t * v i) / ρ t ^ 2 = 1
    rw [he, show ρ t ^ 2 = 1 + t ^ 2 * K from Real.sq_sqrt (by positivity), div_self (by positivity)]
  have hDistinct₀ (i j : ι) (hij : i ≠ j) : (X 0 i, Y 0 i) ≠ (X 0 j, Y 0 j) := by
    simpa only [hX₀, hY₀] using hDistinct i j hij
  have hLocal (i j : ι) : ∀ᶠ t in 𝓝 (0 : ℝ), i ≠ j → (X t i, Y t i) ≠ (X t j, Y t j) := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · exact ((ContinuousAt.ne_iff_eventually_ne ((hX' i).continuousAt.prodMk (hY' i).continuousAt)
        ((hX' j).continuousAt.prodMk (hY' j).continuousAt)).mp (hDistinct₀ i j hij)).mono fun _ he _ => he
  have hShape : ∀ᶠ t in 𝓝 (0 : ℝ), (X t, Y t) ∈ centeredUnitShapeSet ι := by
    have he := eventually_all.mpr fun i => eventually_all.mpr fun j => hLocal i j
    filter_upwards [he] with t h
    exact ⟨hXcenter t, hYcenter t, hUnit t, h⟩
  have hDerivative := hasDerivAt_newtonPotential_along X Y u v 0 hDistinct₀ hX' hY'
  rw [show X 0 = x from funext hX₀, show Y 0 = y from funext hY₀] at hDerivative
  have hPair : (∑ i, (u i * newtonAcceleration x y x i + v i * newtonAcceleration x y y i)) = K := by
    calc
      _ = K - U * (∑ i, (x i * u i + y i * v i)) := by
        simp only [K, speedSquared, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [u, v]
        ring
      _ = K := by rw [hR, mul_zero, sub_zero]
  rw [hPair] at hDerivative
  have hρc : Continuous ρ := by unfold ρ; fun_prop
  have hXc (i : ι) : Continuous (fun t => X t i) :=
    (continuous_const.add (continuous_id.mul continuous_const)).div hρc (fun t => (hρ t).ne')
  have hYc (i : ι) : Continuous (fun t => Y t i) :=
    (continuous_const.add (continuous_id.mul continuous_const)).div hρc (fun t => (hρ t).ne')
  exact ⟨X, Y, funext hX₀, funext hY₀, hShape, fun i => (hX' i).differentiableAt,
    fun i => (hY' i).differentiableAt, hDerivative, (continuous_pi hXc).prodMk (continuous_pi hYc),
    fun t => ⟨hXcenter t, hYcenter t, hUnit t⟩⟩

theorem centeredUnit_forceVariation_differentiable (x y : ι → ℝ) (hs : (x, y) ∈ centeredUnitShapeSet ι) :
    ∃ X Y : ℝ → ι → ℝ, X 0 = x ∧ Y 0 = y ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (X t, Y t) ∈ centeredUnitShapeSet ι) ∧
      (∀ i, DifferentiableAt ℝ (fun t => X t i) 0) ∧ (∀ i, DifferentiableAt ℝ (fun t => Y t i) 0) ∧
      HasDerivAt (fun t => newtonPotential (X t) (Y t))
        (speedSquared (fun i => newtonAcceleration x y x i + newtonPotential x y * x i)
          (fun i => newtonAcceleration x y y i + newtonPotential x y * y i)) 0 := by
  obtain ⟨X, Y, hX, hY, hShape, hDX, hDY, hDeriv, _, _⟩ := centeredUnit_forceVariation_data x y hs
  exact ⟨X, Y, hX, hY, hShape, hDX, hDY, hDeriv⟩

theorem centeredUnit_forceVariation (x y : ι → ℝ) (hs : (x, y) ∈ centeredUnitShapeSet ι) :
    ∃ X Y : ℝ → ι → ℝ, X 0 = x ∧ Y 0 = y ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (X t, Y t) ∈ centeredUnitShapeSet ι) ∧
      HasDerivAt (fun t => newtonPotential (X t) (Y t))
        (speedSquared (fun i => newtonAcceleration x y x i + newtonPotential x y * x i)
          (fun i => newtonAcceleration x y y i + newtonPotential x y * y i)) 0 := by
  obtain ⟨X, Y, hX, hY, hShape, _, _, hDerivative⟩ := centeredUnit_forceVariation_differentiable x y hs
  exact ⟨X, Y, hX, hY, hShape, hDerivative⟩

private theorem radial_of_zero_forceResidual (x y : ι → ℝ)
    (hZero : speedSquared (fun i => newtonAcceleration x y x i + newtonPotential x y * x i)
      (fun i => newtonAcceleration x y y i + newtonPotential x y * y i) = 0) :
    (∀ i, newtonAcceleration x y x i = -newtonPotential x y * x i) ∧
      (∀ i, newtonAcceleration x y y i = -newtonPotential x y * y i) := by
  let U := newtonPotential x y
  let u (i : ι) := newtonAcceleration x y x i + U * x i
  let v (i : ι) := newtonAcceleration x y y i + U * y i
  let K := speedSquared u v
  change K = 0 at hZero
  have hEach (i : ι) : u i ^ 2 + v i ^ 2 = 0 := by
    have hLe : u i ^ 2 + v i ^ 2 ≤ K := by
      change u i ^ 2 + v i ^ 2 ≤ ∑ j, (u j ^ 2 + v j ^ 2)
      exact Finset.single_le_sum (f := fun j => u j ^ 2 + v j ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
    rw [hZero] at hLe
    exact le_antisymm hLe (by positivity)
  constructor <;> intro i
  · have hSq : u i ^ 2 = 0 := by linarith only [hEach i, sq_nonneg (v i), sq_nonneg (u i)]
    have hi : u i = 0 := pow_eq_zero hSq
    dsimp only [u] at hi
    linear_combination hi
  · have hSq : v i ^ 2 = 0 := by linarith only [hEach i, sq_nonneg (u i), sq_nonneg (v i)]
    have hi : v i = 0 := pow_eq_zero hSq
    dsimp only [v] at hi
    linear_combination hi

/-- At a minimum of the unit-inertia potential, the Newtonian force
is purely radial. Thus a minimizing configuration is central. -/
theorem centeredUnit_minimum_isCentral (x y : ι → ℝ) (hs : (x, y) ∈ centeredUnitShapeSet ι)
    (hMin : IsMinOn (fun p : (ι → ℝ) × (ι → ℝ) => newtonPotential p.1 p.2) (centeredUnitShapeSet ι) (x, y)) :
    (∀ i, newtonAcceleration x y x i = -newtonPotential x y * x i) ∧
      (∀ i, newtonAcceleration x y y i = -newtonPotential x y * y i) := by
  obtain ⟨X, Y, hX, hY, hShape, hDerivative⟩ := centeredUnit_forceVariation x y hs
  have hm : IsLocalMin (fun t => newtonPotential (X t) (Y t)) 0 := by
    filter_upwards [hShape] with t h
    have hValue : newtonPotential x y ≤ newtonPotential (X t) (Y t) := @hMin (X t, Y t) h
    simpa only [hX, hY] using hValue
  exact radial_of_zero_forceResidual x y (hm.hasDerivAt_eq_zero hDerivative)

/-- Every noncentral unit-inertia shape admits a collision-free
variation on which the potential has positive derivative. -/
theorem centeredUnit_noncentral_potential_regular_differentiable (x y : ι → ℝ) (hs : (x, y) ∈ centeredUnitShapeSet ι)
    (hn : ¬((∀ i, newtonAcceleration x y x i = -newtonPotential x y * x i) ∧
      (∀ i, newtonAcceleration x y y i = -newtonPotential x y * y i))) :
    ∃ X Y : ℝ → ι → ℝ, X 0 = x ∧ Y 0 = y ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (X t, Y t) ∈ centeredUnitShapeSet ι) ∧
      (∀ i, DifferentiableAt ℝ (fun t => X t i) 0) ∧ (∀ i, DifferentiableAt ℝ (fun t => Y t i) 0) ∧
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => newtonPotential (X t) (Y t)) d 0 := by
  obtain ⟨X, Y, hX, hY, hShape, hDX, hDY, hDerivative⟩ := centeredUnit_forceVariation_differentiable x y hs
  let d := speedSquared (fun i => newtonAcceleration x y x i + newtonPotential x y * x i)
    (fun i => newtonAcceleration x y y i + newtonPotential x y * y i)
  have hd₀ : 0 ≤ d := by unfold d speedSquared; positivity
  have hd : d ≠ 0 := fun he => hn (radial_of_zero_forceResidual x y he)
  exact ⟨X, Y, hX, hY, hShape, hDX, hDY, d, lt_of_le_of_ne hd₀ hd.symm, hDerivative⟩

theorem centeredUnit_noncentral_potential_regular (x y : ι → ℝ) (hs : (x, y) ∈ centeredUnitShapeSet ι)
    (hn : ¬((∀ i, newtonAcceleration x y x i = -newtonPotential x y * x i) ∧
      (∀ i, newtonAcceleration x y y i = -newtonPotential x y * y i))) :
    ∃ X Y : ℝ → ι → ℝ, X 0 = x ∧ Y 0 = y ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (X t, Y t) ∈ centeredUnitShapeSet ι) ∧
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => newtonPotential (X t) (Y t)) d 0 := by
  obtain ⟨X, Y, hX, hY, hShape, _, _, hDerivative⟩ := centeredUnit_noncentral_potential_regular_differentiable x y hs hn
  exact ⟨X, Y, hX, hY, hShape, hDerivative⟩

/-- A noncentral unit-inertia shape admits a continuous normalized force
variation with positive potential derivative at its initial point. -/
theorem centeredUnit_noncentral_potential_regular_continuous (x y : ι → ℝ)
    (hs : (x, y) ∈ centeredUnitShapeSet ι)
    (hn : ¬((∀ i, newtonAcceleration x y x i = -newtonPotential x y * x i) ∧
      (∀ i, newtonAcceleration x y y i = -newtonPotential x y * y i))) :
    ∃ X Y : ℝ → ι → ℝ, X 0 = x ∧ Y 0 = y ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (X t, Y t) ∈ centeredUnitShapeSet ι) ∧
      Continuous (fun t => (X t, Y t)) ∧
      (∀ t, (∑ i, X t i) = 0 ∧ (∑ i, Y t i) = 0 ∧ inertia (X t) (Y t) = 1) ∧
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t => newtonPotential (X t) (Y t)) d 0 := by
  obtain ⟨X, Y, hX, hY, hShape, _, _, hDerivative, hContinuous, hUnit⟩ :=
    centeredUnit_forceVariation_data x y hs
  let d := speedSquared (fun i => newtonAcceleration x y x i + newtonPotential x y * x i)
    (fun i => newtonAcceleration x y y i + newtonPotential x y * y i)
  have hd₀ : 0 ≤ d := by unfold d speedSquared; positivity
  have hd : d ≠ 0 := fun he => hn (radial_of_zero_forceResidual x y he)
  exact ⟨X, Y, hX, hY, hShape, hContinuous, hUnit, d, lt_of_le_of_ne hd₀ hd.symm, hDerivative⟩

end SaariVerification
