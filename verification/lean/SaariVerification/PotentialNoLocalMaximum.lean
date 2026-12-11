import SaariVerification.UnitShapeInverseDistanceSecondVariation
import SaariVerification.SquarePotentialMinimum
import SaariVerification.Collinear
import Mathlib.Algebra.Order.Chebyshev

namespace SaariVerification

open Set Filter Topology
open scoped BigOperators

private theorem secondDerivative_nonpositive_at_localMax (f : ℝ → ℝ) (c : ℝ)
    (hMax : IsLocalMax f 0) (hDiff : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t)
    (hD : HasDerivAt (deriv f) c 0) : c ≤ 0 := by
  by_contra! hc
  have hZero : deriv f 0 = 0 := hMax.deriv_eq_zero
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < deriv f t := by
    have hSlope := hD.tendsto_slope_zero_right.eventually (lt_mem_nhds hc)
    filter_upwards [hSlope, self_mem_nhdsWithin] with t hS ht
    have ht' : 0 < t := ht
    have h' : 0 < t⁻¹ * deriv f t := by simpa only [zero_add, hZero, sub_zero, smul_eq_mul] using hS
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht')).mp h'
  have hNear : {t | 0 < deriv f t ∧ DifferentiableAt ℝ f t ∧ f t ≤ f 0} ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [hPos, hDiff.filter_mono nhdsWithin_le_nhds, hMax.filter_mono nhdsWithin_le_nhds] with t h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨ε, hε, hMem⟩ := Metric.mem_nhdsWithin_iff.mp hNear
  let b := ε / 2
  have hb : 0 < b := by dsimp only [b]; linarith
  have hbε : b < ε := by dsimp only [b]; linarith
  have hAt (t : ℝ) (ht : 0 < t) (htb : t ≤ b) : 0 < deriv f t ∧ DifferentiableAt ℝ f t ∧ f t ≤ f 0 := by
    apply hMem
    refine ⟨?_, ht⟩
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.le] using htb.trans_lt hbε
  have hCont : ContinuousOn f (Icc 0 b) := by
    intro t ht
    rcases lt_or_eq_of_le ht.1 with h | rfl
    · exact (hAt t h ht.2).2.1.continuousAt.continuousWithinAt
    · exact hDiff.self_of_nhds.continuousAt.continuousWithinAt
  have hDeriv : DifferentiableOn ℝ f (Ioo 0 b) := fun t ht =>
    (hAt t ht.1 ht.2.le).2.1.differentiableWithinAt
  obtain ⟨t, ht, htSlope⟩ := exists_deriv_eq_slope f hb hCont hDeriv
  rw [sub_zero] at htSlope
  have hNonpos : deriv f t ≤ 0 := htSlope ▸ div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hAt b hb le_rfl).2.2) hb.le
  exact (not_le_of_gt (hAt t ht.1 ht.2.le).1) hNonpos

def edgeDifference (x : Fin 4 → ℝ) (i : Fin 6) : ℝ :=
  x (fourPairs i).1 - x (fourPairs i).2

private theorem edgeDifference_sq_pos (x y : Fin 4 → ℝ)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j)) (i : Fin 6) :
    0 < edgeDifference x i ^ 2 + edgeDifference y i ^ 2 := by
  have hPair : (fourPairs i).1 ≠ (fourPairs i).2 := by fin_cases i <;> decide
  exact Real.sqrt_pos.mp (newtonDistance_pos _ _ _ _ (hDistinct _ _ hPair))

private theorem unitShape_secondVariation_nonpos_of_localMax (x y u v : Fin 4 → ℝ) (c : ℝ)
    (hs : (x, y) ∈ centeredUnitShapeSet (Fin 4))
    (hMax : IsLocalMaxOn (fun p => c * newtonPotential p.1 p.2) (centeredUnitShapeSet (Fin 4)) (x, y))
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) (hTang : ∑ i, (x i * u i + y i * v i) = 0) :
    c * (∑ i, inverseEdgeSecondVariation (edgeDifference x i) (edgeDifference y i)
      (edgeDifference u i) (edgeDifference v i) (speedSquared u v)) ≤ 0 := by
  obtain ⟨hx, hy, hI, hDistinct⟩ := hs
  let k := speedSquared u v
  have hk : 0 ≤ k := by unfold k speedSquared; positivity
  let s (t : ℝ) := (Real.sqrt (1 + k * t ^ 2))⁻¹
  let X (t : ℝ) (i : Fin 4) := s t * (x i + t * u i)
  let Y (t : ℝ) (i : Fin 4) := s t * (y i + t * v i)
  let F (i : Fin 6) := unitShapeInverseEdge (edgeDifference x i) (edgeDifference y i)
    (edgeDifference u i) (edgeDifference v i) k
  let f (t : ℝ) := newtonPotential (X t) (Y t)
  have hS (t : ℝ) : 0 < s t := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hSc : Continuous s := by
    have h : Continuous (fun t : ℝ => Real.sqrt (1 + k * t ^ 2)) := by fun_prop
    exact h.inv₀ (fun t => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hCX (j : Fin 4) : Continuous (fun t => X t j) := by dsimp only [X]; fun_prop
  have hCY (j : Fin 4) : Continuous (fun t => Y t j) := by dsimp only [Y]; fun_prop
  have hX₀ : X 0 = x := by funext j; simp [X, s]
  have hY₀ : Y 0 = y := by funext j; simp [Y, s]
  have hCollision (i j : Fin 4) : ∀ᶠ t : ℝ in 𝓝 0, i ≠ j → (X t i, Y t i) ≠ (X t j, Y t j) := by
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ h => (h hij).elim)
    · have h0 : (X 0 i, Y 0 i) ≠ (X 0 j, Y 0 j) := by rw [hX₀, hY₀]; exact hDistinct i j hij
      exact ((ContinuousAt.ne_iff_eventually_ne ((hCX i).continuousAt.prodMk (hCY i).continuousAt)
        ((hCX j).continuousAt.prodMk (hCY j).continuousAt)).mp h0).mono fun _ h _ => h
  have hShape : ∀ᶠ t : ℝ in 𝓝 0, (X t, Y t) ∈ centeredUnitShapeSet (Fin 4) := by
    filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hCollision i))] with t ht
    refine ⟨?_, ?_, ?_, ht⟩
    · change (∑ i, X t i) = 0
      simp only [X, ← Finset.mul_sum, Finset.sum_add_distrib, hx, hu, mul_zero, add_zero]
    · change (∑ i, Y t i) = 0
      simp only [Y, ← Finset.mul_sum, Finset.sum_add_distrib, hy, hv, mul_zero, add_zero]
    · have he : inertia (fun j => x j + t * u j) (fun j => y j + t * v j) =
          inertia x y + 2 * t * (∑ j, (x j * u j + y j * v j)) + t ^ 2 * k := by
        simp only [inertia, k, speedSquared, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      change inertia (X t) (Y t) = 1
      dsimp only [X, Y]
      rw [inertia_coordinate_scale, he, hI, hTang, mul_zero, add_zero]
      rw [show (s t) ^ 2 = (1 + k * t ^ 2)⁻¹ by dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by positivity)]]
      rw [mul_comm (t ^ 2) k, inv_mul_cancel₀ (by positivity)]
  have hCont : Continuous (fun t => (X t, Y t)) :=
    (continuous_pi hCX).prodMk (continuous_pi hCY)
  have hT : Tendsto (fun t => (X t, Y t)) (𝓝 0) (𝓝[centeredUnitShapeSet (Fin 4)] (x, y)) := by
    rw [nhdsWithin]
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr hShape⟩
    have he : Tendsto (fun t => (X t, Y t)) (𝓝 0) (𝓝 (X 0, Y 0)) := hCont.continuousAt
    rwa [hX₀, hY₀] at he
  have hLocal : IsLocalMax (fun t => c * f t) 0 := by
    have hm := hT.eventually hMax
    change ∀ᶠ t in 𝓝 0, c * f t ≤ c * f 0
    have hF₀ : f 0 = newtonPotential x y := by dsimp only [f]; rw [hX₀, hY₀]
    rw [hF₀]
    exact hm
  have hF : f = fun t => ∑ i, F i t := by
    funext t
    change newtonPotential (X t) (Y t) = _
    rw [← fourShapeDistance_inv]
    apply Finset.sum_congr rfl
    intro i _
    let a := (fourPairs i).1
    let b := (fourPairs i).2
    have he : newtonDistance (fun j => x j + t * u j) (fun j => y j + t * v j) a b =
        Real.sqrt ((edgeDifference x i + t * edgeDifference u i) ^ 2 +
          (edgeDifference y i + t * edgeDifference v i) ^ 2) := by
      unfold newtonDistance
      congr 1
      dsimp only [squaredDistance, edgeDifference, a, b]
      ring
    change (newtonDistance (fun j => s t * (x j + t * u j)) (fun j => s t * (y j + t * v j)) a b)⁻¹ = _
    rw [newtonDistance_coordinate_scale _ _ _ (hS t).le, he]
    simp only [F, unitShapeInverseEdge, s, mul_inv, inv_inv, div_eq_mul_inv]
    rfl
  have hDeriv : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, DifferentiableAt ℝ (F i) t :=
    eventually_all.mpr fun i => unitShapeInverseEdge_eventually_differentiableAt _ _ _ _ _ hk
      (edgeDifference_sq_pos x y hDistinct i)
  refine secondDerivative_nonpositive_at_localMax (fun t => c * f t) _ hLocal ?_ ?_
  · filter_upwards [hDeriv] with t ht
    rw [hF]
    exact (DifferentiableAt.sum (fun i _ => ht i)).const_mul c
  · have hDiff : deriv (fun t => c * f t) =ᶠ[𝓝 0] fun t => c * ∑ i, deriv (F i) t := by
      filter_upwards [hDeriv] with t ht
      rw [deriv_const_mul_field, hF, deriv_sum (fun i _ => ht i)]
    exact ((HasDerivAt.sum (fun i _ => unitShapeInverseEdge_secondDerivative _ _ _ _ _ hk
      (edgeDifference_sq_pos x y hDistinct i))).const_mul c).congr_of_eventuallyEq hDiff

/-- The second variation along a centered tangent is nonnegative at
a local minimum of the unit-inertia potential. -/
theorem unitShape_potential_secondVariation_nonneg (x y u v : Fin 4 → ℝ)
    (hs : (x, y) ∈ centeredUnitShapeSet (Fin 4))
    (hMin : IsLocalMinOn (fun p => newtonPotential p.1 p.2) (centeredUnitShapeSet (Fin 4)) (x, y))
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) (hTang : ∑ i, (x i * u i + y i * v i) = 0) :
    0 ≤ ∑ i, inverseEdgeSecondVariation (edgeDifference x i) (edgeDifference y i)
      (edgeDifference u i) (edgeDifference v i) (speedSquared u v) := by
  have hMax : IsLocalMaxOn (fun p => (-1 : ℝ) * newtonPotential p.1 p.2)
      (centeredUnitShapeSet (Fin 4)) (x, y) := by simpa only [neg_one_mul] using hMin.neg
  simpa only [neg_one_mul, neg_nonpos] using
    unitShape_secondVariation_nonpos_of_localMax x y u v (-1) hs hMax hu hv hTang

/-- The four-body potential has no local maximum among centered
collision-free planar shapes of unit inertia. -/
theorem centeredUnit_potential_no_localMax (x y : Fin 4 → ℝ) (hs : (x, y) ∈ centeredUnitShapeSet (Fin 4)) :
    ¬IsLocalMaxOn (fun p => newtonPotential p.1 p.2) (centeredUnitShapeSet (Fin 4)) (x, y) := by
  intro hMax
  let u : Fin 4 → ℝ := ![x 1 - x 2, x 2 - x 0, x 0 - x 1, 0]
  let v : Fin 4 → ℝ := ![y 2 - y 1, y 0 - y 2, y 1 - y 0, 0]
  let v' : Fin 4 → ℝ := fun i => -v i
  have hu : ∑ i, u i = 0 := by simp [u, Fin.sum_univ_four]
  have hv : ∑ i, v i = 0 := by simp [v, Fin.sum_univ_four]
  have hv' : ∑ i, v' i = 0 := by simp only [v', Finset.sum_neg_distrib, hv, neg_zero]
  have hT : ∑ i, (x i * u i + y i * v i) = 0 := by simp [u, v, Fin.sum_univ_four]; ring
  have hT' : ∑ i, (x i * v' i + y i * u i) = 0 := by simp [u, v, v', Fin.sum_univ_four]; ring
  have hK : 0 < speedSquared u v := by
    have hb : 0 < u 0 ^ 2 + v 0 ^ 2 := by
      have h := Real.sqrt_pos.mp (newtonDistance_pos x y 1 2 (hs.2.2.2 1 2 (by decide)))
      change 0 < (x 1 - x 2) ^ 2 + (y 1 - y 2) ^ 2 at h
      change 0 < (x 1 - x 2) ^ 2 + (y 2 - y 1) ^ 2
      nlinarith only [h]
    change 0 < ∑ i : Fin 4, (u i ^ 2 + v i ^ 2)
    exact hb.trans_le (Finset.single_le_sum (f := fun i : Fin 4 => u i ^ 2 + v i ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ 0))
  have hK' : speedSquared v' u = speedSquared u v := by simp only [speedSquared, v', neg_sq, add_comm]
  have hDiff (i : Fin 6) : edgeDifference v' i = -edgeDifference v i := by
    dsimp only [edgeDifference, v']
    ring
  have hMax' : IsLocalMaxOn (fun p => 1 * newtonPotential p.1 p.2) (centeredUnitShapeSet (Fin 4)) (x, y) := by
    simpa only [one_mul] using hMax
  have hFirst := unitShape_secondVariation_nonpos_of_localMax x y u v 1 hs hMax' hu hv hT
  have hOther := unitShape_secondVariation_nonpos_of_localMax x y v' u 1 hs hMax' hv' hu hT'
  simp only [one_mul] at hFirst
  simp only [one_mul, hK', hDiff] at hOther
  have hTotal := add_nonpos hFirst hOther
  rw [← Finset.sum_add_distrib] at hTotal
  have hPos : 0 < (∑ i : Fin 6, (inverseEdgeSecondVariation (edgeDifference x i) (edgeDifference y i)
      (edgeDifference u i) (edgeDifference v i) (speedSquared u v) +
      inverseEdgeSecondVariation (edgeDifference x i) (edgeDifference y i)
        (-edgeDifference v i) (edgeDifference u i) (speedSquared u v))) := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    rw [inverseEdgeSecondVariation_add_quarterTurn _ _ _ _ _ (edgeDifference_sq_pos x y hs.2.2.2 i)]
    have hr := Real.sqrt_pos.mpr (edgeDifference_sq_pos x y hs.2.2.2 i)
    dsimp only
    positivity
  exact (not_le_of_gt hPos) hTotal

/-- For a collinear unit-inertia shape, the total second variation of the
potential on three centered orthonormal transverse directions is negative. -/
theorem centeredUnit_horizontal_potential_no_localMin (x : Fin 4 → ℝ)
    (hs : (x, 0) ∈ centeredUnitShapeSet (Fin 4)) :
    ¬IsLocalMinOn (fun p => newtonPotential p.1 p.2) (centeredUnitShapeSet (Fin 4)) (x, 0) := by
  intro hMin
  let w₀ : Fin 3 → Fin 4 → ℚ := ![![1 / 2, 1 / 2, -1 / 2, -1 / 2],
    ![1 / 2, -1 / 2, 1 / 2, -1 / 2], ![1 / 2, -1 / 2, -1 / 2, 1 / 2]]
  let w (i : Fin 3) (j : Fin 4) := (w₀ i j : ℝ)
  let d (i : Fin 6) := fourShapeDistance x 0 i
  have hw (j : Fin 3) : ∑ i, w j i = 0 := by
    have h : ∀ j, ∑ i, w₀ j i = 0 := by decide +kernel
    unfold w
    exact_mod_cast h j
  have hwNorm (j : Fin 3) : speedSquared 0 (w j) = 1 := by
    have h : ∀ j, ∑ i, (w₀ j i) ^ 2 = 1 := by decide +kernel
    simp only [speedSquared, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, w]
    exact_mod_cast h j
  have hwEdges (i : Fin 6) : (∑ j : Fin 3, edgeDifference (w j) i ^ 2) = 2 := by
    have h : ∀ i : Fin 6, (∑ j, (w₀ j (fourPairs i).1 - w₀ j (fourPairs i).2) ^ 2) = 2 := by decide +kernel
    unfold edgeDifference w
    exact_mod_cast h i
  let V (i : Fin 6) (j : Fin 3) := inverseEdgeSecondVariation (edgeDifference x i) (edgeDifference 0 i)
    (edgeDifference 0 i) (edgeDifference (w j) i) (speedSquared 0 (w j))
  have hMax : IsLocalMaxOn (fun p => (-1 : ℝ) * newtonPotential p.1 p.2)
      (centeredUnitShapeSet (Fin 4)) (x, 0) := by simpa only [neg_one_mul] using hMin.neg
  have hNonneg (j : Fin 3) : 0 ≤ ∑ i, V i j := by
    have h := unitShape_secondVariation_nonpos_of_localMax x 0 0 (w j) (-1) hs hMax (by simp) (hw j) (by simp)
    change (-1 : ℝ) * (∑ i, V i j) ≤ 0 at h
    simpa only [neg_one_mul, neg_nonpos] using h
  have hV (i : Fin 6) (j : Fin 3) : V i j = (d i)⁻¹ - edgeDifference (w j) i ^ 2 / d i ^ 3 := by
    simp [V, hwNorm, inverseEdgeSecondVariation, d, edgeDifference, fourShapeDistance,
      newtonDistance, squaredDistance, one_div]
  have hSum (i : Fin 6) : (∑ j, V i j) = 3 * (d i)⁻¹ - 2 * (d i ^ 3)⁻¹ := by
    simp only [hV, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, div_eq_mul_inv, ← Finset.sum_mul, hwEdges]
  have hU : (∑ i, (d i)⁻¹) = newtonPotential x 0 := fourShapeDistance_inv x 0
  have hTotal : 0 ≤ 3 * newtonPotential x 0 - 2 * ∑ i, (d i ^ 3)⁻¹ := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hNonneg j)
    rw [Finset.sum_comm] at h
    simpa only [hSum, Finset.sum_sub_distrib, ← Finset.mul_sum, hU] using h
  have hd (i : Fin 6) : 0 < d i := by
    have he : (fourPairs i).1 ≠ (fourPairs i).2 := by fin_cases i <;> decide
    exact newtonDistance_pos _ _ _ _ (hs.2.2.2 _ _ he)
  have hJ := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun i : Fin 6 => (d i)⁻¹)
    (fun i _ => (inv_pos.mpr (hd i)).le) 2
  norm_num only [hU, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Nat.reduceAdd, inv_pow, OfNat.ofNat_ne_zero] at hJ
  have hLow := squarePotential_le_unitPotential x 0 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hsqrt : (11 / 8 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 8)).2 (by norm_num)
  have hB : (15 / 2 : ℝ) < newtonPotential x 0 := by
    unfold rectanglePotential at hLow
    norm_num only [one_pow, one_add_one_eq_two, inv_one] at hLow
    linarith only [hLow, hsqrt]
  have hSq : 54 < (newtonPotential x 0) ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hB) (show 0 < newtonPotential x 0 + 15 / 2 by linarith only [hB])]
  have hProd := mul_pos (show 0 < newtonPotential x 0 by linarith only [hB]) (sub_pos.mpr hSq)
  nlinarith only [hJ, hTotal, hProd]

def rotateShape (c s : ℝ) (p : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  (fun i => c * p.1 i + s * p.2 i, fun i => c * p.2 i - s * p.1 i)

theorem rotateShape_continuous (c s : ℝ) : Continuous (rotateShape c s) := by
  unfold rotateShape
  fun_prop

theorem rotateShape_preserves_unitShape (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    MapsTo (rotateShape c s) (centeredUnitShapeSet (Fin 4)) (centeredUnitShapeSet (Fin 4)) := by
  rintro ⟨x, y⟩ ⟨hx, hy, hI, hDistinct⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rotateShape, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, mul_zero, add_zero]
  · simp only [rotateShape, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, hy, mul_zero, sub_zero]
  · refine (show inertia (rotateShape c s (x, y)).1 (rotateShape c s (x, y)).2 = inertia x y from ?_).trans hI
    unfold inertia
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [rotateShape]
    linear_combination (x i ^ 2 + y i ^ 2) * h
  · intro i j hij he
    have hd := newtonDistance_pos x y i j (hDistinct i j hij)
    rw [← NewtonianTrajectory.rotate_distance c s h] at hd
    have hSq : squaredDistance ((rotateShape c s (x, y)).1 i, (rotateShape c s (x, y)).2 i)
        ((rotateShape c s (x, y)).1 j, (rotateShape c s (x, y)).2 j) = 0 := by
      rw [he]
      simp [squaredDistance]
    exact (Real.sqrt_pos.mp hd).ne' hSq

theorem rotateShape_preserves_potential (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (p : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    newtonPotential (rotateShape c s p).1 (rotateShape c s p).2 = newtonPotential p.1 p.2 := by
  simp only [rotateShape, newtonPotential, NewtonianTrajectory.rotate_distance c s h]

/-- A collision-free collinear unit-inertia shape cannot be a local
minimum of the potential on the planar shape sphere. -/
theorem centeredUnit_collinear_potential_no_localMin (x y : Fin 4 → ℝ) (hs : (x, y) ∈ centeredUnitShapeSet (Fin 4))
    (hCol : ∀ i j k : Fin 4, (x i - x k) * (y j - y k) - (y i - y k) * (x j - x k) = 0) :
    ¬IsLocalMinOn (fun p => newtonPotential p.1 p.2) (centeredUnitShapeSet (Fin 4)) (x, y) := by
  classical
  intro hMin
  have hNZ : ∃ j : Fin 4, 0 < x j ^ 2 + y j ^ 2 := by
    by_contra! h
    have hZ (j : Fin 4) : x j ^ 2 + y j ^ 2 = 0 := le_antisymm (h j) (by positivity)
    have hI : inertia x y = 1 := hs.2.2.1
    simp only [inertia, hZ, Finset.sum_const_zero] at hI
    norm_num at hI
  obtain ⟨j, hj⟩ := hNZ
  let r := Real.sqrt (x j ^ 2 + y j ^ 2)
  let c := x j / r
  let s := y j / r
  have hr : 0 < r := Real.sqrt_pos.mpr hj
  have hrSq : r ^ 2 = x j ^ 2 + y j ^ 2 := Real.sq_sqrt hj.le
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s, div_pow, ← add_div, ← hrSq, div_self (pow_ne_zero 2 hr.ne')]
  let u := (rotateShape c s (x, y)).1
  have hRot : rotateShape c s (x, y) = (u, 0) := by
    refine Prod.ext rfl (funext fun i => ?_)
    change c * y i - s * x i = 0
    have hCross := NewtonianTrajectory.centered_shape_collinear_cross_zero x y hs.1 hs.2.1 hCol j i
    simp only [c, s, div_mul_eq_mul_div, ← sub_div, hCross, zero_div]
  have hUs : (u, 0) ∈ centeredUnitShapeSet (Fin 4) := hRot ▸ rotateShape_preserves_unitShape c s hcs hs
  have hInv : rotateShape c (-s) (u, 0) = (x, y) := by
    rw [← hRot]
    apply Prod.ext <;> funext i <;> dsimp only [rotateShape] <;>
      first | linear_combination x i * hcs | linear_combination y i * hcs
  have hcNeg : c ^ 2 + (-s) ^ 2 = 1 := by simpa only [neg_sq] using hcs
  have hT : Tendsto (rotateShape c (-s)) (𝓝[centeredUnitShapeSet (Fin 4)] (u, 0))
      (𝓝[centeredUnitShapeSet (Fin 4)] (x, y)) := by
    have hc : ContinuousWithinAt (rotateShape c (-s)) (centeredUnitShapeSet (Fin 4)) (u, 0) :=
      (rotateShape_continuous c (-s)).continuousAt.continuousWithinAt
    have h := hc.tendsto_nhdsWithin (rotateShape_preserves_unitShape c (-s) hcNeg)
    rwa [hInv] at h
  have hMin' : IsLocalMinOn (fun p => newtonPotential p.1 p.2) (centeredUnitShapeSet (Fin 4)) (u, 0) := by
    have ht : ∀ᶠ p in 𝓝[centeredUnitShapeSet (Fin 4)] (x, y),
        newtonPotential x y ≤ newtonPotential p.1 p.2 := hMin
    have he : ∀ᶠ p in 𝓝[centeredUnitShapeSet (Fin 4)] (u, 0), newtonPotential x y ≤
        newtonPotential (rotateShape c (-s) p).1 (rotateShape c (-s) p).2 := hT.eventually ht
    have hU : newtonPotential u 0 = newtonPotential x y := by
      have h := rotateShape_preserves_potential c s hcs (x, y)
      rwa [hRot] at h
    exact he.mono (fun p hp => hU.trans_le (hp.trans_eq (rotateShape_preserves_potential c (-s) hcNeg p)))
  exact centeredUnit_horizontal_potential_no_localMin u hUs hMin'

section EquilateralTriangle

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four Matrix.head_cons Matrix.tail_cons

/-- The canonical centered equilateral triangle of unit inertia has
a negative second variation of the potential. -/
theorem centeredUnit_equilateral_potential_no_localMin :
    let s := Real.sqrt 3
    let x : Fin 4 → ℝ := ![0, s / 3, -s / 6, -s / 6]
    let y : Fin 4 → ℝ := ![0, 0, 1 / 2, -(1 / 2)]
    ¬IsLocalMinOn (fun p => newtonPotential p.1 p.2) (centeredUnitShapeSet (Fin 4)) (x, y) := by
  intro s x y hMin
  let u : Fin 4 → ℝ := ![0, 0, -1, 1]
  let v : Fin 4 → ℝ := ![2 * s / 3, -(2 * s / 3), 0, 0]
  have hs : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hsSq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hDistinct (i j : Fin 4) (hij : i ≠ j) : (x i, y i) ≠ (x j, y j) := by
    intro he
    have hxe := congrArg Prod.fst he
    have hye := congrArg Prod.snd he
    fin_cases i <;> fin_cases j <;> try exact hij rfl
    all_goals norm_num [x, y] at hxe hye <;> linarith only [hxe, hye, hs]
  have hShape : (x, y) ∈ centeredUnitShapeSet (Fin 4) := by
    refine ⟨?_, ?_, ?_, hDistinct⟩
    · change (∑ i, x i) = 0
      norm_num [Fin.sum_univ_four, x]
      ring
    · change (∑ i, y i) = 0
      norm_num [Fin.sum_univ_four, y]
    · change inertia x y = 1
      norm_num [inertia, Fin.sum_univ_four, x, y]
      nlinarith only [hsSq]
  have hu : ∑ i, u i = 0 := by norm_num [Fin.sum_univ_four, u]
  have hv : ∑ i, v i = 0 := by norm_num [Fin.sum_univ_four, v]
  have hT : ∑ i, (x i * u i + y i * v i) = 0 := by norm_num [Fin.sum_univ_four, x, y, u, v]
  have hK : speedSquared u v = 14 / 3 := by
    norm_num [speedSquared, Fin.sum_univ_four, u, v]
    nlinarith only [hsSq]
  have hMax : IsLocalMaxOn (fun p => (-1 : ℝ) * newtonPotential p.1 p.2)
      (centeredUnitShapeSet (Fin 4)) (x, y) := by simpa only [neg_one_mul] using hMin.neg
  have hNonneg := unitShape_secondVariation_nonpos_of_localMax x y u v (-1) hShape hMax hu hv hT
  simp only [neg_one_mul, neg_nonpos, hK] at hNonneg
  let r (i : Fin 6) := Real.sqrt (edgeDifference x i ^ 2 + edgeDifference y i ^ 2)
  let R : Fin 6 → ℝ := ![s / 3, s / 3, s / 3, 1, 1, 1]
  have hR (i : Fin 6) : r i = R i := by
    have hPos : 0 ≤ R i := by fin_cases i <;> norm_num [R] <;> linarith only [hs]
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hPos).mp
    have hSq : (r i) ^ 2 = edgeDifference x i ^ 2 + edgeDifference y i ^ 2 := Real.sq_sqrt (by positivity)
    rw [hSq]
    fin_cases i <;> norm_num [R, edgeDifference, fourPairs, x, y] <;> nlinarith only [hsSq]
  let W : Fin 6 → ℝ := ![s, s, s, 1, 1, 1]
  have hW (i : Fin 6) : (r i)⁻¹ = W i := by
    rw [hR]
    fin_cases i <;> norm_num [R, W] <;> field_simp [hs.ne'] <;> nlinarith only [hsSq]
  let V (i : Fin 6) := inverseEdgeSecondVariation (edgeDifference x i) (edgeDifference y i)
    (edgeDifference u i) (edgeDifference v i) (14 / 3)
  let E : Fin 6 → ℝ := ![-34 * s / 3, -s / 12, -s / 12, 103 / 12, 103 / 12, 2 / 3]
  have hV (i : Fin 6) : V i = E i := by
    unfold V inverseEdgeSecondVariation
    change 14 / 3 / r i - (edgeDifference u i ^ 2 + edgeDifference v i ^ 2) / r i ^ 3 +
      3 * (edgeDifference x i * edgeDifference u i + edgeDifference y i * edgeDifference v i) ^ 2 / r i ^ 5 = E i
    simp only [div_eq_mul_inv, ← inv_pow, hW]
    have hs3 : s ^ 3 = 3 * s := by linear_combination s * hsSq
    have hs5 : s ^ 5 = 9 * s := by linear_combination (s ^ 3 + 3 * s) * hsSq
    have hs7 : s ^ 7 = 27 * s := by linear_combination (s ^ 5 + 3 * s ^ 3 + 9 * s) * hsSq
    fin_cases i <;> norm_num [E, W, edgeDifference, fourPairs, x, y, u, v] <;>
      nlinarith only [hsSq, hs3, hs5, hs7]
  change 0 ≤ ∑ i, V i at hNonneg
  simp only [hV] at hNonneg
  have hBound : (5 / 3 : ℝ) < s := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 3)).mpr (by norm_num)
  norm_num [Fin.sum_univ_succ, E] at hNonneg
  linarith only [hNonneg, hBound]

end EquilateralTriangle

end SaariVerification
