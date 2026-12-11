import SaariVerification.RankTwoGramRealization

namespace SaariVerification

open scoped BigOperators

noncomputable def fourShapeDistance (x y : Fin 4 → ℝ) (i : Fin 6) : ℝ :=
  newtonDistance x y (fourPairs i).1 (fourPairs i).2

private theorem sum_fourShapeDistance (x y : Fin 4 → ℝ) (f : ℝ → ℝ) :
    (∑ e, f (fourShapeDistance x y e)) =
      f (newtonDistance x y 0 1) + f (newtonDistance x y 0 2) + f (newtonDistance x y 0 3) +
      f (newtonDistance x y 1 2) + f (newtonDistance x y 1 3) + f (newtonDistance x y 2 3) := by
  simp [Fin.sum_univ_succ, fourShapeDistance, fourPairs, add_assoc]

theorem centered_fourShapeDistance_sq (x y : Fin 4 → ℝ) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    (∑ i, fourShapeDistance x y i ^ 2) = 4 * inertia x y := by
  rw [sum_fourShapeDistance x y (· ^ 2)]
  simp only [newtonDistance_sq, inertia, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four] at hx hy
  exact centered_squared_distances (x 0, y 0) (x 1, y 1) (x 2, y 2) (x 3, y 3) hx hy

theorem fourShapeDistance_inv (x y : Fin 4 → ℝ) : (∑ i, (fourShapeDistance x y i)⁻¹) = newtonPotential x y := by
  rw [sum_fourShapeDistance x y Inv.inv]
  simp only [Fin.sum_univ_four, newtonPotential, newtonDistance_self, inv_zero]
  have hcomm := newtonDistance_comm x y
  rw [hcomm 1 0, hcomm 2 0, hcomm 3 0, hcomm 2 1, hcomm 3 1, hcomm 3 2]
  ring

set_option maxHeartbeats 2000000 in
/-- Positive length data with a rank-two reference Gram minor are
realized by a centered noncollinear Cartesian shape. -/
theorem positiveDistance_gram_realization (r : Fin 6 → ℝ) (hr : ∀ e, 0 < r e)
    (hGram : doubledGram (r 0 ^ 2) (r 1 ^ 2) (r 2 ^ 2) (r 3 ^ 2) (r 4 ^ 2) (r 5 ^ 2) = 0)
    (hMinor : 0 < r 2 ^ 2 * r 4 ^ 2 - ((r 2 ^ 2 + r 4 ^ 2 - r 0 ^ 2) / 2) ^ 2) :
    ∃ x y : Fin 4 → ℝ, (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
      (0 < (x 0 - x 3) * (y 1 - y 3) - (x 1 - x 3) * (y 0 - y 3)) ∧
      (∀ e, fourShapeDistance x y e = r e) ∧
      4 * inertia x y = (∑ e, r e ^ 2) ∧ newtonPotential x y = ∑ e, (r e)⁻¹ := by
  let A := r 2 ^ 2
  let B := r 4 ^ 2
  let C := (A + B - r 0 ^ 2) / 2
  let F := r 5 ^ 2
  let D := (A + F - r 1 ^ 2) / 2
  let E := (B + F - r 3 ^ 2) / 2
  let u := Real.sqrt A
  let v := Real.sqrt (A * B - C ^ 2)
  let x₀ := gramChartRelativeX C D u
  let y₀ := gramChartRelativeY A C D E u v
  have hA : 0 < A := sq_pos_of_pos (hr 2)
  have hDet : gramDet A B C D E F = 0 := by
    have h := gramDet_from_squared_distances (r 0 ^ 2) (r 1 ^ 2) (r 2 ^ 2) (r 3 ^ 2) (r 4 ^ 2) (r 5 ^ 2)
    rw [hGram] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
  obtain ⟨hBasis, hDistances⟩ := rankTwoGram_real_chart A B C D E F hA hMinor hDet
  let x := fun i => x₀ i - (∑ k, x₀ k) / 4
  let y := fun i => y₀ i - (∑ k, y₀ k) / 4
  have hx : ∑ i, x i = 0 := by simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hy : ∑ i, y i = 0 := by simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hDiffX (i j) : x i - x j = x₀ i - x₀ j := by dsimp only [x]; ring
  have hDiffY (i j) : y i - y j = y₀ i - y₀ j := by dsimp only [y]; ring
  have hDist (e : Fin 6) : fourShapeDistance x y e = r e := by
    have he : squaredDistancesOfGram A B C D E F e = r e ^ 2 := by
      fin_cases e <;> simp [squaredDistancesOfGram, A, B, C, D, E, F] <;> ring
    unfold fourShapeDistance newtonDistance
    simp only [squaredDistance, hDiffX, hDiffY]
    change Real.sqrt (squaredDistance (x₀ (fourPairs e).1, y₀ (fourPairs e).1)
      (x₀ (fourPairs e).2, y₀ (fourPairs e).2)) = _
    rw [hDistances e, he, Real.sqrt_sq (hr e).le]
  refine ⟨x, y, hx, hy, ?_, hDist, ?_, ?_⟩
  · rw [hDiffX, hDiffY, hDiffX, hDiffY]
    have hX : x₀ 3 = 0 := rfl
    have hY : y₀ 3 = 0 := rfl
    simpa only [hX, hY, sub_zero] using hBasis
  · simpa only [hDist] using (centered_fourShapeDistance_sq x y hx hy).symm
  · simpa only [hDist] using (fourShapeDistance_inv x y).symm

end SaariVerification
