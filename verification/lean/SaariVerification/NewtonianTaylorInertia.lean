import SaariVerification.NewtonianTaylorReciprocal

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators PowerSeries

noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem symmetric_force_pairing {R : Type*} [CommRing R]
    (x y u v : ι → R) (w : ι → ι → R) (hW : ∀ i j, w i j = w j i) :
    let ax (i : ι) := ∑ j, (x j - x i) * w i j ^ 3
    let ay (i : ι) := ∑ j, (y j - y i) * w i j ^ 3
    2 * (∑ i, (u i * ax i + v i * ay i)) =
      -(∑ i, ∑ j, ((x i - x j) * (u i - u j) + (y i - y j) * (v i - v j)) * w i j ^ 3) := by
  intro ax ay
  let F (i j : ι) := u i * ((x j - x i) * w i j ^ 3) + v i * ((y j - y i) * w i j ^ 3)
  have hSum : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := Finset.sum_comm
  have hAx : (∑ i, (u i * ax i + v i * ay i)) = ∑ i, ∑ j, F i j := by
    simp only [ax, ay, F, Finset.mul_sum, Finset.sum_add_distrib]
  calc
    2 * (∑ i, (u i * ax i + v i * ay i)) =
        (∑ i, ∑ j, F i j) + ∑ i, ∑ j, F j i := by rw [hAx, hSum, two_mul]
    _ = _ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F]
      rw [hW j i]
      ring

/-- Along the exact Taylor equations, the third inertia derivative is
the derivative of the ordered reciprocal sum, twice the potential.
Thus the certificate's inertia tests from order three coincide with
the potential Lie tests after shifting the order by two. -/
theorem realShapeTaylor_inertia_equations
    (x₀ y₀ : ι → ℝ) (u v : ι → ℂ)
    (hDistinct : ∀ i j, i ≠ j → (x₀ i, y₀ i) ≠ (x₀ j, y₀ j)) :
    let s := realShapeVelocityPhaseValue x₀ y₀ u v 1
    let T := polynomialTaylorFlow scaledPhaseVectorField s
    let X (i : ι) := T (some (.inl (0, i)))
    let Y (i : ι) := T (some (.inl (1, i)))
    let W (i j : ι) := T (some (.inr (i, j)))
    let D := PowerSeries.derivative ℂ
    let I := ∑ i, (X i ^ 2 + Y i ^ 2)
    let K := ∑ i, (D (X i) ^ 2 + D (Y i) ^ 2)
    let S := ∑ i, ∑ j, W i j
    D I = 2 * ∑ i, (X i * D (X i) + Y i * D (Y i)) ∧
    D (D I) = 2 * K - S ∧ D (D (D I)) = D S := by
  classical
  intro s T X Y W D I K S
  let ax (i : ι) := ∑ j, (X j - X i) * W i j ^ 3
  let ay (i : ι) := ∑ j, (Y j - Y i) * W i j ^ 3
  have hForce : T none = 1 := by
    rw [show T none = PowerSeries.C ℂ (s none) from scaledNewtonianTaylor_force s]
    simp only [s, realShapeVelocityPhaseValue, map_one]
  have hA (i : ι) : (D (D (X i)) = ax i) ∧ (D (D (Y i)) = ay i) := by
    have h := scaledNewtonianTaylor_acceleration s i
    change D (D (X i)) = T none * ax i ∧ D (D (Y i)) = T none * ay i at h
    simpa only [hForce, one_mul] using h
  have hSym (i j : ι) : W i j = W j i := realShapeTaylor_reciprocal_symm x₀ y₀ u v 1 i j
  have hEdge (i j : ι) : ((X i - X j) ^ 2 + (Y i - Y j) ^ 2) * W i j ^ 3 = W i j := by
    by_cases he : i = j
    · subst j
      rw [show W i i = 0 from realShapeTaylor_reciprocal_diag x₀ y₀ u v 1 i]
      simp
    · have h := (realShapeTaylor_inverse_cube x₀ y₀ u v 1 i j (hDistinct i j he)).2.1
      change ((X i - X j) ^ 2 + (Y i - Y j) ^ 2) * W i j ^ 2 = 1 at h
      linear_combination W i j * h
  have hRec (i j : ι) : D (W i j) =
      -((X i - X j) * (D (X i) - D (X j)) + (Y i - Y j) * (D (Y i) - D (Y j))) * W i j ^ 3 := by
    have h := scaledNewtonianTaylor_reciprocal s i j
    change D (W i j) = -((X i - X j) * D (X i - X j) + (Y i - Y j) * D (Y i - Y j)) *
      W i j ^ 3 at h
    simpa only [map_sub] using h
  have hSquare (a : ℂ⟦X⟧) : D (a ^ 2) = 2 * a * D a := by
    rw [D.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, mul_assoc]
  have hDTwo : D 2 = 0 := by
    rw [show (2 : ℂ⟦X⟧) = 1 + 1 by norm_num, map_add, D.map_one_eq_zero, add_zero]
  have hK : D K = D S := by
    have he := symmetric_force_pairing X Y (fun i => D (X i)) (fun i => D (Y i)) W hSym
    change 2 * (∑ i, (D (X i) * ax i + D (Y i) * ay i)) =
      -(∑ i, ∑ j, ((X i - X j) * (D (X i) - D (X j)) +
        (Y i - Y j) * (D (Y i) - D (Y j))) * W i j ^ 3) at he
    simp only [K, S, map_sum, map_add, hSquare, fun i => (hA i).1, fun i => (hA i).2, hRec,
      neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, mul_add, mul_assoc] at he ⊢
    exact he
  have hI₁ : D I = 2 * ∑ i, (X i * D (X i) + Y i * D (Y i)) := by
    simp only [I, map_sum, map_add, hSquare, Finset.mul_sum, mul_add, mul_assoc]
  have hI₂ : D (D I) = 2 * K - S := by
    have he := symmetric_force_pairing X Y X Y W hSym
    change 2 * (∑ i, (X i * ax i + Y i * ay i)) =
      -(∑ i, ∑ j, ((X i - X j) * (X i - X j) + (Y i - Y j) * (Y i - Y j)) *
        W i j ^ 3) at he
    simp only [← pow_two, hEdge] at he
    change 2 * (∑ i, (X i * ax i + Y i * ay i)) = -S at he
    rw [hI₁, D.leibniz, smul_eq_mul, smul_eq_mul, hDTwo, mul_zero, add_zero]
    simp only [map_sum, map_add, D.leibniz, smul_eq_mul, fun i => (hA i).1, fun i => (hA i).2]
    have hGroups :
        (∑ i, (X i * ax i + D (X i) * D (X i) + (Y i * ay i + D (Y i) * D (Y i)))) =
          K + ∑ i, (X i * ax i + Y i * ay i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hGroups, mul_add, he, sub_eq_add_neg]
  refine ⟨hI₁, hI₂, ?_⟩
  rw [hI₂, map_sub, D.leibniz, smul_eq_mul, smul_eq_mul, hDTwo, mul_zero, add_zero, hK]
  ring

end

end SaariVerification.NewtonianTrajectory
