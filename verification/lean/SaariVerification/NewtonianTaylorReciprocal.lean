import SaariVerification.NewtonianTaylorFlow

namespace SaariVerification

open scoped BigOperators PowerSeries

noncomputable section

private theorem powerSeries_zero_of_linear_derivative (F A : ℂ⟦X⟧)
    (h₀ : PowerSeries.constantCoeff ℂ F = 0)
    (h : PowerSeries.derivative ℂ F = A * F) : F = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rwa [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ n =>
      have he := congrArg (PowerSeries.coeff ℂ n) h
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at he
      have hz : (∑ a ∈ Finset.antidiagonal n,
          PowerSeries.coeff ℂ a.1 A * PowerSeries.coeff ℂ a.2 F) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        have hsum := Finset.mem_antidiagonal.mp ha
        rw [ih a.2 (by omega), mul_zero]
      rw [hz] at he
      exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)

/-- The inverse-length relation persists along the Taylor equations.
The corresponding inverse cube satisfies the scalar differential
equation used by the rectangle coefficient recursion. -/
theorem inverse_cube_series_equation (X Y W : ℂ⟦X⟧)
    (h₀ : PowerSeries.constantCoeff ℂ ((X ^ 2 + Y ^ 2) * W ^ 2) = 1)
    (hW : PowerSeries.derivative ℂ W =
      -(X * PowerSeries.derivative ℂ X + Y * PowerSeries.derivative ℂ Y) * W ^ 3) :
    let P := X ^ 2 + Y ^ 2
    let D := PowerSeries.derivative ℂ
    P * W ^ 2 = 1 ∧ 2 * P * D (W ^ 3) + 3 * D P * W ^ 3 = 0 := by
  intro P D
  let C := X * D X + Y * D Y
  have hP : D P = 2 * C := by
    change D (X ^ 2 + Y ^ 2) = _
    rw [map_add, D.leibniz_pow, D.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    dsimp only [C]
    ring
  have hW₂ : D (W ^ 2) = 2 * W * D W := by
    rw [D.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, mul_assoc]
  have hW₃ : D (W ^ 3) = 3 * W ^ 2 * D W := by
    rw [D.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSubDiff, mul_assoc]
  change D W = -C * W ^ 3 at hW
  have hE : D (P * W ^ 2 - 1) = (-2 * C * W ^ 2) * (P * W ^ 2 - 1) := by
    rw [map_sub, D.map_one_eq_zero, sub_zero, D.leibniz, smul_eq_mul, smul_eq_mul, hW₂, hP, hW]
    ring
  have hInit : PowerSeries.constantCoeff ℂ (P * W ^ 2 - 1) = 0 := by
    rw [map_sub, map_one, h₀, sub_self]
  have hSq := sub_eq_zero.mp (powerSeries_zero_of_linear_derivative _ _ hInit hE)
  refine ⟨hSq, ?_⟩
  rw [hW₃, hP, hW]
  linear_combination (-6 * C * W ^ 3) * hSq

/-- The exact inverse-cube recurrence used to compute the rectangle
jets. With order m = n+1 the numerator weights are m+(k+1)/2. -/
theorem inverse_cube_coeff_succ (P S : ℂ⟦X⟧) (n : ℕ)
    (hP : PowerSeries.coeff ℂ 0 P ≠ 0)
    (h : 2 * P * PowerSeries.derivative ℂ S + 3 * PowerSeries.derivative ℂ P * S = 0) :
    let p := fun k => PowerSeries.coeff ℂ k P
    let c := fun k => PowerSeries.coeff ℂ k S
    c (n + 1) = -(∑ k ∈ Finset.range (n + 1),
      ((n : ℂ) + 1 + ((k : ℂ) + 1) / 2) * p (k + 1) * c (n - k)) /
        (((n : ℂ) + 1) * p 0) := by
  intro p c
  have hn : (n : ℂ) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have he := congrArg (PowerSeries.coeff ℂ n) h
  have hTwo : (2 : ℂ⟦X⟧) = PowerSeries.C ℂ 2 := (map_ofNat (PowerSeries.C ℂ) 2).symm
  have hThree : (3 : ℂ⟦X⟧) = PowerSeries.C ℂ 3 := (map_ofNat (PowerSeries.C ℂ) 3).symm
  rw [mul_assoc, mul_assoc, hTwo, hThree] at he
  simp only [map_add, map_zero, PowerSeries.coeff_C_mul] at he
  simp only [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_derivative] at he
  change 2 * (∑ k ∈ Finset.range (n + 1), p k * (c (n - k + 1) * ((↑(n - k) : ℂ) + 1))) +
    3 * (∑ k ∈ Finset.range (n + 1), p (k + 1) * ((k : ℂ) + 1) * c (n - k)) = 0 at he
  have hFirst : (∑ k ∈ Finset.range (n + 1), p k * (c (n - k + 1) * ((↑(n - k) : ℂ) + 1))) =
      (∑ k ∈ Finset.range (n + 1), p (k + 1) * c (n - k) * (↑(n - k) : ℂ)) +
        p 0 * (c (n + 1) * ((n : ℂ) + 1)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ (n := n)]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hIdx : n - (k + 1) + 1 = n - k := by
      have := Finset.mem_range.mp hk
      omega
    have hCast : (↑(n - (k + 1)) : ℂ) + 1 = (↑(n - k) : ℂ) := by
      rw [← Nat.cast_succ]
      exact congrArg (fun j : ℕ => (j : ℂ)) hIdx
    rw [hCast, hIdx]
    ring
  rw [hFirst, mul_add, Finset.mul_sum, Finset.mul_sum, add_comm _ (2 * _), add_assoc,
    ← Finset.sum_add_distrib] at he
  have hRest :
      (∑ k ∈ Finset.range (n + 1),
        (2 * (p (k + 1) * c (n - k) * (↑(n - k) : ℂ)) +
          3 * (p (k + 1) * ((k : ℂ) + 1) * c (n - k)))) =
        2 * ∑ k ∈ Finset.range (n + 1),
          ((n : ℂ) + 1 + ((k : ℂ) + 1) / 2) * p (k + 1) * c (n - k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.cast_sub (by have := Finset.mem_range.mp hk; omega)]
    ring
  rw [hRest] at he
  apply (eq_div_iff (mul_ne_zero hn hP)).mpr
  linear_combination he / 2

namespace NewtonianTrajectory

variable {ι : Type*} [Fintype ι]

/-- For each edge of a real collision-free shape, the Newtonian formal
Taylor expansion satisfies the inverse-cube equation with a nonzero
constant squared length. -/
theorem realShapeTaylor_inverse_cube (x y : ι → ℝ) (u v : ι → ℂ) (B : ℂ)
    (i j : ι) (hDistinct : (x i, y i) ≠ (x j, y j)) :
    let s := realShapeVelocityPhaseValue x y u v B
    let T := polynomialTaylorFlow scaledPhaseVectorField s
    let dx := T (some (.inl (0, i))) - T (some (.inl (0, j)))
    let dy := T (some (.inl (1, i))) - T (some (.inl (1, j)))
    let P := dx ^ 2 + dy ^ 2
    let W := T (some (.inr (i, j)))
    PowerSeries.coeff ℂ 0 P ≠ 0 ∧ P * W ^ 2 = 1 ∧
      2 * P * PowerSeries.derivative ℂ (W ^ 3) + 3 * PowerSeries.derivative ℂ P * W ^ 3 = 0 := by
  intro s T dx dy P W
  let d := newtonDistance x y i j
  have hd : d ≠ 0 := (newtonDistance_pos x y i j hDistinct).ne'
  have hD : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hConstant (k : ScaledPhaseIndex ι) : PowerSeries.constantCoeff ℂ (T k) = s k :=
    polynomialTaylorFlow_constantCoeff _ _ _
  have hP : PowerSeries.constantCoeff ℂ P = (d : ℂ) ^ 2 := by
    simp only [P, dx, dy, map_add, map_sub, map_pow, hConstant, s, realShapeVelocityPhaseValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hSquare := congrArg (fun a : ℝ => (a : ℂ)) (newtonDistance_sq x y i j).symm
    simpa only [squaredDistance, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_add] using hSquare
  have hW : PowerSeries.constantCoeff ℂ W = (d : ℂ)⁻¹ := by
    rw [show PowerSeries.constantCoeff ℂ W = s (some (.inr (i, j))) from hConstant _]
    exact Complex.ofReal_inv _
  have h₀ : PowerSeries.constantCoeff ℂ ((dx ^ 2 + dy ^ 2) * W ^ 2) = 1 := by
    change PowerSeries.constantCoeff ℂ (P * W ^ 2) = 1
    rw [map_mul, map_pow, hP, hW, ← mul_pow, mul_inv_cancel₀ hD, one_pow]
  refine ⟨?_, inverse_cube_series_equation dx dy W h₀ (scaledNewtonianTaylor_reciprocal s i j)⟩
  rw [PowerSeries.coeff_zero_eq_constantCoeff, hP]
  exact pow_ne_zero 2 hD

theorem realShapeTaylor_reciprocal_symm (x y : ι → ℝ) (u v : ι → ℂ) (B : ℂ) (i j : ι) :
    let T := polynomialTaylorFlow scaledPhaseVectorField (realShapeVelocityPhaseValue x y u v B)
    T (some (.inr (i, j))) = T (some (.inr (j, i))) := by
  intro T
  let s := realShapeVelocityPhaseValue x y u v B
  let D := PowerSeries.derivative ℂ
  let dx := T (some (.inl (0, i))) - T (some (.inl (0, j)))
  let dy := T (some (.inl (1, i))) - T (some (.inl (1, j)))
  let C := dx * D dx + dy * D dy
  let w := T (some (.inr (i, j)))
  let r := T (some (.inr (j, i)))
  have hw : D w = -C * w ^ 3 := scaledNewtonianTaylor_reciprocal s i j
  have hrevX : T (some (.inl (0, j))) - T (some (.inl (0, i))) = -dx := (neg_sub _ _).symm
  have hrevY : T (some (.inl (1, j))) - T (some (.inl (1, i))) = -dy := (neg_sub _ _).symm
  have hr : D r = -C * r ^ 3 := by
    have h := scaledNewtonianTaylor_reciprocal s j i
    change D r = -((T (some (.inl (0, j))) - T (some (.inl (0, i)))) *
      D (T (some (.inl (0, j))) - T (some (.inl (0, i)))) +
      (T (some (.inl (1, j))) - T (some (.inl (1, i)))) *
      D (T (some (.inl (1, j))) - T (some (.inl (1, i))))) * r ^ 3 at h
    simpa only [hrevX, hrevY, map_neg, neg_mul_neg, C] using h
  have h₀ : PowerSeries.constantCoeff ℂ (w - r) = 0 := by
    change PowerSeries.constantCoeff ℂ
      (polynomialTaylorFlow scaledPhaseVectorField s (some (.inr (i, j))) -
        polynomialTaylorFlow scaledPhaseVectorField s (some (.inr (j, i)))) = 0
    rw [map_sub, polynomialTaylorFlow_constantCoeff, polynomialTaylorFlow_constantCoeff]
    simp only [s, realShapeVelocityPhaseValue, newtonDistance_comm x y i j, sub_self]
  have h : D (w - r) = (-C * (w ^ 2 + w * r + r ^ 2)) * (w - r) := by
    rw [map_sub, hw, hr]
    ring
  exact sub_eq_zero.mp (powerSeries_zero_of_linear_derivative _ _ h₀ h)

theorem realShapeTaylor_reciprocal_diag (x y : ι → ℝ) (u v : ι → ℂ) (B : ℂ) (i : ι) :
    polynomialTaylorFlow scaledPhaseVectorField (realShapeVelocityPhaseValue x y u v B)
      (some (.inr (i, i))) = 0 := by
  let s := realShapeVelocityPhaseValue x y u v B
  let w := polynomialTaylorFlow scaledPhaseVectorField s (some (.inr (i, i)))
  have h₀ : PowerSeries.constantCoeff ℂ w = 0 := by
    dsimp only [w]
    rw [polynomialTaylorFlow_constantCoeff]
    simp only [s, realShapeVelocityPhaseValue, newtonDistance_self, inv_zero, Complex.ofReal_zero]
  have hD : PowerSeries.derivative ℂ w = 0 * w := by
    have h := scaledNewtonianTaylor_reciprocal s i i
    simpa only [w, sub_self, zero_mul, zero_add, neg_zero] using h
  exact powerSeries_zero_of_linear_derivative w 0 h₀ hD

end NewtonianTrajectory

end

end SaariVerification
