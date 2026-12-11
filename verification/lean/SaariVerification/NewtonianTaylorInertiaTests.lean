import SaariVerification.NewtonianTaylorInertia

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators PowerSeries
open MvPolynomial

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The radial and virial constraints and the potential Lie tests
imply that the corresponding inertia coefficients vanish. With potential
orders zero through 57, this gives inertia orders one through 59. -/
theorem realShapeTaylor_inertia_coeff_zero
    (x₀ y₀ : ι → ℝ) (u v : ι → ℂ) (U : ℂ)
    (hDistinct : ∀ i j, i ≠ j → (x₀ i, y₀ i) ≠ (x₀ j, y₀ j))
    (hR : ∑ i, ((x₀ i : ℂ) * u i + (y₀ i : ℂ) * v i) = 0)
    (hK : ∑ i, (u i ^ 2 + v i ^ 2) = U) (N : ℕ) :
    let s := realShapeVelocityPhaseValue x₀ y₀ u v 1
    let T := polynomialTaylorFlow scaledPhaseVectorField s
    let X (i : ι) := T (some (.inl (0, i)))
    let Y (i : ι) := T (some (.inl (1, i)))
    (∀ n ≤ N, aeval s (lieJet scaledPhaseVectorField (scaledPotentialObservable (2 * U)) n) = 0) →
      ∀ n, 0 < n → n ≤ N + 2 → PowerSeries.coeff ℂ n (∑ i, (X i ^ 2 + Y i ^ 2)) = 0 := by
  intro s T X Y hJet n hn hTop
  let D := PowerSeries.derivative ℂ
  let I := ∑ i, (X i ^ 2 + Y i ^ 2)
  let K := ∑ i, (D (X i) ^ 2 + D (Y i) ^ 2)
  let S := ∑ i : ι, ∑ j : ι, T (some (.inr (i, j)))
  obtain ⟨h₁, h₂, h₃⟩ := realShapeTaylor_inertia_equations x₀ y₀ u v hDistinct
  change D I = 2 * ∑ i, (X i * D (X i) + Y i * D (Y i)) at h₁
  change D (D I) = 2 * K - S at h₂
  change D (D (D I)) = D S at h₃
  have hC (k : ScaledPhaseIndex ι) : PowerSeries.constantCoeff ℂ (T k) = s k :=
    polynomialTaylorFlow_constantCoeff _ _ _
  have hX (i : ι) : PowerSeries.constantCoeff ℂ (X i) = (x₀ i : ℂ) := hC _
  have hY (i : ι) : PowerSeries.constantCoeff ℂ (Y i) = (y₀ i : ℂ) := hC _
  have hDX (i : ι) : PowerSeries.constantCoeff ℂ (D (X i)) = u i := by
    change PowerSeries.constantCoeff ℂ (PowerSeries.derivative ℂ (polynomialTaylorFlow _ s _)) = _
    rw [polynomialTaylorFlow_derivative, (scaledPhaseVectorField_position i).1, aeval_X]
    exact hC _
  have hDY (i : ι) : PowerSeries.constantCoeff ℂ (D (Y i)) = v i := by
    change PowerSeries.constantCoeff ℂ (PowerSeries.derivative ℂ (polynomialTaylorFlow _ s _)) = _
    rw [polynomialTaylorFlow_derivative, (scaledPhaseVectorField_position i).2, aeval_X]
    exact hC _
  have hP (k : ℕ) (hk : k ≤ N) :
      PowerSeries.coeff ℂ k (S - PowerSeries.C ℂ (2 * U)) = 0 := by
    rw [scaledNewtonianTaylor_potential_coeff s (2 * U) k, hJet k hk, zero_div]
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · have he := congrArg (PowerSeries.coeff ℂ 0) h₁
    change PowerSeries.coeff ℂ 1 I = 0
    change PowerSeries.coeff ℂ 0 (PowerSeries.derivative ℂ I) = _ at he
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_zero_eq_constantCoeff] at he
    simpa only [Nat.cast_zero, zero_add, mul_one, map_mul, map_ofNat, map_sum, map_add, hX, hY,
      hDX, hDY, hR, mul_zero] using he
  rcases n with _ | n
  · have hK₀ : PowerSeries.constantCoeff ℂ K = U := by
      simp only [K, map_sum, map_add, map_pow, hDX, hDY, hK]
    have hS₀ : PowerSeries.constantCoeff ℂ S = 2 * U := by
      have he := hP 0 (Nat.zero_le N)
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, PowerSeries.constantCoeff_C,
        sub_eq_zero] at he
      exact he
    have he := congrArg (PowerSeries.coeff ℂ 0) h₂
    change PowerSeries.coeff ℂ 0 (PowerSeries.derivative ℂ (PowerSeries.derivative ℂ I)) = _ at he
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      PowerSeries.coeff_zero_eq_constantCoeff] at he
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, mul_one, map_sub, map_mul, map_ofNat, hK₀, hS₀,
      sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (by norm_num)
  · have hV := hP (n + 1) (by omega)
    rw [map_sub, PowerSeries.coeff_succ_C, sub_zero] at hV
    have he := congrArg (PowerSeries.coeff ℂ n) h₃
    change PowerSeries.coeff ℂ n (PowerSeries.derivative ℂ (PowerSeries.derivative ℂ
      (PowerSeries.derivative ℂ I))) = PowerSeries.coeff ℂ n (PowerSeries.derivative ℂ S) at he
    simp only [PowerSeries.coeff_derivative, hV, zero_mul] at he
    have hNZ (k : ℕ) : (k : ℂ) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hNZ n))).resolve_right
      (hNZ (n + 1)))).resolve_right (hNZ (n + 1 + 1))

end

end SaariVerification.NewtonianTrajectory
