import SaariVerification.PolynomialTaylorFlow
import SaariVerification.ScaledNewtonianFlow

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators PowerSeries
open MvPolynomial

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The Cartesian Newtonian equations hold in the formal Taylor series.
The second derivative gives the next position coefficient with the
factor (n+1)(n+2) used by the rectangle calculation. -/
theorem scaledNewtonianTaylor_acceleration (s : ScaledPhaseIndex ι → ℂ) (i : ι) :
    let T := polynomialTaylorFlow scaledPhaseVectorField s
    let D := PowerSeries.derivative ℂ
    let x (j : ι) := T (some (.inl (0, j)))
    let y (j : ι) := T (some (.inl (1, j)))
    let w (i j : ι) := T (some (.inr (i, j)))
    D (D (x i)) = (T none) * ∑ j, (x j - x i) * w i j ^ 3 ∧
      D (D (y i)) = (T none) * ∑ j, (y j - y i) * w i j ^ 3 := by
  intro T D x y w
  have hX : D (x i) = T (some (.inl (2, i))) := by
    change PowerSeries.derivative ℂ (polynomialTaylorFlow _ s _) = _
    rw [polynomialTaylorFlow_derivative, (scaledPhaseVectorField_position i).1, aeval_X]
  have hY : D (y i) = T (some (.inl (3, i))) := by
    change PowerSeries.derivative ℂ (polynomialTaylorFlow _ s _) = _
    rw [polynomialTaylorFlow_derivative, (scaledPhaseVectorField_position i).2, aeval_X]
  constructor
  · rw [hX]
    change PowerSeries.derivative ℂ (polynomialTaylorFlow _ s _) = _
    rw [polynomialTaylorFlow_derivative, (scaledPhaseVectorField_velocity i).1]
    simp only [map_mul, map_sum, map_sub, map_pow, aeval_X, x, w, T]
  · rw [hY]
    change PowerSeries.derivative ℂ (polynomialTaylorFlow _ s _) = _
    rw [polynomialTaylorFlow_derivative, (scaledPhaseVectorField_velocity i).2]
    simp only [map_mul, map_sum, map_sub, map_pow, aeval_X, y, w, T]

theorem scaledNewtonianTaylor_reciprocal (s : ScaledPhaseIndex ι → ℂ) (i j : ι) :
    let T := polynomialTaylorFlow scaledPhaseVectorField s
    let D := PowerSeries.derivative ℂ
    let dx := T (some (.inl (0, i))) - T (some (.inl (0, j)))
    let dy := T (some (.inl (1, i))) - T (some (.inl (1, j)))
    let w := T (some (.inr (i, j)))
    D w = -(dx * D dx + dy * D dy) * w ^ 3 := by
  intro T D dx dy w
  have hX (k : ι) : D (T (some (.inl (0, k)))) = T (some (.inl (2, k))) := by
    change PowerSeries.derivative ℂ (polynomialTaylorFlow _ s _) = _
    rw [polynomialTaylorFlow_derivative, (scaledPhaseVectorField_position k).1, aeval_X]
  have hY (k : ι) : D (T (some (.inl (1, k)))) = T (some (.inl (3, k))) := by
    change PowerSeries.derivative ℂ (polynomialTaylorFlow _ s _) = _
    rw [polynomialTaylorFlow_derivative, (scaledPhaseVectorField_position k).2, aeval_X]
  change PowerSeries.derivative ℂ (polynomialTaylorFlow _ s _) = _
  rw [polynomialTaylorFlow_derivative, scaledPhaseVectorField_reciprocal]
  simp only [map_mul, map_sum, map_add, map_sub, map_neg, map_pow, aeval_X, dx, dy, hX, hY]
  rfl

/-- The adjoined force multiplier stays equal to its initial value. -/
theorem scaledNewtonianTaylor_force (s : ScaledPhaseIndex ι → ℂ) :
    polynomialTaylorFlow scaledPhaseVectorField s none = PowerSeries.C ℂ (s none) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, polynomialTaylorFlow_constantCoeff,
      PowerSeries.constantCoeff_C]
  | succ n =>
    rw [polynomialTaylorFlow_coeff_succ]
    change PowerSeries.coeff ℂ n (aeval (polynomialTaylorFlow scaledPhaseVectorField s) 0) /
      ((n : ℂ) + 1) = _
    simp only [map_zero, zero_div, PowerSeries.coeff_succ_C]

/-- The Taylor potential coefficients are the normalized potential Lie
jets. This links the Taylor recursions to the homogeneous shape tests. -/
theorem scaledNewtonianTaylor_potential_coeff (s : ScaledPhaseIndex ι → ℂ) (U : ℂ) (n : ℕ) :
    let T := polynomialTaylorFlow scaledPhaseVectorField s
    PowerSeries.coeff ℂ n ((∑ i, ∑ j, T (some (.inr (i, j)))) - PowerSeries.C ℂ U) =
      aeval s (lieJet scaledPhaseVectorField (scaledPotentialObservable U) n) / (n.factorial : ℂ) := by
  intro T
  have h := polynomialTaylorFlow_coeff scaledPhaseVectorField s (scaledPotentialObservable (ι := ι) U) n
  rw [scaledPotentialObservable_coordinates] at h
  simpa only [map_sub, map_sum, aeval_X, aeval_C, PowerSeries.algebraMap_apply] using h

end

end SaariVerification.NewtonianTrajectory
