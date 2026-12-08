import SaariVerification.RectangleCoefficientRecurrence
import SaariVerification.NewtonianTaylorReciprocal

namespace SaariVerification

open scoped BigOperators PowerSeries
open MvPolynomial

noncomputable section

namespace RectangleCoefficientState

/-- Take coefficients of the position series and the series of
reciprocal cubes. -/
def ofSeries (z : RectanglePositionLayer ℂ⟦X⟧) (w : RectanglePairLayer ℂ⟦X⟧) :
    RectangleCoefficientState ℂ :=
  { position := fun n a i => PowerSeries.coeff ℂ n (z a i)
    inverseCube := fun n i j => PowerSeries.coeff ℂ n (w i j ^ 3) }

theorem distanceSquare_ofSeries (z : RectanglePositionLayer ℂ⟦X⟧)
    (w : RectanglePairLayer ℂ⟦X⟧) (n : ℕ) (i j : Fin 4) :
    (ofSeries z w).distanceSquare n i j = PowerSeries.coeff ℂ n
      ((z 0 i - z 0 j) ^ 2 + (z 1 i - z 1 j) ^ 2) := by
  simp only [distanceSquare, ofSeries, Fin.sum_univ_two, Finset.sum_add_distrib, map_add, pow_two,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sub]

theorem nextPosition_ofSeries (z : RectanglePositionLayer ℂ⟦X⟧)
    (w : RectanglePairLayer ℂ⟦X⟧) (r : RectanglePairLayer ℂ)
    (h : ∀ a i, PowerSeries.derivative ℂ (PowerSeries.derivative ℂ (z a i)) =
      ∑ j, (z a j - z a i) * w i j ^ 3) (n : ℕ) :
    (ofSeries z w).position (n + 2) = (ofSeries z w).nextPosition (RectangleCoefficientScalars.ofDistances r) n := by
  funext a i
  have he := congrArg (PowerSeries.coeff ℂ n) (h a i)
  simp only [PowerSeries.coeff_derivative, map_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sub] at he
  have hn₁ : (n : ℂ) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hn₂ : (n : ℂ) + 2 ≠ 0 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  simp only [nextPosition, RectangleCoefficientScalars.ofDistances, ← div_eq_mul_inv]
  apply (eq_div_iff (mul_ne_zero hn₁ hn₂)).mpr
  change PowerSeries.coeff ℂ (n + 2) (z a i) * (((n : ℂ) + 1) * ((n : ℂ) + 2)) = _
  simp only [ofSeries]
  rw [Nat.cast_succ] at he
  rw [← he, show n + 1 + 1 = n + 2 by omega]
  ring

theorem inertiaCoefficient_ofSeries (z : RectanglePositionLayer ℂ⟦X⟧)
    (w : RectanglePairLayer ℂ⟦X⟧) (n : ℕ) :
    (ofSeries z w).inertiaCoefficient n =
      PowerSeries.coeff ℂ n (∑ i : Fin 4, (z 0 i ^ 2 + z 1 i ^ 2)) := by
  simp only [inertiaCoefficient, ofSeries, Fin.sum_univ_two, map_sum, map_add, pow_two,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end RectangleCoefficientState

namespace NewtonianTrajectory

open RectangleCoefficientState

private def rectanglePositionPhase (a : Fin 2) (i : Fin 4) : ScaledPhaseIndex (Fin 4) :=
  some (.inl (a.castLE (by decide : 2 ≤ 4), i))

/-- The executable coefficient iteration gives exactly the Newtonian
formal Taylor inertia at every order for real collision-free initial
positions and arbitrary complex velocities. -/
theorem rectangleCoefficient_compute_correct
    (x y : Fin 4 → ℝ) (u v : Fin 4 → ℂ)
    (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j)) (n : ℕ) :
    let X (a : Fin 2) (i : Fin 4) : ℂ := if a = 0 then (x i : ℂ) else (y i : ℂ)
    let V (a : Fin 2) (i : Fin 4) := if a = 0 then u i else v i
    let r (i j : Fin 4) := (newtonDistance x y i j : ℂ)
    let s := realShapeVelocityPhaseValue x y u v 1
    let T := polynomialTaylorFlow scaledPhaseVectorField s
    (compute X V (RectangleCoefficientScalars.ofDistances r) n).inertiaCoefficient n =
      PowerSeries.coeff ℂ n (∑ i : Fin 4,
        (T (some (.inl (0, i))) ^ 2 + T (some (.inl (1, i))) ^ 2)) := by
  intro X V r s T
  let z (a : Fin 2) (i : Fin 4) := T (rectanglePositionPhase a i)
  let w (i j : Fin 4) := T (some (.inr (i, j)))
  let L := ofSeries z w
  let c := RectangleCoefficientScalars.ofDistances r
  have hX₀ : L.position 0 = X := by
    funext a i
    change PowerSeries.coeff ℂ 0 (polynomialTaylorFlow scaledPhaseVectorField s (rectanglePositionPhase a i)) = _
    rw [PowerSeries.coeff_zero_eq_constantCoeff, polynomialTaylorFlow_constantCoeff]
    fin_cases a <;> rfl
  have hX₁ : L.position 1 = V := by
    funext a i
    change PowerSeries.coeff ℂ (0 + 1)
      (polynomialTaylorFlow scaledPhaseVectorField s (rectanglePositionPhase a i)) = _
    rw [polynomialTaylorFlow_coeff_succ]
    have h : ∀ k : ScaledPhaseIndex (Fin 4), PowerSeries.coeff ℂ 0
        (aeval T (MvPolynomial.X k : PhasePolynomial (ScaledPhaseIndex (Fin 4)))) = s k := by
      intro k
      rw [aeval_X, PowerSeries.coeff_zero_eq_constantCoeff]
      exact polynomialTaylorFlow_constantCoeff _ _ _
    simp only [Nat.cast_zero, zero_add, div_one]
    fin_cases a
    · change PowerSeries.coeff ℂ 0 (aeval T (scaledPhaseVectorField (some (.inl (0, i))))) = u i
      rw [(scaledPhaseVectorField_position i).1, h]
      rfl
    · change PowerSeries.coeff ℂ 0 (aeval T (scaledPhaseVectorField (some (.inl (1, i))))) = v i
      rw [(scaledPhaseVectorField_position i).2, h]
      rfl
  have hW₀ : L.inverseCube 0 = fun i j => (r i j)⁻¹ ^ 3 := by
    funext i j
    change PowerSeries.coeff ℂ 0 (w i j ^ 3) = _
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
    change (PowerSeries.constantCoeff ℂ (polynomialTaylorFlow scaledPhaseVectorField s (some (.inr (i, j))))) ^ 3 = _
    rw [polynomialTaylorFlow_constantCoeff]
    change (((newtonDistance x y i j)⁻¹ : ℝ) : ℂ) ^ 3 = _
    rw [Complex.ofReal_inv]
  have hForce : polynomialTaylorFlow scaledPhaseVectorField s none = 1 := by
    have he := scaledNewtonianTaylor_force s
    change polynomialTaylorFlow scaledPhaseVectorField s none = PowerSeries.C ℂ 1 at he
    simpa only [map_one] using he
  have hX (m : ℕ) : L.position (m + 2) = L.nextPosition c m := by
    apply nextPosition_ofSeries
    intro a i
    have he := scaledNewtonianTaylor_acceleration s i
    fin_cases a
    · change PowerSeries.derivative ℂ (PowerSeries.derivative ℂ (T (some (.inl (0, i))))) =
        ∑ j, (T (some (.inl (0, j))) - T (some (.inl (0, i)))) * w i j ^ 3
      simpa only [hForce, one_mul] using he.1
    · change PowerSeries.derivative ℂ (PowerSeries.derivative ℂ (T (some (.inl (1, i))))) =
        ∑ j, (T (some (.inl (1, j))) - T (some (.inl (1, i)))) * w i j ^ 3
      simpa only [hForce, one_mul] using he.2
  have hW (m : ℕ) : L.inverseCube (m + 1) = L.nextInverseCube c m := by
    funext i j
    by_cases hij : i = j
    · subst j
      have hZero : w i i = 0 := realShapeTaylor_reciprocal_diag x y u v 1 i
      change PowerSeries.coeff ℂ (m + 1) (w i i ^ 3) = L.nextInverseCube c m i i
      simp [hZero, nextInverseCube]
    let P := (z 0 i - z 0 j) ^ 2 + (z 1 i - z 1 j) ^ 2
    have hEdge := realShapeTaylor_inverse_cube x y u v 1 i j (hDistinct i j hij)
    have hPNZ : PowerSeries.coeff ℂ 0 P ≠ 0 := hEdge.1
    have hEq : 2 * P * PowerSeries.derivative ℂ (w i j ^ 3) +
        3 * PowerSeries.derivative ℂ P * w i j ^ 3 = 0 := hEdge.2.2
    have hP₀ : PowerSeries.coeff ℂ 0 P = r i j ^ 2 := by
      simp only [P, PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_sub, map_pow, z, T,
        polynomialTaylorFlow_constantCoeff]
      have he := congrArg (fun b : ℝ => (b : ℂ)) (newtonDistance_sq x y i j).symm
      simpa only [squaredDistance, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow] using he
    have hSq (k : ℕ) : L.distanceSquare k i j = PowerSeries.coeff ℂ k P := distanceSquare_ofSeries _ _ _ _ _
    have he := inverse_cube_coeff_succ P (w i j ^ 3) m hPNZ hEq
    rw [nextInverseCube, if_neg hij]
    simp_rw [hSq]
    simpa only [hP₀, L, ofSeries, c, RectangleCoefficientScalars.ofDistances, div_eq_mul_inv] using he
  have he := compute_agrees X V c L hX₀ hX₁ hW₀ hX hW n
  exact (inertiaCoefficient_congr (fun k hk => he.1 k (by omega))).trans (inertiaCoefficient_ofSeries z w n)

end NewtonianTrajectory

end

end SaariVerification
