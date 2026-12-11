import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-!
First integrals for the scalar critical triangle equations, with the
conic equation for the signed common scale and the derivative of its square.
-/
namespace SaariVerification

/-- When both critical circular columns have the same scalar central force,
    the wedge and the scalar energy are constant. The square scale satisfies
    a conic equation, and the wedge determines the logarithmic derivative. -/
theorem critical_triangle_scalar_integrals {k K : Type*} [CommRing k] [Field K] [CharZero K]
    [Algebra k K] (D : Derivation k K K) (h l u c : K) (hu : u ≠ 0)
    (hc : D c = 0) (hSquare : u ^ 2 = h * l)
    (hForce : D (D h) = c / u ^ 3 * h) (lForce : D (D l) = c / u ^ 3 * l) :
    let ω := h * D l - D h * l
    let C := D h * D l + 2 * c / u
    let v := D (h * l)
    D ω = 0 ∧ D C = 0 ∧ v ^ 2 = 4 * C * u ^ 2 - 8 * c * u + ω ^ 2 ∧
      v = 2 * u * D u ∧ D h / h = (v - ω) / (2 * u ^ 2) := by
  dsimp only
  have hSquareDeriv : 2 * u * D u = h * D l + D h * l := by
    have hd := congrArg D hSquare
    simpa only [D.leibniz_pow, D.leibniz, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_assoc, mul_comm l (D h)] using hd
  have hh : h ≠ 0 := fun he => (pow_ne_zero 2 hu) (by rw [hSquare, he, zero_mul])
  have hTwo : D (2 : K) = 0 := D.map_natCast 2
  have hCoefficient : D (2 * c) = 0 := by
    simp only [D.leibniz, smul_eq_mul, hc, hTwo, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_sub, D.leibniz, smul_eq_mul, hForce, lForce]
    ring
  · calc
      _ = c / u ^ 3 * (h * D l + D h * l - 2 * u * D u) := by
        rw [map_add, D.leibniz, D.leibniz_div, hCoefficient, hForce, lForce]
        simp only [smul_eq_mul, mul_zero, zero_sub]
        field_simp [hu]
        ring
      _ = 0 := by rw [← hSquareDeriv, sub_self, mul_zero]
  · simp only [D.leibniz, smul_eq_mul]
    field_simp [hu]
    linear_combination -4 * D h * D l * u * hSquare
  · simpa only [D.leibniz, smul_eq_mul, mul_comm l (D h)] using hSquareDeriv.symm
  · simp only [D.leibniz, smul_eq_mul]
    field_simp [hh, hu]
    linear_combination 2 * D h * hSquare

/-- On the critical conic with nonzero wedge, two explicit linear
    functions provide the logarithmic derivative for the respective
    circular scalars. At least one is nonzero when the scale varies. -/
theorem critical_triangle_conic_linear_factors {k K : Type*} [CommRing k] [Field K] [CharZero K]
    [Algebra k K] (D : Derivation k K K) (u v c C ω : K) (hv : v ≠ 0) (hω : ω ≠ 0)
    (hc : D c = 0) (hC : D C = 0) (hWedge : D ω = 0)
    (hScale : v = 2 * u * D u) (hConic : v ^ 2 = 4 * C * u ^ 2 - 8 * c * u + ω ^ 2) :
    let p := v + ω - (4 * c / ω) * u
    let q := v - ω + (4 * c / ω) * u
    (p ≠ 0 ∨ q ≠ 0) ∧
    2 * u ^ 2 * D p = (v - ω) * p ∧ 2 * u ^ 2 * D q = (v + ω) * q := by
  let a := 4 * c / ω
  change (v + ω - a * u ≠ 0 ∨ v - ω + a * u ≠ 0) ∧
    2 * u ^ 2 * D (v + ω - a * u) = (v - ω) * (v + ω - a * u) ∧
    2 * u ^ 2 * D (v - ω + a * u) = (v + ω) * (v - ω + a * u)
  have hFour : D (4 : K) = 0 := D.map_natCast 4
  have hEight : D (8 : K) = 0 := D.map_natCast 8
  have hA : D a = 0 := by
    simp only [a, D.leibniz_div, D.leibniz, smul_eq_mul, hWedge, hFour, hc, mul_zero,
      add_zero, sub_zero]
  have hAW : a * ω = 4 * c := div_mul_cancel₀ _ hω
  have hConicDerivative : 2 * v * D v = (8 * C * u - 8 * c) * D u := by
    have he := congrArg D hConic
    simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, map_add, map_sub, hWedge, hC, hc, hFour, hEight, mul_zero,
      add_zero] at he
    linear_combination he
  have hV : 2 * u ^ 2 * D v = 4 * C * u ^ 2 - 4 * c * u := by
    apply mul_left_cancel₀ hv
    linear_combination u ^ 2 * hConicDerivative - 4 * u * (C * u - c) * hScale
  refine ⟨?_, ?_, ?_⟩
  · by_cases hp : v + ω - a * u = 0
    · right
      intro hq
      have hTwoV : 2 * v = 0 := by linear_combination hp + hq
      exact (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hv) hTwoV
    · exact Or.inl hp
  · simp only [map_add, map_sub, D.leibniz, smul_eq_mul, hWedge, hA, mul_zero, add_zero, sub_zero]
    linear_combination hV - hConic + a * u * hScale - u * hAW
  · simp only [map_add, map_sub, D.leibniz, smul_eq_mul, hWedge, hA, mul_zero, add_zero, sub_zero]
    linear_combination hV - hConic - a * u * hScale - u * hAW

end SaariVerification
