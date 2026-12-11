import SaariVerification.FiniteTriangleAngularChartLift
import SaariVerification.FiniteTrianglePhysicalAngular

namespace SaariVerification.TriangleCoefficient

open Polynomial

private theorem terminal_x {K : Type*} [Field K] [CharZero K] (m : Bool) (a : K)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0) :
    (terminalColumns m a).1 =
      triangleColumnFromDifferences 1 ((triangleChartPair m a).1 / (triangleChartPair m a).2) := by
  cases m
  · have he : a ^ 2 - a - 1 = 0 := by
      change (polynomialOfCoefficients ([-1, -1, 1] : List ℤ)).eval₂ (Int.castRingHom K) a = 0 at ha
      rw [← eval_map, map_polynomialOfCoefficients, eval_polynomialOfCoefficients] at ha
      simp only [List.map_cons, List.map_nil, map_neg, map_one, hornerCoefficients, mul_zero, add_zero] at ha
      linear_combination ha
    change triangleProportionalColumn (1 - a) = triangleColumnFromDifferences 1 (a / 1)
    rw [div_one, triangle_golden_column a he]
  · change triangleColumnFromDifferences 1 (a⁻¹ ^ 2 /
      ((a ^ 3 * ((-1 - a)^3 - (1:K)^3)) / ((1:K)^3 * (a^3 - (-1-a)^3)))) = _
    apply congrArg (triangleColumnFromDifferences (1 : K))
    change _ = (a^3 - (-1-a)^3) / (a^5 * ((-1-a)^3 - 1))
    simp only [one_pow, one_mul, div_eq_mul_inv, mul_inv_rev, inv_inv, inv_pow]
    ring

/-- The shared integral chart specializes to the two parameters of the
physical monic boundary, including when the shape is independent. -/
theorem terminal_boundary_parameters {K : Type*} [Field K] [CharZero K] (m : Bool) (a q : K)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0) :
    let p := terminalColumns m a
    let x := p.1
    ConicDenominatorsNonzero x p.2.1 p.2.2 q →
      ((x 2 - x 0) / (x 2 - x 1))⁻¹ = triangleChartTNum m a / triangleChartDen m a ∧
      x 2 / (x 2 - x 0) = triangleChartZNum m a / triangleChartDen m a := by
  intro p x hg
  let A := (triangleChartPair m a).1
  let B := (triangleChartPair m a).2
  let s := A / B
  have hx : x = triangleColumnFromDifferences 1 s := terminal_x m a ha
  have h0 : x 2 - x 0 = 1 + s := by
    rw [hx]
    change -(2 * 1 + s) / 3 + 1 + s - (-(2 * 1 + s) / 3) = _
    ring
  have h1 : x 2 - x 1 = s := by
    rw [hx]
    change -(2 * 1 + s) / 3 + 1 + s - (-(2 * 1 + s) / 3 + 1) = _
    ring
  have h2 : x 2 = (1 + 2 * s) / 3 := by
    rw [hx]
    change -(2 * 1 + s) / 3 + 1 + s = _
    ring
  have hB : B ≠ 0 := fun he => hg.2.1 (h1.trans (by simp [s, he]))
  have hAB : A + B ≠ 0 := by
    intro he
    have hzero : 1 + s = 0 := by
      dsimp only [s]
      field_simp [hB]
      linear_combination he
    exact hg.1 (h0.trans hzero)
  rw [h0, h1, h2, inv_div]
  change A / B / (1 + A / B) = 3 * A / (3 * (A + B)) ∧
    (1 + 2 * (A / B)) / 3 / (1 + A / B) = (B + 2 * A) / (3 * (A + B))
  have hBA : B + A ≠ 0 := add_comm B A ▸ hAB
  constructor <;> field_simp [hB, hAB, hBA] <;> ring

end SaariVerification.TriangleCoefficient
