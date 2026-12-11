import SaariVerification.FiniteBoundaryGraph
import SaariVerification.FiniteTriangleCenteredReduction
import SaariVerification.FiniteTransverseTriangleNormalizedShape

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 7400000 in
/-- A finite triangular exterior has a rational conic chart covering
all signed lengths, with nonzero slope denominator. -/
theorem finite_transverse_triangle_exterior_conic_chart {F : Type*}
    [Field F] [CharZero F]
    (x r : Fin 3 → F) (hX : Function.Injective x) (hr : ∀ i, r i ≠ 0)
    (a b : F) (hb : b ≠ 0) (hSq : ∀ i, r i ^ 2 = (a - x i) * b) :
    let h := r 2
    let c := (x 2 - x 0) / (x 2 - x 1)
    let u := r 0 / h
    let v := r 1 / h
    let q := (v - 1) / (u - 1)
    c ≠ 0 ∧ c ≠ 1 ∧ u ^ 2 - 1 ≠ 0 ∧ u ^ 2 - 1 = c * (v ^ 2 - 1) ∧
      (1 - c * q ^ 2 ≠ 0) ∧
      u = (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2) ∧
      v = (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2) ∧
      b = h ^ 2 * (u ^ 2 - 1) / (x 2 - x 0) ∧ a = x 2 + h ^ 2 / b := by
  intro h c u v q
  have h₂₀ : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hX.ne (by decide : (2 : Fin 3) ≠ 0))
  have h₂₁ : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hX.ne (by decide : (2 : Fin 3) ≠ 1))
  have hh : h ≠ 0 := hr 2
  have hC : c ≠ 0 := div_ne_zero h₂₀ h₂₁
  have hC₁ : c ≠ 1 := by
    intro hc
    have he : x 2 - x 0 = x 2 - x 1 := by
      have h := (div_eq_iff h₂₁).mp hc
      rwa [one_mul] at h
    exact (hX.ne (by decide : (0 : Fin 3) ≠ 1)) (by linear_combination -he)
  have hS (i : Fin 3) : (r i / h) ^ 2 - 1 = (x 2 - x i) * b / h ^ 2 := by
    calc
      _ = (r i ^ 2 - h ^ 2) / h ^ 2 := by rw [div_pow, sub_div, div_self (pow_ne_zero _ hh)]
      _ = _ := by
        change (r i ^ 2 - r 2 ^ 2) / h ^ 2 = _
        rw [hSq i, hSq 2]
        ring
  have hU : u ^ 2 - 1 ≠ 0 :=
    (hS 0).trans_ne (div_ne_zero (mul_ne_zero h₂₀ hb) (pow_ne_zero _ hh))
  have hu : u - 1 ≠ 0 := by
    intro hu
    exact hU (by rw [sub_eq_zero.mp hu, one_pow, sub_self])
  have hConic : u ^ 2 - 1 = c * (v ^ 2 - 1) := by
    change (r 0 / h) ^ 2 - 1 = c * ((r 1 / h) ^ 2 - 1)
    rw [hS 0, hS 1]
    dsimp only [c]
    field_simp [h₂₁, hh]
    ring
  have hv : v - 1 = q * (u - 1) := (div_mul_cancel₀ _ hu).symm
  have hEq : u + 1 = c * q * (v + 1) := by
    apply mul_left_cancel₀ hu
    calc
      _ = u ^ 2 - 1 := by ring
      _ = c * (v ^ 2 - 1) := hConic
      _ = c * ((v - 1) * (v + 1)) := by ring
      _ = _ := by rw [hv]; ring
  have hFormula : u * (1 - c * q ^ 2) = 2 * c * q - c * q ^ 2 - 1 := by
    linear_combination hEq + (c * q) * hv
  have hDen : 1 - c * q ^ 2 ≠ 0 := by
    intro he
    have hCq₂ : c * q ^ 2 = 1 := (sub_eq_zero.mp he).symm
    have hCq : c * q = 1 := by
      have hF := hFormula
      rw [he, mul_zero, hCq₂] at hF
      have h : 2 * (c * q - 1) = 0 := by linear_combination -hF
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))
    have hq : q = 1 := by linear_combination hCq₂ - q * hCq
    rw [hq, mul_one] at hCq
    exact hC₁ hCq
  have hV : v * (1 - c * q ^ 2) = 1 + c * q ^ 2 - 2 * q := by
    linear_combination q * hFormula + (1 - c * q ^ 2) * hv
  refine ⟨hC, hC₁, hU, hConic, hDen, (eq_div_iff hDen).mpr hFormula, (eq_div_iff hDen).mpr hV, ?_, ?_⟩
  · apply (eq_div_iff h₂₀).mpr
    have he := (eq_div_iff (pow_ne_zero 2 hh)).mp (hS 0)
    change (u ^ 2 - 1) * h ^ 2 = (x 2 - x 0) * b at he
    linear_combination -he
  · have he := (eq_div_iff hb).mpr (hSq 2).symm
    change a - x 2 = h ^ 2 / b at he
    linear_combination he

end SaariVerification
