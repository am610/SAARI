import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace SaariVerification

open scoped BigOperators

/-- An alternating four-cycle of circular equalities gives zero inertia
in the residue field of a centered configuration. -/
private theorem circular_cycle_centered_inertia_zero {K : Type*} [Field K] [CharZero K]
    (x y : Fin 4 → K) (hx : (∑ a, x a) = 0) (hy : (∑ a, y a) = 0)
    (h01 : x 0 = x 1) (h23 : x 2 = x 3) (h02 : y 0 = y 2) (h13 : y 1 = y 3) :
    (∑ a, x a * y a) = 0 := by
  simp only [Fin.sum_univ_four, ← h01, ← h23, ← h02, ← h13] at hx hy ⊢
  have hx' : x 0 + x 2 = 0 := by linear_combination (1 / 2 : K) * hx
  have hy' : y 0 + y 1 = 0 := by linear_combination (1 / 2 : K) * hy
  calc
    _ = (x 0 + x 2) * (y 0 + y 1) := by ring
    _ = _ := by rw [hx', hy', zero_mul]

private theorem circular_cycle_oriented {K : Type*} [Field K]
    (x y : Fin 4 → K)
    (h02 : (x 0 - x 2) * (y 0 - y 2) = 0)
    (h13 : (x 1 - x 3) * (y 1 - y 3) = 0)
    (h23 : (x 2 - x 3) * (y 2 - y 3) = 0)
    (h03 : (x 0 - x 3) * (y 0 - y 3) ≠ 0)
    (h12 : (x 1 - x 2) * (y 1 - y 2) ≠ 0) (h01 : x 0 = x 1) :
    x 2 = x 3 ∧ y 0 = y 2 ∧ y 1 = y 3 := by
  have hx₁₂ : x 1 - x 2 ≠ 0 := left_ne_zero_of_mul h12
  have hy₀₃ : y 0 - y 3 ≠ 0 := right_ne_zero_of_mul h03
  have hy₀₂ : y 0 = y 2 := sub_eq_zero.mp <|
    (mul_eq_zero.mp h02).resolve_left (h01.symm ▸ hx₁₂)
  have hx₂₃ : x 2 = x 3 := sub_eq_zero.mp <|
    (mul_eq_zero.mp h23).resolve_right (hy₀₂ ▸ hy₀₃)
  have hy₁₃ : y 1 = y 3 := sub_eq_zero.mp <|
    (mul_eq_zero.mp h13).resolve_left (hx₂₃ ▸ hx₁₂)
  exact ⟨hx₂₃, hy₀₂, hy₁₃⟩

/-- The four zero squared lengths of a finite cycle alternate between
the two circular columns if both diagonal lengths are nonzero. -/
theorem circular_four_cycle_inertia_zero {K : Type*} [Field K] [CharZero K]
    (x y : Fin 4 → K) (hx : (∑ a, x a) = 0) (hy : (∑ a, y a) = 0)
    (h01 : (x 0 - x 1) * (y 0 - y 1) = 0)
    (h02 : (x 0 - x 2) * (y 0 - y 2) = 0)
    (h13 : (x 1 - x 3) * (y 1 - y 3) = 0)
    (h23 : (x 2 - x 3) * (y 2 - y 3) = 0)
    (h03 : (x 0 - x 3) * (y 0 - y 3) ≠ 0)
    (h12 : (x 1 - x 2) * (y 1 - y 2) ≠ 0) :
    (∑ a, x a * y a) = 0 := by
  rcases mul_eq_zero.mp h01 with ha | hb
  · have h := sub_eq_zero.mp ha
    obtain ⟨hA, hB, hC⟩ := circular_cycle_oriented x y h02 h13 h23 h03 h12 h
    exact circular_cycle_centered_inertia_zero x y hx hy h hA hB hC
  · have h := sub_eq_zero.mp hb
    obtain ⟨hA, hB, hC⟩ := circular_cycle_oriented y x
      (by simpa only [mul_comm] using h02) (by simpa only [mul_comm] using h13)
      (by simpa only [mul_comm] using h23) (by simpa only [mul_comm] using h03)
      (by simpa only [mul_comm] using h12) h
    have hSwap := circular_cycle_centered_inertia_zero y x hy hx h hA hB hC
    simpa only [mul_comm] using hSwap

/-- A finite chart of a centered configuration with nonzero inertia
cannot have exactly the four squared-length zeros of a cycle. -/
theorem finite_circular_cycle_false {k A : Type*} [Field k] [CharZero k]
    [CommRing A] [IsLocalRing A] [Algebra k A]
    (x y : Fin 4 → A) (hx : (∑ a, x a) = 0) (hy : (∑ a, y a) = 0)
    (I : k) (hI : I ≠ 0) (hInertia : (∑ a, x a * y a) = algebraMap k A I) :
    let ρ := IsLocalRing.residue A
    let sq (a d : Fin 4) := ρ ((x a - x d) * (y a - y d))
    sq 0 1 = 0 → sq 0 2 = 0 → sq 1 3 = 0 → sq 2 3 = 0 → sq 0 3 ≠ 0 → sq 1 2 ≠ 0 → False := by
  intro ρ sq h01 h02 h13 h23 h03 h12
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hx' : (∑ a, ρ (x a)) = 0 := by simpa only [map_sum, map_zero] using congrArg ρ hx
  have hy' : (∑ a, ρ (y a)) = 0 := by simpa only [map_sum, map_zero] using congrArg ρ hy
  have hSq (a d : Fin 4) : sq a d = (ρ (x a) - ρ (x d)) * (ρ (y a) - ρ (y d)) := by
    simp only [sq, map_mul, map_sub]
  have hZero := circular_four_cycle_inertia_zero (ρ ∘ x) (ρ ∘ y) hx' hy'
    (hSq _ _ ▸ h01) (hSq _ _ ▸ h02) (hSq _ _ ▸ h13) (hSq _ _ ▸ h23) (hSq _ _ ▸ h03) (hSq _ _ ▸ h12)
  have hInertia' : (∑ a, ρ (x a) * ρ (y a)) = algebraMap k K I := by
    have h := congrArg ρ hInertia
    simpa only [map_mul, map_sum, show ρ (algebraMap k A I) = algebraMap k K I from rfl] using h
  exact (map_ne_zero_iff (algebraMap k K) (algebraMap k K).injective).mpr hI (hInertia'.symm.trans hZero)

end SaariVerification
