import SaariVerification.InfinityPairedStarCoefficients
import SaariVerification.InfinityPairedStarCentered

namespace SaariVerification.LaurentCircularNewtonianSystem

open scoped BigOperators LaurentSeries

set_option maxHeartbeats 5500000 in
/-- The first positive exponent of the exterior plus acceleration
is proportional to the sum of the exterior reciprocal coefficients. -/
theorem paired_star_exterior_plus_acceleration
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K] (c : K⸨X⸩) (c₀ : K)
    (hc : LaurentTermAt c 0 c₀) (m : ℤ) (hm : 0 < m)
    {I J U : K}
    (T : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation ℂ K K)) I J U)
    (hX : LaurentTermAt (T.x 0) 0 ((T.x 0).coeff 0)) (hY₀ : T.y 0 = 1)
    (hY : ∀ i : Fin 3, LaurentTermAt (T.y i.succ) 0 (-1 / 3 : K))
    (hω : LaurentTermAt T.angularRate (3 * m) (T.angularRate.coeff (3 * m)))
    (v : Fin 3 → K) (hW : ∀ i : Fin 3, LaurentTermAt (T.w 0 i.succ) m (v i)) :
    let D := scaledLaurentEuler c (0 : Derivation ℂ K K)
    LaurentTermAt (D (D (T.x 0))) m ((-3 / 4 : K) * ∑ i, v i) := by
  intro D
  let θ := T.angularRate
  let P (u : K⸨X⸩) := D u + θ * u
  have hCorr := covariant_acceleration_correction_order (k := ℂ) c (T.x 0) θ c₀
    ((T.x 0).coeff 0) (θ.coeff (3 * m)) 0 (3 * m) (by omega) hc hX hω
  simp only [zero_add] at hCorr
  have hCorr' := hCorr.earlier (show m < 3 * m by omega)
  have hOne : LaurentTermAt (T.y 0) 0 1 := by
    rw [hY₀]
    simpa only [HahnSeries.single_zero_one] using LaurentTermAt.const (1 : K)
  have hDiff (i : Fin 3) : LaurentTermAt (T.y i.succ - T.y 0) 0 (-4 / 3 : K) := by
    have he : (-1 / 3 : K) - 1 = -4 / 3 := by ring
    simpa only [he] using (hY i).sub hOne
  have hNonzero : (-4 / 3 : K) ≠ 0 := by norm_num
  have hInverse (i : Fin 3) : LaurentTermAt (T.y i.succ - T.y 0)⁻¹ 0 (-3 / 4 : K) := by
    have h := (hDiff i).inv hNonzero
    have he : (-4 / 3 : K)⁻¹ = -3 / 4 := by
      apply inv_eq_of_mul_eq_one_left
      ring
    simpa only [neg_zero, he] using h
  have hForce (i : Fin 3) :
      LaurentTermAt ((T.x i.succ - T.x 0) * T.w 0 i.succ ^ 3) m (v i * (-3 / 4 : K)) := by
    have hne : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have h := T.square 0 i.succ hne
    have hInv := (hDiff i).ne_zero hNonzero
    have hWnz := T.reciprocal_nonzero 0 i.succ hne
    have he : (T.x i.succ - T.x 0) * T.w 0 i.succ ^ 3 =
        T.w 0 i.succ * (T.y i.succ - T.y 0)⁻¹ := by
      have hSq : (T.x i.succ - T.x 0) * (T.y i.succ - T.y 0) = (T.w 0 i.succ)⁻¹ ^ 2 := by
        linear_combination h
      apply mul_left_cancel₀ hInv
      rw [show (T.y i.succ - T.y 0) * ((T.x i.succ - T.x 0) * T.w 0 i.succ ^ 3) =
        (T.x i.succ - T.x 0) * (T.y i.succ - T.y 0) * T.w 0 i.succ ^ 3 by ring]
      rw [hSq]
      field_simp [hInv, hWnz]
      ring
    rw [he]
    simpa only [add_zero] using (hW i).mul (hInverse i)
  have hNewton : P (P (T.x 0)) = ∑ i : Fin 3, (T.x i.succ - T.x 0) * T.w 0 i.succ ^ 3 := by
    have h := T.acceleration_x 0
    simpa only [P, D, Fin.sum_univ_succ, sub_self, zero_mul, zero_add] using h
  have hTerm := LaurentTermAt.finset_sum Finset.univ (fun i _ => hForce i)
  rw [← hNewton, ← Finset.sum_mul, mul_comm] at hTerm
  have hEq : D (D (T.x 0)) = P (P (T.x 0)) - (P (P (T.x 0)) - D (D (T.x 0))) := by ring
  rw [hEq]
  simpa only [sub_zero] using hTerm.sub hCorr'

end SaariVerification.LaurentCircularNewtonianSystem
