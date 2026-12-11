import SaariVerification.InfinityPairedPotentials
import SaariVerification.InfinityStarPositiveTriangle

namespace SaariVerification.LaurentCircularNewtonianSystem

open scoped BigOperators LaurentSeries

set_option maxHeartbeats 4200000 in
/-- With positive limiting inner lengths, a polar star has a nonzero
Euler time factor at the origin. Its outer circular column determines
the constant coefficient of the frame angular rate. -/
theorem paired_star_logarithmic_time
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K] {I J U : K}
    (c : K⸨X⸩) (p j : ℤ) (hp : p < 0)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation ℂ K K)) I J U)
    (x y : Fin 4 → K) (hX : ∀ a, LaurentTermAt (S.x a) p (x a))
    (hY : ∀ a, LaurentTermAt (S.y a) p (y a)) (hx₀ : x 0 = 0) (hy₀ : y 0 ≠ 0)
    (a : Fin 3) (ha : x a.succ ≠ 0)
    (hW : ∀ i l, LaurentTermAt (S.w i l) 0 ((S.w i l).coeff 0))
    (hOutside : ∀ i, (S.w 0 i).coeff 0 = 0)
    (C : Fin 3 → ℝ) (hC : ∀ i, 0 < C i)
    (hInner₀ : (S.w 1 2).coeff 0 = algebraMap ℂ K (C 0 : ℂ))
    (hInner₁ : (S.w 2 3).coeff 0 = algebraMap ℂ K (C 1 : ℂ))
    (hInner₂ : (S.w 1 3).coeff 0 = algebraMap ℂ K (C 2 : ℂ)) :
    j = 0 ∧ (∀ l < 0, S.angularRate.coeff l = 0) ∧
      S.angularRate.coeff 0 = (p : K) * c.coeff 0 := by
  obtain ⟨hj, hω⟩ := S.regular_time_and_angular_of_bounded_reciprocals
    c p j hp hc hc₀ x y hX hY a.succ 0 ha hy₀ hW
  let D := scaledLaurentEuler c (0 : Derivation ℂ K K)
  let ω := S.angularRate
  let W (a b : Fin 4) := (S.w a b).coeff 0
  let P (u : K⸨X⸩) := D u + ω * u
  let M (u : K⸨X⸩) := D u + (-ω) * u
  have hc' (l : ℤ) (hl : l < 0) : c.coeff l = 0 := hc l (hl.trans_le hj)
  have hω' (l : ℤ) (hl : l < 0) : (-ω).coeff l = 0 := by
    rw [HahnSeries.coeff_neg, hω l hl, neg_zero]
  have hy := (transverse_angular_acceleration_coeff (k := ℂ) hc' hω'
    (fun _ hl => ((hY 0).earlier hl).coeff)).2
  have hYForce := laurent_newton_force_term S.y S.w p 0 y W hY hW 0
  simp only [mul_zero, add_zero, Int.cast_zero, HahnSeries.coeff_neg, ← sub_eq_add_neg, ← pow_two]
    at hy hYForce
  change (M (M (S.y 0))).coeff p = _ at hy
  have hMy : M (M (S.y 0)) = _ := S.acceleration_y 0
  have hz (i : Fin 4) : W 0 i = 0 := hOutside i
  rw [hMy, hYForce.coeff, (hY 0).coeff] at hy
  simp only [hz, zero_pow (by decide : 3 ≠ 0), mul_zero, Finset.sum_const_zero] at hy
  have hω₀ : ω.coeff 0 = (p : K) * c.coeff 0 :=
    (sub_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hy.symm).resolve_right hy₀))).symm
  refine ⟨le_antisymm ?_ hj, hω, hω₀⟩
  by_contra! hj'
  have hc₀' := hc 0 hj'
  have hXForce (i : Fin 4) : (∑ l, (x l - x i) * W i l ^ 3) = 0 := by
    have hx := (transverse_angular_acceleration_coeff (k := ℂ) hc' hω
      (fun _ hl => ((hX i).earlier hl).coeff)).2
    have hR := laurent_newton_force_term S.x S.w p 0 x W hX hW i
    simp only [mul_zero, add_zero, Int.cast_zero] at hx hR
    change (P (P (S.x i))).coeff p = _ at hx
    have hPx : P (P (S.x i)) = _ := S.acceleration_x i
    rw [hPx, hR.coeff, hc₀', hω₀, hc₀'] at hx
    simpa using hx
  let v : Fin 3 → K := fun i => x i.succ
  have hCenter : ∑ i, v i = 0 := by
    have h := LaurentTermAt.finset_sum Finset.univ (fun i _ => hX i)
    rw [S.centered_x] at h
    have hSum : ∑ i, x i = 0 := h.coeff.symm.trans (by simp)
    simpa only [Fin.sum_univ_succ, hx₀, zero_add, v] using hSum
  let w : Fin 3 → ℝ := fun i => C i ^ 3
  have hw (i : Fin 3) : 0 < w i := pow_pos (hC i) 3
  have hOutside' (i : Fin 4) : W i 0 = 0 := by
    change (S.w i 0).coeff 0 = 0
    rw [S.symmetric i 0, hOutside]
  have hSym (i l : Fin 4) : W i l = W l i := congrArg (fun u : K⸨X⸩ => u.coeff 0) (S.symmetric i l)
  have hw₀ : W 1 2 ^ 3 = algebraMap ℂ K (w 0 : ℂ) := by
    rw [show W 1 2 = _ from hInner₀]
    simp only [w, Complex.ofReal_pow, map_pow]
  have hw₁ : W 2 3 ^ 3 = algebraMap ℂ K (w 1 : ℂ) := by
    rw [show W 2 3 = _ from hInner₁]
    simp only [w, Complex.ofReal_pow, map_pow]
  have hw₂ : W 1 3 ^ 3 = algebraMap ℂ K (w 2 : ℂ) := by
    rw [show W 1 3 = _ from hInner₂]
    simp only [w, Complex.ofReal_pow, map_pow]
  have hTriangle (i : Fin 3) :
      triangleWeightedForce (fun l => algebraMap ℂ K (w l : ℂ)) v i =
        algebraMap ℂ K ((0 : ℝ) : ℂ) * v i := by
    simp only [Complex.ofReal_zero, map_zero, zero_mul]
    have hf := hXForce i.succ
    fin_cases i
    · change (x 0 - x 1) * W 1 0 ^ 3 + ((x 1 - x 1) * W 1 1 ^ 3 +
        ((x 2 - x 1) * W 1 2 ^ 3 + ((x 3 - x 1) * W 1 3 ^ 3 + 0))) = 0 at hf
      simpa only [hOutside', zero_pow (by decide : 3 ≠ 0), mul_zero, sub_self, zero_mul,
        zero_add, add_zero, hw₀, hw₂] using hf
    · change (x 0 - x 2) * W 2 0 ^ 3 + ((x 1 - x 2) * W 2 1 ^ 3 +
        ((x 2 - x 2) * W 2 2 ^ 3 + ((x 3 - x 2) * W 2 3 ^ 3 + 0))) = 0 at hf
      simpa only [hOutside', zero_pow (by decide : 3 ≠ 0), mul_zero, sub_self, zero_mul,
        zero_add, add_zero, hSym 2 1, hw₀, hw₁] using hf
    · change (x 0 - x 3) * W 3 0 ^ 3 + ((x 1 - x 3) * W 3 1 ^ 3 +
        ((x 2 - x 3) * W 3 2 ^ 3 + ((x 3 - x 3) * W 3 3 ^ 3 + 0))) = 0 at hf
      have he : (x 1 - x 3) * algebraMap ℂ K (w 2 : ℂ) +
          (x 2 - x 3) * algebraMap ℂ K (w 1 : ℂ) = 0 := by
        simpa only [hOutside', zero_pow (by decide : 3 ≠ 0), mul_zero, sub_self, zero_mul,
          zero_add, add_zero, hSym 3 1, hSym 3 2, hw₁, hw₂] using hf
      change (x 2 - x 3) * algebraMap ℂ K (w 1 : ℂ) +
        (x 1 - x 3) * algebraMap ℂ K (w 2 : ℂ) = 0
      rw [add_comm]
      exact he
  have hv := triangle_force_nonnegative_eigenvalue_eq_zero w hw 0 le_rfl v hCenter hTriangle
  exact ha (congrFun hv a)

end SaariVerification.LaurentCircularNewtonianSystem
