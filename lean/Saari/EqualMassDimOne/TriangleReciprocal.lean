import Saari.EqualMassDimOne.LocalBase
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

open PowerSeries Finset
open scoped PowerSeries

namespace Saari.EqualMass

private lemma coeff_eulerDerivative {K : Type*} [Field K] (f : K⟦X⟧) (n : ℕ) :
    coeff n (X * derivative f) = (n : K) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]; ring

private lemma series_coeff_convolution {K : Type*} [Field K] (f g : K⟦X⟧) (n : ℕ) :
    coeff n (f*g) = ∑ i ∈ range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Coefficient identity before division by the leading squared length. -/
theorem triangle_inverse_sqrt_coeff_mul {K : Type*} [Field K]
    (S g : K⟦X⟧) (hinv : S * g^2 = 1) (m : ℕ) :
    2*(m:K)*coeff 0 S*coeff m g =
      -(∑ r ∈ range m, ((m:K)+r)*coeff r g*coeff (m-r) S) := by
  have hg : g ≠ 0 := by intro he; simp [he] at hinv
  have hd := congrArg (derivative (R := K)) hinv
  rw [derivative.leibniz, derivative_pow, derivative_one] at hd
  simp only [smul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat] at hd
  let E := fun f : K⟦X⟧ => X * derivative f
  have hE : E g*S + E g*S + g*E S = 0 := by
    apply (mul_eq_zero.mp (show g*(E g*S + E g*S + g*E S) = 0 by
      dsimp only [E]
      linear_combination X*hd)).resolve_left hg
  have h := congrArg (coeff m (R := K)) hE
  simp only [map_add, map_zero, series_coeff_convolution (E g) S, series_coeff_convolution g (E S), E, coeff_eulerDerivative] at h
  have hsum : (∑ r ∈ range (m+1), ((m:K)+r)*coeff r g*coeff (m-r) S) = 0 := by
    rw [← h, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    have hrm := Nat.le_of_lt_succ (mem_range.mp hr)
    rw [Nat.cast_sub hrm]
    ring
  rw [sum_range_succ, Nat.sub_self] at hsum
  linear_combination hsum

theorem triangle_inverse_sqrt_coeff {K : Type*} [Field K] [CharZero K]
    (S g : K⟦X⟧) (hs : coeff 0 S = 1) (hinv : S * g^2 = 1)
    {m : ℕ} (hm : 0 < m) :
    coeff m g = -(∑ r ∈ range m, ((m:K) + r) * coeff r g * coeff (m-r) S) / (2*(m:K)) := by
  have h := triangle_inverse_sqrt_coeff_mul S g hinv m
  rw [hs, mul_one] at h
  apply (eq_div_iff (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm.ne'))).2
  linear_combination h

open scoped LaurentSeries

/-- Shift a Laurent series to its leading order and retain its coefficients
as an ordinary power series. -/
private theorem exists_shifted_series {K : Type*} [Field K] (f : LaurentSeries K) (k : ℤ)
    (hk : (k : WithTop ℤ) ≤ f.orderTop) :
    ∃ P : K⟦X⟧, HahnSeries.ofPowerSeries ℤ K P = HahnSeries.single (-k) 1 * f ∧
      ∀ n : ℕ, coeff n P = f.coeff (k+n) := by
  have hm : ((-k : ℤ) : WithTop ℤ) ≤ (HahnSeries.single (-k) (1 : K)).orderTop := by
    rw [le_orderTop_iff_coeff_eq_zero]
    intro j hj
    exact HahnSeries.coeff_single_of_ne (by omega)
  have h0 := orderTop_mul_ge hm hk
  rw [neg_add_cancel] at h0
  obtain ⟨P,hP⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp h0
  refine ⟨P,hP.symm, fun n => ?_⟩
  have h := congrArg (fun f : LaurentSeries K => f.coeff (n : ℤ)) hP
  simpa only [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_single_mul,
    sub_neg_eq_add, add_comm (n : ℤ) k, one_mul] using h.symm

/-- Compute the signed reciprocal series from its leading coefficient and
the shifted squared-distance coefficients. -/
def triangleReciprocalJet {K : Type*} [Field K] (r₀ : K) (S : ℕ → K) : ℕ → K
  | 0 => r₀
  | n+1 =>
    -(∑ j : Fin (n+1), (((n+1:ℕ):K)+(j.val:K)) *
      triangleReciprocalJet r₀ S j.val * S (n+1-j.val)) / (2*((n+1:ℕ):K)*S 0)
termination_by n => n
decreasing_by exact j.isLt

namespace FiniteInertialLaurentModel

/-- Recurrence for the signed reciprocal of any of the six Laurent-model
edges, with its actual leading order k and squared distance Z. -/
theorem signed_reciprocal_coeff {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
    (M : FiniteInertialLaurentModel K) (e : Fin 6) (m : ℕ) :
    let k := (M.d e).order
    2*(m:K)*(M.ZL e).coeff (2*k)*(M.r e).coeff (-k+m) =
      -(∑ j ∈ range m, ((m:K)+j)*(M.r e).coeff (-k+j)*(M.ZL e).coeff (2*k+((m-j : ℕ) : ℤ))) := by
  let k := (M.d e).order
  have hz : ((2*k : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1]
  have hr : ((-k : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
  obtain ⟨S, hS, hSc⟩ := exists_shifted_series _ _ hz
  obtain ⟨g, hg, hgc⟩ := exists_shifted_series _ _ hr
  have hsg : S*g^2 = 1 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_mul, map_pow, map_one, hS, hg, neg_neg, mul_pow]
    have hone : (HahnSeries.single (-(2*k)) (1:K))*(HahnSeries.single k 1)^2 = 1 := by
      rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
        show -(2*k)+(k+k) = 0 by omega, one_mul, one_mul, HahnSeries.single_zero_one]
    calc
      _ = ((HahnSeries.single (-(2*k)) (1:K))*(HahnSeries.single k 1)^2) *
          (M.ZL e * (M.r e)^2) := by ring
      _ = 1 := by rw [hone, one_mul]; exact M.hZr_inv e
  have h := triangle_inverse_sqrt_coeff_mul S g hsg m
  simpa only [hSc, hgc, Nat.cast_zero, add_zero] using h

/-- Agreement with the computed jet holds for each choice of signed edge,
including the shifted internal edges. -/
theorem signed_reciprocal_eq_jet {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
    (M : FiniteInertialLaurentModel K) (e : Fin 6) (m : ℕ) :
    let k := (M.d e).order
    (M.r e).coeff (-k+(m:ℤ)) = triangleReciprocalJet ((M.r e).coeff (-k))
      (fun j => (M.ZL e).coeff (2*k+(j:ℤ))) m := by
  let k := (M.d e).order
  let S := fun j : ℕ => (M.ZL e).coeff (2*k+(j:ℤ))
  let R := fun j : ℕ => (M.r e).coeff (-k+(j:ℤ))
  change R m = triangleReciprocalJet _ S m
  have hS : S 0 ≠ 0 := by
    change (M.ZL e).coeff (2*k+(0:ℕ)) ≠ 0
    rw [Nat.cast_zero, add_zero, ← (M.order_ZL_and_coeff e).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.ZL_ne_zero e)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [triangleReciprocalJet, R, k]
    | succ n =>
      rw [triangleReciprocalJet]
      have hc : 2*((n+1:ℕ):K)*S 0*R (n+1) =
        -(∑ j ∈ range (n+1), (((n+1:ℕ):K)+(j:K))*R j*S (n+1-j)) := by
        simpa only [R, S, Nat.cast_zero, add_zero, k] using M.signed_reciprocal_coeff e (n+1)
      rw [← Fin.sum_univ_eq_sum_range] at hc
      apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num)
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) hS)).2
      rw [mul_comm, hc]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [ih j j.isLt]

/-- Conservation of the potential imposes the four necessary jet equations
at m = 2, 3, 4, 5 (and likewise at every positive order). Internal
reciprocals start at order -1, so their shifted jet index is m+1. -/
theorem triangle_potential_coeff {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
    (M : FiniteInertialLaurentModel K) (m : ℕ) (hm : 0 < m) :
    let jet := fun (e : Fin 6) (k : ℤ) (j : ℕ) => (M.r e).coeff (-k + (j : ℤ))
    (jet 0 1 (m+1) + jet 3 1 (m+1) + jet 1 1 (m+1)) +
      (jet 2 0 m + jet 4 0 m + jet 5 0 m) = 0 := by
  dsimp only
  have hc := congrArg (fun f : LaurentSeries K => f.coeff (m : ℤ)) M.hr_sum
  rw [Fin.sum_univ_six] at hc
  change (M.r 0 + M.r 1 + M.r 2 + M.r 3 + M.r 4 + M.r 5).coeff (m : ℤ) =
    (HahnSeries.C _ : LaurentSeries K).coeff (m : ℤ) at hc
  simp only [HahnSeries.coeff_add, HahnSeries.C_apply,
    HahnSeries.coeff_single_of_ne (by omega : (m : ℤ) ≠ 0)] at hc
  rw [show -(1 : ℤ) + ((m+1 : ℕ) : ℤ) = m by omega, neg_zero, zero_add]
  linear_combination hc

end FiniteInertialLaurentModel
end Saari.EqualMass
