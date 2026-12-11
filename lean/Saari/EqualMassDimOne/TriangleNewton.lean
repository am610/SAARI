import Saari.EqualMassDimOne.TriangleProfile
import Saari.EqualMassDimOne.TTBase
import Saari.EqualMassDimOne.TriangleReciprocal

open scoped LaurentSeries BigOperators
open Finset

namespace Saari.EqualMass

private theorem triangle_force_coeff {K : Type*} [Field K] (r x : LaurentSeries K)
    (hr : (((-1 : ℤ) : WithTop ℤ)) ≤ r.orderTop) (hx : 0 ≤ x.orderTop) (d : ℕ) :
    let R := fun j : ℕ => r.coeff (-1+j)
    (r^3*x).coeff (-3+d) = cauchySeq
      (cauchySeq (cauchySeq R R) R) (fun j => x.coeff (j : ℤ)) d := by
  dsimp only
  have hr₂ : (((-2 : ℤ) : WithTop ℤ)) ≤ (r*r).orderTop := orderTop_mul_ge hr hr
  have hr₃ : (((-3 : ℤ) : WithTop ℤ)) ≤ (r*r*r).orderTop := orderTop_mul_ge hr₂ hr
  have hc₂ (j : ℕ) := coeff_mul_of_orderTop_ge hr hr j
  have hc₃ (j : ℕ) := coeff_mul_of_orderTop_ge hr₂ hr j
  norm_num only at hc₂ hc₃
  have hc := coeff_mul_of_orderTop_ge (a := -3) (b := 0) hr₃ hx d
  rw [show r^3 = r*r*r by ring]
  simpa only [cauchySeq, finSum_eq_sum_range, add_zero, zero_add, hc₃, hc₂,
    show (-1 : ℤ) + -1 = -2 by decide, show (-2 : ℤ) + -1 = -3 by decide] using hc

namespace FiniteInertialLaurentModel

variable {K : Type*} [Field K] [CharZero K] [Algebra ℂ K] {M : FiniteInertialLaurentModel K}

/-- All reciprocals use the same shift, so every exterior sequence begins with zero. -/
noncomputable def triangleForceCoeff (M : FiniteInertialLaurentModel K)
    (q : Fin 4 → LaurentSeries K) (i j : Fin 4) (d : ℕ) : K :=
  let R := fun n : ℕ => (M.r (edgeOfPair i j)).coeff (-1+n)
  cauchySeq (cauchySeq (cauchySeq R R) R)
    (fun n => (q j).coeff (n : ℤ) - (q i).coeff (n : ℤ)) d

/-- Both Newton equations at coefficient d-3. The factor (d-1)(d+1)
retains the resonance at d=1 without division. -/
theorem IsNontrueTriangle.newton_coeff (h : M.IsNontrueTriangle) (i : Fin 4) (d : ℕ) :
    (∀ q ∈ [M.qP, M.qM],
      (((d:K)+1)*((d:K)-1)/4)*(q i).coeff ((d:ℤ)+1) =
        ∑ j ∈ univ.erase i, M.triangleForceCoeff q i j d) := by
  have hr (e : Fin 6) : (((-1 : ℤ) : WithTop ℤ)) ≤ (M.r e).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
    apply WithTop.coe_le_coe.mpr
    fin_cases e
    · change -1 ≤ -(M.d 0).order
      rw [h.hd0]
    · change -1 ≤ -(M.d 1).order
      rw [h.hd1]
    · change -1 ≤ -(M.d 2).order
      rw [h.hd2]
      decide
    · change -1 ≤ -(M.d 3).order
      rw [h.hd3]
    · change -1 ≤ -(M.d 4).order
      rw [h.hd4]
      decide
    · change -1 ≤ -(M.d 5).order
      rw [h.hd5]
      decide
  have aux (q : Fin 4 → LaurentSeries K) (hq : ∀ i, 0 ≤ (q i).orderTop)
      (hN : M.Dt (M.Dt (q i)) =
        ∑ j ∈ univ.erase i, (M.r (edgeOfPair i j))^3 * (q j-q i)) :
      (((d:K)+1)*((d:K)-1)/4)*(q i).coeff ((d:ℤ)+1) =
        ∑ j ∈ univ.erase i, M.triangleForceCoeff q i j d := by
    have hc := congrArg (fun f : LaurentSeries K => f.coeff (-3+(d:ℤ))) hN
    change (M.Dt (M.Dt (q i))).coeff (-3+(d:ℤ)) = _ at hc
    rw [h.hnorm.coeff_Dt_sq, h.hm_t, HahnSeries.coeff_sum,
      show -3+(d:ℤ)+2*2 = d+1 by omega, show -3+(d:ℤ)+2 = d-1 by omega] at hc
    calc
      _ = ∑ j ∈ univ.erase i, ((M.r (edgeOfPair i j))^3 * (q j-q i)).coeff (-3+(d:ℤ)) := by
        rw [← hc]
        push_cast
        ring
      _ = _ := by
        apply sum_congr rfl
        intro j _
        simpa only [triangleForceCoeff, HahnSeries.coeff_sub] using
          triangle_force_coeff _ _ (hr (edgeOfPair i j)) (orderTop_sub_ge (hq j) (hq i)) d
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact aux _ M.qP_orderTop_nonneg (M.hNewton_plus i)
  · exact aux _ M.qM_orderTop_nonneg (M.hNewton_minus i)

/-- In centered coordinates the three internal bodies acquire one third of the
exterior body's acceleration. The exterior displacement has factor four thirds. -/
theorem IsNontrueTriangle.centered_newton_coeff (h : M.IsNontrueTriangle)
    {q : Fin 4 → LaurentSeries K} (hq : q ∈ [M.qP,M.qM]) (i : Fin 3) (k : ℕ) (hk : 3 ≤ k) :
    let force := fun b : Fin 4 => ∑ j ∈ univ.erase b, M.triangleForceCoeff q b j (k-1)
    let n := (k : ℤ)
    let factor := 4/((k : K)*((k : K)-2))
    (q i.castSucc).coeff n + (q 3).coeff n / 3 = factor*(force i.castSucc + force 3/3) ∧
      4*(q 3).coeff n / 3 = factor*(4*force 3/3) := by
  dsimp only
  have eqn (b : Fin 4) := h.newton_coeff b (k-1) q hq
  have hpos : k ≠ 0 := by omega
  have h₂ : (k : K)-2 ≠ 0 := by exact_mod_cast (by omega : (k:ℤ)-2 ≠ 0)
  have h₀ : (k : K) ≠ 0 := by exact_mod_cast hpos
  have hk₁ : 1 ≤ k := by omega
  simp only [Nat.cast_sub hk₁, Nat.cast_one, sub_add_cancel] at eqn
  constructor
  · field_simp [h₂, h₀]
    linear_combination 12 * eqn i.castSucc + 4 * eqn 3
  · field_simp [h₂, h₀]
    linear_combination 4 * eqn 3

/-- The shifted squared distance is obtained by a finite convolution of
the position differences. On each internal edge the minus coordinate starts at order two. -/
noncomputable def triangleSquaredJet (M : FiniteInertialLaurentModel K) (e : Fin 6) (k : ℤ) : ℕ → K :=
  let ij := sqDistPair e
  cauchySeq (fun j => (M.qP ij.2).coeff (j : ℤ) - (M.qP ij.1).coeff (j : ℤ))
    (fun j => (M.qM ij.2).coeff (2*k+j) - (M.qM ij.1).coeff (2*k+j))

theorem IsNontrueTriangle.squared_jet (h : M.IsNontrueTriangle) (e : Fin 6) (m : ℕ) :
    (M.ZL e).coeff (2*(M.d e).order+m) = M.triangleSquaredJet e (M.d e).order m := by
  let ij := sqDistPair e
  let P := M.qP ij.2 - M.qP ij.1
  let Q := M.qM ij.2 - M.qM ij.1
  have hZ : M.ZL e = P*Q := M.ZL_eq_qP_sub_mul_qM_sub e
  have hQ : Q ≠ 0 := fun hz => M.ZL_ne_zero e (by rw [hZ,hz,mul_zero])
  have hP₀ := orderTop_sub_ge (M.qP_orderTop_nonneg ij.2) (M.qP_orderTop_nonneg ij.1)
  have hQ₀ := orderTop_sub_ge (M.qM_orderTop_nonneg ij.2) (M.qM_orderTop_nonneg ij.1)
  have hQk : ((2*(M.d e).order : ℤ) : WithTop ℤ) ≤ Q.orderTop := by
    have cases_e : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
    rcases cases_e e with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h.hd0, ← HahnSeries.order_eq_orderTop_of_ne_zero hQ]
      exact le_of_eq (congrArg (fun z : ℤ => (z : WithTop ℤ)) h.hqM0_ord.symm)
    · rw [h.hd1, ← HahnSeries.order_eq_orderTop_of_ne_zero hQ]
      exact le_of_eq (congrArg (fun z : ℤ => (z : WithTop ℤ)) h.hqM1_ord.symm)
    · rw [h.hd2,mul_zero]; exact hQ₀
    · rw [h.hd3, ← HahnSeries.order_eq_orderTop_of_ne_zero hQ]
      exact le_of_eq (congrArg (fun z : ℤ => (z : WithTop ℤ)) h.hqM3_ord.symm)
    · rw [h.hd4,mul_zero]; exact hQ₀
    · rw [h.hd5,mul_zero]; exact hQ₀
  rw [hZ]
  simpa only [P, Q, triangleSquaredJet, cauchySeq, finSum_eq_sum_range,
    zero_add, HahnSeries.coeff_sub, ij] using coeff_mul_of_orderTop_ge (a := 0) hP₀ hQk m

/-- All four potential equations can be evaluated using only the position jets
and the six signed leading reciprocals. -/
theorem IsNontrueTriangle.potential_jet (h : M.IsNontrueTriangle) (m : ℕ) (hm : 0 < m) :
    let J := fun e k => triangleReciprocalJet ((M.r e).coeff (-k)) (M.triangleSquaredJet e k)
    (J 0 1 (m+1) + J 3 1 (m+1) + J 1 1 (m+1)) + (J 2 0 m + J 4 0 m + J 5 0 m) = 0 := by
  dsimp only
  have he (e : Fin 6) (k : ℤ) (hk : (M.d e).order = k) (j : ℕ) :
      (M.r e).coeff (-k+j) =
        triangleReciprocalJet ((M.r e).coeff (-k)) (M.triangleSquaredJet e k) j := by
    subst k
    simpa only [h.squared_jet] using M.signed_reciprocal_eq_jet e j
  simpa only [he 0 1 h.hd0, he 3 1 h.hd3, he 1 1 h.hd1, he 2 0 h.hd2,
    he 4 0 h.hd4, he 5 0 h.hd5] using M.triangle_potential_coeff m hm

end FiniteInertialLaurentModel
end Saari.EqualMass
