import SaariVerification.DenseMonicQuotient
import SaariVerification.PolynomialCoefficientBound

namespace SaariVerification.ProfilePolynomialWeight

open Polynomial DenseMonicQuotient
open scoped BigOperators

noncomputable section
variable {d : ℕ} {h : Fin (d+1) → ℤ[X]} (w : ℕ)

def weight {n : ℕ} (v : Fin n → ℤ[X]) := ∑ i, coefficientAbsSum (v i) * w^i.val

def size (v : DenseMonicQuotient h) := weight w v.coeffs

theorem size_zero : size w (0 : DenseMonicQuotient h) = 0 := by simp [size,weight,DenseMonicQuotient.coeffs_zero]

theorem size_C (c : ℤ[X]) : size w (DenseMonicQuotient.C (h := h) c) = coefficientAbsSum c := by
  unfold size weight
  rw [Finset.sum_eq_single (0 : Fin (d+1))]
  · change coefficientAbsSum ((ofConstant (h := h) c).coeffs 0) * _ = _
    simp [ofConstant]
  · intro i _ hn
    change coefficientAbsSum ((ofConstant (h := h) c).coeffs i) * _ = 0
    simp [ofConstant,hn]
  · simp

theorem size_add (x y : DenseMonicQuotient h) : size w (x+y) ≤ size w x + size w y := by
  simp only [size,weight,coeffs_add,← Finset.sum_add_distrib,← add_mul]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (coefficientAbsSum_add_le _ _)

theorem size_neg (x : DenseMonicQuotient h) : size w (-x) = size w x := by
  simp only [size,weight,coeffs_neg,coefficientAbsSum_neg]

theorem size_scale (c : ℤ[X]) (x : DenseMonicQuotient h) :
    size w (DenseMonicQuotient.scale c x) ≤ coefficientAbsSum c * size w x := by
  simp only [size,weight,scale,coeffs_ofFn,Finset.mul_sum,← mul_assoc]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (coefficientAbsSum_mul_le _ _)

private def shift (v : DenseMonicQuotient h) : Fin (d+1) → ℤ[X] :=
  Fin.cases 0 (fun i => v.coeffs i.castSucc)

private theorem weight_shift (x : DenseMonicQuotient h) :
    weight w (shift x) = w * weight w (fun i : Fin d => x.coeffs i.castSucc) := by
  unfold weight
  rw [Fin.sum_univ_succ]
  simp only [shift,Fin.cases_zero,coefficientAbsSum_zero,zero_mul,zero_add,Fin.cases_succ,
    Fin.val_succ,pow_succ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem shift_eq (x : DenseMonicQuotient h) (i : Fin (d+1)) :
    (mulX x).coeffs i = shift x i - x.coeffs (Fin.last d) * h i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [mulX,shift]
  · simp [mulX,shift]
    rfl

theorem size_mulX (hh : weight w h ≤ w^(d+1)) (x : DenseMonicQuotient h) :
    size w (mulX x) ≤ w*size w x := by
  have eq : size w x = weight w (fun i : Fin d => x.coeffs i.castSucc) +
      coefficientAbsSum (x.coeffs (Fin.last d)) * w^d := by
    unfold size weight
    rw [Fin.sum_univ_castSucc]
    rfl
  calc
    size w (mulX x) ≤ ∑ i, (coefficientAbsSum (shift x i) + coefficientAbsSum (x.coeffs (Fin.last d)) * coefficientAbsSum (h i)) * w^i.val := by
      unfold size weight
      apply Finset.sum_le_sum
      intro i _
      apply Nat.mul_le_mul_right
      rw [shift_eq,sub_eq_add_neg]
      exact (coefficientAbsSum_add_le _ _).trans (Nat.add_le_add_left
        (by rw [coefficientAbsSum_neg]; exact coefficientAbsSum_mul_le _ _) _)
    _ = weight w (shift x) + coefficientAbsSum (x.coeffs (Fin.last d)) * weight w h := by
      simp only [weight,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    _ ≤ _ := by
      rw [weight_shift,eq]
      calc
        _ ≤ w * weight w (fun i : Fin d => x.coeffs i.castSucc) +
            coefficientAbsSum (x.coeffs (Fin.last d)) * w^(d+1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _
        _ = _ := by rw [pow_succ]; ring

private def listWeight : List ℤ[X] → ℕ
  | [] => 0
  | x::xs => coefficientAbsSum x + w*listWeight xs

private theorem listWeight_ofFn {n : ℕ} (v : Fin n → ℤ[X]) : listWeight w (List.ofFn v) = weight w v := by
  induction n with
  | zero => simp [listWeight,weight]
  | succ n ih =>
    rw [List.ofFn_succ,listWeight,ih]
    unfold weight
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem size_mul (hh : weight w h ≤ w^(d+1)) (x y : DenseMonicQuotient h) :
    size w (x*y) ≤ size w x * size w y := by
  have step (xs : List ℤ[X]) : size w (multiplyCoefficients y xs) ≤ listWeight w xs * size w y := by
    induction xs with
    | nil => simp [multiplyCoefficients_nil,size_zero,listWeight]
    | cons c xs ih =>
      rw [multiplyCoefficients_cons,listWeight,add_mul,mul_assoc]
      exact (size_add w _ _).trans (Nat.add_le_add (size_scale w c y)
        ((size_mulX w hh _).trans (Nat.mul_le_mul_left _ ih)))
  simpa only [mul_eq_multiplyCoefficients,listWeight_ofFn,size] using step (List.ofFn x.coeffs)

theorem coeff_le (hw : 0 < w) (x : DenseMonicQuotient h) (i : Fin (d+1)) :
    coefficientAbsSum (x.coeffs i) ≤ size w x := by
  exact (Nat.le_mul_of_pos_right _ (pow_pos hw _)).trans (Finset.single_le_sum
    (f := fun j : Fin (d+1) => coefficientAbsSum (x.coeffs j) * w^j.val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

end
end SaariVerification.ProfilePolynomialWeight
