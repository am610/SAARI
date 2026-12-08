import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Derivation.Basic

/-!
Over a differential field, a family independent over its field of
constants has a nonzero Wronskian.
-/
namespace SaariVerification

open scoped BigOperators Matrix

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The square matrix of successive derivatives, starting at order zero. -/
def derivationWronskian (D : Derivation k K K) {n : ℕ} (f : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (D : K → K)^[i.val] (f j)

/-- A Wronskian on a family linearly independent over the field of constants
    is nonsingular. A normalized relation among its columns would
    differentiate to a relation among the columns of a smaller Wronskian. -/
theorem derivationWronskian_det_ne_zero (D : Derivation k K K)
    (hConstants : ∀ z : K, D z = 0 → z ∈ (algebraMap k K).range)
    {n : ℕ} (f : Fin n → K) (hf : LinearIndependent k f) :
    (derivationWronskian D f).det ≠ 0 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let d : K → K := D
    let M := derivationWronskian D f
    let N := derivationWronskian D (fun j : Fin n => f j.castSucc)
    have hN : N.det ≠ 0 := ih _ (hf.comp Fin.castSucc (Fin.castSucc_injective n))
    intro hM
    obtain ⟨a, ha, hMa⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
    change M *ᵥ a = 0 at hMa
    have hLast : a (Fin.last n) ≠ 0 := by
      intro hLastZero
      have hz : N *ᵥ (fun j : Fin n => a j.castSucc) = 0 := by
        ext i
        have he := congrFun hMa i.castSucc
        change (∑ j : Fin (n + 1), d^[i.val] (f j) * a j) = 0 at he
        rw [Fin.sum_univ_castSucc, hLastZero, mul_zero, add_zero] at he
        exact he
      have hg := Matrix.eq_zero_of_mulVec_eq_zero hN hz
      apply ha
      funext j
      exact Fin.lastCases hLastZero (fun i => congrFun hg i) j
    let b : Fin (n + 1) → K := (a (Fin.last n))⁻¹ • a
    have hMb : M *ᵥ b = 0 := by
      rw [show b = (a (Fin.last n))⁻¹ • a from rfl, Matrix.mulVec_smul, hMa, smul_zero]
    have hbLast : b (Fin.last n) = 1 := by
      change (a (Fin.last n))⁻¹ * a (Fin.last n) = 1
      exact inv_mul_cancel₀ hLast
    have hEq (i : Fin (n + 1)) : (∑ j, d^[i.val] (f j) * b j) = 0 :=
      congrFun hMb i
    have hd (i : Fin n) : (∑ j : Fin n, d^[i.val] (f j.castSucc) * D (b j.castSucc)) = 0 := by
      have hDiff := congrArg D (hEq i.castSucc)
      simp only [map_zero, map_sum, D.leibniz, smul_eq_mul, Fin.coe_castSucc] at hDiff
      rw [Finset.sum_add_distrib] at hDiff
      have hShift : (∑ j : Fin (n + 1), b j * D (d^[i.val] (f j))) = 0 := by
        simpa only [Fin.val_succ, Function.iterate_succ_apply', mul_comm] using hEq i.succ
      rw [hShift, add_zero, Fin.sum_univ_castSucc, hbLast, D.map_one_eq_zero,
        mul_zero, add_zero] at hDiff
      exact hDiff
    have hDb : N *ᵥ (fun j : Fin n => D (b j.castSucc)) = 0 := funext hd
    have hZero := Matrix.eq_zero_of_mulVec_eq_zero hN hDb
    have hConst (j : Fin (n + 1)) : D (b j) = 0 := by
      refine Fin.lastCases ?_ (fun i => congrFun hZero i) j
      rw [hbLast, D.map_one_eq_zero]
    choose c hc using fun j => hConstants (b j) (hConst j)
    have hRelation : (∑ j, c j • f j) = 0 := by
      simpa only [Algebra.smul_def, hc, mul_comm] using hEq 0
    have hCoeff := (Fintype.linearIndependent_iff.mp hf) c hRelation (Fin.last n)
    have hOne := hc (Fin.last n)
    rw [hCoeff, map_zero, hbLast] at hOne
    exact zero_ne_one hOne

end SaariVerification
