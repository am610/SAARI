import SaariVerification.DenseMonicQuotient
import SaariVerification.SignedPolynomialEvaluation
import Mathlib.Data.List.GetD

namespace SaariVerification.DenseMonicQuotient
variable {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} {h : Fin (d+1) → R}

/-- A coefficient list shorter than the modulus embeds by zero padding. -/
theorem ofFn_short_ints (zs : List ℤ) (hlen : zs.length ≤ d+1) :
    ofFn (h := h) (fun i => (zs.getD i.val 0 : R)) =
      evaluateCoefficients (Int.castRingHom _) root zs := by
  induction zs with
  | nil =>
    apply ext
    intro i
    rw [coeffs_ofFn]
    change ((0 : ℤ) : R) = (0 : DenseMonicQuotient h).coeffs i
    simp [coeffs_zero]
  | cons z zs ih =>
    have htail : zs.length ≤ d := by simpa using hlen
    change _ = (z : DenseMonicQuotient h) + root * _
    rw [← ih (by omega),root_mul_eq_mulX]
    apply ext
    intro i
    rw [coeffs_ofFn,coeffs_add,← map_intCast (C (h := h)) z]
    rw [show C (h := h) (z : R) = ofFn (h := h) (fun k => if k.val = 0 then (z : R) else 0) from rfl]
    simp only [mulX,coeffs_ofFn,Fin.val_last,List.getD_eq_default _ _ htail,Int.cast_zero,zero_mul,sub_zero]
    cases he : i.val with
    | zero => simp [List.getD_cons_zero]
    | succ n => simp [List.getD_cons_succ]

end SaariVerification.DenseMonicQuotient
