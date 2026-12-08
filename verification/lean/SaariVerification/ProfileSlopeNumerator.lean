import SaariVerification.ProfilePolynomialWeight
import SaariVerification.ScalarVectorPolynomialModel
import SaariVerification.BoundedSlopePolynomial

namespace SaariVerification.ProfileSlope
open Polynomial
noncomputable section
variable {d : ℕ} (h : Fin (d+1) → ℤ)

def relationZ : Fin (d+1) → ℤ[X] := Polynomial.C ∘ h
def changeCoeffs : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
def relationQ : Fin (d+1) → ℚ[X] := changeCoeffs ∘ relationZ h
abbrev ZP := DenseMonicQuotient (relationZ h)
abbrev QP := DenseMonicQuotient (relationQ h)
abbrev VectorZ := DenseMonicQuotient h
abbrev Sample := ScalarVectorPolynomialModel.Model h

def evaluateInt (b : ℤ) : ZP h →+* VectorZ h :=
  DenseMonicQuotient.map (evalRingHom b) (fun _ => eval_C)
def liftRat : ZP h →+* QP h := DenseMonicQuotient.map changeCoeffs (fun _ => rfl)
def constRat : ℚ →+* QP h := DenseMonicQuotient.C.comp Polynomial.C

def Good (w : ℕ) : Prop := ProfilePolynomialWeight.weight w (relationZ h) ≤ w^(d+1)

structure Digits (b : ℤ) (w : ℕ) where
  poly : ZP h
  sample : Sample h
  bound : ℕ
  sampled : evaluateInt h b poly = ScalarVectorPolynomialModel.toVector h sample
  bounded : ProfilePolynomialWeight.size w poly ≤ bound

namespace Digits
variable {h} {b : ℤ} {w : ℕ}

def scalar (p : BoundedSlopePolynomial.Digits b) : Digits h b w where
  poly := DenseMonicQuotient.C p.polynomial
  sample := ScalarVectorPolynomialModel.ofScalar h p.value
  bound := p.bound
  sampled := by
    change DenseMonicQuotient.map _ _ (DenseMonicQuotient.C _) = DenseMonicQuotient.C _
    rw [DenseMonicQuotient.map_C]
    exact congrArg DenseMonicQuotient.C p.sampled
  bounded := (ProfilePolynomialWeight.size_C w p.polynomial).le.trans p.bounded

def root (good : Good h w) : Digits h b w where
  poly := DenseMonicQuotient.root
  sample := ScalarVectorPolynomialModel.ofVector h DenseMonicQuotient.root
  bound := w
  sampled := DenseMonicQuotient.map_root _ _
  bounded := by
    have he := ProfilePolynomialWeight.size_mulX w good (1 : ZP h)
    have h1 : ProfilePolynomialWeight.size w (1 : ZP h) = 1 := by
      change ProfilePolynomialWeight.size w (DenseMonicQuotient.C (h := relationZ h) (1 : ℤ[X])) = 1
      rw [ProfilePolynomialWeight.size_C, ← Polynomial.C_1 (R := ℤ),coefficientAbsSum_C]
      decide
    simpa only [h1,mul_one] using he

def add (x y : Digits h b w) : Digits h b w :=
  ⟨x.poly+y.poly,x.sample+y.sample,x.bound+y.bound,
    by rw [map_add,map_add,x.sampled,y.sampled],
    (ProfilePolynomialWeight.size_add w _ _).trans (Nat.add_le_add x.bounded y.bounded)⟩

def mul (good : Good h w) (x y : Digits h b w) : Digits h b w :=
  ⟨x.poly*y.poly,x.sample*y.sample,x.bound*y.bound,
    by rw [map_mul,map_mul,x.sampled,y.sampled],
    (ProfilePolynomialWeight.size_mul w good _ _).trans (Nat.mul_le_mul x.bounded y.bounded)⟩

def neg (x : Digits h b w) : Digits h b w :=
  ⟨-x.poly,-x.sample,x.bound,by rw [map_neg,map_neg,x.sampled],
    (ProfilePolynomialWeight.size_neg w _).le.trans x.bounded⟩

def scale (z : ℤ) (x : Digits h b w) : Digits h b w where
  poly := DenseMonicQuotient.scale (Polynomial.C z) x.poly
  sample := ScalarVectorPolynomialModel.ofScalar h z * x.sample
  bound := z.natAbs*x.bound
  sampled := by
    rw [← DenseMonicQuotient.C_mul_eq_scale, map_mul, map_mul, x.sampled]
    apply congrArg (· * (ScalarVectorPolynomialModel.toVector h) x.sample)
    exact (DenseMonicQuotient.map_C _ _ _).trans (congrArg DenseMonicQuotient.C (show (Polynomial.C z).eval b = z from eval_C))
  bounded := by
    have ht := ProfilePolynomialWeight.size_scale w (Polynomial.C z) x.poly
    rw [coefficientAbsSum_C] at ht
    exact ht.trans (Nat.mul_le_mul_left _ x.bounded)

theorem poly_eq_of_sample (x y : Digits h b w) (hw : 0 < w) (hb : b ≠ 0)
    (hs : x.bound+y.bound < b.natAbs)
    (he : ScalarVectorPolynomialModel.toVector h x.sample = ScalarVectorPolynomialModel.toVector h y.sample) :
    x.poly = y.poly := by
  have se := x.sampled.trans (he.trans y.sampled.symm)
  apply DenseMonicQuotient.ext
  intro i
  apply intPolynomial_eq_of_absSum_eval hb
  · exact (Nat.add_le_add ((ProfilePolynomialWeight.coeff_le w hw x.poly i).trans x.bounded)
      ((ProfilePolynomialWeight.coeff_le w hw y.poly i).trans y.bounded)).trans_lt hs
  · have hc := congrArg (fun v : VectorZ h => v.coeffs i) se
    simpa only [evaluateInt,DenseMonicQuotient.map_coeffs,coe_evalRingHom] using hc
end Digits
end
end SaariVerification.ProfileSlope
