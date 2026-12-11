import SaariVerification.FiniteTriangleIndependentPhysicalData
import SaariVerification.ProfileSlopePolynomial

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
open Polynomial TriangleCoefficient
noncomputable section

def coefficients : Fin 12 → ℤ := ![1,6,13,10,-5,-14,-13,-14,-5,10,13,6]
def radix : ℤ := 2^8192
def radius : ℕ := 32
instance : Fact (ProfileSlope.Good coefficients radius) := ⟨by
  unfold ProfileSlope.Good ProfilePolynomialWeight.weight ProfileSlope.relationZ
  simp only [Function.comp_apply,coefficientAbsSum_C]
  decide +kernel⟩
abbrev B := ProfileSlope.Model coefficients radix radius

private def vector (v : A) : DenseMonicQuotient relation := v
private def denOf (v : A) := Finset.univ.lcm fun i => ((vector v).coeffs i).den
private theorem den_dvd (v : A) (i : Fin 12) : ((vector v).coeffs i).den ∣ denOf v :=
  Finset.dvd_lcm (Finset.mem_univ i)
private theorem den_pos (v : A) : denOf v ≠ 0 := by
  intro hh
  obtain ⟨i,_,hi⟩ := Finset.lcm_eq_zero_iff.mp hh
  exact ((vector v).coeffs i).den_nz hi
private def scaled (v : A) (i : Fin 12) : ℤ :=
  let c := (vector v).coeffs i
  c.num * ((denOf v/c.den : ℕ) : ℤ)

private def shapeRaw (v : A) : ProfileSlope.Raw coefficients radix radius where
  num :=
    { poly := DenseMonicQuotient.ofFn fun i => Polynomial.C (scaled v i)
      sample := ScalarVectorPolynomialModel.ofVector coefficients (DenseMonicQuotient.ofFn (scaled v))
      bound := ∑ i, (scaled v i).natAbs * radius^i.val
      sampled := by
        apply DenseMonicQuotient.ext
        intro i
        change (DenseMonicQuotient.map _ _ (DenseMonicQuotient.ofFn _)).coeffs i = (DenseMonicQuotient.ofFn (h := coefficients) _).coeffs i
        simp only [DenseMonicQuotient.map_coeffs,DenseMonicQuotient.coeffs_ofFn,coe_evalRingHom,eval_C]
      bounded := by simp only [ProfilePolynomialWeight.size,ProfilePolynomialWeight.weight,DenseMonicQuotient.coeffs_ofFn,coefficientAbsSum_C,le_refl] }
  den := denOf v
  den_ne := den_pos v

private theorem compatible (i : Fin 12) : Polynomial.C (relation i) =
    ProfileSlope.relationQ coefficients i := by
  change _ = (Polynomial.C (coefficients i)).map (Int.castRingHom ℚ)
  rw [Polynomial.map_C]
  apply congrArg Polynomial.C
  fin_cases i <;> decide +kernel

private def shapeMap : A →+* ProfileSlope.QP coefficients :=
  DenseMonicQuotient.map Polynomial.C compatible

private theorem scaled_quotient (v : A) (i : Fin 12) :
    (scaled v i : ℚ) * ((denOf v : ℚ)⁻¹) = (vector v).coeffs i := by
  let r := (vector v).coeffs i
  have hx : ((denOf v/r.den : ℕ) : ℚ) * (r.den : ℚ) = denOf v := by
    exact_mod_cast Nat.div_mul_cancel (den_dvd v i)
  have hn : (denOf v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (den_pos v)
  have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  change ((r.num * ((denOf v/r.den : ℕ) : ℤ) : ℤ) : ℚ) * ((denOf v : ℚ)⁻¹) = r
  rw [Int.cast_mul,Int.cast_natCast]
  apply Eq.trans _ r.num_div_den
  field_simp [hn,hd]
  linear_combination (r.num : ℚ) * hx

private theorem shapeVal (v : A) : (shapeRaw v).val = shapeMap v := by
  apply DenseMonicQuotient.ext
  intro i
  change ((ProfileSlope.liftRat coefficients (DenseMonicQuotient.ofFn fun j => Polynomial.C (scaled v j))) *
    (DenseMonicQuotient.C (Polynomial.C ((denOf v : ℚ)⁻¹)))).coeffs i = (DenseMonicQuotient.map Polynomial.C compatible (vector v)).coeffs i
  rw [mul_comm,DenseMonicQuotient.C_mul_eq_scale]
  simp only [DenseMonicQuotient.scale,DenseMonicQuotient.coeffs_ofFn,ProfileSlope.liftRat,DenseMonicQuotient.map_coeffs,
    ProfileSlope.changeCoeffs]
  change Polynomial.C ((denOf v : ℚ)⁻¹) * (Polynomial.C (scaled v i)).map (Int.castRingHom ℚ) = _
  rw [Polynomial.map_C,← Polynomial.C_mul]
  exact congrArg Polynomial.C ((mul_comm _ _).trans (scaled_quotient v i))

def liftShape : A →+* B where
  toFun v := ProfileSlope.mk (shapeRaw v)
  map_zero' := ProfileSlope.injective ((shapeVal 0).trans ((map_zero shapeMap).trans (ProfileSlope.toPolynomial.map_zero).symm))
  map_one' := ProfileSlope.injective ((shapeVal 1).trans ((map_one shapeMap).trans (ProfileSlope.toPolynomial.map_one).symm))
  map_add' u v := by
    apply ProfileSlope.injective
    change (shapeRaw (u+v)).val = ProfileSlope.toPolynomial (ProfileSlope.mk (shapeRaw u) + ProfileSlope.mk (shapeRaw v))
    rw [shapeVal,shapeMap.map_add, (ProfileSlope.toPolynomial (h := coefficients) (b := radix) (w := radius)).map_add]
    exact congrArg₂ (· + ·) (shapeVal u).symm (shapeVal v).symm
  map_mul' u v := by
    apply ProfileSlope.injective
    change (shapeRaw (u*v)).val = ProfileSlope.toPolynomial (ProfileSlope.mk (shapeRaw u) * ProfileSlope.mk (shapeRaw v))
    rw [shapeVal,shapeMap.map_mul, (ProfileSlope.toPolynomial (h := coefficients) (b := radix) (w := radius)).map_mul]
    exact congrArg₂ (· * ·) (shapeVal u).symm (shapeVal v).symm

def qVar : B := ProfileSlope.X
def baseRat : ℚ →+* B := ProfileSlope.rational

theorem specialization {K : Type} [Field K] [CharZero K] (a q : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    ∃ e : B →+* K, (∀ v, e (liftShape v) = evaluate a ha v) ∧ e qVar = q := by
  let f := Polynomial.eval₂RingHom (Rat.castHom K) q
  have hv : (DenseMonicQuotient.modulus relation).eval₂ (f.comp Polynomial.C) a = 0 := by
    rw [show f.comp Polynomial.C = Rat.castHom K from Subsingleton.elim _ _,
      relation_eq,Polynomial.eval₂_map,
      show (Rat.castHom K).comp (Int.castRingHom ℚ) = Int.castRingHom K from Subsingleton.elim _ _]
    exact ha
  have hr : (DenseMonicQuotient.modulus (ProfileSlope.relationQ coefficients)).eval₂ f a = 0 := by
    rw [← DenseMonicQuotient.map_modulus Polynomial.C compatible,Polynomial.eval₂_map]
    exact hv
  let g := DenseMonicQuotient.specialize f a hr
  let e : B →+* K := g.comp (ProfileSlope.toPolynomial (h := coefficients) (b := radix) (w := radius))
  refine ⟨e,?_,?_⟩
  · intro v
    change g (ProfileSlope.toPolynomial (liftShape v)) = _
    rw [show ProfileSlope.toPolynomial (liftShape v) = shapeMap v from shapeVal v]
    have eh := DenseMonicQuotient.specialize_map Polynomial.C compatible f a hr hv (vector v)
    apply eh.trans
    clear eh
    revert hv
    rw [show f.comp Polynomial.C = Rat.castHom K from Subsingleton.elim _ _]
    intro _
    rfl
  · change g (ProfileSlope.toPolynomial (ProfileSlope.X : B)) = q
    rw [ProfileSlope.toPolynomial_X]
    exact (DenseMonicQuotient.specialize_C f a hr _).trans (Polynomial.eval₂_X _ _)
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
