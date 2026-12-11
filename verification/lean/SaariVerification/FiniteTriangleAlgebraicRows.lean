import SaariVerification.DenseMonicQuotient
import SaariVerification.FiniteTriangleAngularChartLift
import SaariVerification.FiniteTriangleAngularCoefficientRows
import SaariVerification.FiniteTriangleBoundaryResidues

namespace SaariVerification.AngularAlgebraicRow

open Polynomial DenseMonicQuotient

def profileDegreePred (m : Bool) := if m then 11 else 1

def profileLow (m : Bool) (i : Fin (profileDegreePred m + 1)) : ℚ :=
  (if m then ([1,6,13,10,-5,-14,-13,-14,-5,10,13,6] : List ℚ) else [-1,-1]).getD i.val 0

abbrev Shape (m : Bool) := DenseMonicQuotient (profileLow m)

private theorem shape_modulus (m : Bool) :
    modulus (profileLow m) = (triangleTerminalProfilePolynomial m).map (Int.castRingHom ℚ) := by
  rw [modulus_eq_coefficients]
  cases m
  · change _ = (polynomialOfCoefficients ([-1,-1,1] : List ℤ)).map _
    rw [map_polynomialOfCoefficients]
    congr 1
  · change _ = (polynomialOfCoefficients ([1,6,13,10,-5,-14,-13,-14,-5,10,13,6,1] : List ℤ)).map _
    rw [map_polynomialOfCoefficients]
    congr 1

private def coordinates (m : Bool) (cs : List ℚ) : Shape m := ofFn fun i => cs.getD i.val 0

def chartT (m : Bool) : Shape m := coordinates m
  (if m then [64/3,250/3,317/3,2,-317/3,-250/3,-329/3,-238/3,52,328/3,176/3,32/3] else [-1,1])

def chartZ (m : Bool) : Shape m := coordinates m
  (if m then [67/9,250/9,317/9,2/3,-317/9,-250/9,-329/9,-238/9,52/3,328/9,176/9,32/9] else [0,1/3])

private def chartInverse (m : Bool) : Shape m := coordinates m
  (if m then [-4010/27,-16568/27,-7007/9,-21,21167/27,16360/27,21416/27,
              15916/27,-9902/27,-7178/9,-11662/27,-2132/27] else [2/3,-1/3])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
private theorem parameters_checked (m : Bool) :
    let r : Shape m := root
    chartInverse m * triangleChartDen m r = 1 ∧
    chartT m * triangleChartDen m r = triangleChartTNum m r ∧
    chartZ m * triangleChartDen m r = triangleChartZNum m r := by
  cases m <;> decide +kernel

noncomputable def specialize {K : Type*} [Field K] [CharZero K] (m : Bool) (a : K)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0) : Shape m →+* K :=
  (AdjoinRoot.lift (Rat.castHom K) a (by
    rw [shape_modulus, eval₂_map, Subsingleton.elim ((Rat.castHom K).comp (Int.castRingHom ℚ)) (Int.castRingHom K)]
    exact ha)).comp toAdjoinRoot

theorem specialize_root {K : Type*} [Field K] [CharZero K] (m : Bool) (a : K) (ha) :
    specialize m a ha root = a := by
  simp [specialize, AdjoinRoot.lift_root]

theorem specialize_parameters {K : Type*} [Field K] [CharZero K] (m : Bool) (a : K) (ha) :
    let f := specialize m a ha
    f (chartT m) = triangleChartTNum m a / triangleChartDen m a ∧
      f (chartZ m) = triangleChartZNum m a / triangleChartDen m a := by
  intro f
  have hr := specialize_root m a ha
  change f root = a at hr
  obtain ⟨hd,ht,hz⟩ := triangleChart_maps f m (root : Shape m)
  rw [hr] at hd ht hz
  obtain ⟨hi,hT,hZ⟩ := parameters_checked m
  have hi' := congrArg f hi
  rw [map_mul, hd, map_one] at hi'
  have hn := right_ne_zero_of_mul (hi'.trans_ne one_ne_zero)
  constructor
  · apply (eq_div_iff hn).2
    simpa only [map_mul, hd, ht] using congrArg f hT
  · apply (eq_div_iff hn).2
    simpa only [map_mul, hd, hz] using congrArg f hZ

/-- Decode each slope coefficient by Horner evaluation in the shape ring. -/
def decode (m : Bool) : List ℤ → Shape m
  | [] => 0
  | c :: cs => (c : Shape m) + mulX (decode m cs)

theorem decode_spec {K : Type*} [Field K] [CharZero K] (m : Bool) (a : K) (ha) (xs : List ℤ) :
    specialize m a ha (decode m xs) = (polynomialOfCoefficients xs).eval₂ (Int.castRingHom K) a := by
  induction xs with
  | nil => simp [decode, polynomialOfCoefficients]
  | cons c cs ih =>
    rw [decode, ← root_mul_eq_mulX, map_add, map_intCast, map_mul, specialize_root, ih,
      polynomialOfCoefficients, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
    rfl

/-- Coefficients below the implicit leading one of a monic boundary factor. -/
def factorDegreePred (i : Fin 7) : ℕ := finiteTriangleBoundaryFactorDegree i - 1
def factorLow (m : Bool) (i : Fin 7) (k : Fin (factorDegreePred i + 1)) : Shape m :=
  (finiteTriangleBoundaryFactorCoefficients (chartT m) (chartZ m) i).getD k.val 0

theorem factor_spec {K : Type*} [Field K] [CharZero K] (m : Bool) (a : K) (ha) (i : Fin 7) :
    (modulus (factorLow m i)).map (specialize m a ha) =
      finiteTriangleScaleBoundaryFactor (triangleChartTNum m a / triangleChartDen m a)
        (triangleChartZNum m a / triangleChartDen m a) i := by
  obtain ⟨ht, hz⟩ := specialize_parameters m a ha
  rw [← ht, ← hz, ← finiteTriangleBoundaryFactor_map, ← polynomialOfCoefficients_boundaryFactor,
    modulus_eq_coefficients]
  congr 2
  fin_cases i <;> rfl

theorem row_dvd {K : Type*} [Field K] [CharZero K] (m : Bool) (a : K)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0)
    (i : Fin 7) (k : ℕ) (cs : List (List ℤ))
    (hc : checkPower (factorLow m i) k (cs.map (decode m)) = true) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum m a / triangleChartDen m a)
      (triangleChartZNum m a / triangleChartDen m a) i ^ k ∣ triangleAngularExactRow a cs := by
  obtain ⟨w, hw⟩ := power_dvd_of_check _ _ _ hc
  refine ⟨w.map (specialize m a ha), ?_⟩
  have he := congrArg (Polynomial.map (specialize m a ha)) hw
  rw [Polynomial.map_mul, Polynomial.map_pow, factor_spec, map_polynomialOfCoefficients, List.map_map] at he
  simpa only [triangleAngularExactRow, Function.comp_def, decode_spec] using he

end SaariVerification.AngularAlgebraicRow
