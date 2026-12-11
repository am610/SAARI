import SaariVerification.FiniteTriangleAlgebraicRows

namespace SaariVerification.AngularPackedRow

open Polynomial BivariateIdentityExpr

def profile (m : Bool) : List ℤ :=
  if m then [1,6,13,10,-5,-14,-13,-14,-5,10,13,6,1] else [-1,-1,1]

private theorem profile_eq (m : Bool) : polynomialOfCoefficients (profile m) = triangleTerminalProfilePolynomial m := by
  cases m <;> rfl

private noncomputable def specialize {K : Type*} [Field K] (a : K) (e : BivariateIdentityExpr) : K[X] :=
  e.polynomial.map (eval₂RingHom (Int.castRingHom K) a)

private theorem specialize_rows {K : Type*} [Field K] (a : K) (cs : List (List ℤ)) :
    specialize a (.rows cs) = triangleAngularExactRow a cs := by
  simp only [specialize, polynomial, bivariateOfCoefficientRows, map_polynomialOfCoefficients,
    List.map_map, Function.comp_def, triangleAngularExactRow]
  rfl

private theorem specialize_scalar {K : Type*} [Field K] (a : K) (w : ℤ) :
    specialize a (.rows [[w]]) = C (w : K) := by
  rw [specialize_rows]
  simp only [triangleAngularExactRow, polynomialOfCoefficients, List.map_cons, List.map_nil,
    mul_zero, add_zero, eval₂_C, Int.coe_castRingHom]

theorem normalized {K : Type*} [Field K] [CharZero K] (m : Bool) (a : K)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0)
    (i : Fin 7) (cs : List (List ℤ)) (s : ℤ)
    (hc : cs.map (AngularAlgebraicRow.decode m) =
      (finiteTriangleBoundaryFactorCoefficients (AngularAlgebraicRow.chartT m) (AngularAlgebraicRow.chartZ m) i).map
        (fun x => (s : AngularAlgebraicRow.Shape m) * x)) :
    triangleAngularExactRow a cs = C (s : K) *
      finiteTriangleScaleBoundaryFactor (triangleChartTNum m a / triangleChartDen m a)
        (triangleChartZNum m a / triangleChartDen m a) i := by
  let f := AngularAlgebraicRow.specialize m a ha
  obtain ⟨ht, hz⟩ := AngularAlgebraicRow.specialize_parameters m a ha
  have he := congrArg (fun xs => (polynomialOfCoefficients xs).map f) hc
  dsimp only at he
  simp only [map_polynomialOfCoefficients] at he
  simp only [List.map_map, Function.comp_def, f, AngularAlgebraicRow.decode_spec, map_mul, map_intCast] at he
  rw [← ht, ← hz, ← finiteTriangleBoundaryFactor_map, ← polynomialOfCoefficients_boundaryFactor,
    map_polynomialOfCoefficients]
  change triangleAngularExactRow a cs = _ at he
  rw [he]
  generalize finiteTriangleBoundaryFactorCoefficients (AngularAlgebraicRow.chartT m) (AngularAlgebraicRow.chartZ m) i = xs
  induction xs with
  | nil => simp [polynomialOfCoefficients]
  | cons c xs ih =>
    simp only [List.map_cons, polynomialOfCoefficients, map_mul, ih]
    ring

/-- An integer polynomial identity modulo the profile identifies the product in any characteristic-zero specialization. -/
theorem product {K : Type*} [Field K] (m : Bool) (a : K)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0)
    (cs ds qs carry : List (List ℤ)) (w : ℤ) (k step : ℕ) (base : ℤ)
    (hBase : base ≠ 0)
    (hA : cs.length - 1 < step) (hB : k * (ds.length-1) + (qs.length-1) < step)
    (hCarry : carry.length-1 < step)
    (hBound : w.natAbs * coefficientRowsAbsSum cs +
      (coefficientRowsAbsSum ds ^ k * coefficientRowsAbsSum qs +
       ((profile m).map Int.natAbs).sum * coefficientRowsAbsSum carry) < base.natAbs)
    (hValue : w * packedRowsValue step base cs = packedRowsValue step base ds ^ k * packedRowsValue step base qs +
      hornerCoefficients (base ^ step) (profile m) * packedRowsValue step base carry) :
    C (w : K) * triangleAngularExactRow a cs =
      triangleAngularExactRow a ds ^ k * triangleAngularExactRow a qs := by
  let lhs : BivariateIdentityExpr := .mul (.rows [[w]]) (.rows cs)
  let rhs : BivariateIdentityExpr := .mul (.pow (.rows ds) k) (.rows qs)
  have he := map_eq_of_profile_packed (profile m) lhs rhs (.rows carry) step base hBase
    (by simpa [lhs, degreeBound] using hA) hB hCarry
    (by simpa [lhs, rhs, coefficientBound, coefficientRowsAbsSum] using hBound)
    (by simpa [lhs, rhs, packedValue, packedRowsValue, hornerCoefficients] using hValue)
  have hroot : (polynomialOfCoefficients (profile m)).eval₂ (Int.castRingHom K) a = 0 := by rwa [profile_eq]
  let f := AdjoinRoot.lift (Int.castRingHom K) a hroot
  have hh := congrArg (Polynomial.map f) he
  have hl : f.comp (AdjoinRoot.mk (polynomialOfCoefficients (profile m))) = eval₂RingHom (Int.castRingHom K) a := by
    exact RingHom.ext fun p => AdjoinRoot.lift_mk hroot p
  simp only [Polynomial.map_map, hl] at hh
  change specialize a lhs = specialize a rhs at hh
  have mul_s (x y : BivariateIdentityExpr) : specialize a (.mul x y) = specialize a x * specialize a y :=
    Polynomial.map_mul _
  have pow_s (x : BivariateIdentityExpr) (n : ℕ) : specialize a (.pow x n) = specialize a x ^ n :=
    Polynomial.map_pow _ _
  rw [show lhs = .mul (.rows [[w]]) (.rows cs) from rfl, mul_s, specialize_scalar, specialize_rows,
    show rhs = .mul (.pow (.rows ds) k) (.rows qs) from rfl, mul_s, pow_s, specialize_rows,
    specialize_rows] at hh
  exact hh


theorem dvd_of_product {K : Type*} [Field K] [CharZero K] (F P D Q : K[X]) (n : ℕ) (w s : ℤ)
    (hw : w ≠ 0) (hd : D = C (s : K) * F ^ n) (h : C (w : K) * P = D * Q) : F ^ n ∣ P := by
  have hn : (w : K) ≠ 0 := by exact_mod_cast hw
  refine ⟨C (w : K)⁻¹ * (C (s : K) * Q), ?_⟩
  calc
    _ = C (w : K)⁻¹ * (C (w : K) * P) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
    _ = _ := by rw [h, hd]; ring

/-- An integer identity modulo the shape equation certifies a full factor power.
The nonzero integer multiplying the input clears all rational denominators. -/
theorem row_dvd {K : Type*} [Field K] [CharZero K] (m : Bool) (a : K)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0)
    (i : Fin 7) (cs ds qs carry : List (List ℤ)) (s w : ℤ) (k step : ℕ) (base : ℤ)
    (hw : w ≠ 0)
    (hD : triangleAngularExactRow a ds = C (s : K) *
      finiteTriangleScaleBoundaryFactor (triangleChartTNum m a / triangleChartDen m a)
        (triangleChartZNum m a / triangleChartDen m a) i)
    (hBase : base ≠ 0)
    (hA : cs.length - 1 < step) (hB : k * (ds.length-1) + (qs.length-1) < step)
    (hCarry : carry.length-1 < step)
    (hBound : w.natAbs * coefficientRowsAbsSum cs +
      (coefficientRowsAbsSum ds ^ k * coefficientRowsAbsSum qs +
       ((profile m).map Int.natAbs).sum * coefficientRowsAbsSum carry) < base.natAbs)
    (hValue : w * packedRowsValue step base cs = packedRowsValue step base ds ^ k * packedRowsValue step base qs +
      hornerCoefficients (base ^ step) (profile m) * packedRowsValue step base carry) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum m a / triangleChartDen m a)
      (triangleChartZNum m a / triangleChartDen m a) i ^ k ∣ triangleAngularExactRow a cs := by
  have hh := product m a ha cs ds qs carry w k step base hBase hA hB hCarry hBound hValue
  rw [hD, mul_pow] at hh
  have hn : (w : K) ≠ 0 := by exact_mod_cast hw
  refine ⟨C (w : K)⁻¹ * (C (s : K) ^ k * triangleAngularExactRow a qs), ?_⟩
  calc
    _ = C (w : K)⁻¹ * (C (w : K) * triangleAngularExactRow a cs) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
    _ = _ := by rw [hh]; ring

end SaariVerification.AngularPackedRow
