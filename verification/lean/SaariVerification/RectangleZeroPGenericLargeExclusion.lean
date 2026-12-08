import SaariVerification.RectangleZeroPGenericCertificates
import SaariVerification.PolynomialSylvesterUnit

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates
set_option maxRecDepth 8192

private instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩
private abbrev reduction := Int.castRingHom (ZMod 101)
private noncomputable abbrev L := pZeroLargeParameterPolynomial.map reduction
private abbrev QuotientRing := AdjoinRoot L
private noncomputable def e : ℤ[X] →+* QuotientRing :=
  (AdjoinRoot.mk L).comp (Polynomial.mapRingHom reduction)

private theorem reduced_parameter_degree : L.natDegree = 347 := by
  change (pZeroLargeParameterPolynomial.map reduction).natDegree = _
  rw [pZeroLargeParameterPolynomial_reduction]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_polynomialOfCoefficients_le
    simpa only [List.length_map] using (by decide : pZeroLargeParameter.length ≤ 347 + 1)
  · rw [coeff_polynomialOfCoefficients]
    decide +kernel

private theorem quotient_nontrivial : Nontrivial QuotientRing := by
  apply AdjoinRoot.nontrivial
  have hL : L ≠ 0 := by
    intro h
    have he := reduced_parameter_degree
    rw [h, natDegree_zero] at he
    exact (by decide : (0 : ℕ) ≠ 347) he
  rw [degree_eq_natDegree hL, reduced_parameter_degree]
  decide

private theorem parameter_evaluation_zero : e pZeroLargeParameterPolynomial = 0 :=
  AdjoinRoot.mk_self (f := L)

private theorem prime_evaluation_zero : e (101 : ℤ[X]) = 0 := by
  change AdjoinRoot.mk L ((101 : ℤ[X]).map reduction) = 0
  rw [Polynomial.map_ofNat]
  change AdjoinRoot.mk L (C (101 : ZMod 101)) = 0
  rw [AdjoinRoot.mk_C]
  have h : (101 : ZMod 101) = 0 := by decide
  rw [h, map_zero]

private theorem genericSixthDegree : pZeroGenericSixthPolynomial.natDegree ≤ 4 := by
  apply natDegree_polynomialOfCoefficients_le
  simpa only [List.length_map] using (by decide : pZeroGenericSixthRows.length ≤ 4 + 1)

private theorem genericTenthDegree : pZeroGenericTenthPolynomial.natDegree ≤ 8 := by
  apply natDegree_polynomialOfCoefficients_le
  simpa only [List.length_map] using (by decide : pZeroGenericTenthRows.length ≤ 8 + 1)

private noncomputable def genericLargeSylvester : ℤ[X] :=
  (polynomialSylvesterMatrix pZeroGenericSixthPolynomial pZeroGenericTenthPolynomial 4 8).det

/-- An integer lift of the modular Bézout relation and of the fourth
coefficient inverse excludes common roots at the large parameter. -/
theorem zeroP_generic_large_no_common_root_of_lifts
    (a b k m : ℤ[X][X]) (v k₀ m₀ : ℤ[X])
    (hBez : a * pZeroGenericSixthPolynomial + b * pZeroGenericTenthPolynomial =
      1 + C pZeroLargeParameterPolynomial * k + 101 * m)
    (hLead : v * pZeroGenericSixthPolynomial.coeff 4 =
      1 + pZeroLargeParameterPolynomial * k₀ + 101 * m₀)
    (t r : ℂ) (ht : pZeroLargeParameterPolynomial.eval₂ (Int.castRingHom ℂ) t = 0)
    (h6 : pZeroGenericSixthPolynomial.eval₂ (eval₂RingHom (Int.castRingHom ℂ) t) r = 0)
    (h10 : pZeroGenericTenthPolynomial.eval₂ (eval₂RingHom (Int.castRingHom ℂ) t) r = 0) : False := by
  letI : Nontrivial QuotientRing := quotient_nontrivial
  let E := Polynomial.mapRingHom e
  have hz₁ : E (C pZeroLargeParameterPolynomial) = 0 := by
    rw [coe_mapRingHom, map_C, parameter_evaluation_zero, C_0]
  have hz₂ : E 101 = 0 := by
    change E (C (101 : ℤ[X])) = 0
    rw [coe_mapRingHom, map_C, prime_evaluation_zero, C_0]
  have hCoprime : IsCoprime (pZeroGenericSixthPolynomial.map e) (pZeroGenericTenthPolynomial.map e) := by
    refine ⟨E a, E b, ?_⟩
    have h := congrArg E hBez
    simpa only [map_add, map_mul, map_one, hz₁, hz₂, zero_mul, add_zero] using h
  have hUnit : IsUnit ((pZeroGenericSixthPolynomial.map e).coeff 4) := by
    rw [coeff_map]
    refine isUnit_iff_exists_inv.mpr ⟨e v, ?_⟩
    rw [mul_comm, ← map_mul, hLead]
    simp only [map_add, map_mul, map_one, parameter_evaluation_zero, prime_evaluation_zero, zero_mul, add_zero]
  have hDegree : (pZeroGenericSixthPolynomial.map e).natDegree = 4 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans genericSixthDegree) hUnit.ne_zero
  have hLead' : IsUnit (pZeroGenericSixthPolynomial.map e).leadingCoeff := by
    rwa [leadingCoeff, hDegree]
  have hDet : IsUnit (e genericLargeSylvester) := by
    rw [genericLargeSylvester, e.map_det, polynomialSylvesterMatrix_map]
    exact polynomialSylvester_det_isUnit_of_isCoprime _ _ 4 8 (by decide) (by decide) hDegree
      (natDegree_map_le.trans genericTenthDegree) hLead' hCoprime
  have hModular : IsCoprime L (genericLargeSylvester.map reduction) :=
    isCoprime_of_adjoinRoot_isUnit _ _ hDet
  exact no_common_complex_root_of_modular_coprime _ _ pZeroLargeParameterPolynomial_leading_ne_zero
    hModular t ht (polynomialSylvester_map_det_eq_zero_of_common_root _ _ _ 4 8 (by decide)
      genericSixthDegree genericTenthDegree r h6 h10)

end SaariVerification.NewtonianTrajectory.RectangleCertificate
