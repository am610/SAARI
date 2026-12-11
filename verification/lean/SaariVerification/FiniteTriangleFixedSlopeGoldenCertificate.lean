import SaariVerification.FiniteTriangleFixedSlopeNonvanishing
import SaariVerification.FiniteTriangleVaryingConicExclusion
import SaariVerification.FiniteTriangleModularGolden004
import SaariVerification.FiniteTriangleModularGolden005
import SaariVerification.FiniteTriangleModularGolden006
import SaariVerification.FiniteTriangleModularGolden022
import SaariVerification.FiniteTriangleModularGolden023
import SaariVerification.FiniteTriangleModularGolden024

namespace SaariVerification.TriangleCoefficient

open scoped BigOperators
open Polynomial TriangleModularCertificates

local instance primeGoldenSlope_29 : Fact (Nat.Prime 29) := ⟨by norm_num⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem golden4_residue : FixedSlopeResidueNonzero 29 false (4 : ZMod 29) := by
  apply fixedSlopeResidue_of_certificate 29 (by decide) false 4 golden4 golden4_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, Bool.false_eq_true, if_false, triangleProportionalColumn, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 29 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, Bool.false_eq_true, if_false, triangleProportionalColumn, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 29 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem golden5_residue : FixedSlopeResidueNonzero 29 false (5 : ZMod 29) := by
  apply fixedSlopeResidue_of_certificate 29 (by decide) false 5 golden5 golden5_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, Bool.false_eq_true, if_false, triangleProportionalColumn, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 29 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, Bool.false_eq_true, if_false, triangleProportionalColumn, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 29 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem golden6_residue : FixedSlopeResidueNonzero 29 false (6 : ZMod 29) := by
  apply fixedSlopeResidue_of_certificate 29 (by decide) false 6 golden6 golden6_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, Bool.false_eq_true, if_false, triangleProportionalColumn, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 29 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, Bool.false_eq_true, if_false, triangleProportionalColumn, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 29 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem golden22_residue : FixedSlopeResidueNonzero 29 false (22 : ZMod 29) := by
  apply fixedSlopeResidue_of_certificate 29 (by decide) false 22 golden22 golden22_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, Bool.false_eq_true, if_false, triangleProportionalColumn, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 29 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, Bool.false_eq_true, if_false, triangleProportionalColumn, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 29 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem golden23_residue : FixedSlopeResidueNonzero 29 false (23 : ZMod 29) := by
  apply fixedSlopeResidue_of_certificate 29 (by decide) false 23 golden23 golden23_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, Bool.false_eq_true, if_false, triangleProportionalColumn, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 29 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, Bool.false_eq_true, if_false, triangleProportionalColumn, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 29 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem golden24_residue : FixedSlopeResidueNonzero 29 false (24 : ZMod 29) := by
  apply fixedSlopeResidue_of_certificate 29 (by decide) false 24 golden24 golden24_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, Bool.false_eq_true, if_false, triangleProportionalColumn, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 29 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, Bool.false_eq_true, if_false, triangleProportionalColumn, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 29 (by decide)]
    decide +kernel

theorem proportionalFixedSlopeNonvanishing (K : Type*) [Field K] [CharZero K] :
    NonzeroFixedSlopeProfile K false := by
  classical
  intro r hr
  have h (i : Fin 6) : FixedSlopeResidueNonzero 29 false (proportionalProfileResidues i) := by
    fin_cases i
    · exact golden4_residue
    · exact golden5_residue
    · exact golden6_residue
    · exact golden22_residue
    · exact golden23_residue
    · exact golden24_residue
  exact fixedSlopeFieldNonvanishing_of_split false (Int.castRingHom (ZMod 29))
    proportionalProfileResidues proportionalProfilePolynomial_split
    (fun i => (h i).choose) (fun i => (h i).choose_spec) r hr

end SaariVerification.TriangleCoefficient
