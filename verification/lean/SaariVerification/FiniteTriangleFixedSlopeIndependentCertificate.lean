import SaariVerification.FiniteTriangleFixedSlopeNonvanishing
import SaariVerification.FiniteTriangleVaryingConicExclusion
import SaariVerification.FiniteTriangleModularIndependent050
import SaariVerification.FiniteTriangleModularIndependent055
import SaariVerification.FiniteTriangleModularIndependent061
import SaariVerification.FiniteTriangleModularIndependent069
import SaariVerification.FiniteTriangleModularIndependent098
import SaariVerification.FiniteTriangleModularIndependent131
import SaariVerification.FiniteTriangleModularIndependent257
import SaariVerification.FiniteTriangleModularIndependent290
import SaariVerification.FiniteTriangleModularIndependent319
import SaariVerification.FiniteTriangleModularIndependent327
import SaariVerification.FiniteTriangleModularIndependent333
import SaariVerification.FiniteTriangleModularIndependent338

namespace SaariVerification.TriangleCoefficient

open scoped BigOperators
open Polynomial TriangleModularCertificates

local instance primeIndependentSlope_389 : Fact (Nat.Prime 389) := ⟨by norm_num⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem independent50_residue : FixedSlopeResidueNonzero 389 true (50 : ZMod 389) := by
  apply fixedSlopeResidue_of_certificate 389 (by decide) true 50 independent50 independent50_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem independent55_residue : FixedSlopeResidueNonzero 389 true (55 : ZMod 389) := by
  apply fixedSlopeResidue_of_certificate 389 (by decide) true 55 independent55 independent55_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem independent61_residue : FixedSlopeResidueNonzero 389 true (61 : ZMod 389) := by
  apply fixedSlopeResidue_of_certificate 389 (by decide) true 61 independent61 independent61_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem independent69_residue : FixedSlopeResidueNonzero 389 true (69 : ZMod 389) := by
  apply fixedSlopeResidue_of_certificate 389 (by decide) true 69 independent69 independent69_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem independent98_residue : FixedSlopeResidueNonzero 389 true (98 : ZMod 389) := by
  apply fixedSlopeResidue_of_certificate 389 (by decide) true 98 independent98 independent98_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem independent131_residue : FixedSlopeResidueNonzero 389 true (131 : ZMod 389) := by
  apply fixedSlopeResidue_of_certificate 389 (by decide) true 131 independent131 independent131_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem independent257_residue : FixedSlopeResidueNonzero 389 true (257 : ZMod 389) := by
  apply fixedSlopeResidue_of_certificate 389 (by decide) true 257 independent257 independent257_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem independent290_residue : FixedSlopeResidueNonzero 389 true (290 : ZMod 389) := by
  apply fixedSlopeResidue_of_certificate 389 (by decide) true 290 independent290 independent290_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem independent319_residue : FixedSlopeResidueNonzero 389 true (319 : ZMod 389) := by
  apply fixedSlopeResidue_of_certificate 389 (by decide) true 319 independent319 independent319_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem independent327_residue : FixedSlopeResidueNonzero 389 true (327 : ZMod 389) := by
  apply fixedSlopeResidue_of_certificate 389 (by decide) true 327 independent327 independent327_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem independent333_residue : FixedSlopeResidueNonzero 389 true (333 : ZMod 389) := by
  apply fixedSlopeResidue_of_certificate 389 (by decide) true 333 independent333 independent333_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel

set_option maxRecDepth 11000 in
set_option maxHeartbeats 12000000 in
private theorem independent338_residue : FixedSlopeResidueNonzero 389 true (338 : ZMod 389) := by
  apply fixedSlopeResidue_of_certificate 389 (by decide) true 338 independent338 independent338_verified
  · rw [eval₂_profileBasicFactors]
    decide +kernel
  · simp only [ConicDenominatorsNonzero, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel
  · simp only [fixedSlopeFieldData, conicFieldData, normalizedProfileColumns, if_true, triangleIndependentColumns, triangleNormalizedReciprocals, triangleColumnFromDifferences, TriangleJetSeed.secondPlusDeterminant, triangleWeightedForce, div_eq_mul_inv, ← zmodFermatInverse_eq 389 (by decide)]
    decide +kernel

theorem independentFixedSlopeNonvanishing (K : Type*) [Field K] [CharZero K] :
    NonzeroFixedSlopeProfile K true := by
  classical
  intro r hr
  have h (i : Fin 12) : FixedSlopeResidueNonzero 389 true (independentProfileResidues i) := by
    fin_cases i
    · exact independent50_residue
    · exact independent55_residue
    · exact independent61_residue
    · exact independent69_residue
    · exact independent98_residue
    · exact independent131_residue
    · exact independent257_residue
    · exact independent290_residue
    · exact independent319_residue
    · exact independent327_residue
    · exact independent333_residue
    · exact independent338_residue
  exact fixedSlopeFieldNonvanishing_of_split true (Int.castRingHom (ZMod 389))
    independentProfileResidues independentProfilePolynomial_split
    (fun i => (h i).choose) (fun i => (h i).choose_spec) r hr

end SaariVerification.TriangleCoefficient
