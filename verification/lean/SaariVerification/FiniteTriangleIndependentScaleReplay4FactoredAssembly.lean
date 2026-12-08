import SaariVerification.FiniteTriangleIndependentScaleReplay4ScaledSteps
import SaariVerification.FiniteTriangleIndependentScaleReplay4Det8
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredDeterminant0
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredScale0
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredContent0
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredLeading0
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredScale1
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredContent1
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredLeading1
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredScale2
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredContent2
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredLeading2
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredScale3
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredContent3
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredLeading3
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredScale4
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredContent4
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredLeading4
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredScale5
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredContent5
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredLeading5
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredScale6
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredContent6
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredLeading6
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredScale7
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredContent7
import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredLeading7

namespace SaariVerification.FiniteTriangleIndependentScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

local instance : Fact (Nat.Prime 113) := ⟨by decide⟩

open scoped BigOperators

private noncomputable def D : ℕ → Residue[X]
  | 0 => (polynomialSylvesterMatrix (pair0.reduce 113) (pair1.reduce 113) 14 8).det
  | 1 => (polynomialSylvesterMatrix (pair1.reduce 113) (pair2.reduce 113) 8 7).det
  | 2 => (polynomialSylvesterMatrix (pair2.reduce 113) (pair3.reduce 113) 7 6).det
  | 3 => (polynomialSylvesterMatrix (pair3.reduce 113) (pair4.reduce 113) 6 5).det
  | 4 => (polynomialSylvesterMatrix (pair4.reduce 113) (pair5.reduce 113) 5 4).det
  | 5 => (polynomialSylvesterMatrix (pair5.reduce 113) (pair6.reduce 113) 4 3).det
  | 6 => (polynomialSylvesterMatrix (pair6.reduce 113) (pair7.reduce 113) 3 2).det
  | 7 => (polynomialSylvesterMatrix (pair7.reduce 113) (pair8.reduce 113) 2 1).det
  | 8 => (polynomialSylvesterMatrix (pair8.reduce 113) (pair9.reduce 113) 1 0).det
  | _ => 1
private noncomputable def degree : ℕ → ℕ
  | 0 => 8
  | 1 => 7
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | 5 => 3
  | 6 => 2
  | 7 => 1
  | _ => 0
private noncomputable def gap : ℕ → ℕ
  | 0 => 7
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | _ => 0
private noncomputable def scaleValue : ℕ → Residue[X]
  | 0 => scalar scale0
  | 1 => scalar scale1
  | 2 => scalar scale2
  | 3 => scalar scale3
  | 4 => scalar scale4
  | 5 => scalar scale5
  | 6 => scalar scale6
  | 7 => scalar scale7
  | _ => 0
private noncomputable def scaleUnit : ℕ → Residue
  | 0 => 35
  | 1 => 56
  | 2 => 82
  | 3 => 105
  | 4 => 63
  | 5 => 91
  | 6 => 41
  | 7 => 72
  | _ => 1
private noncomputable def scalePowers : ℕ → Fin 13 → ℕ
  | 0 => scale0Exponents
  | 1 => scale1Exponents
  | 2 => scale2Exponents
  | 3 => scale3Exponents
  | 4 => scale4Exponents
  | 5 => scale5Exponents
  | 6 => scale6Exponents
  | 7 => scale7Exponents
  | _ => 0
private noncomputable def contentValue : ℕ → Residue[X]
  | 0 => scalar content0
  | 1 => scalar content1
  | 2 => scalar content2
  | 3 => scalar content3
  | 4 => scalar content4
  | 5 => scalar content5
  | 6 => scalar content6
  | 7 => scalar content7
  | _ => 0
private noncomputable def contentUnit : ℕ → Residue
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 23
  | _ => 1
private noncomputable def contentPowers : ℕ → Fin 13 → ℕ
  | 0 => content0Exponents
  | 1 => content1Exponents
  | 2 => content2Exponents
  | 3 => content3Exponents
  | 4 => content4Exponents
  | 5 => content5Exponents
  | 6 => content6Exponents
  | 7 => content7Exponents
  | _ => 0
private noncomputable def leadingValue : ℕ → Residue[X]
  | 0 => scalar leading0
  | 1 => scalar leading1
  | 2 => scalar leading2
  | 3 => scalar leading3
  | 4 => scalar leading4
  | 5 => scalar leading5
  | 6 => scalar leading6
  | 7 => scalar leading7
  | _ => 0
private noncomputable def leadingUnit : ℕ → Residue
  | 0 => 6
  | 1 => 13
  | 2 => 46
  | 3 => 61
  | 4 => 96
  | 5 => 54
  | 6 => 70
  | 7 => 33
  | _ => 1
private noncomputable def leadingPowers : ℕ → Fin 13 → ℕ
  | 0 => leading0Exponents
  | 1 => leading1Exponents
  | 2 => leading2Exponents
  | 3 => leading3Exponents
  | 4 => leading4Exponents
  | 5 => leading5Exponents
  | 6 => leading6Exponents
  | 7 => leading7Exponents
  | _ => 0

private theorem steps (i : ℕ) (hi : i < 8) :
    scaleValue i ^ degree i * D i = contentValue i ^ degree i * D (i+1) * leadingValue i ^ gap i := by
  interval_cases i
  · exact scaled_step0
  · exact scaled_step1
  · exact scaled_step2
  · exact scaled_step3
  · exact scaled_step4
  · exact scaled_step5
  · exact scaled_step6
  · exact scaled_step7

private theorem scales_ne_zero (i : ℕ) (hi : i < 8) : scaleValue i ≠ 0 := by
  interval_cases i
  · intro he
    have hn : (scalar scale0).coeff 840 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale0 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale1).coeff 802 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale1 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale2).coeff 1540 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale2 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale3).coeff 2164 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale3 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale4).coeff 2856 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale4 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale5).coeff 3394 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale5 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale6).coeff 3896 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale6 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale7).coeff 4298 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale7 = 0 at he
    exact hn (by rw [he, coeff_zero])

theorem first_determinant_eq_recorded :
    (polynomialSylvesterMatrix (pair0.reduce 113) (pair1.reduce 113) 14 8).det =
      scalar determinant0 := by
  change D 0 = _
  apply determinant_eq_of_factored_scaled_steps scaleValue contentValue leadingValue D degree gap 8
    (scalar determinant0) sharedFactor (C ∘ scaleUnit) (C ∘ contentUnit) (C ∘ leadingUnit)
    scalePowers contentPowers leadingPowers (C (11 : Residue)) determinant0Exponents
    steps scales_ne_zero (by simpa [D, scalar, determinant8, polynomialOfCoefficients] using det8)
  · intro i hi
    interval_cases i
    · exact factored_scale0
    · exact factored_scale1
    · exact factored_scale2
    · exact factored_scale3
    · exact factored_scale4
    · exact factored_scale5
    · exact factored_scale6
    · exact factored_scale7
  · intro i hi
    interval_cases i
    · exact factored_content0
    · exact factored_content1
    · exact factored_content2
    · exact factored_content3
    · exact factored_content4
    · exact factored_content5
    · exact factored_content6
    · exact factored_content7
  · intro i hi
    interval_cases i
    · exact factored_leading0
    · exact factored_leading1
    · exact factored_leading2
    · exact factored_leading3
    · exact factored_leading4
    · exact factored_leading5
    · exact factored_leading6
    · exact factored_leading7
  · exact factored_determinant0
  · have he : (∏ i ∈ Finset.range 8, scaleUnit i ^ degree i) * (11 : Residue) =
        ∏ i ∈ Finset.range 8, contentUnit i ^ degree i * leadingUnit i ^ gap i := by decide +kernel
    simpa only [Function.comp_apply, map_prod, map_mul, map_pow] using congrArg C he
  · intro j
    fin_cases j <;> decide +kernel

end SaariVerification.FiniteTriangleIndependentScaleReplay4
