import SaariVerification.FiniteTriangleGoldenScaleReplay5ScaledSteps
import SaariVerification.FiniteTriangleGoldenScaleReplay5Det8
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredDeterminant0
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredScale0
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredContent0
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredLeading0
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredScale1
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredContent1
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredLeading1
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredScale2
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredContent2
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredLeading2
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredScale3
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredContent3
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredLeading3
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredScale4
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredContent4
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredLeading4
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredScale5
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredContent5
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredLeading5
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredScale6
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredContent6
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredLeading6
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredScale7
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredContent7
import SaariVerification.FiniteTriangleGoldenScaleReplay5FactoredLeading7

namespace SaariVerification.FiniteTriangleGoldenScaleReplay5

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

local instance : Fact (Nat.Prime 89) := ⟨by decide⟩

open scoped BigOperators

private noncomputable def D : ℕ → Residue[X]
  | 0 => (polynomialSylvesterMatrix (pair0.reduce 89) (pair1.reduce 89) 14 8).det
  | 1 => (polynomialSylvesterMatrix (pair1.reduce 89) (pair2.reduce 89) 8 7).det
  | 2 => (polynomialSylvesterMatrix (pair2.reduce 89) (pair3.reduce 89) 7 6).det
  | 3 => (polynomialSylvesterMatrix (pair3.reduce 89) (pair4.reduce 89) 6 5).det
  | 4 => (polynomialSylvesterMatrix (pair4.reduce 89) (pair5.reduce 89) 5 4).det
  | 5 => (polynomialSylvesterMatrix (pair5.reduce 89) (pair6.reduce 89) 4 3).det
  | 6 => (polynomialSylvesterMatrix (pair6.reduce 89) (pair7.reduce 89) 3 2).det
  | 7 => (polynomialSylvesterMatrix (pair7.reduce 89) (pair8.reduce 89) 2 1).det
  | 8 => (polynomialSylvesterMatrix (pair8.reduce 89) (pair9.reduce 89) 1 0).det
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
  | 0 => 37
  | 1 => 22
  | 2 => 84
  | 3 => 17
  | 4 => 18
  | 5 => 39
  | 6 => 68
  | 7 => 11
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
  | 7 => 82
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
  | 0 => 77
  | 1 => 17
  | 2 => 66
  | 3 => 27
  | 4 => 75
  | 5 => 67
  | 6 => 54
  | 7 => 79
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
    have hn : (scalar scale1).coeff 846 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale1 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale2).coeff 1630 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale2 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale3).coeff 2298 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale3 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale4).coeff 3032 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale4 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale5).coeff 3622 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale5 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale6).coeff 4184 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale6 = 0 at he
    exact hn (by rw [he, coeff_zero])
  · intro he
    have hn : (scalar scale7).coeff 4622 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    change scalar scale7 = 0 at he
    exact hn (by rw [he, coeff_zero])

theorem first_determinant_eq_recorded :
    (polynomialSylvesterMatrix (pair0.reduce 89) (pair1.reduce 89) 14 8).det =
      scalar determinant0 := by
  change D 0 = _
  apply determinant_eq_of_factored_scaled_steps scaleValue contentValue leadingValue D degree gap 8
    (scalar determinant0) sharedFactor (C ∘ scaleUnit) (C ∘ contentUnit) (C ∘ leadingUnit)
    scalePowers contentPowers leadingPowers (C (36 : Residue)) determinant0Exponents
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
  · have he : (∏ i ∈ Finset.range 8, scaleUnit i ^ degree i) * (36 : Residue) =
        ∏ i ∈ Finset.range 8, contentUnit i ^ degree i * leadingUnit i ^ gap i := by decide +kernel
    simpa only [Function.comp_apply, map_prod, map_mul, map_pow] using congrArg C he
  · intro j
    fin_cases j <;> decide +kernel

end SaariVerification.FiniteTriangleGoldenScaleReplay5
