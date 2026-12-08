import SaariVerification.RectangleZeroPCriticalFactorRing

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalParameterFactors

open Polynomial RectangleCertificates ZeroPCriticalFactorRing

private instance : Fact (1 < 229) := ⟨by decide⟩

def tail0 : Fin 1 → ZMod 229 := ![124]

def tail1 : Fin 1 → ZMod 229 := ![181]

def tail2 : Fin 1 → ZMod 229 := ![214]

def tail3 : Fin 2 → ZMod 229 := ![220, 85]

def tail4 : Fin 2 → ZMod 229 := ![141, 169]

def tail5 : Fin 2 → ZMod 229 := ![105, 184]

def tail6 : Fin 3 → ZMod 229 := ![65, 37, 186]

noncomputable def factors : List ℤ[X] := [ZeroPCriticalFactorRing.factor tail0, ZeroPCriticalFactorRing.factor tail1, ZeroPCriticalFactorRing.factor tail2, ZeroPCriticalFactorRing.factor tail3, ZeroPCriticalFactorRing.factor tail4, ZeroPCriticalFactorRing.factor tail5, ZeroPCriticalFactorRing.factor tail6]

private theorem factor0_coefficients : ZeroPCriticalFactorRing.factor tail0 = polynomialOfCoefficients [124, 1] := by
  unfold ZeroPCriticalFactorRing.factor
  congr 1

private theorem factor1_coefficients : ZeroPCriticalFactorRing.factor tail1 = polynomialOfCoefficients [181, 1] := by
  unfold ZeroPCriticalFactorRing.factor
  congr 1

private theorem factor2_coefficients : ZeroPCriticalFactorRing.factor tail2 = polynomialOfCoefficients [214, 1] := by
  unfold ZeroPCriticalFactorRing.factor
  congr 1

private theorem factor3_coefficients : ZeroPCriticalFactorRing.factor tail3 = polynomialOfCoefficients [220, 85, 1] := by
  unfold ZeroPCriticalFactorRing.factor
  congr 1

private theorem factor4_coefficients : ZeroPCriticalFactorRing.factor tail4 = polynomialOfCoefficients [141, 169, 1] := by
  unfold ZeroPCriticalFactorRing.factor
  congr 1

private theorem factor5_coefficients : ZeroPCriticalFactorRing.factor tail5 = polynomialOfCoefficients [105, 184, 1] := by
  unfold ZeroPCriticalFactorRing.factor
  congr 1

private theorem factor6_coefficients : ZeroPCriticalFactorRing.factor tail6 = polynomialOfCoefficients [65, 37, 186, 1] := by
  unfold ZeroPCriticalFactorRing.factor
  congr 1

private def quotientCoefficients : List ℤ := [-13321227797607, -52283410540538, -107827019023694, -165503492731093, -134751334873063, -35836310518078, -1521290502346, -29018388758, -307531484, -1939442, -7266, -15]

private theorem factorization_integer :
    polynomialOfCoefficients pZeroCriticalParameterCoefficients =
      3 * factors.prod + 229 * polynomialOfCoefficients quotientCoefficients := by
  simp only [factors, List.prod_cons, List.prod_nil,
    factor0_coefficients, factor1_coefficients, factor2_coefficients, factor3_coefficients, factor4_coefficients, factor5_coefficients, factor6_coefficients]
  norm_num [quotientCoefficients, pZeroCriticalParameterCoefficients, polynomialOfCoefficients,
    Polynomial.C_eq_intCast]
  ring

theorem factorization_modular :
    (polynomialOfCoefficients pZeroCriticalParameterCoefficients).map (Int.castRingHom (ZMod 229)) =
      C (3 : ZMod 229) *
        (factors.map (fun h => h.map (Int.castRingHom (ZMod 229)))).prod := by
  let f := Polynomial.mapRingHom (Int.castRingHom (ZMod 229))
  change f _ = _
  rw [factorization_integer, map_add f, map_mul f, map_mul f, map_ofNat, map_ofNat]
  have h229 : (229 : (ZMod 229)[X]) = 0 := by
    change C (229 : ZMod 229) = 0
    exact C_eq_zero.mpr (by decide : (229 : ZMod 229) = 0)
  rw [h229, zero_mul, add_zero, map_list_prod]
  rfl

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalParameterFactors
