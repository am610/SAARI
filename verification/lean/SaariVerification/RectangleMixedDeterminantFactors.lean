import SaariVerification.RectangleMixedMatrix
import SaariVerification.RectangleMixedModularCertificates
import SaariVerification.RectangleCheckerboardParameter

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial Matrix RectangleCertificates MixedMatrix
open scoped Matrix

noncomputable section

def mixedCramerPNumeratorCoefficients : List ℤ :=
  [14, 0, -539, -944, 910, 524, 4940, -8044, -159612, -356576, -285429, 509952, 2180184,
   -1062192, -7509408, -3956976, 15718740, 11245536, -25950558, -37125408, 14606916, 42151368,
   -29064936, -34383912, 19391808, 12033504, -18439770, -5049344, 6767544, -1684528, -1262592,
   537296, 480942, -187104, -68439, 47824, -5090, -12404, 1340, -76, 44, 0, 31]

def mixedCramerQNumeratorCoefficients : List ℤ :=
  [39, 0, 136, 552, 1360, 21440, 51690, -36520, 69261, 162528, 199062, -1069440, -2570352,
   6375648, 16653864, 12960960, -40152090, -29093280, 26510760, 62967312, -68503248, -80874528,
   16778988, 78012720, -64207110, -24426336, 31385940, 7214016, -12086736, 3650720, 2730888,
   -629248, -1295133, 451104, 59616, -37496, 960, 736, 890, 696, -631, 0, 6]

local macro "expand_mixed_determinant" : tactic => `(tactic|
  (simp only [Matrix.cramer_apply, Matrix.det_fin_three, Matrix.updateCol_apply, rectangleMixedMatrix,
    rectangleMixedRight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, secondRowB, secondRowMode, secondRight, fourthRowB, fourthRowP, fourthRowQ,
    fourthRight, L, H, K, G, a, b, d, β, mixedSeventhRowConstant, mixedSeventhRowB, mixedSeventhRowP,
    mixedSeventhRowQ, mixedSeventhSample0Coefficients, mixedSeventhSample1Coefficients,
    mixedSeventhSample2Coefficients, mixedSeventhSample3Coefficients, mixedSingularLeftCoefficients,
    mixedSingularLeftLower, mixedSingularRightCoefficients, mixedCramerPNumeratorCoefficients,
    mixedCramerQNumeratorCoefficients, rectangleSquareFactor, rectangleQuarticFactor, polynomialOfCoefficients,
    List.cons_append, List.nil_append, Polynomial.C_eq_intCast];
   norm_num [Fin.ext_iff];
   ring))

set_option maxHeartbeats 4000000 in
theorem rectangleMixedMatrix_det_factor : rectangleMixedMatrix.det =
    157286400 * X ^ 14 * (X - 1) ^ 5 * (X + 1) ^ 5 * (X ^ 2 + 1) ^ 9 *
      polynomialOfCoefficients mixedSingularLeftCoefficients := by
  expand_mixed_determinant

set_option maxHeartbeats 4000000 in
theorem rectangleMixedMatrix_cramerB_factor : rectangleMixedMatrix.cramer rectangleMixedRight 0 =
    25165824 * X ^ 19 * (X - 1) ^ 4 * (X + 1) ^ 4 * (X ^ 2 + 1) ^ 7 *
      polynomialOfCoefficients mixedSingularRightCoefficients := by
  expand_mixed_determinant

set_option maxHeartbeats 4000000 in
theorem rectangleMixedMatrix_cramerP_factor : rectangleMixedMatrix.cramer rectangleMixedRight 1 =
    786432 * X ^ 13 * (X - 1) ^ 4 * (X + 1) ^ 4 * (X ^ 2 + 1) ^ 2 *
      rectangleSquareFactor * rectangleQuarticFactor * polynomialOfCoefficients mixedCramerPNumeratorCoefficients := by
  expand_mixed_determinant

set_option maxHeartbeats 4000000 in
theorem rectangleMixedMatrix_cramerQ_factor : rectangleMixedMatrix.cramer rectangleMixedRight 2 =
    393216 * X ^ 13 * (X - 1) ^ 4 * (X + 1) ^ 4 * (X ^ 2 + 1) ^ 2 *
      rectangleSquareFactor * rectangleQuarticFactor * polynomialOfCoefficients mixedCramerQNumeratorCoefficients := by
  expand_mixed_determinant

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
