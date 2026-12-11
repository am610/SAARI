import SaariVerification.DenseModularCertificate
import SaariVerification.RectangleCertificateSpecialization

namespace SaariVerification.RectangleCertificates

open Polynomial

/-!
Numerators of the sixth- and eighth-derivative remainders after solving
for the two squared modes in the chart with `B = C = 0`. The signed
integer coefficients come from `verification/rectangle_global_certificate.json`.
-/

private instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

private def checkerboardSixthLower : List ℤ :=
  [-6, -44, 103, 466, 1256, 2298, 15716, -9166, -11312, 35850, 146640, -11494, -607320, -452894,
   877284, 132442, -479372, -1439142, 679046, -5130, 503032, -314258, 149388, -92202, 165952,
   -78978, -29528, 49566, -30856, 18998, -3668, 1054, -126, -54]

def checkerboardEighthCoefficients : List ℤ :=
  [-30, -600, -3855, 924, -39615, -70632, 803740, 4255488, 7062104, 15195896, 52071594, 808472,
   -134762150, -153264952, 26160316, 18007680, -797307390, -1024713712, 1943858167, 2411012004,
   -3767299961, -6878186384, 3880147320, 10473830656, -2461136928, -10968151952, -5509483476,
   8046592080, 3673861452, 1496982288, -1826805480, 169833984, 386174630, 30136776, -1572425233,
   243062820, 252255135, -112450312, 271413356, -258841600, 86172680, -25682408, -33699126,
   30813208, -13268870, 4143784, -281428, -84096, 48438, -14592, 3465, 540, -135]

private def checkerboardSixthReduction : List ℕ :=
  [95, 57, 2, 62, 44, 76, 61, 25, 0, 96, 89, 20, 94, 91, 99, 31, 75, 7, 23, 21, 52, 54, 9, 11, 9, 4,
   65, 76, 50, 10, 69, 44, 76, 47, 27]

private def checkerboardEighthReduction : List ℕ :=
  [71, 6, 84, 15, 78, 68, 83, 55, 83, 42, 34, 68, 29, 23, 3, 87, 43, 69, 47, 99, 39, 72, 20, 63, 65,
   12, 66, 52, 87, 82, 3, 60, 19, 93, 34, 58, 60, 58, 96, 89, 86, 74, 29, 27, 5, 57, 59, 37, 59, 53,
   31, 35, 67]

private def checkerboardBezoutFirst : List ℕ :=
  [91, 15, 100, 64, 47, 98, 11, 52, 25, 63, 41, 53, 1, 9, 22, 88, 45, 78, 56, 12, 77, 63, 39, 78,
   20, 42, 14, 33, 34, 70, 18, 8, 26, 67, 53, 82, 87, 11, 39, 83, 20, 51, 23, 71, 95, 80, 100, 45,
   5, 80, 12, 34]

private def checkerboardBezoutSecond : List ℕ :=
  [39, 6, 61, 68, 20, 81, 25, 68, 96, 18, 97, 20, 79, 46, 26, 24, 49, 53, 70, 37, 88, 37, 79, 36, 6,
   68, 28, 98, 24, 63, 9, 16, 16, 27]

private def checkerboardBezoutQuotients : List ℕ :=
  [113, 72, 180, 235, 231, 411, 348, 460, 497, 574, 676, 623, 793, 698, 914, 883, 972, 905, 1056,
   960, 1118, 1166, 1106, 1232, 1201, 1227, 1271, 1415, 1337, 1594, 1426, 1611, 1466, 1647, 1555,
   1643, 1682, 1576, 1552, 1599, 1416, 1656, 1520, 1614, 1641, 1664, 1716, 1631, 1840, 1795, 1685,
   1629, 1469, 1575, 1468, 1582, 1475, 1316, 1332, 1292, 1268, 1117, 1090, 970, 888, 970, 893, 836,
   738, 665, 652, 603, 595, 525, 478, 447, 437, 426, 329, 305, 166, 177, 93, 77, 39, 27]

def checkerboardSixthCoefficients : List ℤ := checkerboardSixthLower ++ [27]

set_option maxRecDepth 4096 in
private theorem checkerboard_modularCoprime :
    IsCoprime (polynomialOfCoefficients (checkerboardSixthReduction.map (Nat.castRingHom (ZMod 101))))
      (polynomialOfCoefficients (checkerboardEighthReduction.map (Nat.castRingHom (ZMod 101)))) := by
  exact coprime_of_modular_evaluation_certificate (prime := 101) (base := 2097152)
    (quotientBound := 10000) (by decide) (by decide)
    checkerboardSixthReduction checkerboardEighthReduction checkerboardBezoutFirst
    checkerboardBezoutSecond checkerboardBezoutQuotients (by decide) (by decide) (by decide)

/-- The two stored checkerboard remainder numerators have no common
    complex root. -/
theorem checkerboard_remainders_no_common_root (t : ℂ)
    (h₆ : (polynomialOfCoefficients checkerboardSixthCoefficients).eval₂ (Int.castRingHom ℂ) t = 0) :
    (polynomialOfCoefficients checkerboardEighthCoefficients).eval₂ (Int.castRingHom ℂ) t ≠ 0 := by
  apply no_common_complex_root_of_modular_coprime _ _ (p := 101) _ _ t h₆
  · rw [checkerboardSixthCoefficients, leadingCoeff_polynomialOfCoefficients_append _ (by decide)]
    decide
  · rw [map_polynomialOfCoefficients, map_polynomialOfCoefficients]
    have hSix : checkerboardSixthCoefficients.map (Int.castRingHom (ZMod 101)) =
        checkerboardSixthReduction.map (Nat.castRingHom (ZMod 101)) := by decide
    have hEight : checkerboardEighthCoefficients.map (Int.castRingHom (ZMod 101)) =
        checkerboardEighthReduction.map (Nat.castRingHom (ZMod 101)) := by decide
    rw [hSix, hEight]
    exact checkerboard_modularCoprime

end SaariVerification.RectangleCertificates
