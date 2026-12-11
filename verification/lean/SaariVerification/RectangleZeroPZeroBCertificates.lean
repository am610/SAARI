import SaariVerification.DenseModularCertificate
import SaariVerification.RectangleCertificateSpecialization

namespace SaariVerification.RectangleCertificates

open Polynomial

/-!
Remainder numerators for the chart with both `B = 0` and `P = 0`.
The signed integer coefficients are from
`verification/rectangle_global_certificate.json`.
-/

private instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

private def zeroPZeroBLeftLower : List ℤ :=
  [15, -60, 240, -600, 1245, 276, 4704, -17436, 114354, -377404, -89792, 968732, 1308510, -2866948,
   7816480, -2121236, -27607547, -30342320, 47005360, -22592132, 147889111, -141198840, -242711104,
   890104872, -828324148, 911212040, -759131136, 880935192, -507842380, 379694648, -312235968,
   230409240, -47361367, 17139940, 36720976, -58438432, 50669883, -25294812, 14659040, -6714316,
   3119202, -624780, -17728, 75404, 73230, -45684, 19616, -6724, 355, 200, -240, 60]

def zeroPZeroBRightCoefficients : List ℤ :=
  [-345, 690, -5520, -750, -15750, -1854, -13584, 210450, 366447, -8877008, -5054336, -35418080,
   -180947408, 74581632, 3283586688, 2816694768, 2685706380, 15864260952, 10143582144, -71138919480,
   -9935790120, -19133413144, -301317470272, -184683935848, -603111342148, -2254241267952,
   -856907420544, 530631092416, 697913546320, 14194855593376, 9234412744320, 14938531490768,
   30104523919010, 4147593113420, 15813286484256, -5989392784836, -2059876609316, -13155722597444,
   -15740461792736, -4713511113652, -3460829232350, -2965869314096, -3134504924800, -6417237884000,
   -672197540528, -2764576130880, -10114798720, -874613280496, -705400728516, 7916959384,
   -344105169728, -333361432, -96084759848, 10780431304, -34011756352, -4202631080, -4928948468,
   -519456784, -1201725056, 41042560, 244338992, -154060256, 68702080, -10081232, 1453551, 1370898,
   -282640, 71426, -17158, -46, -5520, 690, -345]

def zeroPZeroBLeftCoefficients : List ℤ := zeroPZeroBLeftLower ++ [-15]

private def zeroPZeroBLeftReduction : List ℕ :=
  [15, 41, 38, 6, 33, 74, 58, 37, 22, 33, 98, 41, 55, 38, 90, 67, 96, 100, 61, 53, 63, 69, 77, 53, 82,
   39, 14, 62, 63, 96, 78, 61, 58, 38, 2, 67, 1, 32, 1, 63, 19, 6, 48, 58, 5, 69, 22, 43, 52, 99, 63,
   60, 86]

private def zeroPZeroBRightReduction : List ℕ :=
  [59, 84, 35, 58, 6, 65, 51, 67, 19, 84, 7, 95, 51, 0, 29, 1, 28, 62, 38, 58, 40, 91, 18, 73, 80, 23,
   43, 24, 8, 90, 69, 85, 53, 70, 43, 26, 99, 39, 28, 16, 14, 18, 26, 53, 66, 20, 2, 35, 13, 48, 51,
   77, 8, 61, 11, 29, 2, 53, 12, 99, 95, 94, 62, 83, 60, 25, 59, 19, 12, 55, 35, 84, 59]

private def zeroPZeroBBezoutLeft : List ℕ :=
  [61, 65, 91, 24, 30, 29, 25, 31, 87, 47, 84, 18, 95, 90, 28, 50, 81, 64, 80, 15, 72, 96, 11, 79, 5,
   70, 78, 41, 29, 80, 38, 38, 37, 51, 96, 45, 60, 28, 41, 73, 63, 86, 5, 87, 61, 2, 89, 8, 10, 34, 94,
   39, 20, 93, 3, 20, 57, 13, 10, 34, 45, 25, 18, 43, 34, 56, 38, 92, 87, 28, 96, 77]

private def zeroPZeroBBezoutRight : List ℕ :=
  [41, 83, 94, 17, 53, 58, 16, 94, 21, 47, 65, 84, 68, 20, 6, 16, 92, 77, 35, 74, 90, 24, 18, 19, 14,
   64, 34, 37, 51, 56, 81, 86, 66, 0, 87, 86, 87, 77, 27, 30, 10, 69, 100, 52, 20, 86, 8, 99, 36, 82,
   64, 23]

private def zeroPZeroBBezoutQuotient : List ℕ :=
  [33, 117, 201, 209, 200, 266, 306, 411, 407, 413, 526, 576, 691, 700, 712, 648, 837, 905, 1079, 1042,
   1044, 1147, 1277, 1286, 1258, 1371, 1439, 1422, 1562, 1508, 1737, 1892, 1812, 1822, 1842, 1943,
   2020, 2203, 2012, 2098, 2182, 2215, 2173, 2317, 2160, 2345, 2255, 2316, 2461, 2424, 2553, 2605,
   2566, 2597, 2513, 2544, 2534, 2323, 2534, 2374, 2670, 2644, 2531, 2527, 2534, 2529, 2610, 2494,
   2637, 2388, 2576, 2536, 2494, 2515, 2277, 2212, 2211, 2135, 2308, 2212, 2179, 2184, 1978, 1986,
   1782, 1917, 1801, 1640, 1733, 1637, 1522, 1622, 1579, 1401, 1354, 1454, 1335, 1182, 1376, 1159,
   1233, 1100, 1151, 909, 840, 860, 861, 791, 819, 715, 722, 638, 613, 656, 536, 466, 509, 431, 407,
   435, 350, 238, 184, 79]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem zeroPZeroB_modular_coprime :
    IsCoprime (polynomialOfCoefficients (zeroPZeroBLeftReduction.map (Nat.castRingHom (ZMod 101))))
      (polynomialOfCoefficients (zeroPZeroBRightReduction.map (Nat.castRingHom (ZMod 101)))) := by
  exact coprime_of_modular_evaluation_certificate (prime := 101) (base := 8388608)
    (quotientBound := 2671) (by decide) (by decide)
    zeroPZeroBLeftReduction zeroPZeroBRightReduction zeroPZeroBBezoutLeft
    zeroPZeroBBezoutRight zeroPZeroBBezoutQuotient (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem zeroPZeroB_no_common_complex_root (t : ℂ)
    (h : (polynomialOfCoefficients zeroPZeroBLeftCoefficients).eval₂ (Int.castRingHom ℂ) t = 0) :
    (polynomialOfCoefficients zeroPZeroBRightCoefficients).eval₂ (Int.castRingHom ℂ) t ≠ 0 := by
  apply no_common_complex_root_of_modular_coprime _ _ (p := 101) _ _ t h
  · rw [zeroPZeroBLeftCoefficients, leadingCoeff_polynomialOfCoefficients_append _ (by decide)]
    decide
  · rw [map_polynomialOfCoefficients, map_polynomialOfCoefficients]
    have hLeft : zeroPZeroBLeftCoefficients.map (Int.castRingHom (ZMod 101)) =
        zeroPZeroBLeftReduction.map (Nat.castRingHom (ZMod 101)) := by decide
    have hRight : zeroPZeroBRightCoefficients.map (Int.castRingHom (ZMod 101)) =
        zeroPZeroBRightReduction.map (Nat.castRingHom (ZMod 101)) := by decide
    rw [hLeft, hRight]
    exact zeroPZeroB_modular_coprime

end SaariVerification.RectangleCertificates
