import SaariVerification.FiniteTriangleAngularPackedRows

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def independentQuarticNumerator : List (List ℤ) := [
  [291, 1182, 1527, 54, -1554, -1254, -1545, -1074, 756, 1542, 825, 150],
  [-644, -2576, -3304, -96, 3340, 2672, 3376, 2384, -1632, -3368, -1804, -328],
  [528, 2076, 2670, 84, -2706, -2172, -2718, -1908, 1320, 2712, 1452, 264],
  [-268, -1000, -1268, -24, 1268, 1000, 1316, 952, -624, -1312, -704, -128],
  [9]]

theorem independent_quartic_numerator {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a independentQuarticNumerator = C ((9 : ℤ) : K) * finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 6 := by
  let d := triangleChartDen true a
  let u := triangleChartTNum true a
  let v := triangleChartZNum true a
  have eval_list (xs : List ℤ) :
      (polynomialOfCoefficients xs).eval₂ (Int.castRingHom K) a =
        hornerCoefficients a (xs.map (Int.castRingHom K)) := by
    rw [← eval_map, map_polynomialOfCoefficients, eval_polynomialOfCoefficients]
  have hH : (1 + 6*a + 13*a^2 + 10*a^3 - 5*a^4 - 14*a^5 - 13*a^6 - 14*a^7 - 5*a^8 + 10*a^9 + 13*a^10 + 6*a^11 + a^12) = 0 := by
    change (polynomialOfCoefficients ([1,6,13,10,-5,-14,-13,-14,-5,10,13,6,1] : List ℤ)).eval₂ (Int.castRingHom K) a = 0 at ha
    rw [eval_list] at ha
    simp [hornerCoefficients] at ha
    linear_combination ha
  have hd : d = (3 + 9*a + 9*a^2 + 6*a^3 - 6*a^5 - 9*a^6 - 9*a^7 - 3*a^8) := by simp [d, triangleChartDen, triangleChartPair]; ring
  have hu : u = (3 + 9*a + 9*a^2 + 6*a^3) := by simp [u, triangleChartTNum, triangleChartPair]; ring
  have hv : v = (2 + 6*a + 6*a^2 + 4*a^3 - 2*a^5 - 3*a^6 - 3*a^7 - a^8) := by simp [v, triangleChartZNum, triangleChartPair]; ring
  have hn : d ≠ 0 := by
    intro hz
    have he : (- 4010 - 16568*a - 21021*a^2 - 567*a^3 + 21167*a^4 + 16360*a^5 + 21416*a^6 + 15916*a^7 - 9902*a^8 - 21534*a^9 - 11662*a^10 - 2132*a^11) * d - 27 = 0 := by rw [hd]; linear_combination (- 12057 - 13452*a - 10812*a^2 - 3744*a^3 + 7056*a^4 + 10812*a^5 + 15798*a^6 + 6396*a^7) * hH
    rw [hz] at he
    norm_num at he
  have h0 : (291 + 1182*a + 1527*a^2 + 54*a^3 - 1554*a^4 - 1254*a^5 - 1545*a^6 - 1074*a^7 + 756*a^8 + 1542*a^9 + 825*a^10 + 150*a^11) = 9*((u/d)^2) := by
    have h : (291 + 1182*a + 1527*a^2 + 54*a^3 - 1554*a^4 - 1254*a^5 - 1545*a^6 - 1074*a^7 + 756*a^8 + 1542*a^9 + 825*a^10 + 150*a^11) * d^2 = 9*(u^2) := by
      simp only [hd, hu, hv]
      linear_combination (2538 + 10638*a + 18819*a^2 + 21762*a^3 + 13500*a^4 - 5562*a^5 - 27729*a^6 - 43362*a^7 - 39015*a^8 - 19818*a^9 + 2403*a^10 + 18090*a^11 + 21654*a^12 + 16578*a^13 + 7425*a^14 + 1350*a^15) * hH
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [h]
    field_simp [hn] <;> ring_nf <;> simp
  have h1 : (- 644 - 2576*a - 3304*a^2 - 96*a^3 + 3340*a^4 + 2672*a^5 + 3376*a^6 + 2384*a^7 - 1632*a^8 - 3368*a^9 - 1804*a^10 - 328*a^11) = 9*(-(4*(v/d)*(u/d))) := by
    have h : (- 644 - 2576*a - 3304*a^2 - 96*a^3 + 3340*a^4 + 2672*a^5 + 3376*a^6 + 2384*a^7 - 1632*a^8 - 3368*a^9 - 1804*a^10 - 328*a^11) * d^2 = 9*(-(4*v*u)) := by
      simp only [hd, hu, hv]
      linear_combination (- 5580 - 23184*a - 40896*a^2 - 47232*a^3 - 29412*a^4 + 11808*a^5 + 59904*a^6 + 94032*a^7 + 84816*a^8 + 43344*a^9 - 4896*a^10 - 39168*a^11 - 47160*a^12 - 36216*a^13 - 16236*a^14 - 2952*a^15) * hH
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [h]
    field_simp [hn] <;> ring_nf <;> simp
  have h2 : (528 + 2076*a + 2670*a^2 + 84*a^3 - 2706*a^4 - 2172*a^5 - 2718*a^6 - 1908*a^7 + 1320*a^8 + 2712*a^9 + 1452*a^10 + 264*a^11) = 9*(-2*(u/d)+4*(v/d)*(1+u/d)) := by
    have h : (528 + 2076*a + 2670*a^2 + 84*a^3 - 2706*a^4 - 2172*a^5 - 2718*a^6 - 1908*a^7 + 1320*a^8 + 2712*a^9 + 1452*a^10 + 264*a^11) * d^2 = 9*(-2*u*d+4*v*(d+u)) := by
      simp only [hd, hu, hv]
      linear_combination (4482 + 18684*a + 32994*a^2 + 38124*a^3 + 23706*a^4 - 9612*a^5 - 48438*a^6 - 75924*a^7 - 68418*a^8 - 34884*a^9 + 4050*a^10 + 31644*a^11 + 38016*a^12 + 29160*a^13 + 13068*a^14 + 2376*a^15) * hH
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [h]
    field_simp [hn] <;> ring_nf <;> simp
  have h3 : (- 268 - 1000*a - 1268*a^2 - 24*a^3 + 1268*a^4 + 1000*a^5 + 1316*a^6 + 952*a^7 - 624*a^8 - 1312*a^9 - 704*a^10 - 128*a^11) = 9*(-(4*(v/d))) := by
    have h : (- 268 - 1000*a - 1268*a^2 - 24*a^3 + 1268*a^4 + 1000*a^5 + 1316*a^6 + 952*a^7 - 624*a^8 - 1312*a^9 - 704*a^10 - 128*a^11) * d^2 = 9*(-(4*v*d)) := by
      simp only [hd, hu, hv]
      linear_combination (- 2196 - 9000*a - 15804*a^2 - 18216*a^3 - 11412*a^4 + 4392*a^5 + 22932*a^6 + 36216*a^7 + 32796*a^8 + 16920*a^9 - 1692*a^10 - 15048*a^11 - 18288*a^12 - 14112*a^13 - 6336*a^14 - 1152*a^15) * hH
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [h]
    field_simp [hn] <;> ring_nf <;> simp
  change triangleAngularExactRow a independentQuarticNumerator = C ((9 : ℤ) : K) * finiteTriangleScaleBoundaryFactor (u/d) (v/d) 6
  have hcs : independentQuarticNumerator.map (fun xs => (polynomialOfCoefficients xs).eval₂ (Int.castRingHom K) a) =
      [9*((u/d)^2), 9*(-(4*(v/d)*(u/d))), 9*(-2*(u/d)+4*(v/d)*(1+u/d)), 9*(-(4*(v/d))), 9] := by
    simp only [independentQuarticNumerator, List.map_cons, List.map_nil, eval_list, hornerCoefficients]
    norm_num only [Int.coe_castRingHom, Int.cast_ofNat, Int.cast_neg, mul_zero, add_zero]
    refine congrArg₂ List.cons ((show _ = (291 + 1182*a + 1527*a^2 + 54*a^3 - 1554*a^4 - 1254*a^5 - 1545*a^6 - 1074*a^7 + 756*a^8 + 1542*a^9 + 825*a^10 + 150*a^11) by ring).trans h0) ?_
    refine congrArg₂ List.cons ((show _ = (- 644 - 2576*a - 3304*a^2 - 96*a^3 + 3340*a^4 + 2672*a^5 + 3376*a^6 + 2384*a^7 - 1632*a^8 - 3368*a^9 - 1804*a^10 - 328*a^11) by ring).trans h1) ?_
    refine congrArg₂ List.cons ((show _ = (528 + 2076*a + 2670*a^2 + 84*a^3 - 2706*a^4 - 2172*a^5 - 2718*a^6 - 1908*a^7 + 1320*a^8 + 2712*a^9 + 1452*a^10 + 264*a^11) by ring).trans h2) ?_
    refine congrArg₂ List.cons ((show _ = (- 268 - 1000*a - 1268*a^2 - 24*a^3 + 1268*a^4 + 1000*a^5 + 1316*a^6 + 952*a^7 - 624*a^8 - 1312*a^9 - 704*a^10 - 128*a^11) by ring).trans h3) ?_
    rfl
  rw [triangleAngularExactRow, hcs]
  change _ = C ((9 : ℤ) : K) * (X^4 - C (4*(v/d))*X^3 + C (-2*(u/d)+4*(v/d)*(1+u/d))*X^2 - C (4*(v/d)*(u/d))*X + C ((u/d)^2))
  simp only [polynomialOfCoefficients, map_mul, map_neg, map_add, map_sub, map_ofNat, Int.cast_ofNat]
  ring

end SaariVerification.FiniteTriangleIndependentExactAngular
