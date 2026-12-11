import SaariVerification.CentralKiteAlgebraicElimination
import SaariVerification.IntegerPolynomialIntervalSign

namespace SaariVerification

open CoefficientList

private abbrev P := centralKiteEliminantCoefficients
private abbrev A := centralKiteLinearLeadingCoefficients
private abbrev B := centralKiteLinearConstantCoefficients

private def negCoeffs (cs : List ℤ) : List ℤ := cs.map (-1 * ·)

private theorem intEval_negCoeffs (x : ℝ) (cs : List ℤ) :
    intEval x (negCoeffs cs) = -intEval x cs := by
  unfold negCoeffs
  rw [intEval_scale]
  norm_num

private def intervalSigns (cs : List ℤ) (a b c : ℤ) : Prop :=
  let ns := (homogenize [a, b] [c, c] cs).1
  0 < ns.headD 0 ∧ ns.all (fun t => decide (0 ≤ t)) = true

private instance (cs : List ℤ) (a b c : ℤ) : Decidable (intervalSigns cs a b c) := by
  unfold intervalSigns
  infer_instance

private theorem positive_on_certified_interval (cs : List ℤ) (a b c : ℤ) {x : ℝ}
    (hc : 0 < c) (hA : (a : ℝ) ≤ (c : ℝ) * x) (hB : (c : ℝ) * x < (b : ℝ))
    (hCert : intervalSigns cs a b c) : 0 < intEval x cs :=
  intEval_pos_on_interval cs a b c hc hA hB hCert.1 hCert.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem kiteSigns0 : intervalSigns P 0 1046898 1000000 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem kiteSigns1 : intervalSigns (negCoeffs P) 209380 276090 200000 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem kiteSigns2 : intervalSigns (negCoeffs P) 55218 61889 40000 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem kiteSigns3 : intervalSigns (negCoeffs P) 61889 68560 40000 := by decide +kernel

private def halfLineSigns (cs : List ℤ) (a c : ℤ) : Prop :=
  let ns := (homogenize [a, 1] [c] cs).1
  0 < ns.headD 0 ∧ ns.all (fun t => decide (0 ≤ t)) = true

private instance (cs : List ℤ) (a c : ℤ) : Decidable (halfLineSigns cs a c) := by
  unfold halfLineSigns
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem kiteSigns4 : halfLineSigns P 1714001 1000000 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem kiteSignsLowA : intervalSigns (negCoeffs A) 1046898 1046900 1000000 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem kiteSignsLowB : intervalSigns (negCoeffs B) 1046898 1046900 1000000 := by decide +kernel

/-- An admissible root of the degree-thirty-seven factor lies in the
short physical interval. The other positive root gives a negative
squared offset by the linear equation. -/
theorem centralKite_physical_base_interval {z t : ℝ} (hz : 0 < z)
    (hp : intEval z P = 0) (hLin : intEval z B + t ^ 2 * intEval z A = 0) :
    (1714000 / 1000000 : ℝ) ≤ z ∧ z < 1714001 / 1000000 := by
  have hLower : (1714000 / 1000000 : ℝ) ≤ z := by
    apply le_of_not_gt
    intro hlt
    rcases lt_or_ge z (1046898 / 1000000) with h | h
    · exact (positive_on_certified_interval P 0 1046898 1000000 (by decide)
        (by push_cast; linarith only [hz]) (by push_cast; linarith only [h]) kiteSigns0).ne' hp
    rcases lt_or_ge z (1046900 / 1000000) with hl | hl
    · have hc : (1046898 : ℝ) ≤ 1000000 * z := by linarith only [h]
      have hd : (1000000 : ℝ) * z < 1046900 := by linarith only [hl]
      have hA := positive_on_certified_interval _ _ _ _ (by decide) hc hd kiteSignsLowA
      have hB := positive_on_certified_interval _ _ _ _ (by decide) hc hd kiteSignsLowB
      rw [intEval_negCoeffs] at hA hB
      have hProd := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (neg_pos.mp hA).le
      linarith only [hProd, hB, hLin]
    rcases lt_or_ge z (27609 / 20000) with h1 | h1
    · have hn := positive_on_certified_interval (negCoeffs P) 209380 276090 200000
        (by decide) (by push_cast; linarith only [hl]) (by push_cast; linarith only [h1]) kiteSigns1
      rw [intEval_negCoeffs, hp, neg_zero] at hn
      exact (lt_irrefl _ hn).elim
    rcases lt_or_ge z (61889 / 40000) with h2 | h2
    · have hn := positive_on_certified_interval (negCoeffs P) 55218 61889 40000
        (by decide) (by push_cast; linarith only [h1]) (by push_cast; linarith only [h2]) kiteSigns2
      rw [intEval_negCoeffs, hp, neg_zero] at hn
      exact (lt_irrefl _ hn).elim
    · have hn := positive_on_certified_interval (negCoeffs P) 61889 68560 40000
        (by decide) (by push_cast; linarith only [h2]) (by push_cast; linarith only [hlt]) kiteSigns3
      rw [intEval_negCoeffs, hp, neg_zero] at hn
      exact (lt_irrefl _ hn).elim
  refine ⟨hLower, lt_of_not_ge ?_⟩
  intro hHi
  have hn := intEval_pos_on_halfLine P 1714001 1000000 (by decide)
    (by push_cast; linarith only [hHi]) kiteSigns4.1 kiteSigns4.2
  exact hn.ne' hp

private def offsetLowerPolynomial : List ℤ := intAdd (B.map (-10000 * ·)) (A.map (-44521 * ·))
private def offsetUpperPolynomial : List ℤ := intAdd (B.map (10000 * ·)) (A.map (44944 * ·))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem kiteSignsOffsetA : intervalSigns A 1714000 1714001 1000000 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem kiteSignsOffsetLower : intervalSigns offsetLowerPolynomial 1714000 1714001 1000000 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem kiteSignsOffsetUpper : intervalSigns offsetUpperPolynomial 1714000 1714001 1000000 := by decide +kernel

/-- The linear relation at the physical base interval bounds the
absolute axial offset between 2.11 and 2.12. -/
theorem centralKite_physical_offset_interval {z t : ℝ}
    (hz : (1714000 / 1000000 : ℝ) ≤ z ∧ z < 1714001 / 1000000)
    (hLin : intEval z B + t ^ 2 * intEval z A = 0) :
    (211 / 100 : ℝ) < |t| ∧ |t| < 212 / 100 := by
  have hc : (1714000 : ℝ) ≤ 1000000 * z := by linarith only [hz.1]
  have hd : (1000000 : ℝ) * z < 1714001 := by linarith only [hz.2]
  have hA := positive_on_certified_interval _ _ _ _ (by decide) hc hd kiteSignsOffsetA
  have hL := positive_on_certified_interval _ _ _ _ (by decide) hc hd kiteSignsOffsetLower
  have hU := positive_on_certified_interval _ _ _ _ (by decide) hc hd kiteSignsOffsetUpper
  simp only [offsetLowerPolynomial, offsetUpperPolynomial, intEval_add, intEval_scale,
    Int.cast_ofNat, Int.cast_neg] at hL hU
  constructor
  · apply lt_of_not_ge
    intro h
    have hs := pow_le_pow_left₀ (abs_nonneg t) h 2
    rw [sq_abs] at hs
    have hm := mul_le_mul_of_nonneg_right hs hA.le
    norm_num at hm
    linarith only [hm, hL, hLin]
  · apply lt_of_not_ge
    intro h
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 212 / 100) h 2
    rw [sq_abs] at hs
    have hm := mul_le_mul_of_nonneg_right hs hA.le
    norm_num at hm
    linarith only [hm, hU, hLin]

/-- The two kite equations with physical separation and nonzero
axial offset give the equilateral pair or the isolated concave box. -/
theorem centralKite_parameter_boxes {z t : ℝ} (hz : 1 < z) (ht : t ≠ 0)
    (h : centralKiteEquation z t = 0) (h' : centralKiteEquation z (-t) = 0) :
    (z ^ 2 = 3 ∧ t ^ 2 = 4) ∨
      ((1714000 / 1000000 : ℝ) ≤ z ∧ z < 1714001 / 1000000) ∧
        ((211 / 100 : ℝ) < |t| ∧ |t| < 212 / 100) := by
  rcases centralKite_eliminant_of_equations hz ht h h' with hEq | hp
  · exact Or.inl ⟨hEq, centralKite_equilateral_offset hz ht hEq h h'⟩
  · have hLin := centralKite_linear_of_equations hz ht h h'
    have hBase := centralKite_physical_base_interval (zero_lt_one.trans hz) hp hLin
    exact Or.inr ⟨hBase, centralKite_physical_offset_interval hBase hLin⟩

end SaariVerification
