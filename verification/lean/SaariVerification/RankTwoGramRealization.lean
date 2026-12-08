import SaariVerification.GramChart
import SaariVerification.Newtonian

namespace SaariVerification

variable {K : Type*} [Field K]

/-- Coordinates relative to the fourth body in the chart where the
first relative vector is horizontal. -/
def gramChartRelativeX (C D s : K) : Fin 4 → K := ![s, C / s, D / s, 0]

def gramChartRelativeY (A C D E s v : K) : Fin 4 → K := ![0, v / s, (A * E - C * D) / (s * v), 0]

set_option maxHeartbeats 1700000 in
/-- A rank-two Gram point is realized by the explicit Cartesian chart
once the nonzero roots of the first two principal minors are chosen. -/
theorem rankTwoGram_chart_realizes (A B C D E F s v : K)
    (hs : s ≠ 0) (hv : v ≠ 0) (hS : s ^ 2 = A) (hV : v ^ 2 = A * B - C ^ 2)
    (hDet : gramDet A B C D E F = 0) (e : Fin 6) :
    let x := gramChartRelativeX C D s
    let y := gramChartRelativeY A C D E s v
    squaredDistance (x (fourPairs e).1, y (fourPairs e).1) (x (fourPairs e).2, y (fourPairs e).2) =
      squaredDistancesOfGram A B C D E F e := by
  intro x y
  have hBase : A * B - C ^ 2 ≠ 0 := by rw [← hV]; exact pow_ne_zero 2 hv
  obtain ⟨α, β, _, _, hD, hE, hF⟩ := gram_rank_two_chart A B C D E F hBase hDet
  let qx := C / s
  let qy := v / s
  let rx := D / s
  let ry := (A * E - C * D) / (s * v)
  have ha : A ≠ 0 := by rw [← hS]; exact pow_ne_zero 2 hs
  have hq : qx ^ 2 + qy ^ 2 = B := by
    dsimp only [qx, qy]
    rw [div_pow, div_pow, ← add_div, hS, hV]
    exact (div_eq_iff ha).mpr (by ring)
  have hC : s * qx = C := mul_div_cancel₀ _ hs
  have hRx : rx = α * s + β * qx := by
    dsimp only [rx, qx]
    apply (div_eq_iff hs).mpr
    calc
      D = α * A + β * C := by linear_combination hD
      _ = (α * s + β * (C / s)) * s := by rw [← hS]; field_simp; ring
  have hRy : ry = β * qy := by
    dsimp only [ry, qy]
    apply (div_eq_iff (mul_ne_zero hs hv)).mpr
    calc
      A * E - C * D = β * v ^ 2 := by rw [hD, hE, hV]; ring
      _ = β * (v / s) * (s * v) := by field_simp; ring
  have hr : rx ^ 2 + ry ^ 2 = F := by
    calc
      _ = α ^ 2 * s ^ 2 + 2 * α * β * (s * qx) + β ^ 2 * (qx ^ 2 + qy ^ 2) := by rw [hRx, hRy]; ring
      _ = _ := by rw [hS, hC, hq, hF]; ring
  have hPr : s * rx = D := mul_div_cancel₀ _ hs
  have hQr : qx * rx + qy * ry = E := by
    calc
      _ = α * (s * qx) + β * (qx ^ 2 + qy ^ 2) := by rw [hRx, hRy]; ring
      _ = E := by rw [hC, hq, hE]; ring
  fin_cases e
  · change (s - qx) ^ 2 + (0 - qy) ^ 2 = A + B - 2 * C
    linear_combination hS + hq - 2 * hC
  · change (s - rx) ^ 2 + (0 - ry) ^ 2 = A + F - 2 * D
    linear_combination hS + hr - 2 * hPr
  · change (s - 0) ^ 2 + (0 - 0) ^ 2 = A
    simpa only [sub_zero, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hS
  · change (qx - rx) ^ 2 + (qy - ry) ^ 2 = B + F - 2 * E
    linear_combination hq + hr - 2 * hQr
  · change (qx - 0) ^ 2 + (qy - 0) ^ 2 = B
    simpa only [sub_zero] using hq
  · change (rx - 0) ^ 2 + (ry - 0) ^ 2 = F
    simpa only [sub_zero] using hr

/-- A positive rank-two Gram minor supplies the real roots for the
Cartesian reconstruction and gives a noncollinear reference triangle. -/
theorem rankTwoGram_real_chart (A B C D E F : ℝ) (hA : 0 < A) (hMinor : 0 < A * B - C ^ 2)
    (hDet : gramDet A B C D E F = 0) :
    let s := Real.sqrt A
    let v := Real.sqrt (A * B - C ^ 2)
    let x := gramChartRelativeX C D s
    let y := gramChartRelativeY A C D E s v
    x 0 * y 1 - x 1 * y 0 > 0 ∧
      ∀ e, squaredDistance (x (fourPairs e).1, y (fourPairs e).1) (x (fourPairs e).2, y (fourPairs e).2) =
        squaredDistancesOfGram A B C D E F e := by
  intro s v x y
  have hs : 0 < s := Real.sqrt_pos.mpr hA
  have hv : 0 < v := Real.sqrt_pos.mpr hMinor
  refine ⟨?_, rankTwoGram_chart_realizes A B C D E F s v hs.ne' hv.ne' (Real.sq_sqrt hA.le) (Real.sq_sqrt hMinor.le) hDet⟩
  change 0 < s * (v / s) - (C / s) * 0
  rw [mul_zero, sub_zero, mul_div_cancel₀ v hs.ne']
  exact hv

end SaariVerification
