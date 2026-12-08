import SaariVerification.FiniteClosedPathOrders
import SaariVerification.MonomialTimeResonantTerm

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxRecDepth 3800 in
set_option maxHeartbeats 9900000 in
/-- The first corrections to the end sums of an opposite-residue
alternating path follow from the two exact force sums. -/
theorem closed_alternating_path_nonresonant_corrections {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s m : ℤ) (hm : 0 < m) (hms : m < s) (hTime : 3 * s < 2 * N)
    (hOrder : 2 * s + 3 * m = 2 * N)
    (a : K) (ha : a ≠ 0) (X Y W E H : Fin 3 → K⸨X⸩)
    (x y v w w₁ : K)
    (hX₀ : LaurentTermAt (X 0) (2 * s) x) (hX₂ : LaurentTermAt (X 2) (2 * s) (-x))
    (hY₀ : LaurentTermAt (Y 0) 0 y) (hY₁ : LaurentTermAt (Y 1) (2 * m) v)
    (hY₂ : LaurentTermAt (Y 2) 0 (-y))
    (hW₀ : LaurentTermAt (W 0) (-3 * s) w) (hW₁ : LaurentTermAt (W 1) (-3 * m) w₁)
    (hW₂ : LaurentTermAt (W 2) (-3 * s) (-w))
    (hE : ∀ i, LaurentTermAt (E i) 0 ((E i).coeff 0))
    (hH : ∀ i, LaurentTermAt (H i) 0 ((H i).coeff 0)) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    (∀ i, D (D (X i)) = alternatingPathRelativeForce X W i + E i) →
    (∀ i, D (D (Y i)) = alternatingPathRelativeForce Y W i + H i) →
    let b := 2 * N - 3 * s
    let L (j : ℤ) := a ^ 2 * (j : K) * ((j : K) - (N : K))
    let Xsum := X 0 + X 2
    let Ysum := Y 0 + Y 2
    LaurentTermAt (Xsum - HahnSeries.single N (Xsum.coeff N)) (2 * s + b)
      (-4 * x * w / L (2 * s + b)) ∧
    LaurentTermAt Ysum b (-4 * y * w / L b) := by
  intro t D hFX hFY b L Xsum Ysum
  have hs : 0 < s := hm.trans hms
  have hb : 0 < b := by dsimp only [b]; omega
  have hbN : b < N := by dsimp only [b]; omega
  have hXN : N < 2 * s + b := by dsimp only [b]; omega
  have hN : N ≠ 0 := by omega
  have hX0 : LaurentTermAt (X 0 * W 0) (-s) (x * w) := by
    convert hX₀.mul hW₀ using 1
    omega
  have hX2 : LaurentTermAt (X 2 * W 2) (-s) (x * w) := by
    have h := hX₂.mul hW₂
    simpa only [show 2 * s + -(3 : ℤ) * s = -s by omega, neg_mul_neg] using h
  have hY0 : LaurentTermAt (Y 0 * W 0) (-3 * s) (y * w) := by
    simpa only [zero_add] using hY₀.mul hW₀
  have hY2 : LaurentTermAt (Y 2 * W 2) (-3 * s) (y * w) := by
    simpa only [zero_add, neg_mul_neg] using hY₂.mul hW₂
  have hXeq : D (D Xsum) = -2 * (X 0 * W 0 + X 2 * W 2) + (E 0 + E 2) := by
    dsimp only [Xsum]
    rw [map_add D, map_add D, hFX 0, hFX 2]
    change (-2 * X 0 * W 0 - X 1 * W 1 + E 0) + (X 1 * W 1 - 2 * X 2 * W 2 + E 2) = _
    ring
  have hYeq : D (D Ysum) = -2 * (Y 0 * W 0 + Y 2 * W 2) + (H 0 + H 2) := by
    dsimp only [Ysum]
    rw [map_add D, map_add D, hFY 0, hFY 2]
    change (-2 * Y 0 * W 0 - Y 1 * W 1 + H 0) + (Y 1 * W 1 - 2 * Y 2 * W 2 + H 2) = _
    ring
  have hXforce : LaurentTermAt (D (D Xsum)) (2 * s + b - 2 * N) (-4 * x * w) := by
    have h := ((hX0.add hX2).neg_two_mul).add (((hE 0).add (hE 2)).earlier (by omega : -s < 0))
    have he : 2 * s + b - 2 * N = -s := by dsimp only [b]; omega
    rw [he, hXeq]
    convert h using 1
    ring
  have hYforce : LaurentTermAt (D (D Ysum)) (b - 2 * N) (-4 * y * w) := by
    have h := ((hY0.add hY2).neg_two_mul).add (((hH 0).add (hH 2)).earlier (by omega : -3 * s < 0))
    have he : b - 2 * N = -3 * s := by dsimp only [b]; omega
    rw [he, hYeq]
    convert h using 1
    ring
  have hx₀ : Xsum.coeff 0 = 0 := ((hX₀.add hX₂).earlier (by omega : 0 < 2 * s)).coeff
  have hy₀ : Ysum.coeff 0 = 0 := (hY₀.add hY₂).coeff.trans (add_neg_cancel y)
  have hX' := monomial_time_position_term_minus_resonance (k := k) N (2 * s + b)
    hN (by omega) hXN.ne' a ha Xsum (-4 * x * w) hx₀ hXforce
  have hY' := monomial_time_position_term_minus_resonance (k := k) N b
    hN hb.ne' hbN.ne a ha Ysum (-4 * y * w) hy₀ hYforce
  have hRes : LaurentTermAt (HahnSeries.single N (Ysum.coeff N) : K⸨X⸩) N (Ysum.coeff N) :=
    ⟨HahnSeries.orderTop_single_le, HahnSeries.coeff_single_same _ _⟩
  refine ⟨hX', ?_⟩
  have hRest := hY'.add (hRes.earlier hbN)
  simpa only [sub_add_cancel, add_zero] using hRest

end

end SaariVerification
