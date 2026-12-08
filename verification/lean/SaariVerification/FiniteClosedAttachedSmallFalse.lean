import SaariVerification.FiniteClosedAttachedSmallMatching
import SaariVerification.FiniteClosedAttachedSmallPotential

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxRecDepth 4900 in
set_option maxHeartbeats 17900000 in
/-- The common-order nontrue triangle with subcritical time scaling
contradicts regularity of the four singular reciprocals. -/
theorem closed_attached_small_uniform_false
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (s d : ℤ) (hd : 0 < d) (hds : d < s)
    (a : K) (ha : a ≠ 0) (X Y E H : Fin 3 → K⸨X⸩) (r : Fin 4 → K⸨X⸩)
    (x y : Fin 3 → K) (β : Fin 4 → K) (hβ : ∀ i, β i ≠ 0)
    (hX₀ : LaurentTermAt (X 0) 0 (x 0)) (hX₁ : LaurentTermAt (X 1) 0 (x 1))
    (hX₂ : LaurentTermAt (X 2) (2 * d) (x 2))
    (hY₀ : LaurentTermAt (Y 0) (2 * s) (y 0)) (hY₁ : LaurentTermAt (Y 1) (2 * s) (y 1))
    (hY₂ : LaurentTermAt (Y 2) 0 (y 2))
    (hr₀ : LaurentTermAt (r 0) s (β 0)) (hr₁ : LaurentTermAt (r 1) s (β 1))
    (hr₂ : LaurentTermAt (r 2) s (β 2)) (hr₃ : LaurentTermAt (r 3) d (β 3))
    (hSq₀ : X 0 * Y 0 = r 0 ^ 2) (hSq₁ : X 1 * Y 1 = r 1 ^ 2)
    (hSq₂ : (X 1 - X 0) * (Y 1 - Y 0) = r 2 ^ 2) (hSq₃ : X 2 * Y 2 = r 3 ^ 2)
    (hE : ∀ i, LaurentTermAt (E i) 0 ((E i).coeff 0))
    (hH : ∀ i, LaurentTermAt (H i) 0 ((H i).coeff 0))
    (hCancel : x 0 * (β 0)⁻¹ ^ 3 + x 1 * (β 1)⁻¹ ^ 3 = 0) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 * s)) * HahnSeries.C a) (0 : Derivation k K K)
    let W (i : Fin 4) := (r i)⁻¹ ^ 3
    let U := (r 0)⁻¹ + (r 1)⁻¹ + (r 2)⁻¹ + (r 3)⁻¹
    LaurentTermAt U 0 (U.coeff 0) →
    (∀ i, D (D (X i)) = attachedTriangleRelativeForce X W i + E i) →
    (∀ i, D (D (Y i)) = attachedTriangleRelativeForce Y W i + H i) → False := by
  intro t D W U hU hFX hFY
  let w (i : Fin 4) := (β i)⁻¹ ^ 3
  have hw₃ : w 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero (hβ 3))
  have hW₀ : LaurentTermAt (W 0) (-3 * s) (w 0) := by
    simpa only [mul_neg, neg_mul] using (hr₀.inv (hβ 0)).cube
  have hW₁ : LaurentTermAt (W 1) (-3 * s) (w 1) := by
    simpa only [mul_neg, neg_mul] using (hr₁.inv (hβ 1)).cube
  have hW₂ : LaurentTermAt (W 2) (-3 * s) (w 2) := by
    simpa only [mul_neg, neg_mul] using (hr₂.inv (hβ 2)).cube
  have hW₃ : LaurentTermAt (W 3) (-3 * d) (w 3) := by
    simpa only [mul_neg, neg_mul] using (hr₃.inv (hβ 3)).cube
  have hs₀ : x 0 * y 0 = β 0 ^ 2 := by
    have h := (hX₀.mul hY₀).coeff
    rw [zero_add, hSq₀, hr₀.sq.coeff] at h
    exact h.symm
  have hs₁ : x 1 * y 1 = β 1 ^ 2 := by
    have h := (hX₁.mul hY₁).coeff
    rw [zero_add, hSq₁, hr₁.sq.coeff] at h
    exact h.symm
  have hs₂ : (x 1 - x 0) * (y 1 - y 0) = β 2 ^ 2 := by
    have h := ((hX₁.sub hX₀).mul (hY₁.sub hY₀)).coeff
    rw [zero_add, hSq₂, hr₂.sq.coeff] at h
    exact h.symm
  have hs₃ : x 2 * y 2 = β 3 ^ 2 := by
    have h := (hX₂.mul hY₂).coeff
    rw [add_zero, hSq₃, hr₃.sq.coeff] at h
    exact h.symm
  have hxyNZ : x 2 * y 2 ≠ 0 := by
    rw [hs₃]
    exact pow_ne_zero 2 (hβ 3)
  have hx₂ : x 2 ≠ 0 := left_ne_zero_of_mul hxyNZ
  have hy₂ : y 2 ≠ 0 := right_ne_zero_of_mul hxyNZ
  have hyneq : y 0 ≠ y 1 := by
    intro hh
    rw [hh, sub_self, mul_zero] at hs₂
    exact pow_ne_zero 2 (hβ 2) hs₂.symm
  obtain ⟨hsd, hds'⟩ := closed_attached_small_uniform_order_bounds (k := k) s d hd hds a ha
    X Y E H W x y w hx₂ hy₂ hw₃ hX₀ hX₁ hX₂ hY₀ hY₁ hY₂
    hW₀ hW₁ hW₂ hW₃ (hE 2) (hH 0) hCancel (hFX 2) (hFY 0)
  obtain ⟨hXP₀, hXP₁⟩ := closed_attached_small_plus_corrections (k := k) s d hd hds a ha
    X E W x w hX₀ hX₁ hX₂ hW₀ hW₁ hW₂ hW₃ hE hFX
  let h := 2 * s - 3 * d
  let A (j : ℤ) := a ^ 2 * (j : K) * ((j : K) - ((2 * s : ℤ) : K))
  let γ := -(y 2 * w 3) / A (2 * s + h)
  let C := x 0 ^ 2 * (β 0)⁻¹ ^ 5 + x 1 ^ 2 * (β 1)⁻¹ ^ 5
  let dY (i : Fin 3) := Y i - HahnSeries.single (2 * s) (y i)
  have hTime : 4 * s - 3 * d = 2 * s + h := by dsimp only [h]; omega
  have hJets := closed_attached_small_minus_corrections (k := k) s d hd hds hsd hds'
    a ha Y H W y w hY₀ hY₁ hY₂ hW₀ hW₁ hW₂ hW₃ hH hFY
  simp only [hTime] at hJets
  obtain ⟨hYM₀, hYM₁, hYM₂⟩ := hJets
  have hF₂ : D (D (X 2)) = -(X 0 * (r 0)⁻¹ ^ 3) - X 1 * (r 1)⁻¹ ^ 3 - 2 * (X 2 * (r 3)⁻¹ ^ 3) + E 2 := by
    rw [hFX]
    change -X 0 * (r 0)⁻¹ ^ 3 - X 1 * (r 1)⁻¹ ^ 3 - 2 * X 2 * (r 3)⁻¹ ^ 3 + E 2 = _
    ring
  have hXP (i : Fin 2) : LaurentTermAt (X i.castSucc - HahnSeries.single 0 (x i.castSucc)) s
      ((X i.castSucc - HahnSeries.single 0 (x i.castSucc)).coeff s) := by
    fin_cases i
    · exact ⟨hXP₀.lower, rfl⟩
    · exact ⟨hXP₁.lower, rfl⟩
  have hYM (i : Fin 2) : LaurentTermAt (dY i.castSucc) (2 * s + h) γ := by
    fin_cases i
    · exact hYM₀
    · exact hYM₁
  obtain ⟨hOrder, hCoeffX, hCoeffY⟩ := closed_attached_small_order_matching (k := k) s d hd hds hsd hds'
    a ha X Y r x y β (hβ 0) (hβ 1) (hβ 3) hyneq hX₂ hY₂ hx₂ hy₂ hr₀ hr₁ hr₃
    hY₀ hY₁ hSq₀ hSq₁ hs₀ hs₁ hCancel (E 2) (hE 2) hXP hYM hF₂
  change A (2 * d) * x 2 = (3 / 2 : K) * γ * C at hCoeffX
  change A (2 * s + h) * γ = -(y 2 * (β 3)⁻¹ ^ 3) at hCoeffY
  let X' : Fin 4 → K⸨X⸩ := ![X 0, X 1, X 1 - X 0, X 2]
  let Y' : Fin 4 → K⸨X⸩ := ![Y 0, Y 1, Y 1 - Y 0, Y 2]
  let x' : Fin 4 → K := ![x 0, x 1, x 1 - x 0, x 2]
  let y' : Fin 4 → K := ![y 0, y 1, y 1 - y 0, y 2]
  let p (i : Fin 4) := X' i - HahnSeries.single 0 (x' i)
  let q (i : Fin 4) := Y' i - HahnSeries.single (2 * s) (y' i)
  have hSingle (n : ℤ) (b c : K) : HahnSeries.single n (b - c) =
      (HahnSeries.single n b : K⸨X⸩) - HahnSeries.single n c :=
    map_sub (HahnSeries.single.addMonoidHom n) b c
  have hp : p 1 - p 0 = p 2 := by
    change X 1 - HahnSeries.single 0 (x 1) - (X 0 - HahnSeries.single 0 (x 0)) =
      X 1 - X 0 - HahnSeries.single 0 (x 1 - x 0)
    rw [hSingle]
    abel
  have hq : q 1 - q 0 = q 2 := by
    change Y 1 - HahnSeries.single (2 * s) (y 1) - (Y 0 - HahnSeries.single (2 * s) (y 0)) =
      Y 1 - Y 0 - HahnSeries.single (2 * s) (y 1 - y 0)
    rw [hSingle]
    abel
  have hp₂ := hXP₁.sub hXP₀
  change LaurentTermAt (p 1 - p 0) _ _ at hp₂
  rw [hp] at hp₂
  change LaurentTermAt (q 1 - q 0) _ _ at hYM₂
  rw [hq] at hYM₂
  have hP := closed_attached_small_potential_sum s d hd hds hOrder X' Y' r x' y' β
    (fun i => (p i).coeff s) γ hβ
    (by intro i; fin_cases i; exact hr₀; exact hr₁; exact hr₂) hr₃
    (by intro i; fin_cases i; exact hY₀; exact hY₁; exact hY₁.sub hY₀)
    (by intro i; fin_cases i; exact hXP 0; exact hXP 1; exact ⟨hp₂.lower, rfl⟩)
    (by intro i; fin_cases i; exact hSq₀; exact hSq₁; exact hSq₂)
    (by intro i; fin_cases i; exact hs₀; exact hs₁; exact hs₂)
    hCancel hYM₀ hYM₁ ⟨hYM₂.lower, rfl⟩ hq
  change U.coeff (-d) = (β 3)⁻¹ + (3 / 8 : K) * γ ^ 2 * C at hP
  rw [closed_attached_small_potential_coefficient s d hOrder a γ C (x 2) (y 2) (β 3)
    (hβ 3) hs₃ (by simpa only [hTime] using hCoeffY) hCoeffX, (hU.earlier (by omega)).coeff] at hP
  exact mul_ne_zero (by norm_num : (17 / 11 : K) ≠ 0) (inv_ne_zero (hβ 3)) hP.symm

end

end SaariVerification
