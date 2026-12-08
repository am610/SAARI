import SaariVerification.FiniteClosedPathPotential
import SaariVerification.FiniteClosedPathOrders
import SaariVerification.MonomialTimeLaurent

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxHeartbeats 5600000 in
/-- Below an imposed acceleration order, the only potentially
nonzero position coefficients are the two Euler resonances. -/
private theorem monomial_time_coeff_zero_of_bound {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N b j : ℤ) (a : K) (ha : a ≠ 0) (p : K⸨X⸩) (hj : j < b) (hj₀ : j ≠ 0) (hjN : j ≠ N) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    LaurentTermAt (D (D p)) (b - 2 * N) ((D (D p)).coeff (b - 2 * N)) → p.coeff j = 0 := by
  intro t D h
  have hc := monomial_time_laurent_acceleration_coeff (k := k) N a p j
  change (D (D p)).coeff (j - 2 * N) = _ at hc
  rw [((h.earlier (by omega : j - 2 * N < b - 2 * N)).coeff)] at hc
  have hNZ : a ^ 2 * (j : K) * ((j : K) - (N : K)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (Int.cast_ne_zero.mpr hj₀))
      (sub_ne_zero.mpr (Int.cast_injective.ne hjN))
  exact (mul_eq_zero.mp hc.symm).resolve_left hNZ

set_option maxRecDepth 4300 in
set_option maxHeartbeats 11800000 in
/-- The opposite-residue alternating path cannot have a resonant
end separation. The sum of the two small components loses the
middle force exactly, while their squared-length difference is
forced by its surviving term in the potential. -/
theorem closed_alternating_path_resonant_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (s m : ℤ) (hm : 0 < m) (hms : m < s)
    (a : K) (ha : a ≠ 0) (X Y W E H : Fin 3 → K⸨X⸩)
    (x y w : Fin 3 → K) (hYop : y 2 = -y 0) (hXop : x 2 = -x 0)
    (hX₀ : LaurentTermAt (X 0) (2 * s) (x 0)) (hX₂ : LaurentTermAt (X 2) (2 * s) (x 2))
    (hY₀ : LaurentTermAt (Y 0) 0 (y 0)) (hY₁ : LaurentTermAt (Y 1) (2 * m) (y 1))
    (hY₂ : LaurentTermAt (Y 2) 0 (y 2))
    (hW₀ : LaurentTermAt (W 0) (-3 * s) (w 0)) (hW₁ : LaurentTermAt (W 1) (-3 * m) (w 1))
    (hW₂ : LaurentTermAt (W 2) (-3 * s) (w 2))
    (hE : ∀ i, LaurentTermAt (E i) 0 ((E i).coeff 0))
    (hH : ∀ i, LaurentTermAt (H i) 0 ((H i).coeff 0))
    (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (r₀ r₁ r₂ : K⸨X⸩)
    (h₀ : LaurentTermAt r₀ s β) (h₁ : LaurentTermAt r₁ m γ) (h₂ : LaurentTermAt r₂ s (-β))
    (hPot : LaurentTermAt (r₀⁻¹ + r₁⁻¹ + r₂⁻¹) 0 ((r₀⁻¹ + r₁⁻¹ + r₂⁻¹).coeff 0))
    (hR₀ : r₀ ^ 2 = X 0 * Y 0) (hR₂ : r₂ ^ 2 = X 2 * Y 2) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 * s)) * HahnSeries.C a) (0 : Derivation k K K)
    (∀ i, D (D (X i)) = alternatingPathRelativeForce X W i + E i) →
    (∀ i, D (D (Y i)) = alternatingPathRelativeForce Y W i + H i) →
    False := by
  intro t D hFX hFY
  have hs : 0 < s := hm.trans hms
  have hC (v : K) : LaurentTermAt (HahnSeries.C v) 0 v := LaurentTermAt.const v
  have hOuterAcc (V : K⸨X⸩) (v d : K)
      (hV : LaurentTermAt V 0 v) (hF : LaurentTermAt (D (D V)) (-3 * s) d) :
      LaurentTermAt (V - HahnSeries.C v) s ((V - HahnSeries.C v).coeff s) := by
    apply LaurentTermAt.of_coeffs
    intro j hj
    by_cases hzero : j = 0
    · subst j
      exact (hV.sub (hC v)).coeff.trans (sub_self v)
    have hF' : LaurentTermAt (D (D V)) (s - 2 * (2 * s)) ((D (D V)).coeff (s - 2 * (2 * s))) := by
      have he : s - 2 * (2 * s) = -3 * s := by omega
      rw [he]
      exact ⟨hF.lower, rfl⟩
    have hc := monomial_time_coeff_zero_of_bound (k := k) (2 * s) s j a ha V hj hzero (by omega) hF'
    rw [HahnSeries.coeff_sub, hc, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hzero, sub_zero]
  have hY0 : LaurentTermAt (Y 0 * W 0) (-3 * s) (y 0 * w 0) := by
    simpa only [zero_add] using hY₀.mul hW₀
  have hY1 : LaurentTermAt (Y 1 * W 1) (-m) (y 1 * w 1) := by
    convert hY₁.mul hW₁ using 1
    omega
  have hY2 : LaurentTermAt (Y 2 * W 2) (-3 * s) (y 2 * w 2) := by
    simpa only [zero_add] using hY₂.mul hW₂
  have hMinusForce (V A₀ B₀ T : K⸨X⸩) (p q r : K)
      (hA : LaurentTermAt A₀ (-3 * s) p) (hB : LaurentTermAt B₀ (-m) q)
      (hT : LaurentTermAt T 0 r) (hF : D (D V) = -2 * A₀ + B₀ + T) :
      LaurentTermAt (D (D V)) (-3 * s) (-2 * p) := by
    rw [hF]
    simpa only [add_zero] using
      ((LaurentTermAt.neg_two_mul hA).add (hB.earlier (by omega : -3 * s < -m))).add
        (hT.earlier (by omega))
  have hLarge₀ : LaurentTermAt (Y 0 - HahnSeries.C (y 0)) s ((Y 0 - HahnSeries.C (y 0)).coeff s) := by
    apply hOuterAcc (Y 0) (y 0) _ hY₀
    apply hMinusForce (Y 0) (Y 0 * W 0) (-(Y 1 * W 1)) (H 0) _ _ _ hY0 hY1.neg (hH 0)
    rw [hFY 0]
    change -2 * Y 0 * W 0 - Y 1 * W 1 + H 0 = _
    ring
  have hLarge₂ : LaurentTermAt (Y 2 - HahnSeries.C (y 2)) s ((Y 2 - HahnSeries.C (y 2)).coeff s) := by
    apply hOuterAcc (Y 2) (y 2) _ hY₂
    apply hMinusForce (Y 2) (Y 2 * W 2) (Y 1 * W 1) (H 2) _ _ _ hY2 hY1 (hH 2)
    rw [hFY 2]
    change Y 1 * W 1 - 2 * Y 2 * W 2 + H 2 = _
    ring
  have hX0 : LaurentTermAt (X 0 * W 0) (-s) (x 0 * w 0) := by
    convert hX₀.mul hW₀ using 1
    omega
  have hX2 : LaurentTermAt (X 2 * W 2) (-s) (x 2 * w 2) := by
    convert hX₂.mul hW₂ using 1
    omega
  have hCombined : D (D (X 0 + X 2)) = -2 * (X 0 * W 0 + X 2 * W 2) + (E 0 + E 2) := by
    rw [map_add D, map_add D, hFX 0, hFX 2]
    change (-2 * X 0 * W 0 - X 1 * W 1 + E 0) + (X 1 * W 1 - 2 * X 2 * W 2 + E 2) = _
    ring
  have hForceSum : LaurentTermAt (D (D (X 0 + X 2))) (-s) (-2 * (x 0 * w 0 + x 2 * w 2)) := by
    rw [hCombined]
    simpa only [add_zero] using (LaurentTermAt.neg_two_mul (hX0.add hX2)).add
      (((hE 0).add (hE 2)).earlier (by omega : -s < 0))
  have hSmall : LaurentTermAt (X 0 + X 2) (3 * s) ((X 0 + X 2).coeff (3 * s)) := by
    apply LaurentTermAt.of_coeffs
    intro j hj
    rcases lt_trichotomy j (2 * s) with hlt | he | hgt
    · exact ((hX₀.add hX₂).earlier hlt).coeff
    · rw [he]
      exact (hX₀.add hX₂).coeff.trans (by rw [hXop, add_neg_cancel])
    · apply monomial_time_coeff_zero_of_bound (k := k) (2 * s) (3 * s) j a ha (X 0 + X 2)
        hj (by omega) hgt.ne'
      have hEq : 3 * s - 2 * (2 * s) = -s := by omega
      rw [hEq]
      exact ⟨hForceSum.lower, rfl⟩
  have hS : LaurentTermAt (r₀ ^ 2 - r₂ ^ 2) (3 * s) ((r₀ ^ 2 - r₂ ^ 2).coeff (3 * s)) := by
    have hA := (hC (y 0)).mul hSmall
    have hB := (hX₀.mul hLarge₀).sub (hX₂.mul hLarge₂)
    have hIndex : 0 + 3 * s = 3 * s := by omega
    have hIndex' : 2 * s + s = 3 * s := by omega
    rw [hIndex] at hA
    rw [hIndex'] at hB
    have h := hA.add hB
    have hS : HahnSeries.C (y 0) * (X 0 + X 2) +
        (X 0 * (Y 0 - HahnSeries.C (y 0)) - X 2 * (Y 2 - HahnSeries.C (y 2))) = r₀ ^ 2 - r₂ ^ 2 := by
      rw [hYop, map_neg, hR₀, hR₂]
      ring
    rw [hS] at h
    exact ⟨h.lower, rfl⟩
  have hLow := closed_alternating_path_squared_correction s m hm β γ hβ hγ r₀ r₁ r₂ h₀ h₁ h₂ hPot
  exact mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) (pow_ne_zero 3 hβ)) (inv_ne_zero hγ)
    (hLow.coeff.symm.trans (hS.earlier (by omega)).coeff)

end

end SaariVerification
