import SaariVerification.InfinityAdjacentTransverseShape
import SaariVerification.LocalDifferentialOrder
import SaariVerification.TwoReciprocalPoleBalance
import SaariVerification.Newtonian

namespace SaariVerification

open scoped BigOperators

set_option synthInstance.maxHeartbeats 275000 in
set_option maxRecDepth 3700 in
set_option maxHeartbeats 12300000 in
/-- The scaled signed lengths, inertia, potential, and circular Newton
equations exclude a transverse four-pole chart with adjacent zeros. -/
theorem transverse_adjacent_four_poles_false_of_local_data
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Algebra k F] [IsScalarTower k A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (d : Aˣ)
    (n : ℕ) (hn : 0 < n) (ω : F) (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → F)
    (r : Fin 6 → A) (a b : A) :
    let f := algebraMap A F
    let ρ := IsLocalRing.residue A
    let X (i : Fin 4) := f z ^ (-(n : ℤ)) * f (x i)
    let Y (i : Fin 4) := f z ^ (-(n : ℤ)) * f (y i)
    let P (a : F) := D a + ω * a
    let M (a : F) := D a + (-ω) * a
    let W (e : Fin 6) := w (fourPairs e).1 (fourPairs e).2
    (∀ u, f z ^ m * D (f u) ∈ f.range) → f z ^ m * D (f z) = f (d : A) →
    (∀ i j, w i j = w j i) → (∀ i, w i i = 0) →
    (∀ e, f (r e) = f z ^ n * (W e)⁻¹) →
    ((∑ e, W e) ∈ f.range) →
    f a = (w 0 1)⁻¹ → f b = (w 0 2)⁻¹ → a ≠ 0 → b ≠ 0 → ρ a = 0 → ρ b = 0 →
    (∀ e, e ≠ 0 → e ≠ 1 → ρ (r e) ≠ 0) →
    (∀ e, let i := (fourPairs e).1; let j := (fourPairs e).2
      r e ^ 2 = (x i - x j) * (y i - y j)) →
    (∑ i, x i) = 0 → (∑ i, y i) = 0 → (∑ i, ρ (x i) * ρ (y i)) = 0 →
    (∀ i, P (P (X i)) = ∑ j, (X j - X i) * w i j ^ 3) →
    (∀ i, M (M (Y i)) = ∑ j, (Y j - Y i) * w i j ^ 3) → False := by
  classical
  intro f ρ X Y P M W hReg hTrans hSym hDiag hr hPot ha hb ha₀ hb₀ haρ hbρ hPolar hSq hx hy hI hP hM
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hp (e : Fin 6) (h₀ : e ≠ 0) (h₁ : e ≠ 1) : W e ∈ f.range := by
    obtain ⟨v, hv⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hPolar e h₀ h₁)
    have he := hr e
    rw [← hv] at he
    have hW : W e ≠ 0 := by
      intro hj
      rw [hj, inv_zero, mul_zero] at he
      exact (v.isUnit.map f).ne_zero he
    have hMul : f (v : A) * W e = f z ^ n := by
      rw [he, mul_assoc, inv_mul_cancel₀ hW, mul_one]
    refine ⟨(↑v⁻¹ : A) * z ^ n, ?_⟩
    rw [map_mul, map_pow, ← hMul, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  have hp03 : w 0 3 ∈ f.range := hp 2 (by decide) (by decide)
  have hp12 : w 1 2 ∈ f.range := hp 3 (by decide) (by decide)
  have hp13 : w 1 3 ∈ f.range := hp 4 (by decide) (by decide)
  have hp23 : w 2 3 ∈ f.range := hp 5 (by decide) (by decide)
  have hWeak (i : Fin 4) : w 3 i ∈ f.range := by
    fin_cases i
    · rwa [hSym]
    · rwa [hSym]
    · rwa [hSym]
    · change w 3 3 ∈ f.range
      rw [hDiag]
      exact f.range.zero_mem
  have hRec : w 0 1 + w 0 2 ∈ f.range := by
    have hTot : w 0 1 + w 0 2 + w 0 3 + w 1 2 + w 1 3 + w 2 3 ∈ f.range := by
      convert hPot using 1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_four]
      change _ = w 0 1 + (w 0 2 + (w 0 3 + w 1 2 + w 1 3 + w 2 3))
      ring
    have H := f.range.sub_mem (f.range.sub_mem (f.range.sub_mem (f.range.sub_mem hTot hp23) hp13) hp12) hp03
    simpa only [add_sub_cancel_right] using H
  have hFactor (v : A) (hv : v ≠ 0) (hρ : ρ v = 0) : ∃ (s : ℕ) (u : Aˣ),
      0 < s ∧ (f v)⁻¹ = f z ^ (-(s : ℤ)) * f (u : A) := by
    obtain ⟨s, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hv hz
    have hs : 0 < s := by
      by_contra! he
      have hs₀ : s = 0 := by omega
      rw [h, hs₀, pow_zero, mul_one] at hρ
      exact (u.map ρ.toMonoidHom).ne_zero hρ
    refine ⟨s, u⁻¹, hs, ?_⟩
    rw [h, map_mul, map_pow, mul_inv_rev, zpow_neg, zpow_natCast, map_units_inv]
  obtain ⟨s, u, hs, hU⟩ := hFactor a ha₀ haρ
  obtain ⟨t, v, ht, hV⟩ := hFactor b hb₀ hbρ
  rw [ha, inv_inv] at hU
  rw [hb, inv_inv] at hV
  have hRec' := hRec
  rw [hU, hV] at hRec'
  have hEqual := (two_reciprocal_poles_balance f hf hz₀ hzM s t hs ht u v hRec').1
  subst t
  have hR₀ : r 0 = z ^ n * a := by
    apply hf
    rw [map_mul, map_pow, ha]
    exact hr 0
  have hR₁ : r 1 = z ^ n * b := by
    apply hf
    rw [map_mul, map_pow, hb]
    exact hr 1
  have hLead (e : Fin 6) : let i := (fourPairs e).1; let j := (fourPairs e).2
      ρ (r e) ^ 2 = (ρ (x i) - ρ (x j)) * (ρ (y i) - ρ (y j)) := by
    intro i j
    simpa only [i, j, map_pow, map_mul, map_sub] using congrArg ρ (hSq e)
  have hZero₁ : (ρ (x 1) - ρ (x 0)) * (ρ (y 1) - ρ (y 0)) = 0 := by
    have h := hLead 0
    dsimp only at h
    rw [hR₀, map_mul, map_pow, hzρ, zero_pow hn.ne', zero_mul, zero_pow (by decide : 2 ≠ 0)] at h
    change 0 = (ρ (x 0) - ρ (x 1)) * (ρ (y 0) - ρ (y 1)) at h
    linear_combination -h
  have hZero₂ : (ρ (x 2) - ρ (x 0)) * (ρ (y 2) - ρ (y 0)) = 0 := by
    have h := hLead 1
    dsimp only at h
    rw [hR₁, map_mul, map_pow, hzρ, zero_pow hn.ne', zero_mul, zero_pow (by decide : 2 ≠ 0)] at h
    change 0 = (ρ (x 0) - ρ (x 2)) * (ρ (y 0) - ρ (y 2)) at h
    linear_combination -h
  have hNonzero : (ρ (x 1) - ρ (x 2)) * (ρ (y 1) - ρ (y 2)) ≠ 0 := by
    have he : ρ (r 3) ^ 2 = (ρ (x 1) - ρ (x 2)) * (ρ (y 1) - ρ (y 2)) := hLead 3
    rw [← he]
    exact pow_ne_zero _ (hPolar 3 (by decide) (by decide))
  have hx' : ∑ i, (ρ ∘ x) i = 0 := by simpa only [map_sum, map_zero] using congrArg ρ hx
  have hy' : ∑ i, (ρ ∘ y) i = 0 := by simpa only [map_sum, map_zero] using congrArg ρ hy
  exact transverse_adjacent_four_poles_false_of_shape D hz m d n s hn hs u v ω x y w hReg hTrans
    hx' hy' hI hZero₁ hZero₂ hNonzero hU hV (hSym 1 0) hp12 hp13 hp03 hWeak hP hM

end SaariVerification
