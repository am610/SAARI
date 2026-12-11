import SaariVerification.FiniteClosedAttachedReduction
import SaariVerification.FiniteClosedAttachedSmallFalse
import SaariVerification.FiniteClosedAttachedCriticalLeading
import SaariVerification.FiniteTransverseAttachedOppositeResonance
import SaariVerification.LaurentPowerSeriesLeading

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4800 in
set_option maxHeartbeats 5600000 in
/-- A closed nontrue attached triangle has critical time order, and
its attachment order is one third of its common inner order. -/
theorem finite_closed_attached_critical_time_bound {k K : Type*}
    [Field k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (r : Fin 4 → K⟦X⟧)
    (x y extX extY : Fin 3 → K⟦X⟧)
    (hLarge₀ : IsUnit (x 0)) (hLarge₁ : IsUnit (x 1))
    (hLarge₂ : IsUnit (x 1 - x 0)) (hLargeA : IsUnit (y 2))
    (hNonzero : ∀ i, r i ≠ 0) (hZero : ∀ i, PowerSeries.constantCoeff K (r i) = 0) :
    let L := K⸨X⸩
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let W (i : Fin 4) := (f (r i))⁻¹ ^ 3
    x 0 * y 0 = r 0 ^ 2 → x 1 * y 1 = r 1 ^ 2 →
    (x 1 - x 0) * (y 1 - y 0) = r 2 ^ 2 → y 2 * x 2 = r 3 ^ 2 →
    (∑ i, (f (r i))⁻¹) ∈ f.range →
    (∀ i, D (D (f (x i))) = attachedTriangleRelativeForce (f ∘ x) W i + f (extX i)) →
    (∀ i, D (D (f (y i))) = attachedTriangleRelativeForce (f ∘ y) W i + f (extY i)) →
    ∃ (s d : ℕ) (u : Fin 4 → K⟦X⟧ˣ), 0 < d ∧ d < s ∧ 3 * d = s ∧ 2 * N = 3 * s ∧
      (∀ i, r i = (PowerSeries.X : K⟦X⟧) ^ (![s, s, s, d] : Fin 4 → ℕ) i * (u i : K⟦X⟧)) ∧
      ρ (x 0) * (ρ (u 0 : K⟦X⟧))⁻¹ ^ 3 + ρ (x 1) * (ρ (u 1 : K⟦X⟧))⁻¹ ^ 3 = 0 := by
  intro L f t ρ D W h₀ h₁ h₂ h₃ hPot hFX hFY
  obtain ⟨s, d, u, hd, hds, hr, hCancel⟩ := finite_closed_attached_uniform_cancellation_of_relative_equations
    (k := k) N a ha r x y extX extY hLarge₀ hLarge₁ hLarge₂ hLargeA hNonzero hZero
    h₀ h₁ h₂ h₃ hPot hFX hFY
  let B := K⟦X⟧
  let z := (PowerSeries.X : B)
  let n : Fin 4 → ℕ := ![s, s, s, d]
  have hr₀ : r 0 = z ^ s * (u 0 : B) := hr 0
  have hr₁ : r 1 = z ^ s * (u 1 : B) := hr 1
  have hr₂ : r 2 = z ^ s * (u 2 : B) := hr 2
  have hr₃ : r 3 = z ^ d * (u 3 : B) := hr 3
  obtain ⟨v₀, hv₀, _⟩ := path_small_factor (z := z) (s := s) (x 0) (y 0) hLarge₀ (u 0)
    (by rw [← hr₀]; exact h₀)
  obtain ⟨v₁, hv₁, _⟩ := path_small_factor (z := z) (s := s) (x 1) (y 1) hLarge₁ (u 1)
    (by rw [← hr₁]; exact h₁)
  obtain ⟨v₂, hv₂, _⟩ := path_small_factor (z := z) (s := s) (x 1 - x 0) (y 1 - y 0) hLarge₂ (u 2)
    (by rw [← hr₂]; exact h₂)
  obtain ⟨vA, hvA, _⟩ := path_small_factor (z := z) (s := d) (y 2) (x 2) hLargeA (u 3)
    (by rw [← hr₃]; exact h₃)
  let α : Fin 3 → K := ![ρ (x 0), ρ (x 1), ρ (vA : B)]
  let c : Fin 3 → K := ![ρ (v₀ : B), ρ (v₁ : B), ρ (y 2)]
  let β (i : Fin 4) := ρ (u i : B)
  have hβ (i : Fin 4) : β i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  have hp (j : ℕ) (p : B) : LaurentTermAt (f (z ^ j * p)) (j : ℤ) (ρ p) := by
    have he := laurent_zpow_mul_powerSeries_coeff (K := K) (j : ℤ) p
    have hz : f z = t := PowerSeries.coe_X
    rw [map_mul f, map_pow f, hz, ← zpow_natCast]
    exact ⟨(LaurentTermAt.of_coeffs he.1).lower, he.2⟩
  have hReg (p : B) : LaurentTermAt (f p) 0 (ρ p) := by
    simpa only [pow_zero, one_mul, Nat.cast_zero] using hp 0 p
  have hX₂ : LaurentTermAt (f (x 2)) (2 * (d : ℤ)) (α 2) := by
    rw [hvA]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp (2 * d) (vA : B)
  have hY₀ : LaurentTermAt (f (y 0)) (2 * (s : ℤ)) (c 0) := by
    rw [hv₀]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp (2 * s) (v₀ : B)
  have hY₁ : LaurentTermAt (f (y 1)) (2 * (s : ℤ)) (c 1) := by
    rw [hv₁]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp (2 * s) (v₁ : B)
  have hR (i : Fin 4) : LaurentTermAt (f (r i)) (n i : ℤ) (β i) := by rw [hr i]; exact hp _ _
  have hSum : LaurentTermAt ((f (r 0))⁻¹ + (f (r 1))⁻¹ + (f (r 2))⁻¹ + (f (r 3))⁻¹) 0
      (((f (r 0))⁻¹ + (f (r 1))⁻¹ + (f (r 2))⁻¹ + (f (r 3))⁻¹).coeff 0) := by
    obtain ⟨p, he⟩ := hPot
    rw [Fin.sum_univ_four] at he
    rw [← he]
    exact ⟨(hReg p).lower, rfl⟩
  have hL₀ := congrArg f h₀
  have hL₁ := congrArg f h₁
  have hL₂ := congrArg f h₂
  have hL₃ := congrArg f h₃
  simp only [map_mul f, map_sub f, map_pow f] at hL₀ hL₁ hL₂ hL₃
  have hExt (p : Fin 3 → B) (i : Fin 3) : LaurentTermAt (f (p i)) 0 ((f (p i)).coeff 0) :=
    ⟨(hReg (p i)).lower, rfl⟩
  have hTime : 2 * N ≤ 3 * s := by
    apply le_of_not_gt
    intro hLt
    let v : Fin 3 → Bˣ := ![v₀, v₁, v₂]
    have hWF : (fun j => (f (z ^ n j * (u j : B)))⁻¹ ^ 3) = W := by
      funext j
      have he : r j = z ^ n j * (u j : B) := hr j
      change (f (z ^ n j * (u j : B)))⁻¹ ^ 3 = (f (r j))⁻¹ ^ 3
      rw [← he]
    have hFY' (i : Fin 3) : D (D (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
        (fun j => (f (z ^ n j * (u j : B)))⁻¹ ^ 3) i + f (extY i) := by
      rw [hWF]
      exact hFY i
    have hEq : 2 * s = N := finite_transverse_attached_opposite_resonance (k := k) N s (by omega) a ha
      n (by intro i; fin_cases i <;> exact le_rfl) rfl u v y extY hv₀ hv₁ hv₂ hFY' hLt
    have hD : D = scaledLaurentEuler (t ^ (-(2 * (s : ℤ))) * HahnSeries.C a) (0 : Derivation k K K) := by
      dsimp only [D]
      rw [← hEq, Nat.cast_mul, Nat.cast_ofNat]
    rw [hD] at hFX hFY
    exact closed_attached_small_uniform_false (k := k) (s : ℤ) (d : ℤ) (by exact_mod_cast hd)
      (by exact_mod_cast hds) a ha (f ∘ x) (f ∘ y) (f ∘ extX) (f ∘ extY) (f ∘ r)
      α c β hβ (hReg (x 0)) (hReg (x 1)) hX₂ hY₀ hY₁ (hReg (y 2))
      (hR 0) (hR 1) (hR 2) (hR 3) hL₀ hL₁ hL₂ ((mul_comm _ _).trans hL₃)
      (hExt extX) (hExt extY) hCancel hSum hFX hFY
  have hRX₀ : LaurentTermAt (f (r 0)) (s : ℤ) (β 0) := hR 0
  have hRX₁ : LaurentTermAt (f (r 1)) (s : ℤ) (β 1) := hR 1
  have hRX₂ : LaurentTermAt (f (r 2)) (s : ℤ) (β 2) := hR 2
  have hX₀ : LaurentTermAt (f (x 0)) 0 (α 0) := hReg (x 0)
  have hX₁ : LaurentTermAt (f (x 1)) 0 (α 1) := hReg (x 1)
  have hS₀ : α 0 * c 0 = β 0 ^ 2 := by
    have h := (hX₀.mul hY₀).coeff
    rw [zero_add, hL₀, hRX₀.sq.coeff] at h
    exact h.symm
  have hS₁ : α 1 * c 1 = β 1 ^ 2 := by
    have h := (hX₁.mul hY₁).coeff
    rw [zero_add, hL₁, hRX₁.sq.coeff] at h
    exact h.symm
  have hS₂ : (α 1 - α 0) * (c 1 - c 0) = β 2 ^ 2 := by
    have h := ((hX₁.sub hX₀).mul (hY₁.sub hY₀)).coeff
    rw [zero_add, hL₂, hRX₂.sq.coeff] at h
    exact h.symm
  have ha₀ : α 0 ≠ 0 := (hLarge₀.map ρ).ne_zero
  have hc₂ : c 2 ≠ 0 := (hLargeA.map ρ).ne_zero
  obtain ⟨_, _, hOrder, hCritical⟩ := closed_attached_critical_leading_orders (k := k) (N : ℤ) (s : ℤ) (d : ℤ)
    (by exact_mod_cast hd) (by exact_mod_cast hds) (by exact_mod_cast hTime) a
    (f ∘ x) (f ∘ y) (f ∘ extX) (f ∘ extY) (f ∘ r) α c β hβ ha₀ hc₂
    hX₀ hX₁ hX₂ hY₀ hY₁ (hReg (y 2)) hRX₀ hRX₁ hRX₂ (hR 3) hS₀ hS₁ hS₂
    (hExt extX) (hExt extY) hSum hFX hFY
  exact ⟨s, d, u, hd, hds, by exact_mod_cast hOrder, by exact_mod_cast hCritical, hr, hCancel⟩

end

end SaariVerification
