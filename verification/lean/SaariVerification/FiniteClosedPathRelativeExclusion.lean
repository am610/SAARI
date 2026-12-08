import SaariVerification.FiniteTransversePathExclusion
import SaariVerification.FiniteTransversePathEndFactorization
import SaariVerification.FiniteClosedPathResonance
import SaariVerification.FiniteClosedPathNonresonantFalse
import SaariVerification.LaurentPowerSeriesLeading

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4700 in
set_option maxHeartbeats 16200000 in
/-- An exact alternating path at a finite closed chart is excluded
for every pair of limiting large end components. -/
theorem finite_closed_path_false_of_relative_equations {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (hN : 0 < N) (a : K) (ha : a ≠ 0)
    (r x y extX extY : Fin 3 → K⟦X⟧)
    (hLarge₀ : IsUnit (y 0)) (hLarge₁ : IsUnit (x 1)) (hLarge₂ : IsUnit (y 2))
    (hNonzero : ∀ i, r i ≠ 0) (hZero : ∀ i, PowerSeries.constantCoeff K (r i) = 0) :
    let F := K⸨X⸩
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : F := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let W (i : Fin 3) := (f (r i))⁻¹ ^ 3
    (∀ i, x i * y i = r i ^ 2) →
    (∑ i, (f (r i))⁻¹) ∈ f.range →
    (∀ i, D (D (f (x i))) = alternatingPathRelativeForce (f ∘ x) W i + f (extX i)) →
    (∀ i, D (D (f (y i))) = alternatingPathRelativeForce (f ∘ y) W i + f (extY i)) →
    False := by
  intro F f t ρ D W hSq hPot hFX hFY
  by_cases hOut : ρ (y 0) + ρ (y 2) ≠ 0
  · exact finite_transverse_path_false_of_relative_equations (k := k) N a ha r x y extX extY
      hLarge₀ hLarge₁ hLarge₂ hNonzero hZero hOut hSq hPot hFX hFY
  have hOut' : ρ (y 2) = -ρ (y 0) := eq_neg_of_add_eq_zero_right (Classical.not_not.mp hOut)
  let B := K⟦X⟧
  let z := (PowerSeries.X : B)
  obtain ⟨s, m, u, hm, hms, hR, hOpp⟩ := finite_path_end_maximal_factorization (k := k)
    N a ha r x y extX extY hLarge₀ hLarge₁ hLarge₂ hNonzero hZero hSq hPot hFX hFY
  have hR₀ : r 0 = z ^ s * (u 0 : B) := hR 0
  have hR₁ : r 1 = z ^ m * (u 1 : B) := hR 1
  have hR₂ : r 2 = z ^ s * (u 2 : B) := hR 2
  obtain ⟨v₀, hv₀, hv₀'⟩ := path_small_factor (y 0) (x 0) hLarge₀ (u 0)
    ((mul_comm _ _).trans ((hSq 0).trans (congrArg (fun q : B => q ^ 2) hR₀)))
  obtain ⟨v₁, hv₁, _⟩ := path_small_factor (x 1) (y 1) hLarge₁ (u 1)
    ((hSq 1).trans (congrArg (fun q : B => q ^ 2) hR₁))
  obtain ⟨v₂, hv₂, hv₂'⟩ := path_small_factor (y 2) (x 2) hLarge₂ (u 2)
    ((mul_comm _ _).trans ((hSq 2).trans (congrArg (fun q : B => q ^ 2) hR₂)))
  let X := f ∘ x
  let Y := f ∘ y
  let R := f ∘ r
  let α : Fin 3 → K := ![ρ (v₀ : B), ρ (x 1), ρ (v₂ : B)]
  let β : Fin 3 → K := ![ρ (y 0), ρ (v₁ : B), ρ (y 2)]
  let γ (i : Fin 3) := ρ (u i : B)
  let ω (i : Fin 3) := (γ i)⁻¹ ^ 3
  change γ 2 = -γ 0 at hOpp
  have hγ (i : Fin 3) : γ i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  have hω (i : Fin 3) : ω i ≠ 0 := pow_ne_zero 3 (inv_ne_zero (hγ i))
  have hα (i : Fin 3) : α i ≠ 0 := by
    fin_cases i
    · exact (v₀.map ρ.toMonoidHom).ne_zero
    · exact (hLarge₁.map ρ).ne_zero
    · exact (v₂.map ρ.toMonoidHom).ne_zero
  have hβ (i : Fin 3) : β i ≠ 0 := by
    fin_cases i
    · exact (hLarge₀.map ρ).ne_zero
    · exact (v₁.map ρ.toMonoidHom).ne_zero
    · exact (hLarge₂.map ρ).ne_zero
  have hXop : α 2 = -α 0 := by
    have h₀ : ρ (y 0) * ρ (v₀ : B) = γ 0 ^ 2 := by
      simpa only [map_mul, map_pow] using congrArg ρ hv₀'
    have h₂ : ρ (y 2) * ρ (v₂ : B) = γ 2 ^ 2 := by
      simpa only [map_mul, map_pow] using congrArg ρ hv₂'
    rw [hOut', hOpp, neg_sq] at h₂
    apply mul_left_cancel₀ (hβ 0)
    change ρ (y 0) * ρ (v₂ : B) = ρ (y 0) * -ρ (v₀ : B)
    linear_combination h₀ - h₂
  have hYop : β 2 = -β 0 := hOut'
  have hωop : ω 2 = -ω 0 := by
    change (γ 2)⁻¹ ^ 3 = -(γ 0)⁻¹ ^ 3
    rw [hOpp, inv_neg]
    ring
  have hp (n : ℕ) (v : B) :
      LaurentTermAt (f (z ^ n * v)) (n : ℤ) (ρ v) := by
    have h := laurent_zpow_mul_powerSeries_coeff (K := K) (n : ℤ) v
    have hz : f z = t := PowerSeries.coe_X
    rw [map_mul f, map_pow f, hz, ← zpow_natCast]
    exact ⟨(LaurentTermAt.of_coeffs h.1).lower, h.2⟩
  have hRegular (v : B) : LaurentTermAt (f v) 0 (ρ v) := by
    simpa only [pow_zero, one_mul, Nat.cast_zero] using hp 0 v
  have hX₀ : LaurentTermAt (X 0) (2 * (s : ℤ)) (α 0) := by
    change LaurentTermAt (f (x 0)) _ (ρ (v₀ : B))
    rw [hv₀]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp (2 * s) (v₀ : B)
  have hX₁ : LaurentTermAt (X 1) 0 (α 1) := hRegular (x 1)
  have hX₂ : LaurentTermAt (X 2) (2 * (s : ℤ)) (α 2) := by
    change LaurentTermAt (f (x 2)) _ (ρ (v₂ : B))
    rw [hv₂]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp (2 * s) (v₂ : B)
  have hY₀ : LaurentTermAt (Y 0) 0 (β 0) := hRegular (y 0)
  have hY₁ : LaurentTermAt (Y 1) (2 * (m : ℤ)) (β 1) := by
    change LaurentTermAt (f (y 1)) _ (ρ (v₁ : B))
    rw [hv₁]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp (2 * m) (v₁ : B)
  have hY₂ : LaurentTermAt (Y 2) 0 (β 2) := hRegular (y 2)
  have hR₀' : LaurentTermAt (R 0) (s : ℤ) (γ 0) := by
    change LaurentTermAt (f (r 0)) _ (ρ (u 0 : B))
    rw [hR₀]
    exact hp s (u 0 : B)
  have hR₁' : LaurentTermAt (R 1) (m : ℤ) (γ 1) := by
    change LaurentTermAt (f (r 1)) _ (ρ (u 1 : B))
    rw [hR₁]
    exact hp m (u 1 : B)
  have hR₂' : LaurentTermAt (R 2) (s : ℤ) (γ 2) := by
    change LaurentTermAt (f (r 2)) _ (ρ (u 2 : B))
    rw [hR₂]
    exact hp s (u 2 : B)
  have hW₀ : LaurentTermAt (W 0) (-3 * (s : ℤ)) (ω 0) := by
    convert (hR₀'.inv (hγ 0)).cube using 1
    omega
  have hW₁ : LaurentTermAt (W 1) (-3 * (m : ℤ)) (ω 1) := by
    convert (hR₁'.inv (hγ 1)).cube using 1
    omega
  have hW₂ : LaurentTermAt (W 2) (-3 * (s : ℤ)) (ω 2) := by
    convert (hR₂'.inv (hγ 2)).cube using 1
    omega
  have hAcc (V : F) (l : ℤ) (b : K) (h : LaurentTermAt V l b) :
      LaurentTermAt (D (D V)) (l - 2 * (N : ℤ))
        (a ^ 2 * (l : K) * ((l : K) - (N : K)) * b) := by
    have hC (j : ℤ) : (D (D V)).coeff (j - 2 * (N : ℤ)) =
        a ^ 2 * (j : K) * ((j : K) - (N : K)) * V.coeff j := by
      simpa only [Int.cast_natCast] using monomial_time_laurent_acceleration_coeff (k := k) (N : ℤ) a V j
    refine ⟨(LaurentTermAt.of_coeffs ?_).lower, (hC l).trans (by rw [h.coeff])⟩
    intro j hj
    rw [← show (j + 2 * (N : ℤ)) - 2 * (N : ℤ) = j by omega, hC,
      (h.earlier (by omega : j + 2 * (N : ℤ) < l)).coeff, mul_zero]
  have hYAcc₀ : LaurentTermAt (D (D (Y 0))) (-2 * (N : ℤ)) 0 := by
    simpa only [zero_sub, Int.cast_zero, mul_zero, zero_mul] using hAcc (Y 0) 0 (β 0) hY₀
  have hEx (p : Fin 3 → B) (i : Fin 3) : LaurentTermAt (f (p i)) 0 ((f (p i)).coeff 0) :=
    ⟨(hRegular (p i)).lower, rfl⟩
  have hSqR (i : Fin 3) : R i ^ 2 = X i * Y i := by
    change (f (r i)) ^ 2 = f (x i) * f (y i)
    rw [← map_pow f, ← map_mul f, hSq]
  have hPotR : LaurentTermAt ((R 0)⁻¹ + (R 1)⁻¹ + (R 2)⁻¹) 0
      (((R 0)⁻¹ + (R 1)⁻¹ + (R 2)⁻¹).coeff 0) := by
    obtain ⟨p, hp⟩ := hPot
    rw [Fin.sum_univ_three] at hp
    change f p = (R 0)⁻¹ + (R 1)⁻¹ + (R 2)⁻¹ at hp
    rw [← hp]
    exact ⟨(hRegular p).lower, rfl⟩
  obtain ⟨hTime, hCases⟩ := closed_alternating_path_relative_orders (N : ℤ) (s : ℤ) (m : ℤ)
    (by exact_mod_cast hN) (by exact_mod_cast hm) (by exact_mod_cast hms)
    a ha X Y W (fun i => D (D (X i))) (fun i => D (D (Y i))) (f ∘ extX) (f ∘ extY)
    α β ω hα hβ hω hYop hωop hX₀ hX₁ hX₂ hY₀ hY₁ hY₂ hW₀ hW₁ hW₂
    (hEx extX) (hEx extY) hFX hFY hYAcc₀
    (by simpa only [Int.cast_natCast] using hAcc (X 0) _ (α 0) hX₀)
    (by simpa only [Int.cast_natCast] using hAcc (X 2) _ (α 2) hX₂)
    (by simpa only [Int.cast_natCast] using hAcc (Y 1) _ (β 1) hY₁)
  have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hms' : (m : ℤ) < (s : ℤ) := by exact_mod_cast hms
  rcases hCases with ⟨hLin, _⟩ | ⟨hNonlinear, hOrder, _⟩
  · have hD : D = scaledLaurentEuler (t ^ (-(2 * (s : ℤ))) * HahnSeries.C a) (0 : Derivation k K K) :=
      congrArg (fun n : ℤ => scaledLaurentEuler (t ^ (-n) * HahnSeries.C a) (0 : Derivation k K K)) hLin.symm
    exact closed_alternating_path_resonant_false (k := k) (s : ℤ) (m : ℤ) hm' hms'
      a ha X Y W (f ∘ extX) (f ∘ extY) α β ω hYop hXop hX₀ hX₂ hY₀ hY₁ hY₂ hW₀ hW₁ hW₂
      (hEx extX) (hEx extY) (γ 0) (γ 1) (hγ 0) (hγ 1) (R 0) (R 1) (R 2)
      hR₀' hR₁' (hOpp ▸ hR₂') hPotR (hSqR 0) (hSqR 2)
      (by rw [← hD]; exact hFX) (by rw [← hD]; exact hFY)
  · exact closed_alternating_path_nonresonant_false (k := k) (N : ℤ) (s : ℤ) (m : ℤ) hm' hms'
      hTime hOrder hNonlinear.symm a ha X Y R (f ∘ extX) (f ∘ extY)
      (α 0) (β 0) (α 1) (β 1) (γ 0) (γ 1) (hγ 0) (hγ 1) hX₀ hX₁ (hXop ▸ hX₂)
      hY₀ hY₁ (hYop ▸ hY₂) hR₀' hR₁' (hOpp ▸ hR₂') (hEx extX) (hEx extY) hSqR hPotR hFX hFY

end

end SaariVerification
