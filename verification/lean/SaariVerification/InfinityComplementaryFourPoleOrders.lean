import SaariVerification.InfinityTransverseForceComparison
import SaariVerification.InfinityLaurentNewtonForce

namespace SaariVerification

open scoped LaurentSeries

/-- The two inertial exponents of a binary with a zero signed length
are equal when their self-force multipliers agree. -/
theorem binary_zero_exponents_eq {K : Type*} [Field K] [CharZero K]
    (s j a b : ℤ) (hs : 0 < s) (hTime : 2 * j = -3 * s) (hSum : a + b = 2 * s)
    (hSame : ((a : K) + (j : K)) * (a : K) = ((b : K) + (j : K)) * (b : K)) :
    a = s ∧ b = s := by
  have hSum' : (a : K) + (b : K) = (2 : K) * (s : K) := by exact_mod_cast hSum
  have hFactor : ((a : K) - (b : K)) * (((2 * s + j : ℤ) : K)) = 0 := by
    push_cast
    linear_combination hSame - ((a : K) - (b : K)) * hSum'
  have hNZ : (((2 * s + j : ℤ) : K)) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hEq : a = b := Int.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hFactor).resolve_right hNZ))
  omega

/-- The weak force on the two components of a center separation fixes
the angular correction when their orders are opposite. -/
theorem angular_coefficient_of_weak_center {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c ω x y : K⸨X⸩) (j q : ℤ) (hj : j < 0)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0) (hω : ∀ l < j, ω.coeff l = 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : LaurentTermAt x q a) (hy : LaurentTermAt y (-q) b) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let P (u : K⸨X⸩) := D u + ω * u
    let M (u : K⸨X⸩) := D u + (-ω) * u
    (P (P x)).coeff (q + 2 * j) = 0 → (M (M y)).coeff (-q + 2 * j) = 0 →
    ω.coeff j = -((q : K) * c.coeff j) := by
  intro D P M hP hM
  have hω' (l : ℤ) (hl : l < j) : (-ω).coeff l = 0 := by
    rw [HahnSeries.coeff_neg, hω l hl, neg_zero]
  have hX := (transverse_angular_acceleration_coeff (k := k) hc hω
    (fun l hl => (hx.earlier hl).coeff)).2
  have hY := (transverse_angular_acceleration_coeff (k := k) hc hω'
    (fun l hl => (hy.earlier hl).coeff)).2
  change (P (P x)).coeff (q + 2 * j) = _ at hX
  change (M (M y)).coeff (-q + 2 * j) = _ at hY
  rw [hP, hx.coeff] at hX
  rw [hM, hy.coeff, HahnSeries.coeff_neg] at hY
  have hPlus := (mul_eq_zero.mp hX.symm).resolve_right ha
  have hMinus := (mul_eq_zero.mp hY.symm).resolve_right hb
  by_contra hNe
  have hnP : (q : K) * c.coeff j + ω.coeff j ≠ 0 :=
    fun h => hNe (by linear_combination h)
  have hnM : ((-q : ℤ) : K) * c.coeff j + -ω.coeff j ≠ 0 := by
    push_cast
    intro h
    exact hnP (by linear_combination -h)
  have h₁ := (mul_eq_zero.mp hPlus).resolve_right hnP
  have h₂ := (mul_eq_zero.mp hMinus).resolve_right hnM
  have hZero : (((2 * j : ℤ) : K) * c.coeff j) = 0 := by
    push_cast at h₁ h₂ ⊢
    linear_combination h₁ + h₂
  exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hc₀ hZero

/-- The self-force term lies below the crossing-force order. -/
theorem binary_relative_force_term {K : Type*} [Field K]
    (x w crossing : K⸨X⸩) (p s d : ℤ) (hp : p < 0) (hs : 0 < s)
    (hBound : d ≤ 2 * s - p) (a β : K) (hx : LaurentTermAt x d a) (hw : LaurentTermAt w (-s) β)
    (hCrossing : LaurentTermAt crossing (-2 * p) (crossing.coeff (-2 * p))) :
    LaurentTermAt (-2 * x * w ^ 3 + crossing) (d - 3 * s) (-2 * a * β ^ 3) := by
  have hTwo : (-2 : K⸨X⸩) = HahnSeries.single 0 (-2 : K) := by
    have h : (2 : K⸨X⸩) = HahnSeries.single 0 (2 : K) := by
      simpa only [HahnSeries.C_apply] using (map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2).symm
    rw [h]
    apply HahnSeries.ext
    funext l
    by_cases hl : l = 0 <;> simp [HahnSeries.coeff_single, hl]
  have hForce : LaurentTermAt (-2 * x * w ^ 3) (d - 3 * s) (-2 * a * β ^ 3) := by
    rw [hTwo, show d - 3 * s = 0 + d + 3 * -s by omega]
    exact ((LaurentTermAt.const (-2 : K)).mul hx).mul hw.cube
  have hWeak := hCrossing.earlier (show d - 3 * s < -2 * p by omega)
  simpa only [add_zero] using hForce.add hWeak

set_option maxHeartbeats 4200000 in
/-- The leading acceleration of a binary separation comes from its
self force when the four crossing edges are polar. -/
theorem binary_relative_acceleration_multiplier {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c ω x w crossing : K⸨X⸩) (p j s d shift : ℤ) (hp : p < 0) (hs : 0 < s)
    (hTime : 2 * j = -3 * s) (hBound : d ≤ 2 * s - p)
    (hc : ∀ l < j, c.coeff l = 0) (hω : ∀ l < j, ω.coeff l = 0)
    (hShift : ω.coeff j = (shift : K) * c.coeff j)
    (a β : K) (ha : a ≠ 0) (hx : LaurentTermAt x d a) (hw : LaurentTermAt w (-s) β)
    (hCrossing : LaurentTermAt crossing (-2 * p) (crossing.coeff (-2 * p))) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let T (u : K⸨X⸩) := D u + ω * u
    T (T x) = -2 * x * w ^ 3 + crossing →
    c.coeff j ^ 2 * ((((d + shift : ℤ) : K) + (j : K)) * ((d + shift : ℤ) : K)) = -2 * β ^ 3 := by
  intro D T hAccel
  have hForce := binary_relative_force_term x w crossing p s d hp hs hBound a β hx hw hCrossing
  have h := (transverse_angular_acceleration_coeff (k := k) hc hω
    (fun l hl => (hx.earlier hl).coeff)).2
  change (T (T x)).coeff (d + 2 * j) = _ at h
  have hIndex : d + 2 * j = d - 3 * s := by omega
  rw [hIndex, hAccel, hForce.coeff, hx.coeff, hShift] at h
  apply mul_right_cancel₀ ha
  push_cast at h ⊢
  linear_combination -h

/-- Equal self-force multipliers within each binary and opposite signed
reciprocal coefficients between the binaries are incompatible. -/
theorem complementary_binary_multipliers_false {K : Type*} [Field K] [CharZero K]
    (s j a b d e : ℤ) (hs : 0 < s) (hTime : 2 * j = -3 * s)
    (hSum₁ : a + b = 2 * s) (hSum₂ : d + e = 2 * s)
    (c β : K) (hc : c ≠ 0) (hβ : β ≠ 0)
    (hA : c ^ 2 * (((a : K) + (j : K)) * (a : K)) = -2 * β ^ 3)
    (hB : c ^ 2 * (((b : K) + (j : K)) * (b : K)) = -2 * β ^ 3)
    (hD : c ^ 2 * (((d : K) + (j : K)) * (d : K)) = -2 * (-β) ^ 3)
    (hE : c ^ 2 * (((e : K) + (j : K)) * (e : K)) = -2 * (-β) ^ 3) : False := by
  obtain ⟨ha, _⟩ := binary_zero_exponents_eq (K := K) s j a b hs hTime hSum₁
    (mul_left_cancel₀ (pow_ne_zero 2 hc) (hA.trans hB.symm))
  obtain ⟨hd, _⟩ := binary_zero_exponents_eq (K := K) s j d e hs hTime hSum₂
    (mul_left_cancel₀ (pow_ne_zero 2 hc) (hD.trans hE.symm))
  rw [ha] at hA
  rw [hd] at hD
  have h : (4 : K) * β ^ 3 = 0 := by linear_combination hA - hD
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hβ) h

end SaariVerification
