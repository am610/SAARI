import SaariVerification.LogarithmicDerivation
import SaariVerification.TangentResidueDerivation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The leading equations for two adjacent, opposite-type finite
nontrue collision edges are inconsistent at the critical order.
-/
namespace SaariVerification

open scoped BigOperators

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Two adjacent zero products with a nonzero opposite edge have
    opposite circular types. -/
theorem opposite_circular_orientation_of_adjacent_zeros (u₁ v₁ u₂ v₂ : F)
    (h₁ : u₁ * v₁ = 0) (h₂ : u₂ * v₂ = 0) (h₃ : (u₁ - u₂) * (v₁ - v₂) ≠ 0) :
    (u₁ ≠ 0 ∧ v₂ ≠ 0) ∨ (v₁ ≠ 0 ∧ u₂ ≠ 0) := by
  obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp h₃
  have hU : u₁ ≠ u₂ := fun h => hu (sub_eq_zero.mpr h)
  have hV : v₁ ≠ v₂ := fun h => hv (sub_eq_zero.mpr h)
  rcases mul_eq_zero.mp h₁ with hU₁ | hV₁ <;> rcases mul_eq_zero.mp h₂ with hU₂ | hV₂
  · exact (hU (hU₁.trans hU₂.symm)).elim
  · exact Or.inr ⟨fun h => hV (h.trans hV₂.symm), fun h => hU (hU₁.trans h.symm)⟩
  · exact Or.inl ⟨fun h => hU (h.trans hU₂.symm), fun h => hV (hV₁.trans h.symm)⟩
  · exact (hV (hV₁.trans hV₂.symm)).elim

/-- Subtracting the accelerations at the ends of edge 01 isolates the
    two singular edges 01 and 02 from the exterior terms. -/
theorem adjacent_acceleration_difference (D : Derivation k F F) (x : Fin 4 → F)
    (w : Fin 4 → Fin 4 → F) (hSym : w 1 0 = w 0 1)
    (hForce : ∀ a, D (D (x a)) = ∑ c, (x c - x a) * w a c ^ 3) :
    D (D (x 1 - x 0)) =
      -2 * (x 1 - x 0) * w 0 1 ^ 3 - (x 2 - x 0) * w 0 2 ^ 3 +
      ((x 2 - x 1) * w 1 2 ^ 3 + (x 3 - x 1) * w 1 3 ^ 3 -
        (x 3 - x 0) * w 0 3 ^ 3) := by
  simp [map_sub, hForce, Fin.sum_univ_succ, hSym]
  ring

private theorem adjacent_acceleration_difference_other (D : Derivation k F F) (x : Fin 4 → F)
    (w : Fin 4 → Fin 4 → F) (hSym : w 2 0 = w 0 2)
    (hForce : ∀ a, D (D (x a)) = ∑ c, (x c - x a) * w a c ^ 3) :
    D (D (x 2 - x 0)) =
      -2 * (x 2 - x 0) * w 0 2 ^ 3 - (x 1 - x 0) * w 0 1 ^ 3 +
      ((x 1 - x 2) * w 2 1 ^ 3 + (x 3 - x 2) * w 2 3 ^ 3 -
        (x 3 - x 0) * w 0 3 ^ 3) := by
  simp [map_sub, hForce, Fin.sum_univ_succ, hSym]
  ring

private theorem second_div_of_affine (D : Derivation k F F) (B x : F)
    (hx : x ≠ 0) (hxx : D (D x) = 0) :
    x * D (D (B / x)) = D (D B) - 2 * (D x / x) * D B + 2 * (D x / x) ^ 2 * B := by
  simp [div_eq_mul_inv, D.leibniz, D.leibniz_inv, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hxx]
  field_simp
  ring

variable [CharZero F]

/-- The critical divided Newton equations for two adjacent nontrue
    edges of opposite type have no solution over a differential field. -/
theorem adjacent_tangential_critical_exclusion (D : Derivation k F F) (h l b : F)
    (hh : h ≠ 0) (hl : l ≠ 0) (hb : b ≠ 0)
    (hAff : D (D h) = 0) (lAff : D (D l) = 0)
    (hEq : D (D (b ^ 2 / h)) = l / b ^ 3)
    (lEq : D (D (b ^ 2 / l)) = -h / b ^ 3) : False := by
  let B := b ^ 2
  let H := D h / h
  let G := D l / l
  let S := H + G
  let W := G - H
  let A := D B - S * B
  let T := h * l
  have hH : D H = -H ^ 2 := by
    dsimp only [H]
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, hAff, mul_zero, zero_sub]
    ring
  have hG : D G = -G ^ 2 := by
    dsimp only [G]
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, lAff, mul_zero, zero_sub]
    ring
  have hS : D S = -(H ^ 2 + G ^ 2) := by
    change D (H + G) = _
    rw [map_add, hH, hG]
    ring
  have hW : D W = -S * W := by
    change D (G - H) = _
    rw [map_sub, hH, hG]
    dsimp only [S, W]
    ring
  have hT : D T = S * T := by
    dsimp only [T, S, H, G]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hh' : D (D B) - 2 * H * D B + 2 * H ^ 2 * B = T / b ^ 3 := by
    rw [← second_div_of_affine D B h hh hAff]
    change h * D (D (b ^ 2 / h)) = _
    rw [hEq]
    ring
  have hl' : D (D B) - 2 * G * D B + 2 * G ^ 2 * B = -(T / b ^ 3) := by
    rw [← second_div_of_affine D B l hl lAff]
    change l * D (D (b ^ 2 / l)) = _
    rw [lEq]
    dsimp only [T]
    ring
  have hSum : D (D B) - S * D B + (H ^ 2 + G ^ 2) * B = 0 := by
    dsimp only [S]
    linear_combination (hh' + hl') / 2
  have hDiff : W * A = T / b ^ 3 := by
    dsimp only [W, A, S]
    linear_combination (hh' - hl') / 2
  have hA : D A = 0 := by
    change D (D B - S * B) = _
    rw [map_sub, D.leibniz, smul_eq_mul, smul_eq_mul, hS]
    linear_combination hSum
  have hForce : W * A * b ^ 3 = T := (eq_div_iff (pow_ne_zero _ hb)).mp hDiff
  have hNonzero : W * A * b ^ 2 ≠ 0 := by
    have hProduct : W * A * b ^ 3 ≠ 0 := hForce ▸ mul_ne_zero hh hl
    exact mul_ne_zero (mul_ne_zero_iff.mp hProduct).1 (pow_ne_zero _ hb)
  have hForce' := congrArg D hForce
  simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, hW, hA, hT, mul_zero, zero_add] at hForce'
  have hb' : 3 * D b - 2 * S * b = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hNonzero
    linear_combination hForce' - S * hForce
  have hB' : 3 * D B = 4 * S * B := by
    dsimp only [B]
    rw [D.leibniz_pow]
    norm_num [smul_eq_mul, nsmul_eq_mul]
    linear_combination 2 * b * hb'
  have hScale : 3 * A = S * B := by
    dsimp only [A]
    linear_combination hB'
  have hThree : D (3 : F) = 0 := D.map_natCast 3
  have hFive : D (5 : F) = 0 := D.map_natCast 5
  have hScale' := congrArg D hScale
  simp only [D.leibniz, smul_eq_mul, hThree, hA, mul_zero, add_zero] at hScale'
  have hRate : 3 * D S + 4 * S ^ 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hb)
    change B * (3 * D S + 4 * S ^ 2) = 0
    linear_combination -3 * hScale' - S * hB'
  have hRatio : 3 * W ^ 2 = 5 * S ^ 2 := by
    rw [hS] at hRate
    dsimp only [S, W] at hRate ⊢
    linear_combination -2 * hRate
  have hRatio' := congrArg D hRatio
  simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, hThree, hFive, hW, mul_zero, add_zero] at hRatio'
  have hCubed : (10 : F) * S ^ 3 = 0 := by
    linear_combination 3 * hRatio' + 6 * S * hRatio + 10 * S * hRate
  have hS₀ : S = 0 := by
    have hZero := (mul_eq_zero.mp hCubed).resolve_left (by norm_num)
    exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hZero
  have hA₀ : A = 0 := by
    rw [hS₀, zero_mul] at hScale
    exact (mul_eq_zero.mp hScale).resolve_left (by norm_num)
  rw [hA₀, mul_zero, zero_mul] at hForce
  exact mul_ne_zero hh hl hForce.symm

/-- The critical equations are still impossible in the original
    uniformizer when its logarithmic derivative is nonzero. -/
theorem adjacent_tangential_weighted_critical_exclusion (D : Derivation k F F)
    (α h l b : F) (m n : ℤ) (hWeight : 2 * m = 5 * n)
    (hh : h ≠ 0) (hl : l ≠ 0) (hb : b ≠ 0) :
    let P (j : ℤ) (a : F) := D a - (j : F) * α * a
    P m (P 0 h) = 0 → P m (P 0 l) = 0 →
    P (m - 2 * n) (P (-(2 * n)) (b ^ 2 / h)) = l / b ^ 3 →
    P (m - 2 * n) (P (-(2 * n)) (b ^ 2 / l)) = -h / b ^ 3 → False := by
  intro P hAff lAff hEq lEq
  let L := RatFunc F
  letI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : CharZero L := Algebra.charZero_of_charZero F L
  let i : F →ₐ[k] L := IsScalarTower.toAlgHom k F L
  obtain ⟨E, w, hw, hLog, hE⟩ := exists_logarithmic_derivation_extension D (-α)
  have hwLog : E w = -i α * w := by
    simpa only [map_neg] using hLog
  let Δ : Derivation k L L := w ^ m • E
  have hTwice (j : ℤ) (a : F) :
      Δ (Δ (w ^ j * i a)) = w ^ (2 * m + j) * i (P (m + j) (P j a)) :=
    logarithmic_derivation_weighted_second i D E hE hw hwLog m j a
  have hAffine (a : F) (ha : P m (P 0 a) = 0) : Δ (Δ (i a)) = 0 := by
    simpa only [zpow_zero, one_mul, add_zero, ha, map_zero, mul_zero] using hTwice 0 a
  let β : L := w ^ (-n) * i b
  have hβ₀ : β ≠ 0 := mul_ne_zero (zpow_ne_zero _ hw) ((map_ne_zero_iff i i.injective).mpr hb)
  have hβPow (p : ℕ) (j : ℤ) (hj : (-n) * (p : ℤ) = j) :
      β ^ p = w ^ j * i (b ^ p) := by
    dsimp only [β]
    rw [mul_pow, map_pow, ← zpow_natCast (w ^ (-n)), ← zpow_mul, hj]
  have hβSq (a : F) : β ^ 2 / i a = w ^ (-(2 * n)) * i (b ^ 2 / a) := by
    rw [hβPow 2 (-(2 * n)) (by push_cast; ring), map_div₀, mul_div_assoc]
  have hβCube (a : F) : i a / β ^ 3 = w ^ (3 * n) * i (a / b ^ 3) := by
    rw [hβPow 3 (-(3 * n)) (by push_cast; ring), map_div₀, zpow_neg]
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [inv_inv]
    ring
  have hDifference : 2 * m + -(2 * n) = 3 * n := by omega
  have hForce (a c : F)
      (hEq' : P (m - 2 * n) (P (-(2 * n)) (b ^ 2 / a)) = c / b ^ 3) :
      Δ (Δ (β ^ 2 / i a)) = i c / β ^ 3 := by
    rw [hβSq, hTwice, hβCube, hDifference]
    rw [show m + -(2 * n) = m - 2 * n by omega, hEq']
  exact adjacent_tangential_critical_exclusion Δ (i h) (i l) β
    ((map_ne_zero_iff i i.injective).mpr hh) ((map_ne_zero_iff i i.injective).mpr hl) hβ₀
    (hAffine h hAff) (hAffine l lAff) (hForce h l hEq)
    (by simpa only [map_neg] using hForce l (-h) lEq)

omit [CharZero F] in
private theorem two_mul_zpow_natCast (z : F) (n : ℕ) :
    z ^ (2 * (n : ℤ)) = z ^ (2 * n) := by
  have h : (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [h, zpow_natCast]

variable {A : Type*} in
/-- The ring element representing the small-component force after
    multiplication by the cube of the common vanishing power. -/
def adjacentScaledForceCoefficient [CommRing A] (z : A) (n : ℕ) (u v : Aˣ)
    (small large exterior : A) : A :=
  -2 * (z ^ (2 * n) * small) * (↑u⁻¹ : A) ^ 3 -
    large * (↑v⁻¹ : A) ^ 3 + z ^ (3 * n) * exterior

omit [CharZero F] in
/-- The exact scaled adjacent-edge force and its residue. -/
theorem adjacent_scaled_force_coefficient
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra k A]
    (f : A →ₐ[k] F) {z : A} (hz : f z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A)
    (n : ℕ) (hn : n ≠ 0) (u v : Aˣ) (small large exterior : A) :
    let ρ := IsLocalRing.residue A
    let s := adjacentScaledForceCoefficient z n u v small large exterior
    f s = f z ^ (3 * n) *
        (-2 * (f z ^ (2 * n) * f small) / (f z ^ n * f (u : A)) ^ 3 -
          f large / (f z ^ n * f (v : A)) ^ 3 + f exterior) ∧
      ρ s = -ρ large / (ρ (v : A)) ^ 3 := by
  constructor
  · have hzₙ : f z ^ n ≠ 0 := pow_ne_zero _ hz
    have hu : f (u : A) ≠ 0 := (u.isUnit.map f).ne_zero
    have hv : f (v : A) ≠ 0 := (v.isUnit.map f).ne_zero
    have hn3 : f z ^ (3 * n) = (f z ^ n) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
    simp only [adjacentScaledForceCoefficient, map_add, map_sub, map_mul, map_neg,
      map_ofNat, map_pow, map_units_inv, hn3]
    field_simp [hzₙ, hu, hv]
    ring
  · have hz₀ : IsLocalRing.residue A z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hzM
    simp only [adjacentScaledForceCoefficient, map_add, map_sub, map_mul, map_neg, map_ofNat, map_pow, map_units_inv,
      hz₀, zero_pow (by omega : 2 * n ≠ 0), zero_pow (by omega : 3 * n ≠ 0),
      zero_mul, mul_zero, neg_zero, zero_sub, add_zero, div_eq_mul_inv, inv_pow, neg_mul]

omit [CharZero F] in
/-- The scaled adjacent-edge force is regular and only the force from
    the other vanishing edge contributes to its residue. -/
theorem exists_adjacent_scaled_force
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra k A]
    (f : A →ₐ[k] F) {z : A} (hz : f z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A)
    (n : ℕ) (hn : n ≠ 0) (u v : Aˣ) (small large exterior : A) :
    let ρ := IsLocalRing.residue A
    ∃ s : A, f s = f z ^ (3 * n) *
        (-2 * (f z ^ (2 * n) * f small) / (f z ^ n * f (u : A)) ^ 3 -
          f large / (f z ^ n * f (v : A)) ^ 3 + f exterior) ∧
      ρ s = -ρ large / (ρ (v : A)) ^ 3 :=
  ⟨_, adjacent_scaled_force_coefficient f hz hzM n hn u v small large exterior⟩

omit [CharZero F] in
private theorem adjacent_tangential_order_lower_bound
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra k A]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz : f z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A)
    (m n : ℕ) (hn : n ≠ 0) (hD : ∀ a, f (D a) = f z ^ (m : ℤ) * Dtime (f a))
    (b : A) (hTangent : D z = z * b)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (u v : Aˣ) (small large exterior : A)
    (hForce : Dtime (Dtime (f z ^ (2 * n) * f small)) =
      -2 * (f z ^ (2 * n) * f small) / (f z ^ n * f (u : A)) ^ 3 -
      f large / (f z ^ n * f (v : A)) ^ 3 + f exterior)
    (hLarge : IsLocalRing.residue A large ≠ 0) : 5 * n ≤ 2 * m := by
  by_contra! hShort
  obtain ⟨s, hs, hs₀⟩ := exists_adjacent_scaled_force f hz hzM n hn u v small large exterior
  obtain ⟨t, ht, _⟩ :=
    exists_tangent_weighted_acceleration f Dtime D hz (m : ℤ) (2 * n) hD b hTangent d hd small
  let a := Dtime (Dtime (f z ^ (2 * n) * f small))
  let p := 5 * n - 2 * m
  have hS : f s = f z ^ (3 * n) * a := by
    dsimp only [a]
    rw [hForce, hs]
  have hT : f z ^ (2 * n) * f t = f z ^ (2 * m) * a := by
    simpa only [a, two_mul_zpow_natCast] using ht
  have hKey : f z ^ (2 * m) * f s = f z ^ (2 * m) * f (z ^ p * t) := calc
    _ = f z ^ (2 * m + 3 * n) * a := by rw [hS, pow_add, mul_assoc]
    _ = f z ^ (3 * n + 2 * n) * f t := by
      rw [pow_add (f z) (3 * n) (2 * n), mul_assoc, hT, ← mul_assoc, ← pow_add,
        show 2 * m + 3 * n = 3 * n + 2 * m by omega]
    _ = _ := by
      rw [map_mul, map_pow, ← mul_assoc, ← pow_add]
      rw [show 2 * m + p = 3 * n + 2 * n by dsimp only [p]; omega]
  have hEq : s = z ^ p * t := hf (mul_left_cancel₀ (pow_ne_zero _ hz) hKey)
  have hZ : IsLocalRing.residue A z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hzM
  have hp : p ≠ 0 := by dsimp only [p]; omega
  have hv : IsLocalRing.residue A (v : A) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr v.isUnit
  rw [hEq, map_mul, map_pow, hZ, zero_pow hp, zero_mul] at hs₀
  exact div_ne_zero (neg_ne_zero.mpr hLarge) (pow_ne_zero _ hv) hs₀.symm

omit [CharZero F] in
/-- In the critical adjacent-edge force balance, the other vanishing
    edge is the sole contribution to the divided small-component
    acceleration in the residue field. -/
theorem adjacent_tangential_critical_force_residue
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra k A]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz : f z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A)
    (m n : ℕ) (hn : n ≠ 0) (hCritical : 2 * m = 5 * n)
    (hD : ∀ a, f (D a) = f z ^ (m : ℤ) * Dtime (f a))
    (b : A) (hTangent : D z = z * b)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (u v : Aˣ) (small large exterior : A)
    (hForce : Dtime (Dtime (f z ^ (2 * n) * f small)) =
      -2 * (f z ^ (2 * n) * f small) / (f z ^ n * f (u : A)) ^ 3 -
      f large / (f z ^ n * f (v : A)) ^ 3 + f exterior) :
    let R := IsLocalRing.ResidueField A
    let ρ := IsLocalRing.residue A
    let P (j : ℤ) (a : R) := d a - (j : R) * ρ b * a
    P ((m : ℤ) - 2 * n) (P (-(2 * (n : ℤ))) (ρ small)) =
      -ρ large / (ρ (v : A)) ^ 3 := by
  obtain ⟨s, hs, hs₀⟩ := exists_adjacent_scaled_force f hz hzM n hn u v small large exterior
  have hSum : 2 * m = 2 * n + 3 * n := by omega
  have hs' : f z ^ (2 * (n : ℤ)) * f s =
      f z ^ (2 * (m : ℤ)) * Dtime (Dtime (f z ^ (2 * (n : ℤ)) * f small)) := by
    rw [two_mul_zpow_natCast (f z) n, two_mul_zpow_natCast (f z) m, hSum, pow_add,
      hForce, hs, mul_assoc]
  exact (tangent_residue_weighted_acceleration f hf Dtime D hz (m : ℤ) (2 * n) hD
    b hTangent d hd small s hs').symm.trans hs₀

omit [CharZero F] in
/-- For two adjacent edges with opposite leading lengths, the
    small-component force equations require twice the time pole
    order to exceed five times the common length order. -/
theorem adjacent_tangential_order_of_force_equations [CharZero k]
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra k A]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz : f z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A)
    (m n : ℕ) (hn : n ≠ 0)
    (hD : ∀ a, f (D a) = f z ^ (m : ℤ) * Dtime (f a))
    (b : A) (hTangent : D z = z * b)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (u v : Aˣ) (small₁ small₂ large₁ large₂ exterior₁ exterior₂ : A)
    (hForce₁ : Dtime (Dtime (f z ^ (2 * n) * f small₁)) =
      -2 * (f z ^ (2 * n) * f small₁) / (f z ^ n * f (u : A)) ^ 3 -
      f large₂ / (f z ^ n * f (v : A)) ^ 3 + f exterior₁)
    (hForce₂ : Dtime (Dtime (f z ^ (2 * n) * f small₂)) =
      -2 * (f z ^ (2 * n) * f small₂) / (f z ^ n * f (v : A)) ^ 3 -
      f large₁ / (f z ^ n * f (u : A)) ^ 3 + f exterior₂)
    (hRegular : ∀ a ∈ ({large₁, large₂} : Set A),
      (f z ^ n) ^ 3 * Dtime (Dtime (f a)) ∈ f.toRingHom.range) :
    let ρ := IsLocalRing.residue A
    ρ large₁ ≠ 0 → ρ large₂ ≠ 0 → ρ (v : A) = -ρ (u : A) →
    ρ small₁ * ρ large₁ = (ρ (u : A)) ^ 2 →
    ρ small₂ * ρ large₂ = (ρ (v : A)) ^ 2 → 5 * n < 2 * m := by
  intro ρ h₁ h₂ hOpp hSquare₁ hSquare₂
  have hLe := adjacent_tangential_order_lower_bound f hf Dtime D hz hzM m n hn hD
    b hTangent d hd u v small₁ large₂ exterior₁ hForce₁ h₂
  by_contra! hGe
  have hCritical : 2 * m = 5 * n := le_antisymm hGe hLe
  let R := IsLocalRing.ResidueField A
  letI : CharZero R := Algebra.charZero_of_charZero k R
  let P (j : ℤ) (a : R) := d a - (j : R) * ρ b * a
  have hSum : 2 * m = 2 * n + n * 3 := by omega
  have hScale : f z ^ (2 * (m : ℤ)) = f z ^ (2 * n) * (f z ^ n) ^ 3 := by
    rw [two_mul_zpow_natCast, hSum, pow_add, ← pow_mul (f z) n 3]
  have hAffine (a : A) (ha : a ∈ ({large₁, large₂} : Set A)) : P m (P 0 (ρ a)) = 0 := by
    obtain ⟨s, hs⟩ := hRegular a ha
    change f s = _ at hs
    have hs' : f (z ^ (2 * n) * s) = f z ^ (2 * (m : ℤ)) * Dtime (Dtime (f a)) := by
      rw [map_mul, map_pow, hs, hScale, mul_assoc]
    have hz₀ : IsLocalRing.residue A z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hzM
    have h := tangent_residue_scaled_acceleration f hf Dtime D hz (m : ℤ)
      hD b hTangent d hd a (z ^ (2 * n) * s) hs'
    simpa only [P, Int.cast_zero, zero_mul, sub_zero, map_mul, map_pow, hz₀,
      zero_pow (by omega : 2 * n ≠ 0), zero_mul] using h.symm
  have hs₁ := adjacent_tangential_critical_force_residue f hf Dtime D hz hzM m n hn
    hCritical hD b hTangent d hd u v small₁ large₂ exterior₁ hForce₁
  have hs₂ := adjacent_tangential_critical_force_residue f hf Dtime D hz hzM m n hn
    hCritical hD b hTangent d hd v u small₂ large₁ exterior₂ hForce₂
  have hDiv₁ : ρ small₁ = (ρ (u : A)) ^ 2 / ρ large₁ := (eq_div_iff h₁).mpr hSquare₁
  have hDiv₂ : ρ small₂ = (ρ (u : A)) ^ 2 / ρ large₂ := by
    apply (eq_div_iff h₂).mpr
    rw [hSquare₂, hOpp, neg_sq]
  have hOpp₃ : (ρ (v : A)) ^ 3 = -(ρ (u : A)) ^ 3 := by
    rw [hOpp]
    ring
  have hCrit : 2 * (m : ℤ) = 5 * (n : ℤ) := by exact_mod_cast hCritical
  have hu : ρ (u : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  change P (m - 2 * n) (P (-(2 * (n : ℤ))) (ρ small₁)) =
    -ρ large₂ / (ρ (v : A)) ^ 3 at hs₁
  change P (m - 2 * n) (P (-(2 * (n : ℤ))) (ρ small₂)) =
    -ρ large₁ / (ρ (u : A)) ^ 3 at hs₂
  rw [hDiv₁, hOpp₃, div_neg, neg_div, neg_neg] at hs₁
  rw [hDiv₂] at hs₂
  exact adjacent_tangential_weighted_critical_exclusion d (ρ b) (ρ large₁) (ρ large₂) (ρ (u : A))
    (m : ℤ) (n : ℤ) hCrit h₁ h₂ hu (hAffine _ (by simp)) (hAffine _ (by simp)) hs₁ hs₂

omit [CharZero F] in
/-- The inertial equations give the two small-component force
    identities and regularity of every scaled relative acceleration. -/
private theorem adjacent_force_equations_of_inertial_positions
    {A : Type*} [CommRing A] [Algebra k A]
    (f : A →ₐ[k] F) (Dtime : Derivation k F F) (z : A) (n : ℕ)
    (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → F)
    (hX : ∀ a, Dtime (Dtime (f (x a))) = ∑ c, (f (x c) - f (x a)) * w a c ^ 3)
    (hY : ∀ a, Dtime (Dtime (f (y a))) = ∑ c, (f (y c) - f (y a)) * w a c ^ 3)
    (u v : Aˣ) (small₁ small₂ : A)
    (h01 : w 0 1 = (f z ^ n * f (u : A))⁻¹)
    (h02 : w 0 2 = (f z ^ n * f (v : A))⁻¹)
    (h10 : w 1 0 = w 0 1) (h20 : w 2 0 = w 0 2)
    (hy : f (y 1 - y 0) = f z ^ (2 * n) * f small₁)
    (hx : f (x 2 - x 0) = f z ^ (2 * n) * f small₂)
    (hWeights : ∀ a c, (f z ^ n) ^ 3 * w a c ^ 3 ∈ f.toRingHom.range)
    (hExterior : ∀ a c, (a, c) ∈ ({(1, 2), (1, 3), (0, 3), (2, 1), (2, 3)} :
      Finset (Fin 4 × Fin 4)) → w a c ∈ f.toRingHom.range) :
    ∃ e₁ e₂ : A,
      (Dtime (Dtime (f z ^ (2 * n) * f small₁)) =
        -2 * (f z ^ (2 * n) * f small₁) / (f z ^ n * f (u : A)) ^ 3 -
        f (y 2 - y 0) / (f z ^ n * f (v : A)) ^ 3 + f e₁) ∧
      (Dtime (Dtime (f z ^ (2 * n) * f small₂)) =
        -2 * (f z ^ (2 * n) * f small₂) / (f z ^ n * f (v : A)) ^ 3 -
        f (x 1 - x 0) / (f z ^ n * f (u : A)) ^ 3 + f e₂) ∧
      (∀ a c, (f z ^ n) ^ 3 * Dtime (Dtime (f (x a - x c))) ∈ f.toRingHom.range) ∧
      (∀ a c, (f z ^ n) ^ 3 * Dtime (Dtime (f (y a - y c))) ∈ f.toRingHom.range) := by
  let R := f.toRingHom.range
  have hDiff (p : Fin 4 → A) (a c : Fin 4) : f (p a) - f (p c) ∈ R :=
    ⟨p a - p c, map_sub f (p a) (p c)⟩
  have hTerm (p : Fin 4 → A) (a c i j : Fin 4) (hw : w i j ∈ R) :
      (f (p a) - f (p c)) * w i j ^ 3 ∈ R :=
    R.mul_mem (hDiff p a c) (R.pow_mem hw 3)
  obtain ⟨e₁, he₁⟩ := R.sub_mem (R.add_mem (hTerm y 2 1 1 2 (hExterior 1 2 (by decide)))
    (hTerm y 3 1 1 3 (hExterior 1 3 (by decide))))
    (hTerm y 3 0 0 3 (hExterior 0 3 (by decide)))
  obtain ⟨e₂, he₂⟩ := R.sub_mem (R.add_mem (hTerm x 1 2 2 1 (hExterior 2 1 (by decide)))
    (hTerm x 3 2 2 3 (hExterior 2 3 (by decide))))
    (hTerm x 3 0 0 3 (hExterior 0 3 (by decide)))
  have hE₁ : f e₁ = (f (y 2) - f (y 1)) * w 1 2 ^ 3 +
      (f (y 3) - f (y 1)) * w 1 3 ^ 3 - (f (y 3) - f (y 0)) * w 0 3 ^ 3 := he₁
  have hE₂ : f e₂ = (f (x 1) - f (x 2)) * w 2 1 ^ 3 +
      (f (x 3) - f (x 2)) * w 2 3 ^ 3 - (f (x 3) - f (x 0)) * w 0 3 ^ 3 := he₂
  have hForce₁ : Dtime (Dtime (f z ^ (2 * n) * f small₁)) =
      -2 * (f z ^ (2 * n) * f small₁) / (f z ^ n * f (u : A)) ^ 3 -
      f (y 2 - y 0) / (f z ^ n * f (v : A)) ^ 3 + f e₁ := by
    simpa only [← map_sub f (y 1) (y 0), ← map_sub f (y 2) (y 0), hy, h01, h02,
      ← hE₁, div_eq_mul_inv, inv_pow] using
      adjacent_acceleration_difference Dtime (fun a => f (y a)) w h10 hY
  have hForce₂ : Dtime (Dtime (f z ^ (2 * n) * f small₂)) =
      -2 * (f z ^ (2 * n) * f small₂) / (f z ^ n * f (v : A)) ^ 3 -
      f (x 1 - x 0) / (f z ^ n * f (u : A)) ^ 3 + f e₂ := by
    simpa only [← map_sub f (x 2) (x 0), ← map_sub f (x 1) (x 0), hx, h01, h02,
      ← hE₂, div_eq_mul_inv, inv_pow] using
      adjacent_acceleration_difference_other Dtime (fun a => f (x a)) w h20 hX
  have hScaled (p : Fin 4 → A)
      (hP : ∀ a, Dtime (Dtime (f (p a))) = ∑ c, (f (p c) - f (p a)) * w a c ^ 3)
      (a : Fin 4) : (f z ^ n) ^ 3 * Dtime (Dtime (f (p a))) ∈ R := by
    rw [hP, Finset.mul_sum]
    apply R.sum_mem
    intro c _
    rw [mul_left_comm]
    exact R.mul_mem (hDiff p c a) (hWeights a c)
  have hScaledDiff (p : Fin 4 → A)
      (hP : ∀ a, Dtime (Dtime (f (p a))) = ∑ c, (f (p c) - f (p a)) * w a c ^ 3)
      (a c : Fin 4) : (f z ^ n) ^ 3 * Dtime (Dtime (f (p a - p c))) ∈ R := by
    simp only [map_sub, mul_sub]
    exact R.sub_mem (hScaled p hP a) (hScaled p hP c)
  exact ⟨e₁, e₂, hForce₁, hForce₂, hScaledDiff x hX, hScaledDiff y hY⟩

omit [CharZero F] in
/-- With two adjacent opposite-type zeros, the common leading length
    order and the signed-length identities give the divided positions
    required by the adjacent-edge force comparison. -/
theorem adjacent_force_equations_of_inertial_lengths
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra k A]
    (f : A →ₐ[k] F) (Dtime : Derivation k F F) {z : A} (hz : f z ≠ 0) (n : ℕ)
    (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → F)
    (hX : ∀ a, Dtime (Dtime (f (x a))) = ∑ b, (f (x b) - f (x a)) * w a b ^ 3)
    (hY : ∀ a, Dtime (Dtime (f (y a))) = ∑ b, (f (y b) - f (y a)) * w a b ^ 3)
    (u v : Aˣ)
    (h01 : w 0 1 = (f z ^ n * f (u : A))⁻¹)
    (h02 : w 0 2 = (f z ^ n * f (v : A))⁻¹)
    (h10 : w 1 0 = w 0 1) (h20 : w 2 0 = w 0 2)
    (hR : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} :
      Finset (Fin 4 × Fin 4)) → w a b ∈ f.toRingHom.range)
    (hL₁ : f (x 1 - x 0) * f (y 1 - y 0) = (f z ^ n * f (u : A)) ^ 2)
    (hL₂ : f (x 2 - x 0) * f (y 2 - y 0) = (f z ^ n * f (v : A)) ^ 2) :
    let ρ := IsLocalRing.residue A
    ρ (x 1 - x 0) ≠ 0 → ρ (y 2 - y 0) ≠ 0 →
    ∃ a b e₁ e₂ : A,
      (u : A) ^ 2 = (x 1 - x 0) * a ∧ (v : A) ^ 2 = (y 2 - y 0) * b ∧
      (Dtime (Dtime (f z ^ (2 * n) * f a)) =
        -2 * (f z ^ (2 * n) * f a) / (f z ^ n * f (u : A)) ^ 3 -
        f (y 2 - y 0) / (f z ^ n * f (v : A)) ^ 3 + f e₁) ∧
      (Dtime (Dtime (f z ^ (2 * n) * f b)) =
        -2 * (f z ^ (2 * n) * f b) / (f z ^ n * f (v : A)) ^ 3 -
        f (x 1 - x 0) / (f z ^ n * f (u : A)) ^ 3 + f e₂) ∧
      (∀ a c, (f z ^ n) ^ 3 * Dtime (Dtime (f (x a - x c))) ∈ f.toRingHom.range) ∧
      (∀ a c, (f z ^ n) ^ 3 * Dtime (Dtime (f (y a - y c))) ∈ f.toRingHom.range) := by
  intro ρ h₁ h₂
  let S : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (1, 0), (2, 0)}
  let R := f.toRingHom.range
  have hScaledReciprocal (a : Aˣ) :
      (f z ^ n) ^ 3 * ((f z ^ n * f (a : A))⁻¹) ^ 3 ∈ R := by
    refine ⟨(↑a⁻¹ : A) ^ 3, ?_⟩
    have ha : f (a : A) ≠ 0 := (a.isUnit.map f).ne_zero
    have hz' : f z ^ n ≠ 0 := pow_ne_zero _ hz
    simp only [map_pow, map_units_inv, mul_inv_rev]
    field_simp [ha, hz']
    ring
  have hWeights (a b : Fin 4) : (f z ^ n) ^ 3 * w a b ^ 3 ∈ R := by
    by_cases h : (a, b) ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        simp only [h10, h20, h01, h02]
        apply hScaledReciprocal
    · exact R.mul_mem ⟨(z ^ n) ^ 3, by simp⟩ (R.pow_mem (hR a b h) 3)
  have hExterior (a b : Fin 4) (h : (a, b) ∈ ({(1, 2), (1, 3), (0, 3), (2, 1), (2, 3)} :
      Finset (Fin 4 × Fin 4))) : w a b ∈ R := by
    have hDis : Disjoint S ({(1, 2), (1, 3), (0, 3), (2, 1), (2, 3)} :
      Finset (Fin 4 × Fin 4)) := by decide
    exact hR a b (fun h' => Finset.disjoint_left.mp hDis h' h)
  have hSmall (s a : A) (u : Aˣ) (ha : ρ a ≠ 0)
      (hSq : f s * f a = (f z ^ n * f (u : A)) ^ 2) :
      ∃ t : A, f s = f z ^ (2 * n) * f t ∧ (u : A) ^ 2 = a * t := by
    have hUnit : IsUnit a := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ha
    let t := (u : A) ^ 2 * (↑hUnit.unit⁻¹ : A)
    have hInv : (↑hUnit.unit⁻¹ : A) * a = 1 := calc
      _ = (↑hUnit.unit⁻¹ : A) * (↑hUnit.unit : A) :=
        congrArg ((↑hUnit.unit⁻¹ : A) * ·) hUnit.unit_spec.symm
      _ = 1 := Units.inv_mul _
    have ht : t * a = (u : A) ^ 2 := by
      simp only [t, mul_assoc, hInv, mul_one]
    refine ⟨t, ?_, ?_⟩
    · apply mul_right_cancel₀ (hUnit.map f).ne_zero
      rw [hSq, mul_assoc, ← map_mul, ht, map_pow, mul_pow, Nat.mul_comm 2 n, pow_mul (f z) n 2]
    · exact ht.symm.trans (mul_comm _ _)
  obtain ⟨s₁, hs₁, hsq₁⟩ := hSmall (y 1 - y 0) (x 1 - x 0) u h₁
    (by rw [mul_comm]; exact hL₁)
  obtain ⟨s₂, hs₂, hsq₂⟩ := hSmall (x 2 - x 0) (y 2 - y 0) v h₂ hL₂
  obtain ⟨e₁, e₂, ha, hb, hx, hy⟩ :=
    adjacent_force_equations_of_inertial_positions f Dtime z n x y w hX hY u v s₁ s₂
      h01 h02 h10 h20 hs₁ hs₂ hWeights hExterior
  exact ⟨s₁, s₂, e₁, e₂, hsq₁, hsq₂, ha, hb, hx, hy⟩

omit [CharZero F] in
/-- The inertial force equations at opposite-type adjacent zeros give
    the strict physical-time pole order bound. -/
theorem adjacent_tangential_order_of_inertial_lengths [CharZero k]
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra k A]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz : f z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A)
    (m n : ℕ) (hn : n ≠ 0)
    (hD : ∀ a, f (D a) = f z ^ (m : ℤ) * Dtime (f a))
    (c : A) (hTangent : D z = z * c)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → F)
    (hX : ∀ a, Dtime (Dtime (f (x a))) = ∑ b, (f (x b) - f (x a)) * w a b ^ 3)
    (hY : ∀ a, Dtime (Dtime (f (y a))) = ∑ b, (f (y b) - f (y a)) * w a b ^ 3)
    (u v : Aˣ)
    (h01 : w 0 1 = (f z ^ n * f (u : A))⁻¹)
    (h02 : w 0 2 = (f z ^ n * f (v : A))⁻¹)
    (h10 : w 1 0 = w 0 1) (h20 : w 2 0 = w 0 2)
    (hR : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} :
      Finset (Fin 4 × Fin 4)) → w a b ∈ f.toRingHom.range)
    (hL₁ : f (x 1 - x 0) * f (y 1 - y 0) = (f z ^ n * f (u : A)) ^ 2)
    (hL₂ : f (x 2 - x 0) * f (y 2 - y 0) = (f z ^ n * f (v : A)) ^ 2) :
    let ρ := IsLocalRing.residue A
    ρ (x 1 - x 0) ≠ 0 → ρ (y 2 - y 0) ≠ 0 → ρ (v : A) = -ρ (u : A) → 5 * n < 2 * m := by
  intro ρ h₁ h₂ hOpp
  obtain ⟨a, b, e₁, e₂, ha, hb, hForce₁, hForce₂, hx, hy⟩ :=
    adjacent_force_equations_of_inertial_lengths f Dtime hz n x y w hX hY u v
      h01 h02 h10 h20 hR hL₁ hL₂ h₁ h₂
  have hRegular (a : A) (ha : a ∈ ({x 1 - x 0, y 2 - y 0} : Set A)) :
      (f z ^ n) ^ 3 * Dtime (Dtime (f a)) ∈ f.toRingHom.range := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact hx 1 0
    · exact hy 2 0
  have ha' : ρ a * ρ (x 1 - x 0) = (ρ (u : A)) ^ 2 := by
    simpa only [map_mul, map_pow, mul_comm] using (congrArg ρ ha).symm
  have hb' : ρ b * ρ (y 2 - y 0) = (ρ (v : A)) ^ 2 := by
    simpa only [map_mul, map_pow, mul_comm] using (congrArg ρ hb).symm
  exact adjacent_tangential_order_of_force_equations f hf Dtime D hz hzM m n hn hD c
    hTangent d hd u v a b (x 1 - x 0) (y 2 - y 0) e₁ e₂ hForce₁ hForce₂
    hRegular h₁ h₂ hOpp ha' hb'

private theorem constant_of_weighted_quadratics (D : Derivation k F F) (T B : F)
    (hT : T ≠ 0) (hB : B ≠ 0) (hT₃ : D (D (D T)) = 0) (hB₃ : D (D (D B)) = 0)
    (hEq : 4 * D T * B = 3 * T * D B) : D T = 0 ∧ D B = 0 := by
  have h₂ : D (2 : F) = 0 := D.map_natCast 2
  have h₃ : D (3 : F) = 0 := D.map_natCast 3
  have h₄ : D (4 : F) = 0 := D.map_natCast 4
  have h₅ : D (5 : F) = 0 := D.map_natCast 5
  have hFirst : 4 * D (D T) * B + D T * D B - 3 * T * D (D B) = 0 := by
    have h := congrArg D hEq
    simp only [D.leibniz, smul_eq_mul, h₃, h₄, mul_zero, add_zero] at h
    linear_combination h
  have hSecond : 5 * D (D T) * D B - 2 * D T * D (D B) = 0 := by
    have h := congrArg D hFirst
    simp only [D.leibniz, map_add, map_sub, map_zero, smul_eq_mul, h₃, h₄,
      hT₃, hB₃, mul_zero, zero_mul, add_zero, zero_add] at h
    linear_combination h
  have hThird : 3 * D (D T) * D (D B) = 0 := by
    have h := congrArg D hSecond
    simp only [D.leibniz, map_sub, map_zero, smul_eq_mul, h₂, h₅,
      hT₃, hB₃, mul_zero, zero_mul, add_zero, zero_add] at h
    linear_combination h
  have hT₂ : D (D T) = 0 := by
    by_contra ht
    have hb : D (D B) = 0 :=
      (mul_eq_zero.mp hThird).resolve_left (mul_ne_zero (by norm_num) ht)
    have hb' : D B = 0 := by
      rw [hb, mul_zero, sub_zero] at hSecond
      exact (mul_eq_zero.mp hSecond).resolve_left (mul_ne_zero (by norm_num) ht)
    rw [hb', mul_zero] at hEq
    have ht' : D T = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right hB)).resolve_left
      (by norm_num)
    exact ht (by rw [ht', map_zero])
  have ht' : D T = 0 := by
    by_contra ht
    have hb : D (D B) = 0 := by
      rw [hT₂, mul_zero, zero_mul, zero_sub, neg_eq_zero] at hSecond
      exact (mul_eq_zero.mp hSecond).resolve_left (mul_ne_zero (by norm_num) ht)
    have hb' : D B = 0 := by
      simp only [hT₂, hb, mul_zero, zero_mul, zero_add, sub_zero] at hFirst
      exact (mul_eq_zero.mp hFirst).resolve_left ht
    rw [hb', mul_zero] at hEq
    exact mul_ne_zero (mul_ne_zero (by norm_num) ht) hB hEq
  refine ⟨ht', ?_⟩
  rw [ht', mul_zero, zero_mul] at hEq
  exact (mul_eq_zero.mp hEq.symm).resolve_left (mul_ne_zero (by norm_num) hT)

omit [CharZero F] in
private theorem affine_product_second (D : Derivation k F F) (h l : F)
    (hAff : D (D h) = 0) (lAff : D (D l) = 0) :
    D (D (h * l)) = 2 * D h * D l := by
  simp only [D.leibniz, map_add, smul_eq_mul, hAff, lAff, mul_zero, zero_add]
  ring

omit [CharZero F] in
private theorem affine_product_third (D : Derivation k F F) (h l : F)
    (hAff : D (D h) = 0) (lAff : D (D l) = 0) : D (D (D (h * l))) = 0 := by
  have hTwo : D (2 : F) = 0 := D.map_natCast 2
  rw [affine_product_second D h l hAff lAff]
  simp [D.leibniz, smul_eq_mul, hAff, lAff, hTwo]

/-- The lower-order product relation in the adjacent-edge case forces
    both large components and the divided squared length to be constant
    under the limiting derivation. -/
theorem adjacent_tangential_lower_order_constants
    (D : Derivation k F F) (h l x y : F)
    (hh : h ≠ 0) (hl : l ≠ 0) (hB : x * y ≠ 0)
    (hAff : D (D h) = 0) (lAff : D (D l) = 0)
    (xAff : D (D x) = 0) (yAff : D (D y) = 0)
    (hEq : 4 * D (h * l) * (x * y) = 3 * (h * l) * D (x * y)) :
    D h = 0 ∧ D l = 0 ∧ D (x * y) = 0 := by
  obtain ⟨hT', hB'⟩ := constant_of_weighted_quadratics D (h * l) (x * y)
    (mul_ne_zero hh hl) hB (affine_product_third D h l hAff lAff)
    (affine_product_third D x y xAff yAff) hEq
  have hT₂ : D (D (h * l)) = 0 := by rw [hT', map_zero]
  rw [affine_product_second D h l hAff lAff] at hT₂
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hT'
  rcases mul_eq_zero.mp hT₂ with h | l
  · have h' := (mul_eq_zero.mp h).resolve_left (by norm_num)
    rw [h', mul_zero, add_zero] at hT'
    exact ⟨h', (mul_eq_zero.mp hT').resolve_left hh, hB'⟩
  · rw [l, mul_zero, zero_add] at hT'
    exact ⟨(mul_eq_zero.mp hT').resolve_left hl, l, hB'⟩

end SaariVerification
