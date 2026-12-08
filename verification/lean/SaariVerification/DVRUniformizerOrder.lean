import SaariVerification.LocalDerivation
import Mathlib.Tactic

/-!
Orders of nonzero elements in a discrete valuation field, written using
a power of the uniformizer times a unit of its local ring.
-/
namespace SaariVerification

variable {A K : Type*} [CommRing A] [Field K]

/-- A field element of the stated order is a uniformizer power times a local unit. -/
def HasUniformizerOrder (f : A →+* K) (z : A) (x : K) (n : ℤ) : Prop :=
  ∃ u : Aˣ, x = (f z) ^ n * f (u : A)

namespace HasUniformizerOrder

variable {f : A →+* K} {z : A} {x y : K} {m n : ℤ}

theorem ne_zero (hz₀ : f z ≠ 0) (hx : HasUniformizerOrder f z x n) : x ≠ 0 := by
  obtain ⟨u, rfl⟩ := hx
  exact mul_ne_zero (zpow_ne_zero _ hz₀) (u.isUnit.map f).ne_zero

theorem of_unit (u : Aˣ) : HasUniformizerOrder f z (f (u : A)) 0 :=
  ⟨u, by simp⟩

theorem mul (hz₀ : f z ≠ 0) (hx : HasUniformizerOrder f z x m)
    (hy : HasUniformizerOrder f z y n) : HasUniformizerOrder f z (x * y) (m + n) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨u * v, ?_⟩
  rw [zpow_add₀ hz₀, Units.val_mul, map_mul]
  ring

theorem scale (hz₀ : f z ≠ 0) (hx : HasUniformizerOrder f z x n) (m : ℤ) :
    HasUniformizerOrder f z ((f z) ^ m * x) (m + n) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨u, by rw [zpow_add₀ hz₀, mul_assoc]⟩

theorem neg (hx : HasUniformizerOrder f z x n) : HasUniformizerOrder f z (-x) n := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨-u, by rw [Units.val_neg, map_neg, mul_neg]⟩

theorem inv (hz₀ : f z ≠ 0) (hx : HasUniformizerOrder f z x n) :
    HasUniformizerOrder f z x⁻¹ (-n) := by
  obtain ⟨u, rfl⟩ := hx
  have hu : f (↑(u⁻¹ : Aˣ) : A) = (f (u : A))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, Units.mul_inv, map_one]
  refine ⟨u⁻¹, ?_⟩
  rw [hu, zpow_neg]
  symm
  apply eq_inv_of_mul_eq_one_right
  calc
    _ = ((f z) ^ n * ((f z) ^ n)⁻¹) * (f (u : A) * (f (u : A))⁻¹) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ (zpow_ne_zero n hz₀),
      mul_inv_cancel₀ (u.isUnit.map f).ne_zero, mul_one]

theorem pow (hz₀ : f z ≠ 0) (hx : HasUniformizerOrder f z x n) (k : ℕ) :
    HasUniformizerOrder f z (x ^ k) ((k : ℤ) * n) := by
  induction k with
  | zero =>
    simpa only [pow_zero, Nat.cast_zero, zero_mul, Units.val_one, map_one] using
      (of_unit (f := f) (z := z) 1)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hz₀ hx

variable [IsLocalRing A]

private theorem positive_power_mem_maximalIdeal (hz : z ∈ IsLocalRing.maximalIdeal A)
    {k : ℕ} (hk : k ≠ 0) : z ^ k ∈ IsLocalRing.maximalIdeal A := by
  obtain ⟨a, ha⟩ := dvd_pow_self z hk
  rw [ha]
  exact (IsLocalRing.maximalIdeal A).mul_mem_right a hz

theorem regular_iff (hf : Function.Injective f) (hz₀ : f z ≠ 0)
    (hz : z ∈ IsLocalRing.maximalIdeal A) (hx : HasUniformizerOrder f z x n) :
    x ∈ f.range ↔ 0 ≤ n := by
  obtain ⟨u, hx⟩ := hx
  constructor
  · rintro ⟨a, ha⟩
    by_contra! hn
    let k := (-n).toNat
    have hk : k ≠ 0 := by dsimp [k]; omega
    have hkn : (k : ℤ) + n = 0 := by dsimp [k]; omega
    have he : z ^ k * a = (u : A) := by
      apply hf
      rw [map_mul, map_pow, ha, hx, ← zpow_natCast (f z) k, ← mul_assoc, ← zpow_add₀ hz₀,
        hkn, zpow_zero, one_mul]
    have hUnitInMax : (u : A) ∈ IsLocalRing.maximalIdeal A := he ▸
      (IsLocalRing.maximalIdeal A).mul_mem_right a (positive_power_mem_maximalIdeal hz hk)
    exact hUnitInMax u.isUnit
  · intro hn
    refine ⟨z ^ n.toNat * (u : A), ?_⟩
    rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg hn, ← hx]

theorem order_unique (hf : Function.Injective f) (hz₀ : f z ≠ 0)
    (hz : z ∈ IsLocalRing.maximalIdeal A) (hx : HasUniformizerOrder f z x m)
    (hy : HasUniformizerOrder f z x n) : m = n := by
  have hLe {a b : ℤ} (ha : HasUniformizerOrder f z x a)
      (hb : HasUniformizerOrder f z x b) : a ≤ b := by
    obtain ⟨u, hu⟩ := ha
    have h : (f z) ^ (-a) * x ∈ f.range := by
      refine ⟨u, ?_⟩
      rw [hu, ← mul_assoc, ← zpow_add₀ hz₀, neg_add_cancel, zpow_zero, one_mul]
    have hOrder := hb.scale hz₀ (-a)
    have hNonneg := (hOrder.regular_iff hf hz₀ hz).mp h
    omega
  exact le_antisymm (hLe hx hy) (hLe hy hx)

private theorem add_factored (hx : HasUniformizerOrder f z x n)
    {a : A} (ha : a ∈ IsLocalRing.maximalIdeal A) :
    HasUniformizerOrder f z (x + (f z) ^ n * f a) n := by
  obtain ⟨u, rfl⟩ := hx
  have hu : IsUnit ((u : A) + a) := by
    by_contra h
    have hSum : (u : A) + a ∈ IsLocalRing.maximalIdeal A := h
    have hU := (IsLocalRing.maximalIdeal A).sub_mem hSum ha
    rw [add_sub_cancel_right] at hU
    exact hU u.isUnit
  exact ⟨hu.unit, by rw [hu.unit_spec, map_add, mul_add]⟩

theorem add_of_lt (hz₀ : f z ≠ 0) (hz : z ∈ IsLocalRing.maximalIdeal A)
    (hx : HasUniformizerOrder f z x m) (hy : HasUniformizerOrder f z y n)
    (hmn : m < n) : HasUniformizerOrder f z (x + y) m := by
  obtain ⟨u, hu⟩ := hy
  let k := (n - m).toNat
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hkn : m + (k : ℤ) = n := by dsimp [k]; omega
  have he : y = (f z) ^ m * f (z ^ k * (u : A)) := by
    rw [map_mul, map_pow, ← zpow_natCast (f z) k, ← mul_assoc, ← zpow_add₀ hz₀, hkn]
    exact hu
  exact he.symm ▸ add_factored hx
    ((IsLocalRing.maximalIdeal A).mul_mem_right _ (positive_power_mem_maximalIdeal hz hk))

theorem add_regular_mul_of_lt (hz₀ : f z ≠ 0) (hz : z ∈ IsLocalRing.maximalIdeal A)
    (hx : HasUniformizerOrder f z x m) (hy : HasUniformizerOrder f z y n) (hmn : m < n)
    {c : K} (hc : c ∈ f.range) : HasUniformizerOrder f z (x + c * y) m := by
  obtain ⟨a, ha⟩ := hc
  obtain ⟨u, hu⟩ := hy
  let k := (n - m).toNat
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hkn : m + (k : ℤ) = n := by dsimp [k]; omega
  have he : c * y = (f z) ^ m * f (z ^ k * (a * (u : A))) := by
    rw [← ha, hu, map_mul, map_mul, map_pow, ← zpow_natCast (f z) k]
    have hPow : (f z) ^ m * (f z) ^ (k : ℤ) = (f z) ^ n := by
      rw [← zpow_add₀ hz₀, hkn]
    linear_combination (-(f a * f (u : A))) * hPow
  exact he.symm ▸ add_factored hx
    ((IsLocalRing.maximalIdeal A).mul_mem_right _ (positive_power_mem_maximalIdeal hz hk))

theorem add_regular (hz₀ : f z ≠ 0) (hz : z ∈ IsLocalRing.maximalIdeal A)
    (hx : HasUniformizerOrder f z x n) (hn : n < 0) (hy : y ∈ f.range) :
    HasUniformizerOrder f z (x + y) n := by
  obtain ⟨a, ha⟩ := hy
  let k := (-n).toNat
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hkn : n + (k : ℤ) = 0 := by dsimp [k]; omega
  have he : y = (f z) ^ n * f (z ^ k * a) := by
    rw [map_mul, map_pow, ← zpow_natCast (f z) k, ← mul_assoc, ← zpow_add₀ hz₀, hkn,
      zpow_zero, one_mul, ha]
  exact he.symm ▸ add_factored hx
    ((IsLocalRing.maximalIdeal A).mul_mem_right _ (positive_power_mem_maximalIdeal hz hk))

theorem derivation {k : Type*} [Field k] [CharZero k]
    [Algebra k A] [Algebra k K] [Algebra A K] (D : Derivation k K K)
    (hRegular : ∀ a : A, ∃ b : A, D (algebraMap A K a) = algebraMap A K b)
    (hz₀ : algebraMap A K z ≠ 0) (hz : z ∈ IsLocalRing.maximalIdeal A)
    {d : A} (hd : IsUnit d) (hD : D (algebraMap A K z) = algebraMap A K d)
    (hx : HasUniformizerOrder (algebraMap A K) z x n) (hn : n ≠ 0) :
    HasUniformizerOrder (algebraMap A K) z (D x) (n - 1) := by
  obtain ⟨u, rfl⟩ := hx
  exact transverse_derivation_uniformizer_term D hRegular hz₀ hz hd hD u hn

end HasUniformizerOrder

/-- For a regular derivation, differentiating a field element with a
    bounded pole increases the pole bound by at most one. -/
theorem derivative_regular_scaled_pow {k : Type*} [Field k] [Algebra k K]
    (D : Derivation k K K) (f : A →+* K)
    (hRegular : ∀ a : A, D (f a) ∈ f.range)
    {z : A} (hz : f z ≠ 0) (n : ℤ) {x : K} (hx : (f z) ^ n * x ∈ f.range) :
    (f z) ^ (n + 1) * D x ∈ f.range := by
  let Z := f z
  let W := Z ^ n * x
  have hW : D W ∈ f.range := by
    obtain ⟨a, ha⟩ := hx
    rw [show W = f a from ha.symm]
    exact hRegular a
  have hN : (n : K) ∈ f.range :=
    ⟨(n : A), map_intCast f n⟩
  have h1 : Z * Z ^ (n - 1) = Z ^ n := by
    calc
      _ = Z ^ (1 : ℤ) * Z ^ (n - 1) := by rw [zpow_one]
      _ = Z ^ (1 + (n - 1)) := (zpow_add₀ hz _ _).symm
      _ = Z ^ n := by rw [show 1 + (n - 1) = n by omega]
  have h2 : Z ^ (n + 1) = Z ^ n * Z := by rw [zpow_add₀ hz, zpow_one]
  have he : Z ^ (n + 1) * D x = Z * D W - (n : K) * D Z * W := by
    rw [show W = Z ^ n * x from rfl, h2, D.leibniz, D.leibniz_zpow]
    simp only [smul_eq_mul, zsmul_eq_mul]
    linear_combination (-((n : K) * D Z * x)) * h1
  change Z ^ (n + 1) * D x ∈ f.range
  rw [he]
  exact f.range.sub_mem (f.range.mul_mem ⟨z, rfl⟩ hW)
    (f.range.mul_mem (f.range.mul_mem hN (hRegular z)) hx)

end SaariVerification
