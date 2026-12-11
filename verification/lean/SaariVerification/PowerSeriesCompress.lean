import SaariVerification.PowerSeriesSupportedSubring

namespace SaariVerification

noncomputable section

open PowerSeries Finset Nat
open scoped PowerSeries BigOperators

/-- Taking the coefficients at multiples preserves Cauchy products
when both inputs have vanishing coefficients between those multiples. -/
theorem powerSeries_coeff_mul_of_multiple_support {K : Type*} [Field K]
    (n j : ℕ) (hn : 0 < n) (f g : K⟦X⟧)
    (hf : f ∈ supportedPowerSeriesThrough K n (n * j))
    (hg : g ∈ supportedPowerSeriesThrough K n (n * j)) :
    coeff K (n * j) (f * g) =
      ∑ p ∈ antidiagonal j, coeff K (n * p.1) f * coeff K (n * p.2) g := by
  rw [coeff_mul]
  let adapt : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun p => (n * p.1, n * p.2), fun _ _ h => Prod.ext
      (Nat.mul_left_cancel hn (congrArg Prod.fst h)) (Nat.mul_left_cancel hn (congrArg Prod.snd h))⟩
  have hs : (antidiagonal j).map adapt ⊆ antidiagonal (n * j) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    apply mem_antidiagonal.mpr
    change n * q.1 + n * q.2 = n * j
    rw [← Nat.mul_add, mem_antidiagonal.mp hq]
  have hzero (p : ℕ × ℕ) (hp : p ∈ antidiagonal (n * j)) (hnot : p ∉ (antidiagonal j).map adapt) :
      coeff K p.1 f * coeff K p.2 g = 0 := by
    have h := mem_antidiagonal.mp hp
    by_cases h₁ : n ∣ p.1
    · by_cases h₂ : n ∣ p.2
      · exfalso
        obtain ⟨a, ha⟩ := h₁
        obtain ⟨b, hb⟩ := h₂
        apply hnot
        apply mem_map.mpr
        have he : a + b = j := by
          apply Nat.mul_left_cancel hn
          rwa [Nat.mul_add, ← ha, ← hb]
        exact ⟨(a, b), mem_antidiagonal.mpr he, Prod.ext ha.symm hb.symm⟩
      · rw [hg p.2 (by omega) h₂, mul_zero]
    · rw [hf p.1 (by omega) h₁, zero_mul]
  rw [← Finset.sum_subset hs hzero, Finset.sum_map]
  rfl

/-- Formal power series supported on multiples of a fixed degree. -/
def supportedPowerSeries (K : Type*) [Field K] (n : ℕ) : Subring K⟦X⟧ :=
  ⨅ j : ℕ, supportedPowerSeriesThrough K n j

/-- Membership in the supported subring can be checked coefficientwise. -/
theorem mem_supportedPowerSeries_iff {K : Type*} [Field K] {n : ℕ} {f : K⟦X⟧} :
    f ∈ supportedPowerSeries K n ↔ ∀ i, ¬ n ∣ i → coeff K i f = 0 := by
  change (f ∈ ⨅ j : ℕ, supportedPowerSeriesThrough K n j) ↔ _
  rw [Subring.mem_iInf]
  exact ⟨fun h i hi => h i i le_rfl hi, fun h _ i _ => h i⟩

/-- Replace the original monomial of degree `n` by an unramified variable. -/
def powerSeriesCompress {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) :
    supportedPowerSeries K n →+* K⟦X⟧ where
  toFun f := PowerSeries.mk (fun j => coeff K (n * j) f.1)
  map_zero' := by ext j; simp only [coeff_mk, ZeroMemClass.coe_zero, map_zero]
  map_one' := by
    ext j
    simp only [coeff_mk, OneMemClass.coe_one, coeff_one, Nat.mul_eq_zero, hn.ne', false_or]
  map_add' f g := by
    ext j
    simp only [coeff_mk, AddMemClass.coe_add, map_add]
  map_mul' f g := by
    ext j
    change coeff K j (PowerSeries.mk (fun i => coeff K (n * i) (f.1 * g.1))) =
      coeff K j (PowerSeries.mk (fun i => coeff K (n * i) f.1) * PowerSeries.mk (fun i => coeff K (n * i) g.1))
    rw [coeff_mk, powerSeries_coeff_mul_of_multiple_support n j hn, coeff_mul]
    · simp only [coeff_mk]
    · exact fun i _ => mem_supportedPowerSeries_iff.mp f.2 i
    · exact fun i _ => mem_supportedPowerSeries_iff.mp g.2 i

/-- Coefficients in the unramified variable are coefficients at the
original multiples. -/
theorem coeff_powerSeriesCompress {K : Type*} [Field K] (n : ℕ) (hn : 0 < n)
    (j : ℕ) (f : supportedPowerSeries K n) :
    coeff K j (powerSeriesCompress n hn f) = coeff K (n * j) f.1 := by
  change coeff K j (PowerSeries.mk (fun i => coeff K (n * i) f.1)) = _
  rw [coeff_mk]

/-- Extraction of the supported coefficients preserves all information. -/
theorem powerSeriesCompress_injective {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) :
    Function.Injective (powerSeriesCompress (K := K) n hn) := by
  intro f g h
  apply Subtype.ext
  ext j
  by_cases hj : n ∣ j
  · obtain ⟨i, rfl⟩ := hj
    exact (coeff_powerSeriesCompress n hn i f).symm.trans
      ((congrArg (coeff K i) h).trans (coeff_powerSeriesCompress n hn i g))
  · rw [mem_supportedPowerSeries_iff.mp f.2 j hj, mem_supportedPowerSeries_iff.mp g.2 j hj]

/-- A monomial of degree divisible by `n` belongs to the supported subring. -/
theorem powerSeries_X_pow_mem_supported {K : Type*} [Field K] (n d : ℕ) (h : n ∣ d) :
    (PowerSeries.X : K⟦X⟧) ^ d ∈ supportedPowerSeries K n := by
  apply mem_supportedPowerSeries_iff.mpr
  intro i hi
  have hne : i ≠ d := fun he => hi (he.symm ▸ h)
  rw [coeff_X_pow, if_neg hne]

/-- A supported monomial of degree `n*d` becomes the monomial of degree `d`. -/
theorem powerSeriesCompress_X_pow {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) (d : ℕ) :
    powerSeriesCompress n hn ⟨(PowerSeries.X : K⟦X⟧) ^ (n * d),
      powerSeries_X_pow_mem_supported n _ (dvd_mul_right n d)⟩ = PowerSeries.X ^ d := by
  ext j
  simp only [coeff_powerSeriesCompress, coeff_X_pow, Nat.mul_left_cancel_iff hn]

/-- Supported compression commutes with ground-field constants. -/
theorem powerSeriesCompress_constant {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) (c : K) :
    powerSeriesCompress n hn ⟨C K c, Subring.mem_iInf.mpr (fun j =>
      powerSeries_constant_mem_supportedThrough n j c)⟩ = C K c := by
  ext j
  simp only [coeff_powerSeriesCompress, coeff_C, Nat.mul_eq_zero, hn.ne', false_or]

/-- A unit whose value and inverse are supported defines a unit of the
supported subring. Both retain their original coefficients. -/
def supportedPowerSeriesUnit {K : Type*} [Field K] (n : ℕ) (u : K⟦X⟧ˣ)
    (hu : (u : K⟦X⟧) ∈ supportedPowerSeries K n)
    (hi : (↑u⁻¹ : K⟦X⟧) ∈ supportedPowerSeries K n) : (supportedPowerSeries K n)ˣ where
  val := ⟨u, hu⟩
  inv := ⟨↑u⁻¹, hi⟩
  val_inv := Subtype.ext (Units.mul_inv u)
  inv_val := Subtype.ext (Units.inv_mul u)

end

end SaariVerification
