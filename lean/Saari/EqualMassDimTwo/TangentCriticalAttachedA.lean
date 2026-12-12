import Saari.EqualMassDimTwo.TangentCriticalSpec

/-!
# Equal-Mass (`no_dim_two`): order / leading-coefficient calculus in `C((T))` (`0 sorry`)

Helper layer for the exclusion of the critical attached triangle (TeX Section 4.17).

* `CritAtt.Lead f n c`: `f = c T^n + O(T^{n+1})` (`c = 0` allowed), closed under sums, products,
  inverses (`c ≠ 0`), square roots, and weakening of the index.
* `CritAtt.dl ξ f = ∂_T f / ∂_T ξ` (the derivation `d/dξ` transported to `C((T))`), with the
  rule `Lead f n c → Lead (dl ξ (dl ξ f)) (n + 2e) (n (n + e) c / (e² ξ₀²))` when
  `ξ = ξ₀ T^{-e} + …`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent
namespace CritAtt

open HahnSeries

set_option linter.unusedSectionVars false

variable {C : Type*} [Field C]

/-- `f = c T^n + O(T^{n+1})`; `c = 0` is allowed. -/
def Lead (f : LaurentSeries C) (n : ℤ) (c : C) : Prop :=
  (∀ m < n, f.coeff m = 0) ∧ f.coeff n = c

theorem lead_iff_ps {f : LaurentSeries C} {n : ℤ} {c : C} :
    Lead f n c ↔ ∃ g : PowerSeries C, f = single n (1 : C) * ofPowerSeries ℤ C g ∧
      PowerSeries.constantCoeff g = c := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨PowerSeries.mk fun i => f.coeff (n + i), ?_, ?_⟩
    · ext m
      obtain ⟨k, rfl⟩ : ∃ k, m = k + n := ⟨m - n, by ring⟩
      rw [coeff_single_mul_add, one_mul, PowerSeries.coeff_coe]
      by_cases hk : k < 0
      · rw [ite_eq_left hk]; exact h1 _ (by omega)
      · rw [ite_eq_right hk, PowerSeries.coeff_mk]
        congr 1
        omega
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
      simpa using h2
  · rintro ⟨g, rfl, hg⟩
    refine ⟨fun m hm => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + n := ⟨m - n, by ring⟩
      rw [coeff_single_mul_add, one_mul, PowerSeries.coeff_coe, ite_eq_left (by omega)]
    · have := coeff_single_mul_add (r := (1 : C)) (x := ofPowerSeries ℤ C g) (a := 0) (b := n)
      rw [zero_add] at this
      rw [this, one_mul, PowerSeries.coeff_coe, ite_eq_right (by omega)]
      simpa using hg

namespace Lead

variable {f g : LaurentSeries C} {n m : ℤ} {c c' : C}

theorem coeff_eq (h : Lead f n c) : f.coeff n = c := h.2

/-- Transport along equalities of the series, the index and the coefficient. -/
theorem cast (h : Lead f n c) (hf : f = g) (hn : n = m) (hc : c = c') : Lead g m c' := by
  subst hf hn hc; exact h

theorem unique (h : Lead f n c) (h' : Lead f n c') : c = c' := h.2.symm.trans h'.2

theorem mono (h : Lead f n c) (hm : m < n) : Lead f m 0 :=
  ⟨fun k hk => h.1 k (by omega), h.1 m hm⟩

theorem weaken (h : Lead f n c) (hm : m ≤ n) : ∃ c'', Lead f m c'' := by
  rcases hm.lt_or_eq with h1 | h1
  · exact ⟨0, h.mono h1⟩
  · exact ⟨c, h1 ▸ h⟩

/-- A nonzero leading coefficient cannot sit strictly below a valid index. -/
theorem absurd_lt (h : Lead f n c) (hc : c ≠ 0) (h' : Lead f m c') (hnm : n < m) : False :=
  hc (h.unique (h'.mono hnm))

theorem index_unique (h : Lead f n c) (hc : c ≠ 0) (h' : Lead f m c') (hc' : c' ≠ 0) : n = m := by
  rcases lt_trichotomy n m with h1 | h1 | h1
  · exact (h.absurd_lt hc h' h1).elim
  · exact h1
  · exact (h'.absurd_lt hc' h h1).elim

theorem ne_zero (h : Lead f n c) (hc : c ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact hc (by simpa using h.2.symm)

theorem zero : Lead (0 : LaurentSeries C) n 0 := ⟨fun _ _ => rfl, rfl⟩

theorem add (h : Lead f n c) (h' : Lead g n c') : Lead (f + g) n (c + c') :=
  ⟨fun k hk => by rw [coeff_add, h.1 k hk, h'.1 k hk, add_zero], by rw [coeff_add, h.2, h'.2]⟩

theorem neg (h : Lead f n c) : Lead (-f) n (-c) :=
  ⟨fun k hk => by rw [coeff_neg, h.1 k hk, neg_zero], by rw [coeff_neg, h.2]⟩

theorem sub (h : Lead f n c) (h' : Lead g n c') : Lead (f - g) n (c - c') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

theorem mul (h : Lead f n c) (h' : Lead g m c') : Lead (f * g) (n + m) (c * c') := by
  obtain ⟨a, rfl, ha⟩ := lead_iff_ps.mp h
  obtain ⟨b, rfl, hb⟩ := lead_iff_ps.mp h'
  refine lead_iff_ps.mpr ⟨a * b, ?_, by rw [map_mul, ha, hb]⟩
  rw [map_mul, show single (n + m) (1 : C) = single n (1 : C) * single m (1 : C) by
    rw [single_mul_single, one_mul]]
  ring

theorem const (a : C) : Lead (HahnSeries.C a : LaurentSeries C) 0 a :=
  ⟨fun k hk => by rw [C_apply, coeff_single_of_ne (by omega)], by rw [C_apply, coeff_single_same]⟩

theorem one : Lead (1 : LaurentSeries C) 0 1 := by
  rw [← C_one]; exact const 1

theorem const_mul (a : C) (h : Lead f n c) : Lead (HahnSeries.C a * f) n (a * c) := by
  have := (const a).mul h
  rwa [zero_add] at this

theorem sq (h : Lead f n c) : Lead (f ^ 2) (2 * n) (c ^ 2) := by
  have := h.mul h
  rwa [← two_mul, ← pow_two, ← pow_two] at this

theorem cube (h : Lead f n c) : Lead (f ^ 3) (3 * n) (c ^ 3) := by
  have := h.sq.mul h
  rwa [show 2 * n + n = 3 * n by ring, ← pow_succ, ← pow_succ] at this

theorem inv (h : Lead f n c) (hc : c ≠ 0) : Lead f⁻¹ (-n) c⁻¹ := by
  obtain ⟨a, rfl, ha⟩ := lead_iff_ps.mp h
  refine lead_iff_ps.mpr ⟨a⁻¹, ?_, by rw [PowerSeries.constantCoeff_inv, ha]⟩
  have ha' : PowerSeries.constantCoeff a ≠ 0 := by rw [ha]; exact hc
  have h1 : ofPowerSeries ℤ C a * ofPowerSeries ℤ C a⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel a ha', map_one]
  have h2 : single n (1 : C) * single (-n) (1 : C) = (1 : LaurentSeries C) := by
    rw [single_mul_single, add_neg_cancel, one_mul]; rfl
  refine inv_eq_of_mul_eq_one_right ?_
  calc single n (1 : C) * ofPowerSeries ℤ C a * (single (-n) (1 : C) * ofPowerSeries ℤ C a⁻¹)
      = (single n (1 : C) * single (-n) (1 : C)) *
          (ofPowerSeries ℤ C a * ofPowerSeries ℤ C a⁻¹) := by ring
    _ = 1 := by rw [h1, h2, one_mul]

theorem div (h : Lead f n c) (h' : Lead g m c') (hc : c' ≠ 0) : Lead (f / g) (n - m) (c / c') := by
  rw [div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg]; exact h.mul (h'.inv hc)

end Lead

/-- Every nonzero series has a leading term. -/
theorem exists_lead {f : LaurentSeries C} (hf : f ≠ 0) : ∃ n c, c ≠ 0 ∧ Lead f n c :=
  ⟨f.order, f.coeff f.order, fun h => hf (coeff_order_eq_zero.mp h),
    fun _ hm => coeff_eq_zero_of_lt_order hm, rfl⟩

/-- Square roots: half the order, and the square of the leading coefficient. -/
theorem lead_sqrt {g h : LaurentSeries C} {m : ℤ} {c : C} (hg : g ^ 2 = h) (hh : Lead h m c)
    (hc : c ≠ 0) : ∃ k b, 2 * k = m ∧ b ^ 2 = c ∧ b ≠ 0 ∧ Lead g k b := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hg
    exact hh.ne_zero hc hg.symm
  obtain ⟨k, b, hb, hgl⟩ := exists_lead hg0
  have h2 := hgl.sq
  rw [hg] at h2
  have hk := h2.index_unique (pow_ne_zero 2 hb) hh hc
  exact ⟨k, b, hk, (hk ▸ h2).unique hh, hb, hgl⟩

section Deriv

variable [CharZero C]

local notation "∂" => DimTwoFlowBox.laurentDeriv C

theorem Lead.deriv {f : LaurentSeries C} {n : ℤ} {c : C} (h : Lead f n c) :
    Lead (∂ f) (n - 1) ((n : C) * c) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [DimTwoFlowBox.laurentDeriv_coeff, h.1 (k + 1) (by omega), mul_zero]
  · rw [DimTwoFlowBox.laurentDeriv_coeff, sub_add_cancel, h.2]

theorem deriv_const (a : C) : ∂ (HahnSeries.C a) = 0 :=
  (DimTwoFlowBox.laurentDeriv_eq_zero_iff C _).mpr ⟨a, rfl⟩

/-- `d/dξ` transported to `C((T))`. -/
noncomputable def dl (ξ f : LaurentSeries C) : LaurentSeries C := ∂ f / ∂ ξ

theorem dl_add (ξ f g : LaurentSeries C) : dl ξ (f + g) = dl ξ f + dl ξ g := by
  unfold dl; rw [map_add, add_div]

theorem dl_neg (ξ f : LaurentSeries C) : dl ξ (-f) = -dl ξ f := by
  unfold dl; rw [map_neg, neg_div]

theorem dl_sub (ξ f g : LaurentSeries C) : dl ξ (f - g) = dl ξ f - dl ξ g := by
  unfold dl; rw [map_sub, sub_div]

theorem dl_const (ξ : LaurentSeries C) (a : C) : dl ξ (HahnSeries.C a) = 0 := by
  unfold dl; rw [deriv_const, zero_div]

theorem dl_zero (ξ : LaurentSeries C) : dl ξ 0 = 0 := by
  unfold dl; rw [map_zero, zero_div]

theorem dl_const_mul (ξ : LaurentSeries C) (a : C) (f : LaurentSeries C) :
    dl ξ (HahnSeries.C a * f) = HahnSeries.C a * dl ξ f := by
  unfold dl
  rw [Derivation.leibniz, deriv_const, smul_zero, add_zero, smul_eq_mul, mul_div_assoc]

theorem dl_self {ξ : LaurentSeries C} (hξ : ∂ ξ ≠ 0) : dl ξ ξ = 1 := div_self hξ

/-- Second derivative. -/
noncomputable def dd (ξ f : LaurentSeries C) : LaurentSeries C := dl ξ (dl ξ f)

theorem dd_add (ξ f g : LaurentSeries C) : dd ξ (f + g) = dd ξ f + dd ξ g := by
  unfold dd; rw [dl_add, dl_add]

theorem dd_sub (ξ f g : LaurentSeries C) : dd ξ (f - g) = dd ξ f - dd ξ g := by
  unfold dd; rw [dl_sub, dl_sub]

theorem dd_const (ξ : LaurentSeries C) (a : C) : dd ξ (HahnSeries.C a) = 0 := by
  unfold dd; rw [dl_const, dl_zero]

theorem dd_const_mul (ξ : LaurentSeries C) (a : C) (f : LaurentSeries C) :
    dd ξ (HahnSeries.C a * f) = HahnSeries.C a * dd ξ f := by
  unfold dd; rw [dl_const_mul, dl_const_mul]

theorem dd_self {ξ : LaurentSeries C} (hξ : ∂ ξ ≠ 0) : dd ξ ξ = 0 := by
  unfold dd; rw [dl_self hξ, ← C_one, dl_const]

theorem dd_zero (ξ : LaurentSeries C) : dd ξ 0 = 0 := by
  unfold dd; rw [dl_zero, dl_zero]

/-- `dd` kills affine functions of `ξ`. -/
theorem dd_affine {ξ : LaurentSeries C} (hξ : ∂ ξ ≠ 0) (a b : C) :
    dd ξ (HahnSeries.C a * ξ + HahnSeries.C b) = 0 := by
  rw [dd_add, dd_const_mul, dd_self hξ, dd_const, mul_zero, add_zero]

variable {ξ : LaurentSeries C} {e : ℤ} {ξ₀ : C}

theorem deriv_ne_zero (he : 0 < e) (hξ₀ : ξ₀ ≠ 0) (hξ : Lead ξ (-e) ξ₀) : ∂ ξ ≠ 0 := by
  refine hξ.deriv.ne_zero (mul_ne_zero ?_ hξ₀)
  exact_mod_cast (by omega : -e ≠ 0)

theorem Lead.dl (he : 0 < e) (hξ₀ : ξ₀ ≠ 0) (hξ : Lead ξ (-e) ξ₀) {f : LaurentSeries C} {n : ℤ}
    {c : C} (h : Lead f n c) : Lead (dl ξ f) (n + e) (-(n : C) * c / ((e : C) * ξ₀)) := by
  have he' : (e : C) ≠ 0 := by exact_mod_cast he.ne'
  have h1 := h.deriv.div hξ.deriv
    (mul_ne_zero (by exact_mod_cast (by omega : -e ≠ 0)) hξ₀)
  have h2 : n - 1 - (-e - 1) = n + e := by ring
  have h3 : (n : C) * c / (((-e : ℤ) : C) * ξ₀) = -(n : C) * c / ((e : C) * ξ₀) := by
    push_cast
    field_simp
  rw [h2, h3] at h1
  exact h1

/-- The second-derivative rule: growth exponent `r = -n/e` gives the factor `r (r - 1)`. -/
theorem Lead.dd (he : 0 < e) (hξ₀ : ξ₀ ≠ 0) (hξ : Lead ξ (-e) ξ₀) {f : LaurentSeries C} {n : ℤ}
    {c : C} (h : Lead f n c) :
    Lead (dd ξ f) (n + 2 * e) ((n : C) * ((n : C) + e) * c / ((e : C) ^ 2 * ξ₀ ^ 2)) := by
  have he' : (e : C) ≠ 0 := by exact_mod_cast he.ne'
  have h1 := Lead.dl he hξ₀ hξ (Lead.dl he hξ₀ hξ h)
  have h2 : n + e + e = n + 2 * e := by ring
  have h3 : -((n + e : ℤ) : C) * (-(n : C) * c / ((e : C) * ξ₀)) / ((e : C) * ξ₀) =
      (n : C) * ((n : C) + e) * c / ((e : C) ^ 2 * ξ₀ ^ 2) := by
    push_cast
    field_simp
  rw [h2, h3] at h1
  exact h1

/-- The factor `r (r - 1)` vanishes only for `n = 0` and `n = -e`. -/
theorem dd_coeff_eq_zero {e n : ℤ} {ξ₀ c : C} (he : 0 < e) (hξ₀ : ξ₀ ≠ 0) (hc : c ≠ 0)
    (h : (n : C) * ((n : C) + e) * c / ((e : C) ^ 2 * ξ₀ ^ 2) = 0) : n = 0 ∨ n = -e := by
  have he' : (e : C) ≠ 0 := by exact_mod_cast he.ne'
  rcases div_eq_zero_iff.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; exact_mod_cast h
      · right
        have : ((n + e : ℤ) : C) = 0 := by push_cast; exact h
        have := Int.cast_eq_zero.mp this
        omega
    · exact (hc h).elim
  · exact (mul_ne_zero (pow_ne_zero 2 he') (pow_ne_zero 2 hξ₀) h).elim

theorem dd_coeff_ne_zero {e n : ℤ} {ξ₀ c : C} (he : 0 < e) (hξ₀ : ξ₀ ≠ 0) (hc : c ≠ 0)
    (hn : n ≠ 0) (hne : n ≠ -e) :
    (n : C) * ((n : C) + e) * c / ((e : C) ^ 2 * ξ₀ ^ 2) ≠ 0 := fun h => by
  rcases dd_coeff_eq_zero he hξ₀ hc h with h | h
  · exact hn h
  · exact hne h

/-- A series with vanishing `dl` is constant. -/
theorem eq_const_of_dl_eq_zero (hξ' : ∂ ξ ≠ 0) {f : LaurentSeries C} (h : dl ξ f = 0) :
    ∃ a : C, f = HahnSeries.C a := by
  unfold dl at h
  rcases div_eq_zero_iff.mp h with h | h
  · exact (DimTwoFlowBox.laurentDeriv_eq_zero_iff C f).mp h
  · exact (hξ' h).elim

/-- A series with vanishing second derivative is affine in `ξ`. -/
theorem eq_affine_of_dd_eq_zero (hξ' : ∂ ξ ≠ 0) {f : LaurentSeries C} (h : dd ξ f = 0) :
    ∃ a b : C, f = HahnSeries.C a * ξ + HahnSeries.C b := by
  obtain ⟨a, ha⟩ := eq_const_of_dl_eq_zero hξ' h
  have h1 : dl ξ (f - HahnSeries.C a * ξ) = 0 := by
    rw [dl_sub, dl_const_mul, dl_self hξ', mul_one, ha, sub_self]
  obtain ⟨b, hb⟩ := eq_const_of_dl_eq_zero hξ' h1
  exact ⟨a, b, by rw [← hb]; ring⟩

end Deriv

end CritAtt
end DimTwoTangent
end Saari.EqualMass
