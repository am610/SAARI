import SaariVerification.ScaledLogLaurentDerivation

/-!
At a prescribed Laurent exponent, a term may vanish. Keeping the order
bound in that case permits coefficient comparisons at Euler resonances.
-/

namespace SaariVerification

open scoped LaurentSeries

noncomputable section

variable {K : Type*} [Field K]

/-- All coefficients below (n) vanish, and the coefficient at (n) is (c). -/
structure LaurentTermAt (f : K⸨X⸩) (n : ℤ) (c : K) : Prop where
  lower : (n : WithTop ℤ) ≤ f.orderTop
  coeff : f.coeff n = c

namespace LaurentTermAt

variable {f g : K⸨X⸩} {n m : ℤ} {a b : K}

theorem of_series (f : K⸨X⸩) : LaurentTermAt f f.order f.leadingCoeff := by
  constructor
  · by_cases hf : f = 0
    · simp [hf]
    · rw [HahnSeries.order_eq_orderTop_of_ne hf]
  · exact (HahnSeries.leadingCoeff_eq (x := f)).symm

theorem ne_zero (hf : LaurentTermAt f n a) (ha : a ≠ 0) : f ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (hf.coeff ▸ ha)

theorem order_eq (hf : LaurentTermAt f n a) (ha : a ≠ 0) : f.order = n := by
  have hcoeff : f.coeff n ≠ 0 := hf.coeff ▸ ha
  have htop := le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hcoeff) hf.lower
  rw [← HahnSeries.order_eq_orderTop_of_ne (hf.ne_zero ha)] at htop
  exact WithTop.coe_eq_coe.mp htop

theorem leadingCoeff_eq (hf : LaurentTermAt f n a) (ha : a ≠ 0) :
    f.leadingCoeff = a := by
  rw [HahnSeries.leadingCoeff_eq, hf.order_eq ha, hf.coeff]

theorem compare (hf : LaurentTermAt f n a) (hg : LaurentTermAt f m b)
    (ha : a ≠ 0) (hb : b ≠ 0) : n = m ∧ a = b :=
  ⟨(hf.order_eq ha).symm.trans (hg.order_eq hb),
    (hf.leadingCoeff_eq ha).symm.trans (hg.leadingCoeff_eq hb)⟩

theorem earlier (hf : LaurentTermAt f n a) (hm : m < n) : LaurentTermAt f m 0 := by
  have hlt : (m : WithTop ℤ) < f.orderTop := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hm) hf.lower
  exact ⟨hlt.le, HahnSeries.coeff_eq_zero_of_lt_orderTop hlt⟩

theorem index_le (hf : LaurentTermAt f n a) (h : f ≠ 0) : n ≤ f.order := by
  have hl := hf.lower
  rw [← HahnSeries.order_eq_orderTop_of_ne h] at hl
  exact WithTop.coe_le_coe.mp hl

theorem index_le_of (hf : LaurentTermAt f n a) (hg : LaurentTermAt f m b) (hb : b ≠ 0) :
    n ≤ m :=
  hg.order_eq hb ▸ hf.index_le (hg.ne_zero hb)

theorem strict_of_zero (hf : LaurentTermAt f n 0) (h : f ≠ 0) : n < f.order := by
  refine lt_of_le_of_ne (hf.index_le h) ?_
  intro hn
  exact HahnSeries.coeff_order_ne_zero h (hn ▸ hf.coeff)

theorem const (a : K) : LaurentTermAt (HahnSeries.single (0 : ℤ) a) 0 a := by
  refine ⟨?_, HahnSeries.coeff_single_same _ _⟩
  by_contra! h
  have hn : (HahnSeries.single (0 : ℤ) a).orderTop ≠ ⊤ := ne_of_lt (lt_of_lt_of_le h le_top)
  have hf := (HahnSeries.ne_zero_iff_orderTop).mpr hn
  rw [← HahnSeries.order_eq_orderTop_of_ne hf, WithTop.coe_lt_coe] at h
  exact HahnSeries.coeff_order_ne_zero hf (HahnSeries.coeff_single_of_ne (ne_of_lt h))

theorem add (hf : LaurentTermAt f n a) (hg : LaurentTermAt g n b) :
    LaurentTermAt (f + g) n (a + b) := by
  refine ⟨(le_min hf.lower hg.lower).trans HahnSeries.min_orderTop_le_orderTop_add, ?_⟩
  rw [HahnSeries.coeff_add, hf.coeff, hg.coeff]

theorem neg (hf : LaurentTermAt f n a) : LaurentTermAt (-f) n (-a) := by
  exact ⟨by rw [HahnSeries.orderTop_neg]; exact hf.lower, by rw [HahnSeries.coeff_neg, hf.coeff]⟩

theorem sub (hf : LaurentTermAt f n a) (hg : LaurentTermAt g n b) :
    LaurentTermAt (f - g) n (a - b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : LaurentTermAt f n a) (hg : LaurentTermAt g m b) :
    LaurentTermAt (f * g) (n + m) (a * b) := by
  have hl : ((n + m : ℤ) : WithTop ℤ) ≤ (f * g).orderTop := by
    rw [WithTop.coe_add]
    exact (add_le_add hf.lower hg.lower).trans HahnSeries.orderTop_add_le_mul
  refine ⟨hl, ?_⟩
  by_cases hfn : f = 0
  · have ha : a = 0 := by simpa [hfn] using hf.coeff.symm
    simp [hfn, ha]
  by_cases hgn : g = 0
  · have hb : b = 0 := by simpa [hgn] using hg.coeff.symm
    simp [hgn, hb]
  have h1 := hf.index_le hfn
  have h2 := hg.index_le hgn
  by_cases hsum : n + m = f.order + g.order
  · have hn : n = f.order := by omega
    have hm : m = g.order := by omega
    rw [hsum, HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq,
      HahnSeries.leadingCoeff_eq, ← hn, ← hm, hf.coeff, hg.coeff]
  have hlt : n + m < f.order + g.order := by omega
  have hz : (f * g).coeff (n + m) = 0 := by
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    rw [← HahnSeries.order_eq_orderTop_of_ne (mul_ne_zero hfn hgn),
      HahnSeries.order_mul hfn hgn, WithTop.coe_lt_coe]
    exact hlt
  rw [hz, ← hf.coeff, ← hg.coeff]
  rcases lt_or_eq_of_le h1 with hn | hn
  · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr hn).trans_eq (HahnSeries.order_eq_orderTop_of_ne hfn)), zero_mul]
  · have hm : m < g.order := by omega
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr hm).trans_eq (HahnSeries.order_eq_orderTop_of_ne hgn)), mul_zero]

theorem inv (hf : LaurentTermAt f n a) (ha : a ≠ 0) :
    LaurentTermAt f⁻¹ (-n) a⁻¹ := by
  have hi : (f⁻¹).leadingCoeff ≠ 0 :=
    HahnSeries.leadingCoeff_ne_iff.mpr (inv_ne_zero (hf.ne_zero ha))
  have hprod := hf.mul (of_series f⁻¹)
  rw [mul_inv_cancel₀ (hf.ne_zero ha)] at hprod
  have hone : LaurentTermAt (1 : K⸨X⸩) 0 1 := by
    simpa only [HahnSeries.single_zero_one] using (const (1 : K))
  have h := hprod.compare hone (mul_ne_zero ha hi) one_ne_zero
  have hn : (f⁻¹).order = -n := by omega
  have hc : (f⁻¹).leadingCoeff = a⁻¹ := by
    calc
      (f⁻¹).leadingCoeff = a⁻¹ * (a * (f⁻¹).leadingCoeff) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      _ = a⁻¹ := by rw [h.2, mul_one]
  simpa only [hn, hc] using (of_series f⁻¹)

theorem sq (hf : LaurentTermAt f n a) : LaurentTermAt (f ^ 2) (2 * n) (a ^ 2) := by
  simpa only [pow_two, two_mul] using hf.mul hf

theorem cube (hf : LaurentTermAt f n a) : LaurentTermAt (f ^ 3) (3 * n) (a ^ 3) := by
  have hi : 2 * n + n = 3 * n := by omega
  rw [← hi]
  simpa only [pow_succ _ 2] using hf.sq.mul hf

variable {G : K⸨X⸩} {N : ℤ} {γ : K}

/-- The scaled Euler derivative with constant coefficient field. -/
abbrev pathLaurentDerivative (G : K⸨X⸩) :=
  scaledLaurentEuler G (0 : Derivation K K K)

theorem derivative (hf : LaurentTermAt f n a) (hG : LaurentTermAt G N γ) :
    LaurentTermAt (pathLaurentDerivative G f) (n + N) (γ * ((n : K) * a)) := by
  have he : LaurentTermAt (laurentEulerWithCoefficients (0 : Derivation K K K) f) n
      ((n : K) * a) := by
    refine ⟨?_, by simp [laurentEulerWithCoefficients_coeff, hf.coeff]⟩
    by_contra! h
    have hne : (laurentEulerWithCoefficients (0 : Derivation K K K) f) ≠ 0 := by
      intro hz
      simp [hz] at h
    rw [← HahnSeries.order_eq_orderTop_of_ne hne, WithTop.coe_lt_coe] at h
    have hz := (hf.earlier h).coeff
    exact HahnSeries.coeff_order_ne_zero hne (by simp [laurentEulerWithCoefficients_coeff, hz])
  rw [scaledLaurentEuler_apply, add_comm n N]
  exact hG.mul he

theorem derivative_twice (hf : LaurentTermAt f n a) (hG : LaurentTermAt G N γ) :
    LaurentTermAt (pathLaurentDerivative G (pathLaurentDerivative G f)) (n + 2 * N)
      (γ ^ 2 * (n : K) * ((n + N : ℤ) : K) * a) := by
  convert (hf.derivative hG).derivative hG using 1 <;> ring

theorem derivative_const (G : K⸨X⸩) (a : K) :
    pathLaurentDerivative G (HahnSeries.single (0 : ℤ) a) = 0 := by
  rw [scaledLaurentEuler_apply]
  suffices laurentEulerWithCoefficients (0 : Derivation K K K)
      (HahnSeries.single (0 : ℤ) a) = 0 by rw [this, mul_zero]
  apply HahnSeries.ext
  funext n
  by_cases h : n = 0 <;> simp [laurentEulerWithCoefficients_coeff, HahnSeries.coeff_single, h]

end LaurentTermAt

end

end SaariVerification
