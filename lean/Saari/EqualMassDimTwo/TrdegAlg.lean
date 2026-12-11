import Saari.EqualMassDimTwo.TrdegSpec
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Equal-Mass (`no_dim_two`): line-potential rigidity (`LinePotentialRigid`)

Proves `linePotentialRigid : LinePotentialRigid κ` for every field `κ ⊇ ℝ`.

Abstract part (a field `E ⊇ κ` with a `κ`-derivation `D` whose constants are `κ`, and `θ` with `D θ = 1`):
* `exists_ratio_mem_of_relation`, `grouped_sum_eq_zero`: independence of `D`-exponentials over a
  `D`-stable intermediate field `K`;
* `quadratic_of_deriv3`: `D³ p = 0` gives `p = a + b θ + c θ²`;
* `recip_mem_adjoin`: the reciprocal distances lie in `κ(θ)`;
* `linear_of_sq_mul_quadratic`: then `r = 1 / (v + u θ)` (the quadratic is a square);
* `linear_coeff_eq_zero`: a constant sum of such simple fractions has no pole (`u = 0`);
* `deriv_eq_zero_of_recip_sum_const`: the combination.

Concrete part: `E = FractionRing κ⟦t⟧`, `D = λ⁻¹ • derivFracPS` with the integrating factor
`λ' = μ λ` (`intFactor`), `θ = ∫ λ` (`primPS`), and `derivFracPS_eq_zero` (constants are `κ`).
-/

open scoped BigOperators IntermediateField
open Polynomial

namespace Saari.EqualMass

namespace DimTwoTrdeg

section Abstract

variable {κ E : Type*} [Field κ] [Field E] [Algebra κ E]

theorem transcendental_of_deriv_ne_zero [CharZero κ] (D : Derivation κ E E) {x : E}
    (hx : D x ≠ 0) : Transcendental κ x := by
  intro halg
  have hint : IsIntegral κ x := halg.isIntegral
  have h1 := D.map_aeval (minpoly κ x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
  have h2 : aeval x (derivative (minpoly κ x)) = 0 :=
    (mul_eq_zero.mp h1.symm).resolve_right hx
  have hd0 : derivative (minpoly κ x) ≠ 0 := fun h => by
    have := Polynomial.derivative_eq_zero.mp h
    have := minpoly.natDegree_pos hint
    omega
  exact absurd (minpoly.degree_le_of_ne_zero κ x hd0 h2)
    (not_le.mpr (Polynomial.degree_derivative_lt (minpoly.ne_zero hint)))

/-- The simple extension `κ(θ)` is stable under a `κ`-derivation with `D θ = 1`. -/
theorem deriv_mem_adjoin (D : Derivation κ E E) {θ : E} (hθ : D θ = 1) :
    ∀ x ∈ κ⟮θ⟯, D x ∈ κ⟮θ⟯ := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx, hθ]; exact one_mem _
  | algebraMap x => rw [D.map_algebraMap]; exact zero_mem _
  | add x y hx hy ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | inv x hx ih =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) ih
  | mul x y hx hy ihx ihy =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

/-- **Independence lemma.** -/
theorem exists_ratio_mem_of_relation {ι : Type*} [DecidableEq ι] (D : Derivation κ E E)
    (hconst : ∀ x, D x = 0 → ∃ k : κ, x = algebraMap κ E k)
    (K : IntermediateField κ E) (hK : ∀ x ∈ K, D x ∈ K) (g l : ι → E) :
    ∀ (n : ℕ) (s : Finset ι) (c : ι → E), s.card = n → (∀ i ∈ s, g i ≠ 0) →
      (∀ i ∈ s, D (g i) = l i * g i) → (∀ i ∈ s, l i ∈ K) → (∀ i ∈ s, c i ∈ K) →
      ∑ i ∈ s, c i * g i = 0 → ∀ j ∈ s, c j ≠ 0 →
      ∃ i ∈ s, i ≠ j ∧ c i ≠ 0 ∧ g i / g j ∈ K := by
  intro n
  induction n with
  | zero =>
    intro s c hs _ _ _ _ _ j hj
    rw [Finset.card_eq_zero.mp hs] at hj
    simp at hj
  | succ n ih =>
    intro s c hs hg hD hl hc hsum j hj hcj
    obtain ⟨i0, hi0, hi0j, hci0⟩ : ∃ i0 ∈ s, i0 ≠ j ∧ c i0 ≠ 0 := by
      by_contra hne
      push Not at hne
      have : ∑ i ∈ s, c i * g i = c j * g j :=
        Finset.sum_eq_single_of_mem j hj fun i hi hij => by rw [hne i hi hij, zero_mul]
      rw [this] at hsum
      exact mul_ne_zero hcj (hg j hj) hsum
    set c' : ι → E := fun i => D (c i / c i0) + c i / c i0 * (l i - l i0) with hc'
    have hc'K : ∀ i ∈ s, c' i ∈ K := fun i hi =>
      add_mem (hK _ (div_mem (hc i hi) (hc i0 hi0)))
        (mul_mem (div_mem (hc i hi) (hc i0 hi0)) (sub_mem (hl i hi) (hl i0 hi0)))
    have hsum' : ∑ i ∈ s, c' i * g i = 0 := by
      have h1 : ∑ i ∈ s, c i / c i0 * g i = 0 := by
        have : ∑ i ∈ s, c i / c i0 * g i = (c i0)⁻¹ * ∑ i ∈ s, c i * g i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, hsum, mul_zero]
      have h2 := congrArg D h1
      rw [map_sum, map_zero] at h2
      have : ∑ i ∈ s, c' i * g i =
          ∑ i ∈ s, D (c i / c i0 * g i) - l i0 * ∑ i ∈ s, c i / c i0 * g i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [D.leibniz, hD i hi]; simp only [smul_eq_mul, hc']; ring
      rw [this, h2, h1]; simp
    have hc'i0 : c' i0 = 0 := by simp [hc', div_self hci0]
    have hsum'' : ∑ i ∈ s.erase i0, c' i * g i = 0 := by
      rw [← Finset.add_sum_erase s _ hi0, hc'i0, zero_mul, zero_add] at hsum'; exact hsum'
    by_cases hcj' : c' j = 0
    · refine ⟨i0, hi0, hi0j, hci0, ?_⟩
      have hw : D (c j / c i0 * g j / g i0) = 0 := by
        have h1 : D (c j / c i0) = -(c j / c i0 * (l j - l i0)) := eq_neg_of_add_eq_zero_left hcj'
        rw [Derivation.leibniz_div, D.leibniz, hD j hj, hD i0 hi0, h1]
        simp only [smul_eq_mul]; ring
      obtain ⟨k, hk⟩ := hconst _ hw
      have hgj := hg j hj
      have hgi := hg i0 hi0
      have hk0 : algebraMap κ E k ≠ 0 := by
        rw [← hk]; exact div_ne_zero (mul_ne_zero (div_ne_zero hcj hci0) hgj) hgi
      have : g i0 / g j = c j / c i0 / algebraMap κ E k := by
        rw [← hk]; field_simp
      rw [this]
      exact div_mem (div_mem (hc j hj) (hc i0 hi0)) (K.algebraMap_mem k)
    · obtain ⟨i, hi, hij, hci, hmem⟩ := ih (s.erase i0) c'
        (by rw [Finset.card_erase_of_mem hi0, hs]; rfl)
        (fun i hi => hg i (Finset.mem_of_mem_erase hi))
        (fun i hi => hD i (Finset.mem_of_mem_erase hi))
        (fun i hi => hl i (Finset.mem_of_mem_erase hi))
        (fun i hi => hc'K i (Finset.mem_of_mem_erase hi)) hsum'' j
        (Finset.mem_erase.mpr ⟨hi0j.symm, hj⟩) hcj'
      refine ⟨i, Finset.mem_of_mem_erase hi, hij, fun h0 => hci ?_, hmem⟩
      simp [hc', h0]

open Classical in
/-- Grouped form of the independence lemma. -/
theorem grouped_sum_eq_zero {ι : Type*} [DecidableEq ι] (D : Derivation κ E E)
    (hconst : ∀ x, D x = 0 → ∃ k : κ, x = algebraMap κ E k)
    (K : IntermediateField κ E) (hK : ∀ x ∈ K, D x ∈ K) (g l c : ι → E) (s : Finset ι)
    (hg : ∀ i ∈ s, g i ≠ 0) (hD : ∀ i ∈ s, D (g i) = l i * g i) (hl : ∀ i ∈ s, l i ∈ K)
    (hc : ∀ i ∈ s, c i ∈ K) (hsum : ∑ i ∈ s, c i * g i = 0) {j : ι} (hj : j ∈ s) :
    ∑ i ∈ s, (if g i / g j ∈ K then c i * (g i / g j) else 0) = 0 := by
  by_contra hne
  set h : E := ∑ i ∈ s, (if g i / g j ∈ K then c i * (g i / g j) else 0) with hh
  have hgj := hg j hj
  have hjj : g j / g j ∈ K := by rw [div_self hgj]; exact one_mem _
  have hhK : h ∈ K := sum_mem fun i hi => by
    split_ifs with hi'
    · exact mul_mem (hc i hi) hi'
    · exact zero_mem _
  set c' : ι → E := fun i => if i = j then h else if g i / g j ∈ K then 0 else c i with hc'
  have hsum' : ∑ i ∈ s, c' i * g i = 0 := by
    have h1 : ∑ i ∈ s, c' i * g i =
        h * g j + ∑ i ∈ s, (if g i / g j ∈ K then 0 else c i * g i) := by
      rw [← Finset.add_sum_erase s _ hj, ← Finset.add_sum_erase s (fun i => ite _ _ _) hj]
      simp only [hc', hjj, ↓reduceIte, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
      split_ifs <;> simp
    have h2 : h * g j = ∑ i ∈ s, (if g i / g j ∈ K then c i * g i else 0) := by
      rw [hh, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · field_simp
      · simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hsum
    split_ifs <;> simp
  obtain ⟨i, hi, hij, hci, hmem⟩ := exists_ratio_mem_of_relation D hconst K hK g l s.card s c' rfl
    hg hD hl (fun i hi => by
      simp only [hc']
      split_ifs
      exacts [hhK, zero_mem _, hc i hi]) hsum' j hj (by simpa [hc'] using hne)
  simp [hc', hij, hmem] at hci

/-- `D (D (D p)) = 0` forces `p` to be a quadratic polynomial in `θ` over the constants. -/
theorem quadratic_of_deriv3 [CharZero κ] (D : Derivation κ E E)
    (hconst : ∀ x, D x = 0 → ∃ k : κ, x = algebraMap κ E k) {θ : E} (hθ : D θ = 1) {p : E}
    (h : D (D (D p)) = 0) :
    ∃ a b c : κ, p = algebraMap κ E a + algebraMap κ E b * θ + algebraMap κ E c * θ ^ 2 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap κ E).injective
  obtain ⟨k2, h2⟩ := hconst _ h
  have h1' : D (D p - algebraMap κ E k2 * θ) = 0 := by
    rw [map_sub, D.leibniz, hθ, D.map_algebraMap, h2]; simp
  obtain ⟨k1, h1⟩ := hconst _ h1'
  have hDp : D p = algebraMap κ E k1 + algebraMap κ E k2 * θ := by rw [← h1]; ring
  have h0' : D (p - algebraMap κ E k1 * θ - algebraMap κ E (k2 / 2) * θ ^ 2) = 0 := by
    rw [map_sub, map_sub, D.leibniz, D.leibniz, D.leibniz_pow, hθ, D.map_algebraMap,
      D.map_algebraMap, hDp, map_div₀]
    simp only [smul_eq_mul, map_ofNat, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
    ring
  obtain ⟨k0, h0⟩ := hconst _ h0'
  exact ⟨k0, k1, k2 / 2, by rw [← h0]; ring⟩

/-- A rational function of a transcendental `θ` whose square is the inverse of a quadratic
polynomial in `θ` is the inverse of a linear polynomial. -/
theorem linear_of_sq_mul_quadratic {θ : E} (hθt : Transcendental κ θ) {r : E} (hr : r ∈ κ⟮θ⟯)
    {a b c : κ}
    (h : r ^ 2 * (algebraMap κ E a + algebraMap κ E b * θ + algebraMap κ E c * θ ^ 2) = 1) :
    ∃ u v : κ, r * (algebraMap κ E v + algebraMap κ E u * θ) = 1 ∧ b = 2 * u * v ∧ c = u ^ 2 := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff κ r).mp hr
  have hinj := transcendental_iff_injective.mp hθt
  have hQ : aeval θ (C a + C b * X + C c * X ^ 2) =
      algebraMap κ E a + algebraMap κ E b * θ + algebraMap κ E c * θ ^ 2 := by simp
  rw [← hQ] at h
  have hq0 : aeval θ q ≠ 0 := by intro h0; rw [h0, div_zero] at h; simp at h
  have hp0 : p ≠ 0 := by rintro rfl; simp at h
  have hpq : p ^ 2 * (C a + C b * X + C c * X ^ 2) = q ^ 2 := by
    apply hinj
    rw [div_pow, div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero 2 hq0)] at h
    simpa only [map_mul, map_pow] using h
  obtain ⟨s, rfl⟩ : p ∣ q := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).mp ⟨_, hpq.symm⟩
  have hQs : C a + C b * X + C c * X ^ 2 = s ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0); rw [hpq]; ring
  have hdeg : s.natDegree ≤ 1 := by
    have h1 : (C a + C b * X + C c * X ^ 2).natDegree ≤ 2 := by compute_degree
    rw [hQs, natDegree_pow] at h1; omega
  have hs := eq_X_add_C_of_natDegree_le_one hdeg
  generalize s.coeff 1 = u at hs
  generalize s.coeff 0 = v at hs
  subst hs
  have hsq : (C u * X + C v) ^ 2 = C (v ^ 2) + C (2 * u * v) * X + C (u ^ 2) * X ^ 2 := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [hsq] at hQs
  refine ⟨u, v, ?_, ?_, ?_⟩
  · have hs0 : algebraMap κ E v + algebraMap κ E u * θ ≠ 0 := by
      intro h0; apply hq0; rw [map_mul]; simp [add_comm, h0]
    have hp0' : aeval θ p ≠ 0 := fun h0 => hq0 (by rw [map_mul, h0, zero_mul])
    have hsθ : aeval θ (C u * X + C v) = algebraMap κ E v + algebraMap κ E u * θ := by
      simp [add_comm]
    rw [map_mul, hsθ, div_mul_eq_mul_div, div_eq_one_iff_eq (mul_ne_zero hp0' hs0)]
  · have := congrArg (fun f => f.coeff 1) hQs
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at this
    simpa using this
  · have := congrArg (fun f => f.coeff 2) hQs
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at this
    simpa using this

open Classical in
/-- A constant sum of inverses of linear polynomials in a transcendental `θ` with a positivity
condition on the constant terms has no genuine pole. -/
theorem linear_coeff_eq_zero {ι : Type*} [Fintype ι] {θ : E} (hθt : Transcendental κ θ)
    (r : ι → E) (u v : ι → κ) (c0 : κ)
    (h1 : ∀ e, r e * (algebraMap κ E (v e) + algebraMap κ E (u e) * θ) = 1)
    (hv : ∀ e, v e ≠ 0) (hsum : ∑ e, r e = algebraMap κ E c0)
    (hpos : ∀ S : Finset ι, S.Nonempty → ∑ e ∈ S, (v e)⁻¹ ≠ 0) : ∀ e, u e = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨e0, he0⟩ := hne
  have hinj := transcendental_iff_injective.mp hθt
  set x0 : κ := -v e0 / u e0 with hx0
  have hx00 : x0 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hv e0)) he0
  set S : Finset ι := Finset.univ.filter fun e => v e + u e * x0 = 0 with hS
  set T : Finset ι := Finset.univ.filter fun e => ¬ (v e + u e * x0 = 0) with hT
  set L : ι → κ[X] := fun e => C (v e) + C (u e) * X with hL
  have hLθ : ∀ e, aeval θ (L e) = algebraMap κ E (v e) + algebraMap κ E (u e) * θ := fun e => by
    simp [hL]
  set N : ι → κ[X] := fun e => ∏ e' ∈ T.erase e, L e' with hN
  have hTr : ∀ e ∈ T, r e * aeval θ (∏ e' ∈ T, L e') = aeval θ (N e) := fun e he => by
    rw [← Finset.mul_prod_erase T L he, map_mul, ← mul_assoc, hLθ, h1 e, one_mul]
  have hSr : ∀ e ∈ S, r e * (θ - algebraMap κ E x0) = algebraMap κ E (-x0 * (v e)⁻¹) := by
    intro e he
    have he' : v e + u e * x0 = 0 := (Finset.mem_filter.mp he).2
    have hv' : v e = -(u e * x0) := eq_neg_of_add_eq_zero_left he'
    have hue : u e ≠ 0 := by rintro h0; rw [h0, zero_mul, add_zero] at he'; exact hv e he'
    have h2 : -x0 * (v e)⁻¹ = (u e)⁻¹ := by rw [hv']; field_simp
    have h3 := h1 e
    rw [hv', map_neg, map_mul] at h3
    have hu' : algebraMap κ E (u e) ≠ 0 := by simpa using hue
    rw [h2, map_inv₀]
    apply eq_inv_of_mul_eq_one_left
    rw [← h3]; ring
  have hkey : aeval θ (C (-x0 * ∑ e ∈ S, (v e)⁻¹) * ∏ e' ∈ T, L e' + (X - C x0) * ∑ e ∈ T, N e)
      = aeval θ (C c0 * (X - C x0) * ∏ e' ∈ T, L e') := by
    have hA : algebraMap κ E (-x0 * ∑ e ∈ S, (v e)⁻¹) = (∑ e ∈ S, r e) * (θ - algebraMap κ E x0) := by
      rw [Finset.mul_sum, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e he => (hSr e he).symm
    have hB : aeval θ (∑ e ∈ T, N e) = (∑ e ∈ T, r e) * aeval θ (∏ e' ∈ T, L e') := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e he => (hTr e he).symm
    have hC : algebraMap κ E c0 = ∑ e ∈ S, r e + ∑ e ∈ T, r e := by
      rw [← hsum, hS, hT, Finset.sum_filter_add_sum_filter_not]
    simp only [map_add, map_mul, map_sub, aeval_X, aeval_C]
    rw [← map_mul (algebraMap κ E), hA, hB, hC]
    ring
  have hpoly := congrArg (eval x0) (hinj hkey)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, sub_self, zero_mul, mul_zero,
    add_zero, eval_prod] at hpoly
  have hSne : S.Nonempty := ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hx0]; field_simp; ring⟩⟩
  rcases mul_eq_zero.mp hpoly with h | h
  · exact hpos S hSne ((mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hx00))
  · obtain ⟨e, he, h0⟩ := Finset.prod_eq_zero_iff.mp h
    exact (Finset.mem_filter.mp he).2 (by simpa [hL] using h0)

open Classical in
/-- If the `r e` are `D`-exponentials over `κ(θ)` (via `r² p = 1`, `p ∈ κ(θ)`) with constant sum and
no vanishing sub-sum, then every `r e` lies in `κ(θ)`. -/
theorem recip_mem_adjoin {ι : Type*} [Fintype ι] [CharZero κ] (D : Derivation κ E E)
    (hconst : ∀ x, D x = 0 → ∃ k : κ, x = algebraMap κ E k) {θ : E} (hθ : D θ = 1)
    (p r : ι → E) (c0 : κ) (hp : ∀ e, p e ∈ κ⟮θ⟯) (hr : ∀ e, r e ^ 2 * p e = 1)
    (hsum : ∑ e, r e = algebraMap κ E c0)
    (hpos : ∀ S : Finset ι, S.Nonempty → ∑ e ∈ S, r e ≠ 0) : ∀ e, r e ∈ κ⟮θ⟯ := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap κ E).injective
  intro e0
  by_contra he0
  have hr0 : ∀ e, r e ≠ 0 := fun e h0 => by simpa [h0] using hr e
  have hp0 : ∀ e, p e ≠ 0 := fun e h0 => by simpa [h0] using hr e
  have hK := deriv_mem_adjoin D hθ
  have hgr := grouped_sum_eq_zero D hconst κ⟮θ⟯ hK (fun o : Option ι => o.elim 1 r)
    (fun o => o.elim 0 fun e => -D (p e) / (2 * p e))
    (fun o => o.elim (-algebraMap κ E c0) fun _ => 1) Finset.univ
    (by rintro (_ | e) _ <;> simp [hr0])
    (by
      rintro (_ | e) _
      · simp
      · have h := congrArg D (hr e)
        rw [D.leibniz, D.leibniz_pow, D.map_one_eq_zero] at h
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Option.elim_some, Nat.add_one_sub_one,
          pow_one] at h ⊢
        have h2 := hr0 e
        have h3 := hp0 e
        have h' : r e * D (p e) + 2 * p e * D (r e) = 0 :=
          (mul_eq_zero.mp (show r e * (r e * D (p e) + 2 * p e * D (r e)) = 0 by
            linear_combination h)).resolve_left h2
        field_simp
        linear_combination h')
    (by
      rintro (_ | e) _
      · exact zero_mem _
      · exact div_mem (neg_mem (hK _ (hp e))) (mul_mem (by exact_mod_cast natCast_mem κ⟮θ⟯ 2) (hp e)))
    (by
      rintro (_ | e) _
      · exact neg_mem (algebraMap_mem _ _)
      · exact one_mem _)
    (by simp [Fintype.sum_option, hsum]) (j := some e0) (Finset.mem_univ _)
  rw [Fintype.sum_option] at hgr
  have hnone : ¬ ((1 : E) / r e0 ∈ κ⟮θ⟯) := fun h => he0 (by simpa using inv_mem h)
  simp only [Option.elim_none, Option.elim_some, hnone, ↓reduceIte, zero_add, one_mul] at hgr
  rw [← Finset.sum_filter, ← Finset.sum_div, div_eq_zero_iff, or_iff_left (hr0 e0)] at hgr
  exact hpos _ ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [div_self (hr0 e0)]; exact one_mem _⟩⟩ hgr

/-- **Abstract line-potential rigidity** in a differential field with constants `κ`. -/
theorem deriv_eq_zero_of_recip_sum_const {ι : Type*} [Fintype ι] [CharZero κ]
    (D : Derivation κ E E) (hconst : ∀ x, D x = 0 → ∃ k : κ, x = algebraMap κ E k) {θ : E}
    (hθ : D θ = 1) (p r : ι → E) (c0 : κ) (h3 : ∀ e, D (D (D (p e))) = 0)
    (hr : ∀ e, r e ^ 2 * p e = 1) (hsum : ∑ e, r e = algebraMap κ E c0)
    (hpos1 : ∀ S : Finset ι, S.Nonempty → ∑ e ∈ S, r e ≠ 0)
    (hpos2 : ∀ u v : ι → κ, (∀ e, r e * (algebraMap κ E (v e) + algebraMap κ E (u e) * θ) = 1) →
      (∀ e, v e ≠ 0) ∧ ∀ S : Finset ι, S.Nonempty → ∑ e ∈ S, (v e)⁻¹ ≠ 0) :
    ∀ e, D (p e) = 0 := by
  have hθt : Transcendental κ θ := transcendental_of_deriv_ne_zero D (by rw [hθ]; exact one_ne_zero)
  choose a b c hp using fun e => quadratic_of_deriv3 D hconst hθ (h3 e)
  have hθK : θ ∈ κ⟮θ⟯ := IntermediateField.mem_adjoin_simple_self κ θ
  have hpK : ∀ e, p e ∈ κ⟮θ⟯ := fun e => by
    rw [hp e]
    exact add_mem (add_mem (algebraMap_mem _ _) (mul_mem (algebraMap_mem _ _) hθK))
      (mul_mem (algebraMap_mem _ _) (pow_mem hθK 2))
  have hrK := recip_mem_adjoin D hconst hθ p r c0 hpK hr hsum hpos1
  choose u v huv hb hc using fun e =>
    linear_of_sq_mul_quadratic hθt (hrK e) (by rw [← hp e]; exact hr e)
  obtain ⟨hv, hS⟩ := hpos2 u v huv
  have hu := linear_coeff_eq_zero hθt r u v c0 huv hv hsum hS
  intro e
  rw [hp e, hb e, hc e, hu e]
  simp

end Abstract

section Concrete

variable {κ : Type} [Field κ]

/-- Coefficients of the integrating factor `λ' = μ λ`, `λ(0) = 1`. -/
private noncomputable def lamCoeff (μ : PowerSeries κ) : ℕ → κ
  | 0 => 1
  | n + 1 => ((n + 1 : ℕ) : κ)⁻¹ *
      ∑ i : Fin (n + 1), PowerSeries.coeff i μ * lamCoeff μ (n - i)
decreasing_by omega

/-- The integrating factor `λ = exp ∫ μ`. -/
noncomputable def intFactor (μ : PowerSeries κ) : PowerSeries κ := PowerSeries.mk (lamCoeff μ)

theorem constantCoeff_intFactor (μ : PowerSeries κ) :
    PowerSeries.constantCoeff (intFactor μ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, intFactor, PowerSeries.coeff_mk, lamCoeff]

theorem derivPS_intFactor [CharZero κ] (μ : PowerSeries κ) :
    derivPS (intFactor μ) = μ * intFactor μ := by
  ext n
  have hn : ((n + 1 : ℕ) : κ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  rw [coeff_derivPS, intFactor, PowerSeries.coeff_mk, lamCoeff, mul_inv_cancel_left₀ hn,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i μ * PowerSeries.coeff j (PowerSeries.mk (lamCoeff μ))) n,
    Fin.sum_univ_eq_sum_range (fun i => PowerSeries.coeff i μ * lamCoeff μ (n - i)) (n + 1)]
  simp only [PowerSeries.coeff_mk]

/-- Formal primitive vanishing at `0`. -/
noncomputable def primPS (f : PowerSeries κ) : PowerSeries κ :=
  PowerSeries.mk fun n => if n = 0 then 0 else ((n : ℕ) : κ)⁻¹ * PowerSeries.coeff (n - 1) f

theorem constantCoeff_primPS (f : PowerSeries κ) : PowerSeries.constantCoeff (primPS f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, primPS, PowerSeries.coeff_mk]
  simp

theorem derivPS_primPS [CharZero κ] (f : PowerSeries κ) : derivPS (primPS f) = f := by
  ext n
  have hn : ((n + 1 : ℕ) : κ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  rw [coeff_derivPS, primPS, PowerSeries.coeff_mk]
  simp only [n.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [mul_inv_cancel_left₀ hn]

local notation "𝔼" => FractionRing (PowerSeries κ)

/-- The constants of `derivFracPS` on `Frac κ⟦t⟧` are exactly `κ` (characteristic `0`). -/
theorem derivFracPS_eq_zero [CharZero κ] (x : 𝔼) (hx : derivFracPS x = 0) :
    ∃ k : κ, x = algebraMap κ 𝔼 k := by
  obtain ⟨g, h, hh, rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries κ) x
  have hh0 : h ≠ 0 := nonZeroDivisors.ne_zero hh
  obtain ⟨w', hw'⟩ : ∃ w', PowerSeries.divXPowOrder h * w' = 1 :=
    ⟨_, PowerSeries.Inv_divided_by_X_pow_order_rightInv hh0⟩
  have hι : Function.Injective (algebraMap (PowerSeries κ) 𝔼) := IsFractionRing.injective _ _
  generalize hn : h.order.toNat = n at *
  have hh' : algebraMap (PowerSeries κ) 𝔼 h ≠ 0 := fun h0 => hh0 (hι (by rw [h0, map_zero]))
  have hX : (PowerSeries.X : PowerSeries κ) ^ n ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hxf : algebraMap (PowerSeries κ) 𝔼 g / algebraMap (PowerSeries κ) 𝔼 h *
      algebraMap (PowerSeries κ) 𝔼 (PowerSeries.X ^ n) = algebraMap (PowerSeries κ) 𝔼 (g * w') := by
    rw [div_mul_eq_mul_div, div_eq_iff hh', ← map_mul, ← map_mul]
    congr 1
    calc g * PowerSeries.X ^ n = g * (PowerSeries.X ^ n * (PowerSeries.divXPowOrder h * w')) := by
          rw [hw', mul_one]
      _ = g * w' * (PowerSeries.X ^ n * PowerSeries.divXPowOrder h) := by ring
      _ = g * w' * h := by rw [← hn, PowerSeries.X_pow_order_mul_divXPowOrder]
  generalize g * w' = f at hxf
  have h1 := congrArg derivFracPS hxf
  rw [Derivation.leibniz, hx, smul_zero, add_zero, fractionRingDerivation_algebraMap,
    fractionRingDerivation_algebraMap, smul_eq_mul] at h1
  have h3 : derivPS ((PowerSeries.X : PowerSeries κ) ^ n) * PowerSeries.X =
      PowerSeries.C (n : κ) * PowerSeries.X ^ n := by
    rw [Derivation.leibniz_pow, derivPS_X]
    rcases n with _ | n
    · simp
    · simp [pow_succ]; ring
  have h2 : algebraMap (PowerSeries κ) 𝔼 (f * (PowerSeries.C (n : κ) * PowerSeries.X ^ n)) =
      algebraMap (PowerSeries κ) 𝔼 (derivPS f * PowerSeries.X * PowerSeries.X ^ n) := by
    rw [← h3]
    simp only [map_mul]
    rw [← hxf, ← h1]; ring
  have h4 : PowerSeries.C (n : κ) * f = derivPS f * PowerSeries.X :=
    mul_right_cancel₀ hX (by rw [← hι h2]; ring)
  have hf : ∀ k, k ≠ n → PowerSeries.coeff k f = 0 := by
    intro k hk
    have h5 := congrArg (PowerSeries.coeff k) h4
    rw [PowerSeries.coeff_C_mul] at h5
    rcases k with _ | k
    · rw [PowerSeries.coeff_zero_mul_X] at h5
      exact (mul_eq_zero.mp h5).resolve_left (Nat.cast_ne_zero.mpr (Ne.symm hk))
    · rw [PowerSeries.coeff_succ_mul_X, coeff_derivPS] at h5
      have h6 : ((n : κ) - ((k + 1 : ℕ) : κ)) * PowerSeries.coeff (k + 1) f = 0 := by
        rw [sub_mul, h5, sub_self]
      refine (mul_eq_zero.mp h6).resolve_left fun h0 => hk ?_
      exact (Nat.cast_injective (sub_eq_zero.mp h0)).symm
  have hfe : f = PowerSeries.C (PowerSeries.coeff n f) * PowerSeries.X ^ n := by
    ext k
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs with hk
    · rw [hk, mul_one]
    · rw [hf k hk, mul_zero]
  refine ⟨PowerSeries.coeff n f, mul_right_cancel₀ (b := algebraMap (PowerSeries κ) 𝔼 (PowerSeries.X ^ n))
    (fun h0 => hX (hι (by rw [h0, map_zero]))) ?_⟩
  rw [hxf, IsScalarTower.algebraMap_apply κ (PowerSeries κ) 𝔼, ← map_mul]
  exact congrArg _ hfe

end Concrete

/-- **Line-potential rigidity** (`LinePotentialRigid`), for every field `κ ⊇ ℝ`. -/
theorem linePotentialRigid (κ : Type) [Field κ] [Algebra ℝ κ] : LinePotentialRigid κ := by
  intro P β γ r μ c0 hP hβ hγ hr hρ hsum
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap ℝ κ).injective
  choose ρ hρ0 hρ using hρ
  have hρsum : ∀ S : Finset (Fin 6), S.Nonempty → ∑ e ∈ S, algebraMap ℝ κ (ρ e) ≠ 0 :=
    fun S hS h0 => by
      rw [← map_sum, map_eq_zero] at h0
      exact (Finset.sum_pos (fun e _ => hρ0 e) hS).ne' h0
  let ι : PowerSeries κ →+* FractionRing (PowerSeries κ) :=
    algebraMap (PowerSeries κ) (FractionRing (PowerSeries κ))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hκ : ∀ k : κ, algebraMap κ (FractionRing (PowerSeries κ)) k = ι (PowerSeries.C k) :=
    fun k => IsScalarTower.algebraMap_apply κ (PowerSeries κ) _ k
  set lam := intFactor μ with hlam_def
  set θ := primPS lam with hθ_def
  have hlam : ι lam ≠ 0 := by
    intro h0
    have h1 := constantCoeff_intFactor μ
    rw [← hlam_def, hι (h0.trans (map_zero ι).symm)] at h1
    simp at h1
  let D : Derivation κ (FractionRing (PowerSeries κ)) (FractionRing (PowerSeries κ)) :=
    (ι lam)⁻¹ • derivFracPS
  have hD : ∀ x, D x = (ι lam)⁻¹ * derivFracPS x := fun x => rfl
  have hDι : ∀ f, D (ι f) = ι (derivPS f) / ι lam := fun f => by
    rw [hD, fractionRingDerivation_algebraMap, inv_mul_eq_div]
  have hconst : ∀ x, D x = 0 → ∃ k : κ, x = algebraMap κ (FractionRing (PowerSeries κ)) k :=
    fun x hx => derivFracPS_eq_zero x (by
      rw [hD] at hx; exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hlam))
  have hθ : D (ι θ) = 1 := by rw [hDι, derivPS_primPS, div_self hlam]
  have h1 : ∀ e, D (ι (P e)) = ι (β e) / ι lam := fun e => by rw [hDι, hP]
  have h2 : ∀ e, D (D (ι (P e))) = ι (γ e + γ e) / ι (lam ^ 2) := fun e => by
    rw [h1, hD, Derivation.leibniz_div, fractionRingDerivation_algebraMap,
      fractionRingDerivation_algebraMap, hβ, derivPS_intFactor]
    simp only [smul_eq_mul, map_add, map_mul, map_pow, map_ofNat]
    field_simp
    ring
  have h3 : ∀ e, D (D (D (ι (P e)))) = 0 := fun e => by
    rw [h2, hD, Derivation.leibniz_div, fractionRingDerivation_algebraMap,
      fractionRingDerivation_algebraMap, map_add, hγ, Derivation.leibniz_pow, derivPS_intFactor]
    simp only [smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_pow, map_ofNat,
      Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    field_simp
    ring
  have key := deriv_eq_zero_of_recip_sum_const D hconst hθ (fun e => ι (P e)) (fun e => ι (r e)) c0
    h3 (fun e => by rw [← map_pow, ← map_mul, hr, map_one]) (by rw [← map_sum, hsum, hκ])
    (fun S hS h0 => by
      rw [← map_sum] at h0
      have h4 := congrArg PowerSeries.constantCoeff (hι (h0.trans (map_zero ι).symm))
      rw [map_sum, map_zero] at h4
      simp only [hρ] at h4
      exact hρsum S hS h4)
    (fun u v huv => by
      have hv1 : ∀ e, algebraMap ℝ κ (ρ e) * v e = 1 := fun e => by
        have h := huv e
        rw [hκ, hκ, ← map_mul, ← map_add, ← map_mul] at h
        have h4 := congrArg PowerSeries.constantCoeff (hι (h.trans (map_one ι).symm))
        simpa [hρ, hθ_def, constantCoeff_primPS] using h4
      refine ⟨fun e h0 => by simpa [h0] using hv1 e, fun S hS => ?_⟩
      simp only [fun e => inv_eq_of_mul_eq_one_left (hv1 e)]
      exact hρsum S hS)
  intro e
  have hβ0 : ι (β e) = 0 := by
    have h4 := key e
    simp only [h1] at h4
    exact (div_eq_zero_iff.mp h4).resolve_right hlam
  have hγ0 : ι (γ e + γ e) = 0 := by
    have h4 := h2 e
    simp only [key e, map_zero] at h4
    exact (div_eq_zero_iff.mp h4.symm).resolve_right (by rw [map_pow]; exact pow_ne_zero 2 hlam)
  refine ⟨by rw [hι (hβ0.trans (map_zero ι).symm), map_zero], ?_⟩
  have h5 := congrArg PowerSeries.constantCoeff (hι (hγ0.trans (map_zero ι).symm))
  rw [map_add, map_zero] at h5
  exact add_self_eq_zero.mp h5

end DimTwoTrdeg

end Saari.EqualMass
