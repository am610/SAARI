import Saari.EqualMassDimTwo.TangentInertial
import Saari.EqualMassDimTwo.TangentInfinite

/-!
# Equal-Mass (`no_dim_two`): the block count of TeX Section 4.11 (`0 sorry`)

The count `5 ≤ b₊ + b₋` (hypothesis `h5` of `no_complementary_pole`) and the curve hypotheses
`hmin`, `hcurve` of `no_complementary_pole_infinite` are consequences of
"the projective signed-distance image of the divisor is a curve". This is NOT a property of an
arbitrary `DivisorialPlace` (a place may be centred at a point of the distance closure), so it is
recorded as the predicate `HasDistanceCurve`: in a chart of the projective coordinates
`[1 : d₀ : … : d₅]` (`d_e = (r e)⁻¹`) whose coordinates are all regular at the place, the element
`τ` of `P.T` (whose residue is transcendental) is a polynomial in the chart coordinates.

* `five_le_blocks`: `h5` for a `TangentInertialModel` of a flow box at such a place;
* `exists_tangentInertialModel_count`, `exists_flowBox_masks_count`: all of `hU`, `hzero`, `hP`,
  `hM`, `h5` of `no_complementary_pole` for the real model (finite shape);
* `infinite_curve`, `infinite_hyps`: `hmin`, `hcurve` (and `hr0`, `hU`, `hI`, `hgram`) of
  `no_complementary_pole_infinite` at an infinite-shape place.

Places with `HasDistanceCurve` are produced in `Saari.EqualMassDimTwo.TangentCountPlace`.
-/

namespace Saari.EqualMass
namespace DimTwoCount

open Finset DimTwoTangent DimTwoGraphs DimTwoDivisor

universe u v

section Generic

variable {K : Type v} {L : Type u} {F : Type*} [Field K] [Field L] [Field F] [Algebra K L]
  [Algebra K F] {X : Derivation K L L}

/-- `z`-order of the flow box = valuation of the place. -/
def OrderClause (P : DivisorialPlace K L) (FB : TangentFlowBox K F X) : Prop :=
  ∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
    (FB.emb (algebraMap P.O L f)).orderTop = ((k : ℤ) : WithTop ℤ)

theorem OrderClause.reg {P : DivisorialPlace K L} {FB : TangentFlowBox K F X}
    (h : OrderClause P FB) (f : P.O) : 0 ≤ (FB.emb (algebraMap P.O L f)).orderTop := by
  by_cases hf : f = 0
  · rw [hf, map_zero, map_zero, HahnSeries.orderTop_zero]; exact le_top
  · obtain ⟨k, -, hk⟩ := h f hf
    rw [hk]
    exact_mod_cast Int.natCast_nonneg k

theorem OrderClause.unit_coeff {P : DivisorialPlace K L} {FB : TangentFlowBox K F X}
    (h : OrderClause P FB) {w : P.O} (hw : IsUnit w) :
    (FB.emb (algebraMap P.O L w)).coeff 0 ≠ 0 := by
  obtain ⟨k, hk1, hk⟩ := h w hw.ne_zero
  have h0 : IsDiscreteValuationRing.addVal P.O w = 0 := by
    obtain ⟨u, rfl⟩ := hw
    exact IsDiscreteValuationRing.addVal_eq_zero_of_unit u
  have hk0 : k = 0 := by
    rw [h0] at hk1
    exact_mod_cast hk1.symm
  subst hk0
  exact HahnSeries.coeff_orderTop_ne (by rw [hk]; rfl)

/-- the leading coefficient of an element of `P.T` is not a constant. -/
theorem OrderClause.coeff_T_not_const {P : DivisorialPlace K L} {FB : TangentFlowBox K F X}
    (h : OrderClause P FB) {τ : L} (hτ : τ ∈ P.T) (c : K) :
    (FB.emb τ).coeff 0 ≠ algebraMap K F c := by
  have htr : Transcendental K τ :=
    P.hbasis.1.transcendental ⟨τ, Set.mem_insert_of_mem _ hτ⟩
  have hne : τ - algebraMap K L c ≠ 0 := fun h0 =>
    htr (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap c)
  have hmem : τ - algebraMap K L c ∈ IntermediateField.adjoin K P.T :=
    sub_mem (IntermediateField.subset_adjoin K P.T hτ) (IntermediateField.algebraMap_mem _ c)
  obtain ⟨w, hw, hwe⟩ := P.hT_units _ hmem hne
  have h1 := h.unit_coeff hw
  rw [hwe, map_sub, FB.emb_const, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same] at h1
  exact fun h2 => h1 (sub_eq_zero.mpr h2)

/-- polynomials in regular elements with constant leading coefficients have the same property. -/
theorem adjoin_const (FB : TangentFlowBox K F X) (S : Set L)
    (hS : ∀ s ∈ S, 0 ≤ (FB.emb s).orderTop ∧ ∃ c : K, (FB.emb s).coeff 0 = algebraMap K F c)
    {x : L} (hx : x ∈ Algebra.adjoin K S) :
    0 ≤ (FB.emb x).orderTop ∧ ∃ c : K, (FB.emb x).coeff 0 = algebraMap K F c := by
  induction hx using Algebra.adjoin_induction with
  | mem s hs => exact hS s hs
  | algebraMap r =>
    rw [FB.emb_const]
    exact ⟨orderTop_C_nonneg _, r, by rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]⟩
  | add a b _ _ ha hb =>
    obtain ⟨ha1, ca, ha2⟩ := ha
    obtain ⟨hb1, cb, hb2⟩ := hb
    rw [map_add]
    exact ⟨orderTop_add_nonneg ha1 hb1, ca + cb, by rw [HahnSeries.coeff_add, ha2, hb2, map_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨ha1, ca, ha2⟩ := ha
    obtain ⟨hb1, cb, hb2⟩ := hb
    rw [map_mul]
    exact ⟨orderTop_mul_nonneg ha1 hb1, ca * cb,
      by rw [coeff_zero_mul_of_reg ha1 hb1, ha2, hb2, map_mul]⟩

end Generic

section TwoValues

variable {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F]

/-- a centred family with at most two values is a multiple of a constant family. -/
theorem exists_scalar_of_two_values [DecidableEq F] (P : Fin 4 → F)
    (hcard : (univ.image P).card ≤ 2) (hs : ∑ i, P i = 0) :
    ∃ (α : F) (u : Fin 4 → K), ∀ i, P i = α * algebraMap K F (u i) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  by_cases hall : ∀ i, P i = P 0
  · have h0 : P 0 = 0 := by
      rw [Fin.sum_univ_four, hall 1, hall 2, hall 3] at hs
      have h4 : (4 : F) * P 0 = 0 := by linear_combination hs
      exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
    exact ⟨0, fun _ => 0, fun i => by rw [hall i, h0, zero_mul]⟩
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    set a := P 0 with ha
    set b := P j with hb
    have hval : ∀ i, P i = a ∨ P i = b := by
      intro i
      by_contra hcon
      push Not at hcon
      have hsub : ({a, b, P i} : Finset F) ⊆ univ.image P := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_image_of_mem P (mem_univ 0)
        · exact mem_image_of_mem P (mem_univ j)
        · exact mem_image_of_mem P (mem_univ i)
      have h3 : ({a, b, P i} : Finset F).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp only [mem_singleton]; exact fun h => hcon.2 h.symm
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => hj h.symm, fun h => hcon.1 h.symm⟩
      have := card_le_card hsub
      omega
    let S : Fin 4 → F := fun i => if P i = a then 1 else 0
    have hP : ∀ i, P i = b + (a - b) * S i := by
      intro i
      simp only [S]
      rcases hval i with h | h
      · rw [ite_eq_left h, h]; ring
      · rw [ite_eq_right (by rw [h]; exact hj), h]; ring
    have hsum : 4 * b + (a - b) * ∑ i, S i = 0 := by
      rw [← hs, Fin.sum_univ_four, Fin.sum_univ_four, hP 0, hP 1, hP 2, hP 3]
      ring
    refine ⟨a - b, fun i => (if P i = a then 1 else 0) - (∑ k, if P k = a then (1 : K) else 0) / 4,
      fun i => ?_⟩
    have hmap : algebraMap K F ((if P i = a then 1 else 0) -
        (∑ k, if P k = a then (1 : K) else 0) / 4) = S i - (∑ k, S k) / 4 := by
      simp only [S, map_sub, map_div₀, map_sum, apply_ite (algebraMap K F), map_one, map_zero,
        map_ofNat]
    rw [hmap]
    linear_combination hP i + (1 / 4 : F) * hsum

/-- two-valued centred families with unit inertia have constant squared distances. -/
theorem prod_const_of_two_values [DecidableEq F] (P Q : Fin 4 → F)
    (hP : (univ.image P).card ≤ 2) (hQ : (univ.image Q).card ≤ 2)
    (hsP : ∑ i, P i = 0) (hsQ : ∑ i, Q i = 0) (hI : ∑ i, P i * Q i = 1) (i j : Fin 4) :
    ∃ c : K, (P j - P i) * (Q j - Q i) = algebraMap K F c := by
  obtain ⟨α, u, hu⟩ := exists_scalar_of_two_values (K := K) P hP hsP
  obtain ⟨β, w, hw⟩ := exists_scalar_of_two_values (K := K) Q hQ hsQ
  have h1 : α * β * algebraMap K F (∑ k, u k * w k) = 1 := by
    rw [← hI, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hu k, hw k, map_mul]; ring
  have hq : (∑ k, u k * w k) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at h1
    exact zero_ne_one h1
  have h2 : α * β = algebraMap K F (∑ k, u k * w k)⁻¹ := by
    rw [map_inv₀]; exact eq_inv_of_mul_eq_one_left h1
  refine ⟨(∑ k, u k * w k)⁻¹ * ((u j - u i) * (w j - w i)), ?_⟩
  rw [hu, hu, hw, hw, map_mul, ← h2]
  simp only [map_mul, map_sub]
  ring

/-- square roots of constants are constants. -/
theorem const_of_sq (P : FlowCoeff K F) {x : F} {a : K} (h : x ^ 2 = algebraMap K F a) :
    ∃ e : K, x = algebraMap K F e := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, map_zero]⟩
  · have h1 : P.d (x * x) = 0 := by
      rw [← pow_two, h]; exact P.d.map_algebraMap a
    rw [Derivation.leibniz, smul_eq_mul] at h1
    have h2 : (2 * x) * P.d x = 0 := by linear_combination h1
    have h3 : P.d x = 0 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hx)
    obtain ⟨e, he⟩ := P.const x h3
    exact ⟨e, he.symm⟩

end TwoValues

/-! ## The surface model -/

section Model

variable (M : DimTwoSurfaceModel)

/-- projective signed-distance coordinates `[1 : d₀ : … : d₅]`, `d_e = (r e)⁻¹`. -/
noncomputable def projCoord : Option (Fin 6) → M.L
  | none => 1
  | some e => (M.r e)⁻¹

/-- **The projective signed-distance image of the place is a curve**: in the chart `i₀` all
coordinates are regular at the place, and `P.T` contains a polynomial in the chart coordinates. -/
def HasDistanceCurve (P : DivisorialPlace ℂ M.L) : Prop :=
  ∃ i₀ : Option (Fin 6),
    (∀ k, ∃ y : P.O, algebraMap P.O M.L y = projCoord M k / projCoord M i₀) ∧
    ∃ τ ∈ P.T, τ ∈ Algebra.adjoin ℂ (Set.range fun k => projCoord M k / projCoord M i₀)

lemma r_ne_zero (e : Fin 6) : M.r e ≠ 0 := by
  intro h
  have := M.hZr_inv e
  rw [h] at this
  simp at this

lemma dist_sq (e : Fin 6) : ((M.r e)⁻¹) ^ 2 = M.Z e := by
  rw [inv_pow]; exact (eq_inv_of_mul_eq_one_left (M.hZr_inv e)).symm

lemma projCoord_ne_zero (k : Option (Fin 6)) : projCoord M k ≠ 0 := by
  cases k with
  | none => exact one_ne_zero
  | some e => exact inv_ne_zero (r_ne_zero M e)

variable {M}
variable {F : Type*} [Field F] [Algebra ℂ F]

/-- the chart coordinates cannot all have constant leading coefficients. -/
theorem chart_not_all_const {P : DivisorialPlace ℂ M.L} {FB : TangentFlowBox ℂ F M.D}
    (hord : OrderClause P FB) {i₀ : Option (Fin 6)}
    (hreg : ∀ k, ∃ y : P.O, algebraMap P.O M.L y = projCoord M k / projCoord M i₀)
    {τ : M.L} (hτT : τ ∈ P.T)
    (hτ : τ ∈ Algebra.adjoin ℂ (Set.range fun k => projCoord M k / projCoord M i₀))
    (hc : ∀ k, ∃ c : ℂ, (FB.emb (projCoord M k / projCoord M i₀)).coeff 0 = algebraMap ℂ F c) :
    False := by
  obtain ⟨-, c, hcτ⟩ := adjoin_const FB _ (fun s hs => by
    obtain ⟨k, rfl⟩ := hs
    obtain ⟨y, hy⟩ := hreg k
    refine ⟨?_, hc k⟩
    have := hord.reg y
    rwa [hy] at this) hτ
  exact hord.coeff_T_not_const hτT c hcτ

/-- **`h5` of `no_complementary_pole`** (TeX Section 4.11, `sec:d2-tangent-finite-graphs`): at a place whose
distance image is a curve, the two limiting circular coordinates have at least five blocks in
total. -/
theorem five_le_blocks [DecidableEq F] {P : DivisorialPlace ℂ M.L} (hcurve : HasDistanceCurve M P)
    (FB : TangentFlowBox ℂ F M.D) (hord : OrderClause P FB)
    (T : TangentInertialModel FB.toFlowCoeff FB.m) (hT : ∀ e, T.rr e = FB.emb (M.r e)) :
    5 ≤ (univ.image T.Pc).card + (univ.image T.Mc).card := by
  by_contra hlt
  have hP2 := T.two_le_card_image_Pc
  have hM2 := T.two_le_card_image_Mc
  have hZ : ∀ e, FB.emb (M.Z e) = T.Zs e := by
    intro e
    have h1 : FB.emb (M.Z e) * T.rr e ^ 2 = 1 := by
      rw [hT, ← map_pow, ← map_mul, M.hZr_inv, map_one]
    have h2 : T.rr e ^ 2 * T.Zs e = 1 := T.hZr e
    linear_combination (T.Zs e) * h1 - (FB.emb (M.Z e)) * h2
  have hZc : ∀ e, ∃ c : ℂ, (FB.emb (M.Z e)).coeff 0 = algebraMap ℂ F c := by
    intro e
    rw [hZ, T.coeff_Zs]
    exact prod_const_of_two_values T.Pc T.Mc (by omega) (by omega) T.sum_Pc T.sum_Mc
      T.sum_Pc_mul_Mc _ _
  have hdreg : ∀ e, 0 ≤ (FB.emb (M.r e)⁻¹).orderTop := fun e =>
    orderTop_nonneg_of_sq (by rw [← map_pow, dist_sq, hZ]; exact T.Zs_reg e)
  have hdc : ∀ e, ∃ c : ℂ, (FB.emb (M.r e)⁻¹).coeff 0 = algebraMap ℂ F c := by
    intro e
    obtain ⟨c, hc⟩ := hZc e
    refine const_of_sq FB.toFlowCoeff (a := c) ?_
    rw [pow_two, ← coeff_zero_mul_of_reg (hdreg e) (hdreg e), ← map_mul, ← pow_two, dist_sq, hc]
  have hwreg : ∀ k, 0 ≤ (FB.emb (projCoord M k)).orderTop ∧
      ∃ c : ℂ, (FB.emb (projCoord M k)).coeff 0 = algebraMap ℂ F c := by
    intro k
    cases k with
    | none =>
      have h1 : FB.emb (projCoord M none) = HahnSeries.C (algebraMap ℂ F 1) := by
        rw [← FB.emb_const, map_one]; rfl
      rw [h1]
      exact ⟨orderTop_C_nonneg _, 1, by rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]⟩
    | some e => exact ⟨hdreg e, hdc e⟩
  obtain ⟨i₀, hreg, τ, hτT, hτ⟩ := hcurve
  -- the chart denominator is a unit with constant leading coefficient
  have hW0 := projCoord_ne_zero M i₀
  have hinvreg : 0 ≤ (FB.emb (projCoord M i₀)⁻¹).orderTop := by
    obtain ⟨y, hy⟩ := hreg none
    have := hord.reg y
    rw [hy] at this
    have h1 : projCoord M none / projCoord M i₀ = (projCoord M i₀)⁻¹ := by
      rw [div_eq_mul_inv]; exact one_mul _
    rwa [h1] at this
  obtain ⟨cW, hcW⟩ := (hwreg i₀).2
  have hmul : (FB.emb (projCoord M i₀)).coeff 0 * (FB.emb (projCoord M i₀)⁻¹).coeff 0 = 1 := by
    rw [← coeff_zero_mul_of_reg (hwreg i₀).1 hinvreg, ← map_mul, mul_inv_cancel₀ hW0, map_one]
    simp
  have hinvc : (FB.emb (projCoord M i₀)⁻¹).coeff 0 = algebraMap ℂ F cW⁻¹ := by
    rw [map_inv₀ (algebraMap ℂ F), ← hcW]; exact eq_inv_of_mul_eq_one_right hmul
  refine chart_not_all_const hord hreg hτT hτ fun k => ?_
  obtain ⟨ck, hck⟩ := (hwreg k).2
  refine ⟨ck * cW⁻¹, ?_⟩
  rw [div_eq_mul_inv, map_mul, coeff_zero_mul_of_reg (hwreg k).1 hinvreg, hck, hinvc, map_mul]

/-- **`hmin` and `hcurve` of `no_complementary_pole_infinite`** at an infinite-shape place whose
distance image is a curve (`r e := (M.r e)⁻¹`, the signed distances). -/
theorem infinite_curve {P : DivisorialPlace ℂ M.L} (hcurve : HasDistanceCurve M P)
    (hinf : ∃ e, ∀ y : P.O, algebraMap P.O M.L y ≠ M.Z e)
    (FB : TangentFlowBox ℂ F M.D) (hord : OrderClause P FB) :
    ∃ N : ℤ, N < 0 ∧ (∀ e, N ≤ (FB.emb (M.r e)⁻¹).order) ∧
      ∃ e f, (FB.emb (M.r f)⁻¹).coeff N ≠ 0 ∧
        FB.d ((FB.emb (M.r e)⁻¹).coeff N / (FB.emb (M.r f)⁻¹).coeff N) ≠ 0 := by
  obtain ⟨i₀, hreg, τ, hτT, hτ⟩ := hcurve
  obtain ⟨e₁, he₁⟩ := hinf
  have hd₁ : ∀ y : P.O, algebraMap P.O M.L y ≠ (M.r e₁)⁻¹ := fun y hy =>
    he₁ (y ^ 2) (by rw [map_pow, hy, dist_sq])
  cases i₀ with
  | none =>
    obtain ⟨y, hy⟩ := hreg (some e₁)
    exact absurd (by rw [hy]; simp [projCoord]) (hd₁ y)
  | some f =>
    have hf0 : (M.r f)⁻¹ ≠ 0 := inv_ne_zero (r_ne_zero M f)
    obtain ⟨y0, hy0⟩ := hreg none
    have hy0' : algebraMap P.O M.L y0 = ((M.r f)⁻¹)⁻¹ := by
      rw [hy0]; simp [projCoord]
    have hy0ne : y0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hy0'
      exact inv_ne_zero hf0 hy0'.symm
    have hnu : ¬ IsUnit y0 := by
      intro hu
      obtain ⟨u, rfl⟩ := hu
      obtain ⟨y, hy⟩ := hreg (some e₁)
      refine hd₁ (y * (u⁻¹ : (P.O)ˣ)) ?_
      have h1 : algebraMap P.O M.L ((u⁻¹ : (P.O)ˣ) : P.O) = (M.r f)⁻¹ := by
        have h2 : algebraMap P.O M.L (u : P.O) * algebraMap P.O M.L ((u⁻¹ : (P.O)ˣ) : P.O) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        rw [hy0'] at h2
        have := eq_inv_of_mul_eq_one_right h2
        rwa [inv_inv] at this
      rw [map_mul, hy, h1]
      simp only [projCoord]
      exact div_mul_cancel₀ _ hf0
    obtain ⟨k, hk1, hk⟩ := hord y0 hy0ne
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exfalso
        apply hnu
        rw [h] at hk1
        exact (IsDiscreteValuationRing.addVal_eq_zero_iff (R := P.O)).mp (by exact_mod_cast hk1)
      · exact h
    rw [hy0'] at hk
    -- orders
    set W := FB.emb (M.r f)⁻¹ with hWdef
    set Wi := FB.emb ((M.r f)⁻¹)⁻¹ with hWidef
    have hWWi : W * Wi = 1 := by
      rw [hWdef, hWidef, ← map_mul, mul_inv_cancel₀ hf0, map_one]
    have hW0 : W ≠ 0 := left_ne_zero_of_mul_eq_one hWWi
    have hWi0 : Wi ≠ 0 := right_ne_zero_of_mul_eq_one hWWi
    have hWiord : Wi.order = k := by
      have := HahnSeries.order_eq_orderTop_of_ne_zero hWi0
      rw [hk] at this
      exact_mod_cast this
    have hWord : W.order = -(k : ℤ) := by
      have h1 := HahnSeries.order_mul hW0 hWi0
      rw [hWWi, HahnSeries.order_one, hWiord] at h1
      omega
    have hWtop : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ W.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hW0, hWord]
    have hWcoeff : W.coeff (-(k : ℤ)) ≠ 0 := by
      refine HahnSeries.coeff_orderTop_ne ?_
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hW0, hWord]
    -- chart coordinates
    have hq : ∀ e, ∃ y : P.O, algebraMap P.O M.L y = (M.r e)⁻¹ / (M.r f)⁻¹ := fun e => hreg (some e)
    have hqreg : ∀ e, 0 ≤ (FB.emb ((M.r e)⁻¹ / (M.r f)⁻¹)).orderTop := fun e => by
      obtain ⟨y, hy⟩ := hq e
      have := hord.reg y
      rwa [hy] at this
    have hfac : ∀ e, FB.emb (M.r e)⁻¹ = FB.emb ((M.r e)⁻¹ / (M.r f)⁻¹) * W := fun e => by
      rw [hWdef, ← map_mul, div_mul_cancel₀ _ hf0]
    have hcoeff : ∀ e, (FB.emb (M.r e)⁻¹).coeff (-(k : ℤ)) =
        (FB.emb ((M.r e)⁻¹ / (M.r f)⁻¹)).coeff 0 * W.coeff (-(k : ℤ)) := fun e => by
      have := coeff_mul_at_sum_orderTop (f := FB.emb ((M.r e)⁻¹ / (M.r f)⁻¹)) (g := W)
        (a := 0) (b := -(k : ℤ)) (by exact_mod_cast hqreg e) hWtop
      rw [zero_add] at this
      rw [hfac e, this]
    refine ⟨-(k : ℤ), by omega, fun e => ?_, ?_⟩
    · have hne : FB.emb ((M.r e)⁻¹ / (M.r f)⁻¹) ≠ 0 :=
        (map_ne_zero _).mpr (div_ne_zero (inv_ne_zero (r_ne_zero M e)) hf0)
      rw [hfac e, HahnSeries.order_mul hne hW0, hWord]
      have h1 := hqreg e
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at h1
      have h2 : (0 : ℤ) ≤ (FB.emb ((M.r e)⁻¹ / (M.r f)⁻¹)).order := by exact_mod_cast h1
      omega
    · by_contra hcon
      push Not at hcon
      refine chart_not_all_const hord hreg hτT hτ fun j => ?_
      cases j with
      | none =>
        refine ⟨0, ?_⟩
        have h1 : projCoord M none / projCoord M (some f) = ((M.r f)⁻¹)⁻¹ := by
          simp [projCoord]
        rw [h1, map_zero]
        refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
        rw [← hWidef, hk]
        exact_mod_cast hkpos
      | some e =>
        have h1 := hcon e f hWcoeff
        rw [hcoeff e, mul_div_assoc, div_self hWcoeff, mul_one] at h1
        obtain ⟨c, hc⟩ := FB.const _ h1
        exact ⟨c, hc.symm⟩

variable (M)

/-- the model-level hypotheses `hr0`, `hU`, `hI`, `hgram` of `no_complementary_pole_infinite`
for the signed distances `r e := (M.r e)⁻¹`. -/
theorem infinite_model_hyps :
    (∀ e, (M.r e)⁻¹ ≠ 0) ∧
    (∑ e, ((M.r e)⁻¹)⁻¹ = algebraMap ℂ M.L (M.U0 : ℂ)) ∧
    (∑ e, ((M.r e)⁻¹) ^ 2 = algebraMap ℂ M.L 4) ∧
    gramExpr (fun e => ((M.r e)⁻¹) ^ 2) = 0 := by
  refine ⟨fun e => inv_ne_zero (r_ne_zero M e), ?_, ?_, ?_⟩
  · simp only [inv_inv]; exact M.hr_sum
  · simp only [dist_sq, map_ofNat]; exact M.hZ_sum
  · simp only [dist_sq]
    rw [← aeval_planarGram_eq_gramExpr]; exact M.hZ_gram

end Model

/-! ## The real model (finite shape) -/

/-- `exists_tangentInertialModel` together with the block count `h5`. -/
theorem exists_tangentInertialModel_count (M : DimTwoSurfaceModel)
    (P : DivisorialPlace ℂ M.core.L) (hX : IsTangential P.O M.core.D)
    (hfin : ∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e)
    (hcurve : HasDistanceCurve M.core P) :
    ∃ FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D,
      (∀ g, FB.d g = DimTwoFlowBox.laurentDeriv ℂ g) ∧ FB.ξ = HahnSeries.single 1 1 ∧ FB.κ = ⊥ ∧
      OrderClause P FB ∧ 0 ≤ FB.m ∧
      ∃ T : TangentInertialModel FB.toFlowCoeff FB.m,
        (∀ e, T.rr e = FB.emb (M.core.r e)) ∧ T.U = (M.U0 : ℂ) ∧
        5 ≤ (@Finset.image _ _ (Classical.decEq _) T.Pc univ).card +
          (@Finset.image _ _ (Classical.decEq _) T.Mc univ).card := by
  classical
  obtain ⟨FB, hd, hξ, hκ, hord, hm, T, hT1, hT2⟩ :=
    DimTwoInertial.exists_tangentInertialModel M P hX hfin
  refine ⟨FB, hd, hξ, hκ, hord, hm, T, hT1, hT2, ?_⟩
  convert five_le_blocks hcurve FB hord T hT1

/-- **All of `hU`, `hzero`, `hP`, `hM`, `h5` of `no_complementary_pole` for the real model** at a
finite-shape tangential place whose distance image is a curve, with
`r := fun e => (M.core.r e)⁻¹`, `U := M.U0`, `P := Pc`, `M := Mc`. -/
theorem exists_flowBox_masks_count (M : DimTwoSurfaceModel)
    (P : DivisorialPlace ℂ M.core.L) (hX : IsTangential P.O M.core.D)
    (hfin : ∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e)
    (hcurve : HasDistanceCurve M.core P) :
    ∃ (FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D) (Pc Mc : Fin 4 → LaurentSeries ℂ),
      (∀ g, FB.d g = DimTwoFlowBox.laurentDeriv ℂ g) ∧ FB.ξ = HahnSeries.single 1 1 ∧ FB.κ = ⊥ ∧
      OrderClause P FB ∧ 0 ≤ FB.m ∧
      (∑ e, ((M.core.r e)⁻¹)⁻¹ = algebraMap ℂ M.core.L (M.U0 : ℂ)) ∧
      (∀ e, (FB.emb ((M.core.r e)⁻¹)⁻¹).orderTop < 0 ↔
        (@eqMask _ (Classical.decEq _) Pc e || @eqMask _ (Classical.decEq _) Mc e) = true) ∧
      2 ≤ (@Finset.image _ _ (Classical.decEq _) Pc univ).card ∧
      2 ≤ (@Finset.image _ _ (Classical.decEq _) Mc univ).card ∧
      5 ≤ (@Finset.image _ _ (Classical.decEq _) Pc univ).card +
        (@Finset.image _ _ (Classical.decEq _) Mc univ).card ∧
      (∑ i, Pc i = 0) ∧ (∑ i, Mc i = 0) ∧ (∑ i, Pc i * Mc i = 1) := by
  classical
  obtain ⟨FB, hd, hξ, hκ, hord, hm, T, hT1, -, h5⟩ :=
    exists_tangentInertialModel_count M P hX hfin hcurve
  refine ⟨FB, T.Pc, T.Mc, hd, hξ, hκ, hord, hm, ?_, ?_, ?_, ?_, ?_, T.sum_Pc, T.sum_Mc,
    T.sum_Pc_mul_Mc⟩
  · simp only [inv_inv]
    exact M.core.hr_sum
  · intro e
    rw [inv_inv, ← hT1]
    convert T.pole_iff e
  · convert T.two_le_card_image_Pc
  · convert T.two_le_card_image_Mc
  · convert h5

end DimTwoCount
end Saari.EqualMass
