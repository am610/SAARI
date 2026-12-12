import Mathlib

/-!
# Equal-Mass (`no_dim_two`): the tangential flow box (`0 sorry`)

`saari_equal_mass.tex` Section 4.2 (coefficient continuation, Section `sec:d2-coefficient-continuation`).  Near a generic point of a
tangential divisor there are coordinates `(z, ξ)` with the divisor at `z = 0`, `D(z) = 0` and the
physical-time field `X = z^{-m} ∂_ξ`.  Algebraically: every element of the phase field is a Laurent
series in `z` whose coefficients lie in a differential field `(F, d)` (`d = ∂_ξ`), and `X` acts
coefficientwise followed by the shift `z^{-m}`.

* `FlowCoeff C F`: the coefficient field. `d : Derivation C F F`, a time coordinate `ξ` with `d ξ = 1`,
  and field of constants `C`.
* `TangentFlowBox X`: the flow box of a derivation `X` of a field `L`: a ring embedding
  `emb : L →+* F((z))` with `coeff (emb (X f)) n = d (coeff (emb f) (n + m))`, together with the
  differential subfield `κ ⊆ F` of functions algebraic on the divisor (transcendence degree one).

Tools proved here, used by the local exclusion modules `…Tangent*`:

* `FlowCoeff.transcendental_of_d_ne_zero`, `transcendental_xi`;
* `FlowCoeff.affine_of_dd_eq_zero`: `d (d f) = 0` iff `f = a ξ + b` with constants `a b`;
* `FlowCoeff.exists_valuationSubring_at`: a "point `ξ = c`" of the flow box as a valuation subring of
  `F` containing `C[ξ]` in which `ξ - c` is a non-unit (identity theorem / local branch substitute);
* `Sm v d n x`: `x, d x, …, dⁿ x` are `v`-integral ("holomorphic at the point to order `n`"), with
  closure under ring operations, inverses of units and square roots of units;
* `pole_third_derivative`: if `t g' = (r + t a) g` with `d t = 1` and `a` holomorphic, then
  `t³ g''' = (r (r-1) (r-2) + t w) g` with `w` integral (`r = -1/2`: constant `-15/8`; `r = -1`: `-6`);
* `no_imaginary_log_ratio`: `(k'/k)² = -(h'/h)²` is impossible for `h` nonconstant and `k` algebraic
  over `C(h)` (the residue argument of Section 4.3, `δ = 0`, done with minimal polynomials).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

/-- **Coefficient field of a flow box** (Section 4.2): a differential field `(F, d)` over its field
of constants `C`, with a fast-time coordinate `ξ`, `d ξ = 1`. -/
structure FlowCoeff (C F : Type*) [Field C] [Field F] [Algebra C F] where
  /-- `∂_ξ`. -/
  d : Derivation C F F
  /-- the flow-box time coordinate. -/
  ξ : F
  d_ξ : d ξ = 1
  /-- `C` is the full field of constants. -/
  const : ∀ x : F, d x = 0 → x ∈ (algebraMap C F).range

/-- **Tangential flow box** (Section 4.2) of a derivation `X` (physical time) on a field `L`
(phase field, possibly after a finite cover): `X = z^{-m} ∂_ξ` on Laurent expansions in the
divisor coordinate `z`. `κ` is the differential field of functions algebraic on the divisor. -/
structure TangentFlowBox (C : Type*) {L : Type*} (F : Type*) [Field C] [Field L] [Field F]
    [Algebra C L] [Algebra C F] (X : Derivation C L L) extends FlowCoeff C F where
  /-- pole order of the physical-time field along the divisor. -/
  m : ℤ
  /-- expansion in the divisor coordinate `z`. -/
  emb : L →+* LaurentSeries F
  emb_const : ∀ c : C, emb (algebraMap C L c) = HahnSeries.C (algebraMap C F c)
  /-- `X = z^{-m} ∂_ξ` coefficientwise. -/
  emb_X : ∀ (f : L) (n : ℤ), (emb (X f)).coeff n = d ((emb f).coeff (n + m))
  /-- functions algebraic on the (normalization of a finite cover of the) divisor. -/
  κ : IntermediateField C F
  κ_d : ∀ x ∈ κ, d x ∈ κ
  /-- the divisor is a curve. -/
  κ_alg : ∀ x ∈ κ, ∀ y ∈ κ, d x ≠ 0 → IsAlgebraic (IntermediateField.adjoin C {x}) y

section Coeff

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-- An element with nonzero derivative is transcendental over the constants. -/
theorem transcendental_of_derivation_ne_zero (D : Derivation C F F) {x : F} (hx : D x ≠ 0) :
    Transcendental C x := by
  intro halg
  have hint : IsIntegral C x := halg.isIntegral
  set p := minpoly C x with hp
  have h0 : aeval x p = 0 := minpoly.aeval C x
  have h1 := D.map_aeval p x
  rw [h0, map_zero, smul_eq_mul] at h1
  have h2 : aeval x (derivative p) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h hx
  have hpos : 0 < p.natDegree := minpoly.natDegree_pos hint
  have hd0 : derivative p ≠ 0 := by
    intro h
    have := Polynomial.derivative_eq_zero.mp h
    omega
  have hle := minpoly.degree_le_of_ne_zero C x hd0 h2
  have hlt : (derivative p).degree < p.degree :=
    Polynomial.degree_derivative_lt (minpoly.ne_zero hint)
  exact absurd hle (not_le.mpr hlt)

namespace FlowCoeff

variable (P : FlowCoeff C F)

theorem transcendental_of_d_ne_zero {x : F} (hx : P.d x ≠ 0) : Transcendental C x :=
  transcendental_of_derivation_ne_zero P.d hx

theorem transcendental_xi : Transcendental C P.ξ :=
  P.transcendental_of_d_ne_zero (by rw [P.d_ξ]; exact one_ne_zero)

theorem aeval_xi_injective : Function.Injective (aeval (R := C) P.ξ) :=
  transcendental_iff_injective.mp P.transcendental_xi

omit [CharZero C] in
@[simp] theorem d_algebraMap (a : C) : P.d (algebraMap C F a) = 0 := P.d.map_algebraMap a

omit [CharZero C] in
/-- `d (p(ξ)) = p'(ξ)`. -/
theorem d_aeval (p : C[X]) : P.d (aeval P.ξ p) = aeval P.ξ (derivative p) := by
  rw [P.d.map_aeval, P.d_ξ, smul_eq_mul, mul_one]

omit [CharZero C] in
/-- **Affine functions** (Section 4.3: "its components are affine"): `f'' = 0` iff
`f = a ξ + b`. -/
theorem affine_of_dd_eq_zero {f : F} (h : P.d (P.d f) = 0) :
    ∃ a b : C, f = aeval P.ξ (Polynomial.C a * X + Polynomial.C b) := by
  obtain ⟨a, ha⟩ := P.const _ h
  have h2 : P.d (f - algebraMap C F a * P.ξ) = 0 := by
    rw [map_sub, P.d.leibniz, P.d_ξ, P.d_algebraMap, ← ha]; simp
  obtain ⟨b, hb⟩ := P.const _ h2
  refine ⟨a, b, ?_⟩
  simp only [map_add, map_mul, aeval_C, aeval_X]
  rw [hb]; ring

/-- **A point of the flow box**: a valuation subring of `F` containing the constants and `ξ` in
which `ξ - c` is not a unit. It plays the role of evaluation of local branches at `ξ = c`. -/
theorem exists_valuationSubring_at (c : C) :
    ∃ V : ValuationSubring F, (∀ a : C, algebraMap C F a ∈ V) ∧ P.ξ ∈ V ∧
      V.valuation (P.ξ - algebraMap C F c) < 1 := by
  let A : Subring F := (aeval (R := C) P.ξ).range.toSubring
  have ht : P.ξ - algebraMap C F c ∈ A := ⟨X - Polynomial.C c, by simp⟩
  let I : Ideal A := Ideal.span {⟨_, ht⟩}
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton']
    rintro ⟨⟨a, q, rfl⟩, ha⟩
    have h1 : aeval P.ξ (q * (X - Polynomial.C c)) = aeval P.ξ (1 : C[X]) := by
      simpa using congrArg Subtype.val ha
    have h2 : q * (X - Polynomial.C c) = 1 := P.aeval_xi_injective h1
    have := congrArg (eval c) h2
    simp at this
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨V, fun a => hAV ⟨Polynomial.C a, by simp⟩, hAV ⟨X, by simp⟩, ?_⟩
  have : (P.ξ - algebraMap C F c) ∈ V.nonunits :=
    hIV ⟨⟨_, ht⟩, Ideal.subset_span rfl, rfl⟩
  exact V.mem_nonunits_iff.mp this

end FlowCoeff

end Coeff

/-! ## Holomorphy to finite order at a point -/

section Smooth

variable {C F : Type*} [Field C] [Field F] [Algebra C F]
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- `x, d x, …, dⁿ x` are integral for `v`. -/
def Sm (v : Valuation F Γ) (d : Derivation C F F) : ℕ → F → Prop
  | 0, x => v x ≤ 1
  | n + 1, x => v x ≤ 1 ∧ Sm v d n (d x)

variable {v : Valuation F Γ} {d : Derivation C F F}

theorem Sm.le_one : ∀ {n : ℕ} {x : F}, Sm v d n x → v x ≤ 1
  | 0, _, h => h
  | _ + 1, _, h => h.1

theorem Sm.pred : ∀ {n : ℕ} {x : F}, Sm v d (n + 1) x → Sm v d n x
  | 0, _, h => h.1
  | _ + 1, _, h => ⟨h.1, Sm.pred h.2⟩

theorem Sm.mono {n m : ℕ} (hmn : m ≤ n) {x : F} (h : Sm v d n x) : Sm v d m x := by
  induction n generalizing x with
  | zero => obtain rfl : m = 0 := by omega
            exact h
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h1 | h1
    · exact ih (by omega) h.pred
    · obtain rfl : m = n + 1 := by omega
      exact h

theorem Sm.deriv {n : ℕ} {x : F} (h : Sm v d (n + 1) x) : Sm v d n (d x) := h.2

theorem Sm.zero (n : ℕ) : Sm v d n 0 := by
  induction n with
  | zero => simp [Sm]
  | succ n ih => exact ⟨by simp, by simpa using ih⟩

theorem Sm.const (hC : ∀ a : C, v (algebraMap C F a) ≤ 1) (a : C) :
    ∀ n : ℕ, Sm v d n (algebraMap C F a)
  | 0 => hC a
  | n + 1 => ⟨hC a, by rw [d.map_algebraMap]; exact Sm.zero n⟩

theorem Sm.add : ∀ {n : ℕ} {x y : F}, Sm v d n x → Sm v d n y → Sm v d n (x + y)
  | 0, _, _, hx, hy => (v.map_add _ _).trans (max_le hx hy)
  | n + 1, _, _, hx, hy =>
    ⟨(v.map_add _ _).trans (max_le hx.1 hy.1), by rw [map_add]; exact Sm.add hx.2 hy.2⟩

theorem Sm.neg : ∀ {n : ℕ} {x : F}, Sm v d n x → Sm v d n (-x)
  | 0, _, hx => by simpa [Sm] using hx
  | n + 1, _, hx => ⟨by simpa using hx.1, by rw [map_neg]; exact Sm.neg hx.2⟩

theorem Sm.sub {n : ℕ} {x y : F} (hx : Sm v d n x) (hy : Sm v d n y) : Sm v d n (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem Sm.mul : ∀ {n : ℕ} {x y : F}, Sm v d n x → Sm v d n y → Sm v d n (x * y)
  | 0, _, _, hx, hy => by
    show v _ ≤ 1
    rw [map_mul]; exact mul_le_one' hx hy
  | n + 1, x, y, hx, hy => by
    refine ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, ?_⟩
    rw [d.leibniz, smul_eq_mul, smul_eq_mul]
    exact (Sm.mul hx.pred hy.2).add (Sm.mul hy.pred hx.2)

theorem Sm.pow {n : ℕ} {x : F} (hx : Sm v d n x) (hC : ∀ a : C, v (algebraMap C F a) ≤ 1) :
    ∀ k : ℕ, Sm v d n (x ^ k)
  | 0 => by simpa using Sm.const hC 1 n
  | k + 1 => by rw [pow_succ]; exact (Sm.pow hx hC k).mul hx

/-- Inverse of a unit. -/
theorem Sm.inv : ∀ {n : ℕ} {x : F}, Sm v d n x → v x = 1 → Sm v d n x⁻¹
  | 0, _, _, h1 => by
    show v _ ≤ 1
    rw [map_inv₀, h1, inv_one]
  | n + 1, x, hx, h1 => by
    refine ⟨by rw [map_inv₀, h1, inv_one], ?_⟩
    have hi : Sm v d n x⁻¹ := Sm.inv hx.pred h1
    rw [d.leibniz_inv, smul_eq_mul]
    rw [pow_two]
    exact ((hi.mul hi).neg).mul hx.2

theorem Sm.div {n : ℕ} {x y : F} (hx : Sm v d n x) (hy : Sm v d n y) (h1 : v y = 1) :
    Sm v d n (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul (hy.inv h1)

/-- `v β = 1` when `β² ` is a unit. -/
theorem val_eq_one_of_sq {β B : F} (hβ : β ^ 2 = B) (hB : v B = 1) : v β = 1 := by
  have h : v β ^ 2 = 1 := by rw [← map_pow, hβ, hB]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

/-- Square root of a unit (needs `2` invertible in the residue field: `v 2 = 1`). -/
theorem Sm.sqrt (h2 : v (2 : F) = 1) (hC : ∀ a : C, v (algebraMap C F a) ≤ 1) :
    ∀ {n : ℕ} {β B : F}, β ^ 2 = B → Sm v d n B → v B = 1 → Sm v d n β
  | 0, β, B, hβ, _, h1 => (val_eq_one_of_sq hβ h1).le
  | n + 1, β, B, hβ, hB, h1 => by
    have hv : v β = 1 := val_eq_one_of_sq hβ h1
    refine ⟨hv.le, ?_⟩
    have hβ0 : β ≠ 0 := by
      intro h; rw [h, map_zero] at hv; exact zero_ne_one hv
    have h20 : (2 : F) ≠ 0 := by
      intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
    have hd : d β = d B * (2 : F)⁻¹ * β⁻¹ := by
      have h := congrArg d hβ
      rw [pow_two, d.leibniz, smul_eq_mul] at h
      field_simp
      linear_combination h
    have hi : Sm v d n β⁻¹ := (Sm.sqrt h2 hC hβ hB.pred h1).inv hv
    have htwo : Sm v d n (2 : F)⁻¹ := by
      have : (2 : F) = algebraMap C F 2 := (map_ofNat (algebraMap C F) 2).symm
      rw [this]
      exact (Sm.const hC 2 n).inv (by rw [← this]; exact h2)
    rw [hd]
    exact (hB.2.mul htwo).mul hi

end Smooth

/-! ## The third derivative at a pole -/

section Pole

variable {C F : Type*} [Field C] [Field F] [Algebra C F]
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- **Third derivative at a (fractional) pole.** If `t g' = (r + t a) g` (`g ~ t^r`), `d t = 1`,
`r` constant and `a` holomorphic to second order, then `t³ g''' = (r (r-1) (r-2) + t w) g` with `w`
integral. -/
theorem pole_third_derivative {v : Valuation F Γ} {d : Derivation C F F}
    (hC : ∀ a : C, v (algebraMap C F a) ≤ 1) {t g a : F} (r : C)
    (ht : d t = 1) (hvt : v t ≤ 1) (ha : Sm v d 2 a)
    (hg : t * d g = (algebraMap C F r + t * a) * g) :
    ∃ w : F, v w ≤ 1 ∧
      t ^ 3 * d (d (d g)) = (algebraMap C F (r * (r - 1) * (r - 2)) + t * w) * g := by
  set ρ := algebraMap C F r with hρ
  have hdρ : d ρ = 0 := d.map_algebraMap r
  set a1 := d a
  set a2 := d a1
  set g1 := d g
  set g2 := d g1
  set g3 := d g2
  have E2 : g1 + t * g2 = (a + t * a1) * g + (ρ + t * a) * g1 := by
    have h := congrArg d hg
    simp only [d.leibniz, smul_eq_mul, map_add, ht, hdρ] at h
    linear_combination h
  have E3 : 2 * g2 + t * g3 = (2 * a1 + t * a2) * g + 2 * (a + t * a1) * g1 + (ρ + t * a) * g2 := by
    have h := congrArg d E2
    simp only [d.leibniz, smul_eq_mul, map_add, ht, hdρ] at h
    linear_combination h
  refine ⟨3 * ρ ^ 2 * a + 3 * ρ * t * a ^ 2 + t ^ 2 * a ^ 3 + 3 * ρ * t * a1 - 3 * ρ * a
      + 3 * t ^ 2 * a * a1 + t ^ 2 * a2, ?_, ?_⟩
  · have hρs : Sm v d 0 ρ := hC r
    have hts : Sm v d 0 t := hvt
    have h3 : Sm v d 0 (3 : F) := by
      have : (3 : F) = algebraMap C F 3 := (map_ofNat (algebraMap C F) 3).symm
      rw [this]; exact hC 3
    have ha0 : Sm v d 0 a := ha.le_one
    have ha1 : Sm v d 0 a1 := ha.2.le_one
    have ha2 : Sm v d 0 a2 := ha.2.2
    have hp : ∀ (x : F) (k : ℕ), Sm v d 0 x → Sm v d 0 (x ^ k) := fun x k hx => hx.pow hC k
    exact ((((((((h3.mul (hp ρ 2 hρs)).mul ha0).add (((h3.mul hρs).mul hts).mul (hp a 2 ha0))).add
      ((hp t 2 hts).mul (hp a 3 ha0))).add (((h3.mul hρs).mul hts).mul ha1)).sub
      ((h3.mul hρs).mul ha0)).add ((((h3.mul (hp t 2 hts)).mul ha0)).mul ha1)).add
      ((hp t 2 hts).mul ha2))
  · rw [map_mul, map_mul, map_sub, map_sub, map_one, map_ofNat]
    linear_combination t ^ 2 * E3 + (ρ - 2 + t * a) * t * E2
      + ((ρ - 2 + t * a) * (ρ - 1 + t * a) + 2 * t * (a + t * a1)) * hg

end Pole

/-! ## Logarithmic derivatives with imaginary ratio -/

section LogRatio

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-- The Euler operator `X · d/dX` multiplies the `j`-th coefficient by `j`. -/
private lemma coeff_X_mul_derivative (p : C[X]) (j : ℕ) :
    (X * derivative p).coeff j = (j : C) * p.coeff j := by
  cases j with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private lemma natDegree_X_mul_derivative_le (p : C[X]) :
    (X * derivative p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_X_mul_derivative, coeff_eq_zero_of_natDegree_lt hN, mul_zero]

/-- Core: `D h = h`, `D k = c k` with `c` constant and `k ≠ 0` algebraic over `C(h)`, `h`
transcendental, force `n = dd · c` for an integer `n` and a positive integer `dd`. -/
theorem log_ratio_core (D : Derivation C F F) {h k : F} (c : C) (hh : D h = h)
    (hk : D k = algebraMap C F c * k) (hk0 : k ≠ 0) (htr : Transcendental C h)
    (halg : IsAlgebraic (IntermediateField.adjoin C {h}) k) :
    ∃ (n : ℤ) (dd : ℕ), 0 < dd ∧ (n : C) = (dd : C) * c := by
  classical
  set K0 := IntermediateField.adjoin C {h} with hK0
  have hcl : ∀ x : F, x ∈ K0 → D x ∈ K0 := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      rw [hx, hh]; exact IntermediateField.mem_adjoin_simple_self C h
    | algebraMap x => rw [D.map_algebraMap]; exact zero_mem _
    | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
    | inv x hx ihx =>
      rw [D.leibniz_inv, smul_eq_mul]
      exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) ihx
    | mul x y hx hy ihx ihy =>
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)
  have hint : IsIntegral K0 k := halg.isIntegral
  set p := minpoly K0 k with hp
  set dd := p.natDegree with hdd
  have hddpos : 0 < dd := minpoly.natDegree_pos hint
  have hmonic : p.Monic := minpoly.monic hint
  -- the auxiliary polynomial of degree `< dd`
  let cf : ℕ → K0 := fun j =>
    ⟨D (p.coeff j : F) + algebraMap C F (((j : C) - (dd : C)) * c) * (p.coeff j : F),
      add_mem (hcl _ (p.coeff j).2) (mul_mem (K0.algebraMap_mem _) (p.coeff j).2)⟩
  let q : K0[X] := ∑ j ∈ Finset.range dd, Polynomial.C (cf j) * X ^ j
  have hqdeg : q.degree < dd := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : m ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [this]
  have hsum : ∑ j ∈ Finset.range (dd + 1), (p.coeff j : F) * k ^ j = 0 := by
    have h := minpoly.aeval K0 k
    rw [← hp, aeval_eq_sum_range] at h
    simpa [Algebra.smul_def] using h
  have hDsum : ∑ j ∈ Finset.range (dd + 1),
      (D (p.coeff j : F) + algebraMap C F ((j : C) * c) * (p.coeff j : F)) * k ^ j = 0 := by
    have h := congrArg D hsum
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [D.leibniz, D.leibniz_pow, hk, smul_eq_mul, smul_eq_mul, map_mul, map_natCast]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have : k ^ j = k ^ (j - 1) * k := by rw [← pow_succ]; congr 1; omega
      rw [this]; simp only [nsmul_eq_mul]; ring
  have hq0 : aeval k q = 0 := by
    have e : aeval k q = ∑ j ∈ Finset.range dd, (cf j : F) * k ^ j := by
      simp only [q, map_sum, map_mul, aeval_C, map_pow, aeval_X]
      rfl
    rw [e]
    have htop : (D (p.coeff dd : F) + algebraMap C F (((dd : C) - (dd : C)) * c) * (p.coeff dd : F))
        * k ^ dd = 0 := by
      have : p.coeff dd = 1 := hmonic
      rw [this]; simp
    have hall : ∑ j ∈ Finset.range (dd + 1),
        (D (p.coeff j : F) + algebraMap C F (((j : C) - (dd : C)) * c) * (p.coeff j : F)) * k ^ j
          = 0 := by
      have e2 : ∀ j ∈ Finset.range (dd + 1),
          (D (p.coeff j : F) + algebraMap C F (((j : C) - (dd : C)) * c) * (p.coeff j : F)) * k ^ j
          = (D (p.coeff j : F) + algebraMap C F ((j : C) * c) * (p.coeff j : F)) * k ^ j
            - algebraMap C F ((dd : C) * c) * ((p.coeff j : F) * k ^ j) := by
        intro j _
        simp only [map_mul, map_sub]; ring
      rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, hDsum, ← Finset.mul_sum, hsum]
      simp
    rw [Finset.sum_range_succ, htop, add_zero] at hall
    exact hall
  have hqz : q = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero K0 k hne hq0
    rw [← hp, Polynomial.degree_eq_natDegree hmonic.ne_zero] at hle
    exact absurd hle (not_le.mpr hqdeg)
  -- constant coefficient
  have hc0 : (cf 0 : F) = 0 := by
    have h := congrArg (fun r : K0[X] => r.coeff 0) hqz
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single 0] at h
    · simpa using congrArg (fun r : K0 => (r : F)) h
    · intro j _ hj; simp [Ne.symm hj]
    · intro h0; exact absurd (Finset.mem_range.mpr hddpos) h0
  set a0 : F := (p.coeff 0 : F) with ha0
  have ha0ne : a0 ≠ 0 := by
    have := minpoly.coeff_zero_ne_zero hint hk0
    intro h; apply this; exact Subtype.ext h
  have hDa0 : D a0 = algebraMap C F ((dd : C) * c) * a0 := by
    have h : D a0 + algebraMap C F ((((0 : ℕ) : C) - (dd : C)) * c) * a0 = 0 := hc0
    simp only [Nat.cast_zero, zero_sub, map_mul, map_neg] at h ⊢
    linear_combination h
  obtain ⟨Pn, Qn, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff C a0).mp (p.coeff 0).2
  have hQ0 : aeval h Qn ≠ 0 := by
    intro h0; rw [h0, div_zero] at hPQ; exact ha0ne hPQ
  have hP0 : aeval h Pn ≠ 0 := by
    intro h0; rw [h0, zero_div] at hPQ; exact ha0ne hPQ
  have hrel : a0 * aeval h Qn = aeval h Pn := by rw [hPQ]; field_simp
  have hDP : ∀ R : C[X], D (aeval h R) = aeval h (X * derivative R) := by
    intro R; rw [D.map_aeval, hh, smul_eq_mul, map_mul, aeval_X]; ring
  have hpoly : aeval h (Polynomial.C ((dd : C) * c) * Pn * Qn + Pn * (X * derivative Qn)
      - X * derivative Pn * Qn) = 0 := by
    have hd := congrArg D hrel
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hDP, hDP, hDa0] at hd
    simp only [map_sub, map_add, map_mul, aeval_C, aeval_X] at hd ⊢
    rw [← hrel]
    linear_combination (aeval h Qn) * hd
  have hinj := transcendental_iff_injective.mp htr
  have hpz : Polynomial.C ((dd : C) * c) * Pn * Qn + Pn * (X * derivative Qn)
      - X * derivative Pn * Qn = 0 := hinj (by rw [hpoly, map_zero])
  have hPn : Pn ≠ 0 := by rintro rfl; simp at hP0
  have hQn : Qn ≠ 0 := by rintro rfl; simp at hQ0
  have hco := congrArg (fun r : C[X] => r.coeff (Pn.natDegree + Qn.natDegree)) hpz
  simp only [coeff_sub, coeff_add, coeff_zero] at hco
  have c1 : (Polynomial.C ((dd : C) * c) * Pn * Qn).coeff (Pn.natDegree + Qn.natDegree)
      = (dd : C) * c * (Pn.leadingCoeff * Qn.leadingCoeff) := by
    rw [mul_assoc, coeff_C_mul, ← natDegree_mul hPn hQn, coeff_natDegree, leadingCoeff_mul]
  have c2 : (Pn * (X * derivative Qn)).coeff (Pn.natDegree + Qn.natDegree)
      = Pn.leadingCoeff * ((Qn.natDegree : C) * Qn.leadingCoeff) := by
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_X_mul_derivative_le Qn),
      coeff_X_mul_derivative]; rfl
  have c3 : (X * derivative Pn * Qn).coeff (Pn.natDegree + Qn.natDegree)
      = ((Pn.natDegree : C) * Pn.leadingCoeff) * Qn.leadingCoeff := by
    rw [coeff_mul_add_eq_of_natDegree_le (natDegree_X_mul_derivative_le Pn) le_rfl,
      coeff_X_mul_derivative]; rfl
  rw [c1, c2, c3] at hco
  have hl : Pn.leadingCoeff * Qn.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hPn) (leadingCoeff_ne_zero.mpr hQn)
  refine ⟨(Pn.natDegree : ℤ) - (Qn.natDegree : ℤ), dd, hddpos, ?_⟩
  push_cast
  have : ((Pn.natDegree : C) - (Qn.natDegree : C) - (dd : C) * c)
      * (Pn.leadingCoeff * Qn.leadingCoeff) = 0 := by linear_combination -hco
  rcases mul_eq_zero.mp this with h | h
  · linear_combination h
  · exact absurd h hl

/-- **No imaginary ratio of logarithmic derivatives on a curve** (Section 4.3, `δ = 0`,
Section `sec:d2-tangent-binaries`). If `h` is nonconstant, `k` is algebraic over `C(h)` and
`(k'/k)² = -(h'/h)²`, we have a contradiction (in the TeX: integer residues of `dh/h`, `dk/k` on
the complete curve cannot have ratio `± i`). -/
theorem no_imaginary_log_ratio (P : FlowCoeff C F) {h k : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hdh : P.d h ≠ 0) (halg : IsAlgebraic (IntermediateField.adjoin C {h}) k)
    (hsq : (P.d k / k) ^ 2 = -(P.d h / h) ^ 2) : False := by
  set H := P.d h / h with hH
  set G := P.d k / k with hG
  have hHne : H ≠ 0 := div_ne_zero hdh hh0
  set c := G / H with hc
  have hc2 : c ^ 2 = -1 := by
    rw [hc, div_pow, hsq]; field_simp
  have hc0 : c ≠ 0 := by
    intro h; rw [h] at hc2; norm_num at hc2
  have hdc : P.d c = 0 := by
    have h := congrArg P.d hc2
    rw [pow_two, P.d.leibniz, smul_eq_mul, map_neg, P.d.map_one_eq_zero, neg_zero] at h
    have : 2 * c * P.d c = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · have h2F : (2 : F) ≠ 0 := by
        rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
      exact absurd h1 (mul_ne_zero h2F hc0)
    · exact h1
  obtain ⟨c0, hc0'⟩ := P.const c hdc
  let D : Derivation C F F := H⁻¹ • P.d
  have hDh : D h = h := by
    show H⁻¹ • P.d h = h
    rw [smul_eq_mul, hH]; field_simp
  have hDk : D k = algebraMap C F c0 * k := by
    show H⁻¹ • P.d k = _
    rw [smul_eq_mul, hc0', hc, hG]; field_simp
  obtain ⟨n, dd, hdd, hn⟩ := log_ratio_core D c0 hDh hDk hk0 (P.transcendental_of_d_ne_zero hdh) halg
  have hc0sq : c0 ^ 2 = -1 := by
    apply (algebraMap C F).injective
    rw [map_pow, hc0', hc2]; simp
  have hz : ((n ^ 2 + (dd : ℤ) ^ 2 : ℤ) : C) = 0 := by
    push_cast; rw [hn]; linear_combination (dd : C) ^ 2 * hc0sq
  have hz' : n ^ 2 + (dd : ℤ) ^ 2 = 0 := by exact_mod_cast hz
  have : 0 < (dd : ℤ) ^ 2 := by positivity
  nlinarith [sq_nonneg n]

end LogRatio

end DimTwoTangent
end Saari.EqualMass
