import Saari.EqualMassDimTwo.TangentSeriesRelabel

/-!
# Equal-Mass (`no_dim_two`, D2.6): algebraicity of divided leading coefficients (`0 sorry`)

Abstract layer of the algebraicity supply for the critical systems of TeX Sections 4.14-4.17.

In the concrete flow box the `z^n`-coefficient of the image of an element of `z`-order `n` is
`v^n • g` with `g` in the image `κ` of the residue field of the divisor (transcendence degree one)
and `v` the leading coefficient of the uniformiser. The field `κ` is not `d`-stable: `d κ ⊆ θ • κ`
with `θ • v^m ∈ κ` (holonomy factor). The inertial components carry in addition the leading
coefficient `e` of the rotation gauge (`p`-components `e • v^n • κ`, `q`-components
`e⁻¹ • v^n • κ`, `d e ∈ θ • κ • e`).

`LeadData T` records exactly this. Consequences proved here:

* `LeadData.theta_mem`, `LeadData.isAlgebraic_v`: if some `x ∈ κ` is affine and nonconstant
  (`d x ≠ 0`, `d (d x) = 0`) then `θ ∈ κ`, and for `m ≠ 0` the element `v` is algebraic over `C(x)`;
* `LeadData.e_mem_of_Pc_const`, `LeadData.e_mem_of_Mc_const`: a nonzero constant limiting
  coordinate difference puts the gauge factor `e` into `κ`;
* `LeadData.isAlgebraic_coeff_p/q/rr`: every leading coefficient of `p i - p j`, `q i - q j`,
  `rr e` is then algebraic over `C(x)`;
* the four shapes `halgCrit`, `halgLog`, `halgA`, `halgB` of
  `TangentInertialModel.path_false_closed` / `attached_false_closed`;
* stability under `relabel` and `swap`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open DimTwoGraphs

section Exchange

variable {C F : Type*} [Field C] [Field F] [Algebra C F]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- **Exchange**: two elements algebraic over `C(t)`, the first transcendental over `C`: the second
is algebraic over `C(first)`. -/
theorem isAlgebraic_adjoin_exchange {t x y : F}
    (hx : IsAlgebraic (IntermediateField.adjoin C {t}) x)
    (hy : IsAlgebraic (IntermediateField.adjoin C {t}) y) (hxt : Transcendental C x) :
    IsAlgebraic (IntermediateField.adjoin C {x}) y := by
  have ht : Transcendental C t := by
    intro ht
    have : Algebra.IsAlgebraic C (IntermediateField.adjoin C {t}) :=
      IntermediateField.isAlgebraic_adjoin_simple ht.isIntegral
    exact hxt (hx.restrictScalars C)
  have h1 : IsAlgebraic (Algebra.adjoin C {t}) x :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin C {t}) (IntermediateField.adjoin C {t}) F).mpr hx
  have h2 : IsAlgebraic (Algebra.adjoin C {x}) t := IsAlgebraic.adjoin_singleton ht hxt h1
  have h3 : IsAlgebraic (IntermediateField.adjoin C {x}) t :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin C {x}) (IntermediateField.adjoin C {x}) F).mp h2
  have htA : t ∈ (algebraicClosure (IntermediateField.adjoin C {x}) F).restrictScalars C :=
    mem_algebraicClosure_iff.mpr h3
  have hle : IntermediateField.adjoin C {t} ≤
      (algebraicClosure (IntermediateField.adjoin C {x}) F).restrictScalars C :=
    IntermediateField.adjoin_simple_le_iff.mpr htA
  have h4 : IsAlgebraic (algebraicClosure (IntermediateField.adjoin C {x}) F) y :=
    IsAlgebraic.tower_top_of_subalgebra_le (R := C) hle hy
  exact h4.restrictScalars (IntermediateField.adjoin C {x})

/-- an element with an algebraic nonzero integer power is algebraic. -/
theorem isAlgebraic_of_zpow {R : Type*} [Field R] [Algebra R F] {v : F} {k : ℤ} (hk : k ≠ 0)
    (h : IsAlgebraic R (v ^ k)) : IsAlgebraic R v := by
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hneg.le
    have hn0 : 0 < n := by omega
    rw [hn, zpow_neg, zpow_natCast] at h
    exact (IsAlgebraic.inv_iff.mp h).of_pow hn0
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos.le
    have hn0 : 0 < n := by omega
    rw [hn, zpow_natCast] at h
    exact h.of_pow hn0

end Exchange

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]
variable {P : FlowCoeff C F} {m : ℤ}

/-- **Leading-coefficient data of the concrete flow box** for an inertial model `T`. -/
structure LeadData (T : TangentInertialModel P m) where
  /-- image of the residue field of the divisor in the coefficient field. -/
  κ : IntermediateField C F
  /-- holonomy factor: `d = θ • (derivation of κ)` on `κ`. -/
  θ : F
  /-- leading coefficient of the uniformiser divided by the flow-box coordinate `z`. -/
  v : F
  /-- leading coefficient of the rotation gauge. -/
  e : F
  hθ : θ ≠ 0
  hv : v ≠ 0
  he : e ≠ 0
  κ_alg : ∀ x ∈ κ, ∀ y ∈ κ, Transcendental C x → IsAlgebraic (IntermediateField.adjoin C {x}) y
  κ_d : ∀ x ∈ κ, ∃ g ∈ κ, P.d x = θ * g
  θ_v : θ * v ^ m ∈ κ
  e_d : ∃ g ∈ κ, P.d e = θ * g * e
  lead_p : ∀ (i j : Fin 4) (n : ℤ), (∀ k < n, (T.p i - T.p j).coeff k = 0) →
    ∃ g ∈ κ, (T.p i - T.p j).coeff n = e * v ^ n * g
  lead_q : ∀ (i j : Fin 4) (n : ℤ), (∀ k < n, (T.q i - T.q j).coeff k = 0) →
    ∃ g ∈ κ, (T.q i - T.q j).coeff n = e⁻¹ * v ^ n * g
  lead_rr : ∀ (a : Fin 6) (n : ℤ), (∀ k < n, (T.rr a).coeff k = 0) →
    ∃ g ∈ κ, (T.rr a).coeff n = v ^ n * g

namespace LeadData

variable {T : TangentInertialModel P m} (D : LeadData T)

omit [CharZero C] in
/-- data for the relabelled model. -/
def relabel (σ : Equiv.Perm (Fin 4)) : LeadData (T.relabel σ) where
  κ := D.κ
  θ := D.θ
  v := D.v
  e := D.e
  hθ := D.hθ
  hv := D.hv
  he := D.he
  κ_alg := D.κ_alg
  κ_d := D.κ_d
  θ_v := D.θ_v
  e_d := D.e_d
  lead_p := fun i j n h => D.lead_p (σ i) (σ j) n h
  lead_q := fun i j n h => D.lead_q (σ i) (σ j) n h
  lead_rr := fun a n h => D.lead_rr (edgeMap σ a) n h

omit [CharZero C] in
/-- data for the model with the two circular components exchanged. -/
def swap : LeadData T.swap where
  κ := D.κ
  θ := D.θ
  v := D.v
  e := D.e⁻¹
  hθ := D.hθ
  hv := D.hv
  he := inv_ne_zero D.he
  κ_alg := D.κ_alg
  κ_d := D.κ_d
  θ_v := D.θ_v
  e_d := by
    obtain ⟨g, hg, h⟩ := D.e_d
    refine ⟨-g, D.κ.neg_mem hg, ?_⟩
    have h1 : P.d (D.e * D.e⁻¹) = 0 := by
      rw [mul_inv_cancel₀ D.he]; exact P.d.map_one_eq_zero
    rw [Derivation.leibniz, h] at h1
    simp only [smul_eq_mul] at h1
    have he := D.he
    have h2 : D.e * (P.d D.e⁻¹ + D.θ * g * D.e⁻¹) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 he
    · linear_combination h3
  lead_p := fun i j n h => by
    obtain ⟨g, hg, hh⟩ := D.lead_q i j n h
    exact ⟨g, hg, hh⟩
  lead_q := fun i j n h => by
    obtain ⟨g, hg, hh⟩ := D.lead_p i j n h
    exact ⟨g, hg, by rw [inv_inv]; exact hh⟩
  lead_rr := D.lead_rr

omit [CharZero C] in
theorem const_mem (c : C) : algebraMap C F c ∈ D.κ := D.κ.algebraMap_mem c

omit [CharZero C] in
/-- limiting plus differences lie in `e • κ`. -/
theorem Pc_sub (i j : Fin 4) : ∃ g ∈ D.κ, T.Pc i - T.Pc j = D.e * g := by
  obtain ⟨g, hg, h⟩ := D.lead_p i j 0 (fun k hk =>
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      (lt_of_lt_of_le (by exact_mod_cast hk) (orderTop_sub_nonneg (T.hp_reg i) (T.hp_reg j))))
  refine ⟨g, hg, ?_⟩
  rw [HahnSeries.coeff_sub] at h
  rw [TangentInertialModel.Pc, TangentInertialModel.Pc, h, zpow_zero, mul_one]

omit [CharZero C] in
/-- limiting minus differences lie in `e⁻¹ • κ`. -/
theorem Mc_sub (i j : Fin 4) : ∃ g ∈ D.κ, T.Mc i - T.Mc j = D.e⁻¹ * g := D.swap.Pc_sub i j

omit [CharZero C] in
theorem Pc_sub_mem (he : D.e ∈ D.κ) (i j : Fin 4) : T.Pc i - T.Pc j ∈ D.κ := by
  obtain ⟨g, hg, h⟩ := D.Pc_sub i j
  rw [h]; exact D.κ.mul_mem he hg

omit [CharZero C] in
theorem Mc_sub_mem (he : D.e ∈ D.κ) (i j : Fin 4) : T.Mc i - T.Mc j ∈ D.κ := by
  obtain ⟨g, hg, h⟩ := D.Mc_sub i j
  rw [h]; exact D.κ.mul_mem (D.κ.inv_mem he) hg

omit [CharZero C] in
/-- the gauge-free products `(Pc i - Pc j) (Mc k - Mc l)` lie in `κ`. -/
theorem Pc_mul_Mc_mem (i j k l : Fin 4) : (T.Pc i - T.Pc j) * (T.Mc k - T.Mc l) ∈ D.κ := by
  obtain ⟨g, hg, h⟩ := D.Pc_sub i j
  obtain ⟨g', hg', h'⟩ := D.Mc_sub k l
  have : (T.Pc i - T.Pc j) * (T.Mc k - T.Mc l) = g * g' := by
    rw [h, h']; field_simp [D.he]
  rw [this]; exact D.κ.mul_mem hg hg'

omit [CharZero C] in
/-- **Gauge fixing**: a nonzero constant limiting plus difference puts `e` into `κ`. -/
theorem e_mem_of_Pc_const {i j : Fin 4} (hne : T.Pc i ≠ T.Pc j) (hc : P.d (T.Pc i - T.Pc j) = 0) :
    D.e ∈ D.κ := by
  obtain ⟨g, hg, h⟩ := D.Pc_sub i j
  obtain ⟨c, hcc⟩ := P.const _ hc
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [mul_zero] at h; exact hne (sub_eq_zero.mp h)
  have : D.e = algebraMap C F c * g⁻¹ := by
    rw [hcc, h]; field_simp
  rw [this]; exact D.κ.mul_mem (D.const_mem c) (D.κ.inv_mem hg)

omit [CharZero C] in
/-- **Gauge fixing**: a nonzero constant limiting minus difference puts `e` into `κ`. -/
theorem e_mem_of_Mc_const {i j : Fin 4} (hne : T.Mc i ≠ T.Mc j) (hc : P.d (T.Mc i - T.Mc j) = 0) :
    D.e ∈ D.κ := by
  have := D.swap.e_mem_of_Pc_const (i := i) (j := j) hne hc
  have h2 := D.κ.inv_mem this
  rwa [show (D.swap.e)⁻¹ = D.e from inv_inv _] at h2

omit [CharZero C] in
/-- **Key point**: an affine nonconstant element of `κ` forces `θ ∈ κ`. -/
theorem theta_mem {x : F} (hx : x ∈ D.κ) (hdx : P.d x ≠ 0) (hddx : P.d (P.d x) = 0) :
    D.θ ∈ D.κ := by
  obtain ⟨g, hg, h⟩ := D.κ_d x hx
  obtain ⟨c, hc⟩ := P.const _ hddx
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [mul_zero] at h; exact hdx h
  have : D.θ = algebraMap C F c * g⁻¹ := by
    rw [hc, h]; field_simp
  rw [this]; exact D.κ.mul_mem (D.const_mem c) (D.κ.inv_mem hg)

omit [CharZero C] in
theorem v_zpow_mem {x : F} (hx : x ∈ D.κ) (hdx : P.d x ≠ 0) (hddx : P.d (P.d x) = 0) :
    D.v ^ m ∈ D.κ := by
  have h := D.κ.mul_mem (D.κ.inv_mem (D.theta_mem hx hdx hddx)) D.θ_v
  rwa [← mul_assoc, inv_mul_cancel₀ D.hθ, one_mul] at h

/-- every element of `κ` is algebraic over `C(x)` for a nonconstant `x ∈ κ`. -/
theorem isAlgebraic_of_mem {x y : F} (hx : x ∈ D.κ) (hdx : P.d x ≠ 0) (hy : y ∈ D.κ) :
    IsAlgebraic (IntermediateField.adjoin C {x}) y :=
  D.κ_alg x hx y hy (transcendental_of_derivation_ne_zero P.d hdx)

/-- **Key point**: for `m ≠ 0` the leading coefficient `v` of the uniformiser is algebraic over
`C(x)` for every affine nonconstant `x ∈ κ`. -/
theorem isAlgebraic_v (hm : m ≠ 0) {x : F} (hx : x ∈ D.κ) (hdx : P.d x ≠ 0)
    (hddx : P.d (P.d x) = 0) : IsAlgebraic (IntermediateField.adjoin C {x}) D.v := by
  exact isAlgebraic_of_zpow hm (D.isAlgebraic_of_mem hx hdx (D.v_zpow_mem hx hdx hddx))

theorem isAlgebraic_v_zpow (hm : m ≠ 0) {x : F} (hx : x ∈ D.κ) (hdx : P.d x ≠ 0)
    (hddx : P.d (P.d x) = 0) (n : ℤ) : IsAlgebraic (IntermediateField.adjoin C {x}) (D.v ^ n) := by
  have h := D.isAlgebraic_v hm hx hdx hddx
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [zpow_natCast]; exact h.pow k
  · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hn.le
    rw [zpow_neg, zpow_natCast]; exact (h.pow k).inv

/-- **Leading coefficients of reciprocal distances** are algebraic over `C(x)`. -/
theorem isAlgebraic_coeff_rr (hm : m ≠ 0) {x : F} (hx : x ∈ D.κ) (hdx : P.d x ≠ 0)
    (hddx : P.d (P.d x) = 0) (a : Fin 6) (n : ℤ) (hlow : ∀ k < n, (T.rr a).coeff k = 0) :
    IsAlgebraic (IntermediateField.adjoin C {x}) ((T.rr a).coeff n) := by
  obtain ⟨g, hg, h⟩ := D.lead_rr a n hlow
  rw [h]
  exact (D.isAlgebraic_v_zpow hm hx hdx hddx n).mul (D.isAlgebraic_of_mem hx hdx hg)

/-- **Leading coefficients of plus differences** are algebraic over `C(x)` (gauge fixed). -/
theorem isAlgebraic_coeff_p (hm : m ≠ 0) (he : D.e ∈ D.κ) {x : F} (hx : x ∈ D.κ)
    (hdx : P.d x ≠ 0) (hddx : P.d (P.d x) = 0) (i j : Fin 4) (n : ℤ)
    (hlow : ∀ k < n, (T.p i - T.p j).coeff k = 0) :
    IsAlgebraic (IntermediateField.adjoin C {x}) ((T.p i - T.p j).coeff n) := by
  obtain ⟨g, hg, h⟩ := D.lead_p i j n hlow
  rw [h]
  exact ((D.isAlgebraic_of_mem hx hdx he).mul (D.isAlgebraic_v_zpow hm hx hdx hddx n)).mul
    (D.isAlgebraic_of_mem hx hdx hg)

/-- **Leading coefficients of minus differences** are algebraic over `C(x)` (gauge fixed). -/
theorem isAlgebraic_coeff_q (hm : m ≠ 0) (he : D.e ∈ D.κ) {x : F} (hx : x ∈ D.κ)
    (hdx : P.d x ≠ 0) (hddx : P.d (P.d x) = 0) (i j : Fin 4) (n : ℤ)
    (hlow : ∀ k < n, (T.q i - T.q j).coeff k = 0) :
    IsAlgebraic (IntermediateField.adjoin C {x}) ((T.q i - T.q j).coeff n) :=
  D.swap.isAlgebraic_coeff_p hm (D.κ.inv_mem he) hx hdx hddx i j n hlow

/-- gauge-free product of a plus and a minus leading coefficient (no gauge fixing needed). -/
theorem isAlgebraic_coeff_p_mul_q (hm : m ≠ 0) {x : F} (hx : x ∈ D.κ)
    (hdx : P.d x ≠ 0) (hddx : P.d (P.d x) = 0) (i j k l : Fin 4) (n n' : ℤ)
    (hlow : ∀ a < n, (T.p i - T.p j).coeff a = 0) (hlow' : ∀ a < n', (T.q k - T.q l).coeff a = 0) :
    IsAlgebraic (IntermediateField.adjoin C {x})
      ((T.p i - T.p j).coeff n * (T.q k - T.q l).coeff n') := by
  obtain ⟨g, hg, h⟩ := D.lead_p i j n hlow
  obtain ⟨g', hg', h'⟩ := D.lead_q k l n' hlow'
  have : (T.p i - T.p j).coeff n * (T.q k - T.q l).coeff n' = D.v ^ n * g * (D.v ^ n' * g') := by
    rw [h, h']; field_simp [D.he]
  rw [this]
  exact ((D.isAlgebraic_v_zpow hm hx hdx hddx n).mul (D.isAlgebraic_of_mem hx hdx hg)).mul
    ((D.isAlgebraic_v_zpow hm hx hdx hddx n').mul (D.isAlgebraic_of_mem hx hdx hg'))

omit [CharZero C] in
/-- ratio of two minus leading coefficients at the same order: in `κ` (no gauge, no `v`). -/
theorem coeff_q_div_mem (i j k l : Fin 4) (n : ℤ)
    (hlow : ∀ a < n, (T.q i - T.q j).coeff a = 0) (hlow' : ∀ a < n, (T.q k - T.q l).coeff a = 0) :
    (T.q i - T.q j).coeff n / (T.q k - T.q l).coeff n ∈ D.κ := by
  obtain ⟨g, hg, h⟩ := D.lead_q i j n hlow
  obtain ⟨g', hg', h'⟩ := D.lead_q k l n hlow'
  have : (T.q i - T.q j).coeff n / (T.q k - T.q l).coeff n = g / g' := by
    rw [h, h']
    by_cases hg0 : g' = 0
    · rw [hg0]; simp
    · have := D.he; have := D.hv
      have hv : D.v ^ n ≠ 0 := zpow_ne_zero n D.hv
      field_simp
  rw [this]; exact D.κ.div_mem hg hg'

/-! ### The four algebraicity hypotheses of Sections 4.15 / 4.17 -/

/-- **`halgCrit`** of `TangentInertialModel.path_false_closed`. -/
theorem halgCrit (hm : m ≠ 0) (he : D.e ∈ D.κ) (hdx : P.d (T.Mc 1 - T.Mc 0) ≠ 0)
    (hddx : P.d (P.d (T.Mc 1 - T.Mc 0)) = 0) (s : ℕ)
    (hlow : ∀ k < ((2 * s : ℕ) : ℤ), (T.p 1 - T.p 0).coeff k = 0) :
    IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
      ((T.p 1 - T.p 0).coeff ((2 * s : ℕ) : ℤ)) :=
  D.isAlgebraic_coeff_p hm he (D.Mc_sub_mem he 1 0) hdx hddx 1 0 _ hlow

/-- **`halgLog`** of `TangentInertialModel.path_false_closed`. -/
theorem halgLog (hm : m ≠ 0) (he : D.e ∈ D.κ) (hdx : P.d (T.Mc 1 - T.Mc 0) ≠ 0)
    (hddx : P.d (P.d (T.Mc 1 - T.Mc 0)) = 0) (t : ℕ)
    (hlow : ∀ k < ((2 * t : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) :
    IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
      ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * t : ℕ) : ℤ)) :=
  (D.isAlgebraic_of_mem (D.Mc_sub_mem he 1 0) hdx (D.Pc_sub_mem he 2 0)).mul
    (D.isAlgebraic_coeff_q hm he (D.Mc_sub_mem he 1 0) hdx hddx 2 0 _ hlow)

omit [CharZero C] in
theorem attB_sub_attA (s : ℕ) :
    (T.q 2 - T.q 0).coeff ((2 * s : ℕ) : ℤ) - (T.q 1 - T.q 0).coeff ((2 * s : ℕ) : ℤ) =
      (T.q 2 - T.q 1).coeff ((2 * s : ℕ) : ℤ) := by
  rw [← HahnSeries.coeff_sub]; congr 1; ring

/-- **`halgA`** of `TangentInertialModel.attached_false_closed` (no condition on `m`, no affine
hypothesis: the ratio lies in `κ`). The quotient is `T.attA s / (T.attB s - T.attA s)`
by definition. -/
theorem halgA (he : D.e ∈ D.κ) (hdx : P.d (T.Pc 1 - T.Pc 0) ≠ 0) (s : ℕ)
    (hlow1 : ∀ k < ((2 * s : ℕ) : ℤ), (T.q 1 - T.q 0).coeff k = 0)
    (hlow2 : ∀ k < ((2 * s : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) :
    IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
      ((T.q 1 - T.q 0).coeff ((2 * s : ℕ) : ℤ) /
        ((T.q 2 - T.q 0).coeff ((2 * s : ℕ) : ℤ) - (T.q 1 - T.q 0).coeff ((2 * s : ℕ) : ℤ))) := by
  rw [attB_sub_attA]
  refine D.isAlgebraic_of_mem (D.Pc_sub_mem he 1 0) hdx (D.coeff_q_div_mem 1 0 2 1 _ hlow1 ?_)
  intro k hk
  have : T.q 2 - T.q 1 = (T.q 2 - T.q 0) - (T.q 1 - T.q 0) := by ring
  rw [this, HahnSeries.coeff_sub, hlow1 k hk, hlow2 k hk, sub_zero]

/-- **`halgB`** of `TangentInertialModel.attached_false_closed`. -/
theorem halgB (he : D.e ∈ D.κ) (hdx : P.d (T.Pc 1 - T.Pc 0) ≠ 0) (s : ℕ)
    (hlow1 : ∀ k < ((2 * s : ℕ) : ℤ), (T.q 1 - T.q 0).coeff k = 0)
    (hlow2 : ∀ k < ((2 * s : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) :
    IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
      ((T.q 2 - T.q 0).coeff ((2 * s : ℕ) : ℤ) /
        ((T.q 2 - T.q 0).coeff ((2 * s : ℕ) : ℤ) - (T.q 1 - T.q 0).coeff ((2 * s : ℕ) : ℤ))) := by
  rw [attB_sub_attA]
  refine D.isAlgebraic_of_mem (D.Pc_sub_mem he 1 0) hdx (D.coeff_q_div_mem 2 0 2 1 _ hlow2 ?_)
  intro k hk
  have : T.q 2 - T.q 1 = (T.q 2 - T.q 0) - (T.q 1 - T.q 0) := by ring
  rw [this, HahnSeries.coeff_sub, hlow1 k hk, hlow2 k hk, sub_zero]

/-! ### The same with the gauge fixed by a constant large component (TeX: `h`, resp. `w`) -/

include D in
/-- `halgCrit` when the middle large component `h = Pc 2 - Pc 0` is a nonzero constant. -/
theorem halgCrit_of_const (hm : m ≠ 0) (hne : T.Pc 2 ≠ T.Pc 0) (hdh : P.d (T.Pc 2 - T.Pc 0) = 0)
    (hdx : P.d (T.Mc 1 - T.Mc 0) ≠ 0) (hddx : P.d (P.d (T.Mc 1 - T.Mc 0)) = 0) (s : ℕ)
    (hlow : ∀ k < ((2 * s : ℕ) : ℤ), (T.p 1 - T.p 0).coeff k = 0) :
    IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
      ((T.p 1 - T.p 0).coeff ((2 * s : ℕ) : ℤ)) :=
  D.halgCrit hm (D.e_mem_of_Pc_const hne hdh) hdx hddx s hlow

include D in
/-- `halgLog` when the middle large component `h = Pc 2 - Pc 0` is a nonzero constant. -/
theorem halgLog_of_const (hm : m ≠ 0) (hne : T.Pc 2 ≠ T.Pc 0) (hdh : P.d (T.Pc 2 - T.Pc 0) = 0)
    (hdx : P.d (T.Mc 1 - T.Mc 0) ≠ 0) (hddx : P.d (P.d (T.Mc 1 - T.Mc 0)) = 0) (t : ℕ)
    (hlow : ∀ k < ((2 * t : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) :
    IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
      ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * t : ℕ) : ℤ)) :=
  D.halgLog hm (D.e_mem_of_Pc_const hne hdh) hdx hddx t hlow

include D in
/-- `halgA` and `halgB` when the attached large component `w = Mc 3 - Mc 0` is a nonzero
constant. -/
theorem halgAB_of_const (hw : T.Mc 3 ≠ T.Mc 0) (hdw : P.d (T.Mc 3 - T.Mc 0) = 0)
    (hdx : P.d (T.Pc 1 - T.Pc 0) ≠ 0) (s : ℕ)
    (hlow1 : ∀ k < ((2 * s : ℕ) : ℤ), (T.q 1 - T.q 0).coeff k = 0)
    (hlow2 : ∀ k < ((2 * s : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) :
    IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
      ((T.q 1 - T.q 0).coeff ((2 * s : ℕ) : ℤ) /
        ((T.q 2 - T.q 0).coeff ((2 * s : ℕ) : ℤ) - (T.q 1 - T.q 0).coeff ((2 * s : ℕ) : ℤ))) ∧
    IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
      ((T.q 2 - T.q 0).coeff ((2 * s : ℕ) : ℤ) /
        ((T.q 2 - T.q 0).coeff ((2 * s : ℕ) : ℤ) - (T.q 1 - T.q 0).coeff ((2 * s : ℕ) : ℤ))) :=
  ⟨D.halgA (D.e_mem_of_Mc_const hw hdw) hdx s hlow1 hlow2,
    D.halgB (D.e_mem_of_Mc_const hw hdw) hdx s hlow1 hlow2⟩

end LeadData

end DimTwoTangent
end Saari.EqualMass
