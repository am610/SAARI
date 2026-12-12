import Saari.EqualMassDimTwo.TangentSeriesTriangle
import Saari.EqualMassDimTwo.TangentSeriesVar

/-!
# Equal-Mass (`no_dim_two`): Section 4.12 for every labelling (`0 sorry`)

`saari_equal_mass.tex` Section 4.12 (isolated nontrue triangle) for an inertial tangential model
`T : TangentInertialModel P m`, all labellings of the bodies and both circular axes.

Proved here from the series:
* the order analysis of TeX Section `sec:d2-tangent-finite-graphs`: the three interior reciprocals have ONE common pole
  order (`TangentInertialModel.tri_orders`: potential ⇒ the largest order occurs twice; the small
  differences `ΔM` add up ⇒ the smallest order occurs twice);
* `δ = 2m - 3t < 0`: refuted (`triangleLeading_of_neg` of `...SeriesTriangle`);
* the variation hypothesis: `VarZ` implies that the limiting plus coordinates of the divided system
  are not all constant (`Mc_const_of_Pc_const`).

The case `δ ≥ 0` (TeX Section `sec:d2-tangent-finite-triangle`: square-class reduction and continuation for `δ > 0`, the
critical system for `δ = 0`) is the NAMED hypothesis `TriangleHigh P`, a statement about the
divided system `TriCore P t 0 0 δ` (nothing else is assumed).

Final statements: `TangentInertialModel.hA_lead` (the `hlead` of `hA_of_triangleLeading`) and
`TangentInertialModel.hA` (the `hA` of `no_complementary_pole`).

Also shared with `...SeriesTriangleTrue2`: order lemmas for Laurent series, the combinatorial
labelling lemmas `tri_labels`, `edge_cases`, `count_one_unique`, `count_zero`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

/-! ## Labels -/

/-- A transitive three-edge mask is a triangle `{i,j,k}`; the three edges at `l` are absent. -/
lemma tri_labels : ∀ c : Fin 64, maskCount (maskOfCode c) = 3 → IsTransMask (maskOfCode c) →
    ∃ i j k l : Fin 4, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) ∧
      maskOfCode c (edgeOfPair i j) = true ∧ maskOfCode c (edgeOfPair i k) = true ∧
      maskOfCode c (edgeOfPair j k) = true ∧ maskOfCode c (edgeOfPair i l) = false ∧
      maskOfCode c (edgeOfPair j l) = false ∧ maskOfCode c (edgeOfPair k l) = false := by
  decide +kernel

lemma count_one_unique : ∀ c : Fin 64, maskCount (maskOfCode c) = 1 →
    ∃ e, maskOfCode c e = true ∧ ∀ f, maskOfCode c f = true → f = e := by
  decide +kernel

lemma count_zero : ∀ c : Fin 64, maskCount (maskOfCode c) = 0 → ∀ e, maskOfCode c e = false := by
  decide +kernel

lemma edge_cases : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → ∀ e : Fin 6,
    e = edgeOfPair i j ∨ e = edgeOfPair i k ∨ e = edgeOfPair j k ∨ e = edgeOfPair i l ∨
      e = edgeOfPair j l ∨ e = edgeOfPair k l := by
  decide

lemma edgeOfPair_ne_of_ne : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    edgeOfPair i j ≠ edgeOfPair i k ∧ edgeOfPair i j ≠ edgeOfPair j k ∧
      edgeOfPair i k ≠ edgeOfPair j k := by
  decide

/-! ## Orders of Laurent series -/

section Orders

variable {F : Type*} [Field F]

lemma orderTop_eq_zero_of_coeff {x : LaurentSeries F} (h0 : 0 ≤ x.orderTop)
    (hc : x.coeff 0 ≠ 0) : x.orderTop = 0 :=
  le_antisymm (by exact_mod_cast HahnSeries.orderTop_le_of_coeff_ne_zero hc) h0

lemma one_le_orderTop_of_coeff {x : LaurentSeries F} (h0 : 0 ≤ x.orderTop)
    (hc : x.coeff 0 = 0) : ((1 : ℤ) : WithTop ℤ) ≤ x.orderTop := by
  by_cases hx : x = 0
  · rw [hx, HahnSeries.orderTop_zero]; exact le_top
  · have ho := HahnSeries.order_eq_orderTop_of_ne_zero hx
    rw [← ho] at h0 ⊢
    have h1 : (0 : ℤ) ≤ x.order := by exact_mod_cast h0
    have h2 : x.order ≠ 0 := fun h =>
      hx (HahnSeries.coeff_order_eq_zero.mp (by rw [h]; exact hc))
    exact_mod_cast (by omega : (1 : ℤ) ≤ x.order)

/-- `r² Z = 1` and `ord r = -n` give `ord Z = 2n`. -/
lemma orderTop_of_sq_mul {r Z : LaurentSeries F} {n : ℕ} (h : r ^ 2 * Z = 1)
    (hr : r.orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ)) :
    Z.orderTop = ((2 * (n : ℤ) : ℤ) : WithTop ℤ) := by
  have hZ : Z ≠ 0 := by rintro rfl; simp at h
  have ho := HahnSeries.order_eq_orderTop_of_ne_zero hZ
  have e := congrArg HahnSeries.orderTop h
  rw [HahnSeries.orderTop_mul, pow_two, HahnSeries.orderTop_mul, hr, ← ho,
    HahnSeries.orderTop_one] at e
  rw [← ho]
  have e' : (-(n : ℤ)) + (-(n : ℤ)) + Z.order = 0 := by exact_mod_cast e
  exact_mod_cast (by omega : Z.order = 2 * (n : ℤ))

/-- a sole largest pole contradicts a regular sum. -/
lemma no_sole_pole {x y w : LaurentSeries F} (hy : x.orderTop < y.orderTop)
    (hw : x.orderTop < w.orderTop) (hx : x.orderTop < 0) : ¬ 0 ≤ (x + (y + w)).orderTop := by
  have h1 : x.orderTop < (y + w).orderTop :=
    lt_of_lt_of_le (lt_min hy hw) HahnSeries.min_orderTop_le_orderTop_add
  rw [HahnSeries.orderTop_add_eq_left h1]; exact not_le.mpr hx

lemma le_orderTop_add {x y : LaurentSeries F} {k : WithTop ℤ} (hx : k ≤ x.orderTop)
    (hy : k ≤ y.orderTop) : k ≤ (x + y).orderTop :=
  (le_min hx hy).trans HahnSeries.min_orderTop_le_orderTop_add

lemma le_orderTop_sub {x y : LaurentSeries F} {k : WithTop ℤ} (hx : k ≤ x.orderTop)
    (hy : k ≤ y.orderTop) : k ≤ (x - y).orderTop := by
  rw [sub_eq_add_neg]
  exact le_orderTop_add hx (by rw [HahnSeries.orderTop_neg]; exact hy)

end Orders

section Core

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

/-- **Named hypothesis (not proved in this file): Section 4.12 with `δ = 2m - 3t ≥ 0`** (TeX Section `sec:d2-tangent-finite-triangle`). For the
divided system of an isolated nontrue triangle `{0,1,2}` (three interior lengths of common order
`t`, distinct limiting plus coordinates, Newton's equations `D² x = z^δ · force`) whose limiting
plus coordinates are not all constant, there is a contradiction. -/
def TriangleHigh (P : FlowCoeff C F) : Prop :=
  ∀ (t b : ℕ) (K : TriCore P t 0 0 b), ev (K.pp 1 - K.pp 0) ≠ 0 → ev (K.pp 2 - K.pp 0) ≠ 0 →
    ev (K.pp 2 - K.pp 1) ≠ 0 → ¬ (∀ i, P.d (ev (K.pp i)) = 0) → False

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

omit [CharZero C] in
/-- the three interior reciprocals have a regular sum. -/
theorem potential_orders (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 3 → 0 ≤ (T.rr e).orderTop) :
    0 ≤ (T.rr 0 + (T.rr 1 + T.rr 3)).orderTop := by
  have hU := T.hU
  rw [Fin.sum_univ_six] at hU
  have e : T.rr 0 + (T.rr 1 + T.rr 3) =
      HahnSeries.C (algebraMap C F T.U) - (T.rr 2 + T.rr 4 + T.rr 5) := by
    rw [← hU]; ring
  rw [e]
  exact orderTop_sub_nonneg (orderTop_C_nonneg _)
    (orderTop_add_nonneg (orderTop_add_nonneg (hext 2 (by decide) (by decide) (by decide))
      (hext 4 (by decide) (by decide) (by decide))) (hext 5 (by decide) (by decide) (by decide)))

omit [CharZero C] in
/-- order of the small difference on an edge with a pole of order `n` and distinct limiting plus
coordinates. -/
theorem dq_order {n : ℕ} (e : Fin 6) (hr : (T.rr e).orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ))
    (hP : T.Pc (sqDistPair e).2 - T.Pc (sqDistPair e).1 ≠ 0) :
    (T.q (sqDistPair e).2 - T.q (sqDistPair e).1).orderTop = ((2 * (n : ℤ) : ℤ) : WithTop ℤ) := by
  have h := orderTop_of_sq_mul (T.hZr e) hr
  have hp : (T.p (sqDistPair e).2 - T.p (sqDistPair e).1).orderTop = 0 :=
    orderTop_eq_zero_of_coeff (orderTop_sub_nonneg (T.hp_reg _) (T.hp_reg _))
      (by rw [HahnSeries.coeff_sub]; exact hP)
  rw [HahnSeries.orderTop_mul, hp, zero_add] at h
  exact h

omit [CharZero C] in
/-- a pole on an edge with distinct limiting plus coordinates: equal limiting minus coordinates. -/
theorem Mc_eq_of_pole (e : Fin 6) (hr : (T.rr e).orderTop < 0)
    (hP : T.Pc (sqDistPair e).2 - T.Pc (sqDistPair e).1 ≠ 0) :
    T.Mc (sqDistPair e).2 = T.Mc (sqDistPair e).1 := by
  have h := (T.pole_iff_coeff e).mp hr
  rw [T.coeff_Zs] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hP)

omit [CharZero C] in
/-- **Common order of an isolated nontrue triangle** (TeX Section `sec:d2-tangent-finite-graphs`). -/
theorem tri_orders {n0 n1 n3 : ℕ}
    (hr0 : (T.rr 0).orderTop = ((-(n0 : ℤ) : ℤ) : WithTop ℤ))
    (hr1 : (T.rr 1).orderTop = ((-(n1 : ℤ) : ℤ) : WithTop ℤ))
    (hr3 : (T.rr 3).orderTop = ((-(n3 : ℤ) : ℤ) : WithTop ℤ))
    (hn0 : 0 < n0) (hn1 : 0 < n1) (hn3 : 0 < n3)
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 3 → 0 ≤ (T.rr e).orderTop)
    (h01 : T.Pc 1 - T.Pc 0 ≠ 0) (h02 : T.Pc 2 - T.Pc 0 ≠ 0) (h12 : T.Pc 2 - T.Pc 1 ≠ 0) :
    n0 = n1 ∧ n1 = n3 := by
  have d0 : (T.q 1 - T.q 0).orderTop = ((2 * (n0 : ℤ) : ℤ) : WithTop ℤ) := T.dq_order 0 hr0 h01
  have d1 : (T.q 2 - T.q 0).orderTop = ((2 * (n1 : ℤ) : ℤ) : WithTop ℤ) := T.dq_order 1 hr1 h02
  have d3 : (T.q 2 - T.q 1).orderTop = ((2 * (n3 : ℤ) : ℤ) : WithTop ℤ) := T.dq_order 3 hr3 h12
  have pot := T.potential_orders hext
  -- the largest order occurs twice
  have M0 : ¬(n1 < n0 ∧ n3 < n0) := by
    rintro ⟨a, b⟩
    refine no_sole_pole (x := T.rr 0) (y := T.rr 1) (w := T.rr 3) ?_ ?_ ?_ pot
    · rw [hr0, hr1]; exact_mod_cast (by omega : -(n0 : ℤ) < -(n1 : ℤ))
    · rw [hr0, hr3]; exact_mod_cast (by omega : -(n0 : ℤ) < -(n3 : ℤ))
    · rw [hr0]; exact_mod_cast (by omega : -(n0 : ℤ) < 0)
  have M1 : ¬(n0 < n1 ∧ n3 < n1) := by
    rintro ⟨a, b⟩
    have e : T.rr 0 + (T.rr 1 + T.rr 3) = T.rr 1 + (T.rr 0 + T.rr 3) := by ring
    rw [e] at pot
    refine no_sole_pole ?_ ?_ ?_ pot
    · rw [hr0, hr1]; exact_mod_cast (by omega : -(n1 : ℤ) < -(n0 : ℤ))
    · rw [hr1, hr3]; exact_mod_cast (by omega : -(n1 : ℤ) < -(n3 : ℤ))
    · rw [hr1]; exact_mod_cast (by omega : -(n1 : ℤ) < 0)
  have M3 : ¬(n0 < n3 ∧ n1 < n3) := by
    rintro ⟨a, b⟩
    have e : T.rr 0 + (T.rr 1 + T.rr 3) = T.rr 3 + (T.rr 0 + T.rr 1) := by ring
    rw [e] at pot
    refine no_sole_pole ?_ ?_ ?_ pot
    · rw [hr0, hr3]; exact_mod_cast (by omega : -(n3 : ℤ) < -(n0 : ℤ))
    · rw [hr1, hr3]; exact_mod_cast (by omega : -(n3 : ℤ) < -(n1 : ℤ))
    · rw [hr3]; exact_mod_cast (by omega : -(n3 : ℤ) < 0)
  -- the smallest order occurs twice
  have m0 : ¬(n0 < n1 ∧ n0 < n3) := by
    rintro ⟨a, b⟩
    have e : T.q 1 - T.q 0 = (T.q 2 - T.q 0) - (T.q 2 - T.q 1) := by ring
    have h := le_orderTop_sub (k := ((2 * (n0 : ℤ) + 1 : ℤ) : WithTop ℤ))
      (x := T.q 2 - T.q 0) (y := T.q 2 - T.q 1)
      (by rw [d1]; exact_mod_cast (by omega : 2 * (n0 : ℤ) + 1 ≤ 2 * (n1 : ℤ)))
      (by rw [d3]; exact_mod_cast (by omega : 2 * (n0 : ℤ) + 1 ≤ 2 * (n3 : ℤ)))
    rw [← e, d0] at h
    have h' : 2 * (n0 : ℤ) + 1 ≤ 2 * (n0 : ℤ) := by exact_mod_cast h
    omega
  have m1 : ¬(n1 < n0 ∧ n1 < n3) := by
    rintro ⟨a, b⟩
    have e : T.q 2 - T.q 0 = (T.q 1 - T.q 0) + (T.q 2 - T.q 1) := by ring
    have h := le_orderTop_add (k := ((2 * (n1 : ℤ) + 1 : ℤ) : WithTop ℤ))
      (x := T.q 1 - T.q 0) (y := T.q 2 - T.q 1)
      (by rw [d0]; exact_mod_cast (by omega : 2 * (n1 : ℤ) + 1 ≤ 2 * (n0 : ℤ)))
      (by rw [d3]; exact_mod_cast (by omega : 2 * (n1 : ℤ) + 1 ≤ 2 * (n3 : ℤ)))
    rw [← e, d1] at h
    have h' : 2 * (n1 : ℤ) + 1 ≤ 2 * (n1 : ℤ) := by exact_mod_cast h
    omega
  have m3 : ¬(n3 < n0 ∧ n3 < n1) := by
    rintro ⟨a, b⟩
    have e : T.q 2 - T.q 1 = (T.q 2 - T.q 0) - (T.q 1 - T.q 0) := by ring
    have h := le_orderTop_sub (k := ((2 * (n3 : ℤ) + 1 : ℤ) : WithTop ℤ))
      (x := T.q 2 - T.q 0) (y := T.q 1 - T.q 0)
      (by rw [d1]; exact_mod_cast (by omega : 2 * (n3 : ℤ) + 1 ≤ 2 * (n1 : ℤ)))
      (by rw [d0]; exact_mod_cast (by omega : 2 * (n3 : ℤ) + 1 ≤ 2 * (n0 : ℤ)))
    rw [← e, d3] at h
    have h' : 2 * (n3 : ℤ) + 1 ≤ 2 * (n3 : ℤ) := by exact_mod_cast h
    omega
  omega

/-- if the limiting plus coordinates are constant and bodies `0,1,2` share the limiting minus
coordinate, the limiting minus coordinates are constant (inertia). -/
theorem Mc_const_of_Pc_const (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0)
    (hP3 : P.d (T.Pc 3) = 0) : ∀ i, P.d (T.Mc i) = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have sP := T.sum_Pc
  have sM := T.sum_Mc
  have sI := T.sum_Pc_mul_Mc
  rw [Fin.sum_univ_four] at sP sM sI
  rw [hM1, hM2] at sM sI
  have hM3 : T.Mc 3 = -3 * T.Mc 0 := by linear_combination sM
  have hI : -4 * (T.Pc 3 * T.Mc 0) = 1 := by
    rw [hM3] at sI
    linear_combination sI - T.Mc 0 * sP
  have hP30 : T.Pc 3 ≠ 0 := by
    intro h0; rw [h0, zero_mul, mul_zero] at hI; exact zero_ne_one hI
  have e := congrArg P.d hI
  rw [Derivation.map_one_eq_zero, Derivation.leibniz, Derivation.leibniz, hP3] at e
  simp only [smul_eq_mul, mul_zero, add_zero] at e
  have h4 : P.d (-4 : F) = 0 := by
    rw [show (-4 : F) = algebraMap C F (-4) by rw [map_neg, map_ofNat]]; exact P.d_algebraMap _
  rw [h4, mul_zero, add_zero] at e
  have e0 : P.d (T.Mc 0) = 0 := by
    have e1 : (-4 * T.Pc 3) * P.d (T.Mc 0) = 0 := by linear_combination e
    exact (mul_eq_zero.mp e1).resolve_left (mul_ne_zero (by norm_num) hP30)
  intro i
  fin_cases i
  · exact e0
  · show P.d (T.Mc 1) = 0
    rw [hM1]; exact e0
  · show P.d (T.Mc 2) = 0
    rw [hM2]; exact e0
  · show P.d (T.Mc 3) = 0
    rw [hM3, Derivation.leibniz, e0]
    have h3 : P.d (-3 : F) = 0 := by
      rw [show (-3 : F) = algebraMap C F (-3) by rw [map_neg, map_ofNat]]; exact P.d_algebraMap _
    rw [h3]; simp

variable [IsAlgClosed C]

/-- **Section 4.12 for a fixed labelling**: triangle `{0,1,2}` (poles of `rr 0`, `rr 1`, `rr 3`
only), distinct limiting plus coordinates. -/
theorem triangle_fixed (hvar : T.VarZ) (hhigh : TriangleHigh P)
    (hp0 : (T.rr 0).orderTop < 0) (hp1 : (T.rr 1).orderTop < 0) (hp3 : (T.rr 3).orderTop < 0)
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 3 → 0 ≤ (T.rr e).orderTop)
    (h01 : T.Pc 1 - T.Pc 0 ≠ 0) (h02 : T.Pc 2 - T.Pc 0 ≠ 0) (h12 : T.Pc 2 - T.Pc 1 ≠ 0) :
    False := by
  obtain ⟨n0, hn0, hr0⟩ := T.exists_pole_order hp0
  obtain ⟨n1, hn1, hr1⟩ := T.exists_pole_order hp1
  obtain ⟨n3, hn3, hr3⟩ := T.exists_pole_order hp3
  obtain ⟨e01, e13⟩ := T.tri_orders hr0 hr1 hr3 hn0 hn1 hn3 hext h01 h02 h12
  subst e01
  subst e13
  rcases lt_or_ge (2 * m) (3 * (n0 : ℤ)) with hneg | hpos
  · exact (T.triangleLeading_of_neg hn0 hr0 hr1 hr3 hext h01 h02 hneg).false
  · obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = 2 * m - 3 * (n0 : ℤ) :=
      ⟨(2 * m - 3 * (n0 : ℤ)).toNat, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨K, hp, -⟩ := T.exists_triCore (ℓ := 0) hn0 hr0 hr1 hr3 hext 0 b
      (by push_cast; omega)
    refine hhigh n0 b K ?_ ?_ ?_ ?_
    · rw [map_sub, T.ev_eq_Pc (hp 1), T.ev_eq_Pc (hp 0)]; exact h01
    · rw [map_sub, T.ev_eq_Pc (hp 2), T.ev_eq_Pc (hp 0)]; exact h02
    · rw [map_sub, T.ev_eq_Pc (hp 2), T.ev_eq_Pc (hp 1)]; exact h12
    · intro hc
      have hPc : ∀ i, P.d (T.Pc i) = 0 := fun i => by rw [← T.ev_eq_Pc (hp i)]; exact hc i
      have hM1 : T.Mc 1 = T.Mc 0 := T.Mc_eq_of_pole 0 hp0 h01
      have hM2 : T.Mc 2 = T.Mc 0 := T.Mc_eq_of_pole 1 hp1 h02
      exact hvar.not_const ⟨hPc, T.Mc_const_of_Pc_const hM1 hM2 (hPc 3)⟩

/-- Section 4.12 for bodies `i, j, k` sharing the limiting minus coordinate. -/
theorem triangle_labelled (hvar : T.VarZ) (hhigh : TriangleHigh P) (i j k l : Fin 4)
    (hd : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)
    (hM1 : T.Mc i = T.Mc j) (hM2 : T.Mc i = T.Mc k)
    (hMl : T.Mc i ≠ T.Mc l ∧ T.Mc j ≠ T.Mc l ∧ T.Mc k ≠ T.Mc l)
    (hP : T.Pc i ≠ T.Pc j ∧ T.Pc i ≠ T.Pc k ∧ T.Pc j ≠ T.Pc k)
    (hPl : T.Pc i ≠ T.Pc l ∧ T.Pc j ≠ T.Pc l ∧ T.Pc k ≠ T.Pc l) : False := by
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := hd
  obtain ⟨σ, s0, s1, s2, s3⟩ := exists_perm_of_ne i j k l hij hik hil hjk hjl hkl
  have P0 : (T.relabel σ).Pc 0 = T.Pc i := by rw [relabel_Pc, s0]
  have P1 : (T.relabel σ).Pc 1 = T.Pc j := by rw [relabel_Pc, s1]
  have P2 : (T.relabel σ).Pc 2 = T.Pc k := by rw [relabel_Pc, s2]
  have P3 : (T.relabel σ).Pc 3 = T.Pc l := by rw [relabel_Pc, s3]
  have M0 : (T.relabel σ).Mc 0 = T.Mc i := by rw [relabel_Mc, s0]
  have M1 : (T.relabel σ).Mc 1 = T.Mc j := by rw [relabel_Mc, s1]
  have M2 : (T.relabel σ).Mc 2 = T.Mc k := by rw [relabel_Mc, s2]
  have M3 : (T.relabel σ).Mc 3 = T.Mc l := by rw [relabel_Mc, s3]
  have pole : ∀ e : Fin 6, (T.relabel σ).Mc (sqDistPair e).2 = (T.relabel σ).Mc (sqDistPair e).1 →
      ((T.relabel σ).rr e).orderTop < 0 := by
    intro e h
    rw [(T.relabel σ).pole_iff_coeff, (T.relabel σ).coeff_Zs, h, sub_self, mul_zero]
  have reg : ∀ e : Fin 6,
      (T.relabel σ).Pc (sqDistPair e).2 ≠ (T.relabel σ).Pc (sqDistPair e).1 →
      (T.relabel σ).Mc (sqDistPair e).2 ≠ (T.relabel σ).Mc (sqDistPair e).1 →
      0 ≤ ((T.relabel σ).rr e).orderTop := by
    intro e h1 h2
    by_contra hlt
    rw [not_le, (T.relabel σ).pole_iff_coeff, (T.relabel σ).coeff_Zs] at hlt
    rcases mul_eq_zero.mp hlt with h | h
    · exact h1 (sub_eq_zero.mp h)
    · exact h2 (sub_eq_zero.mp h)
  refine (T.relabel σ).triangle_fixed ((T.varZ_relabel σ).mpr hvar) hhigh
    (pole 0 ?_) (pole 1 ?_) (pole 3 ?_) ?_ ?_ ?_ ?_
  · show (T.relabel σ).Mc 1 = (T.relabel σ).Mc 0
    rw [M0, M1]; exact hM1.symm
  · show (T.relabel σ).Mc 2 = (T.relabel σ).Mc 0
    rw [M0, M2]; exact hM2.symm
  · show (T.relabel σ).Mc 2 = (T.relabel σ).Mc 1
    rw [M1, M2]; exact hM2.symm.trans hM1
  · intro e h0 h1 h3
    fin_cases e
    · exact absurd rfl h0
    · exact absurd rfl h1
    · refine reg 2 ?_ ?_
      · show (T.relabel σ).Pc 3 ≠ (T.relabel σ).Pc 0
        rw [P0, P3]; exact hPl.1.symm
      · show (T.relabel σ).Mc 3 ≠ (T.relabel σ).Mc 0
        rw [M0, M3]; exact hMl.1.symm
    · exact absurd rfl h3
    · refine reg 4 ?_ ?_
      · show (T.relabel σ).Pc 3 ≠ (T.relabel σ).Pc 1
        rw [P1, P3]; exact hPl.2.1.symm
      · show (T.relabel σ).Mc 3 ≠ (T.relabel σ).Mc 1
        rw [M1, M3]; exact hMl.2.1.symm
    · refine reg 5 ?_ ?_
      · show (T.relabel σ).Pc 3 ≠ (T.relabel σ).Pc 2
        rw [P2, P3]; exact hPl.2.2.symm
      · show (T.relabel σ).Mc 3 ≠ (T.relabel σ).Mc 2
        rw [M2, M3]; exact hMl.2.2.symm
  · rw [P0, P1]; exact sub_ne_zero.mpr hP.1.symm
  · rw [P0, P2]; exact sub_ne_zero.mpr hP.2.1.symm
  · rw [P1, P2]; exact sub_ne_zero.mpr hP.2.2.symm

/-- Section 4.12 when the limiting MINUS coordinates carry the triangle. -/
theorem triangle_minus [DecidableEq F] (hvar : T.VarZ) (hhigh : TriangleHigh P)
    (h3 : maskCount (eqMask T.Mc) = 3) (htr : IsTransMask (eqMask T.Mc))
    (h0 : maskCount (eqMask T.Pc) = 0) : False := by
  have hcM : maskOfCode (codeOfMask (eqMask T.Mc)) = eqMask T.Mc :=
    funext (maskOfCode_codeOfMask _)
  have hcP : maskOfCode (codeOfMask (eqMask T.Pc)) = eqMask T.Pc :=
    funext (maskOfCode_codeOfMask _)
  obtain ⟨i, j, k, l, hd, a1, a2, a3, a4, a5, a6⟩ :=
    tri_labels (codeOfMask (eqMask T.Mc)) (by rw [hcM]; exact h3) (by rw [hcM]; exact htr)
  rw [hcM] at a1 a2 a3 a4 a5 a6
  have hz := count_zero (codeOfMask (eqMask T.Pc)) (by rw [hcP]; exact h0)
  rw [hcP] at hz
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := hd
  rw [eqMask_edgeOfPair _ hij, decide_eq_true_iff] at a1
  rw [eqMask_edgeOfPair _ hik, decide_eq_true_iff] at a2
  rw [eqMask_edgeOfPair _ hil, decide_eq_false_iff_not] at a4
  rw [eqMask_edgeOfPair _ hjl, decide_eq_false_iff_not] at a5
  rw [eqMask_edgeOfPair _ hkl, decide_eq_false_iff_not] at a6
  have hPne : ∀ a b : Fin 4, a ≠ b → T.Pc a ≠ T.Pc b := by
    intro a b hab
    have := hz (edgeOfPair a b)
    rw [eqMask_edgeOfPair _ hab, decide_eq_false_iff_not] at this
    exact this
  exact T.triangle_labelled hvar hhigh i j k l ⟨hij, hik, hil, hjk, hjl, hkl⟩ a1 a2 ⟨a4, a5, a6⟩
    ⟨hPne _ _ hij, hPne _ _ hik, hPne _ _ hjk⟩ ⟨hPne _ _ hil, hPne _ _ hjl, hPne _ _ hkl⟩

/-- **`hA` of `no_complementary_pole`** for an inertial tangential model (`P := T.Pc`,
`M := T.Mc`), conditional on `VarZ` (proved at curve places, `DimTwoCount.varZ_of_distanceCurve`)
and on the named case `TriangleHigh P` (`δ ≥ 0`). -/
theorem hA [DecidableEq F] (hvar : T.VarZ) (hhigh : TriangleHigh P) :
    PatternA (eqMask T.Pc) (eqMask T.Mc) → False := by
  rintro (⟨h3, htr, h0⟩ | ⟨h3, htr, h0⟩)
  · exact T.swap.triangle_minus (T.varZ_swap.mpr hvar) hhigh h3 htr h0
  · exact T.triangle_minus hvar hhigh h3 htr h0

/-- The `hlead` of `hA_of_triangleLeading` (same hypotheses as `hA`). -/
theorem hA_lead [DecidableEq F] (hvar : T.VarZ) (hhigh : TriangleHigh P) :
    PatternA (eqMask T.Pc) (eqMask T.Mc) → TriangleLeading P :=
  fun h => (T.hA hvar hhigh h).elim

end TangentInertialModel

end Core

end DimTwoTangent
end Saari.EqualMass
