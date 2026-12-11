import Saari.EqualMassDimTwo.TangentPoint

/-!
# Equal-Mass (`no_dim_two`, D2.6): algebraic functions of the flow-box time (`0 sorry`)

Tools for the algebraic proof of `CriticalStarExclusion` (`saari_equal_mass.tex` Section 4.10).

For a coefficient field `P : FlowCoeff C F` (derivation `d`, time `ξ`, `d ξ = 1`):

* `P.algCl : Subfield F`, the elements of `F` algebraic over `C[ξ]`; it contains the constants and
  `ξ`, is closed under square roots (`algCl_of_sq`) and under the derivation (`algCl_d`, implicit
  differentiation of a polynomial relation of minimal degree);
* `FlowPoint.not_flat`: a nonzero element of `P.algCl` is not divisible by every power of the
  local coordinate `t = ξ - x₀` in the valuation ring of a point (a function field of one variable
  has only discrete places; done by hand with the constant coefficient of a polynomial relation);
* `Hol pt x`: `x` and all its derivatives are integral at the point; `Val pt x c`: moreover `x`
  has the value `c` at the point.  Closure under ring operations, inverses and square roots of
  units;
* `FlowPoint.flat_of_logDeriv`: if `d a = f a` with `f` holomorphic and `a = t ^ (k+1) h` with `h`
  holomorphic, then `a` is divisible by every power of `t`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

set_option linter.unusedSectionVars false

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

namespace FlowCoeff

variable (P : FlowCoeff C F)

/-- evaluation of polynomials at the time coordinate. -/
noncomputable def φ : C[X] →+* F := (aeval (R := C) P.ξ : C[X] →ₐ[C] F)

theorem φ_apply (c : C[X]) : P.φ c = aeval P.ξ c := rfl

theorem φ_injective : Function.Injective P.φ := P.aeval_xi_injective

/-- `C[ξ] → F` as an algebra structure (local use only). -/
@[reducible] noncomputable def polyAlgebra : Algebra C[X] F := P.φ.toAlgebra

/-- The elements of `F` algebraic over `C[ξ]`. -/
noncomputable def algCl : Subfield F :=
  letI := P.polyAlgebra
  { (Subalgebra.algebraicClosure C[X] F).toSubring with
    inv_mem' := fun _ hx => IsAlgebraic.inv hx }

theorem mem_algCl_iff {x : F} :
    x ∈ P.algCl ↔ ∃ p : C[X][X], p ≠ 0 ∧ p.eval₂ P.φ x = 0 := Iff.rfl

theorem algCl_aeval (R : C[X]) : aeval P.ξ R ∈ P.algCl := by
  let _ := P.polyAlgebra
  exact (isAlgebraic_algebraMap R : IsAlgebraic C[X] (algebraMap C[X] F R))

theorem algCl_const (a : C) : algebraMap C F a ∈ P.algCl := by
  have := P.algCl_aeval (Polynomial.C a)
  simpa using this

theorem algCl_xi : P.ξ ∈ P.algCl := by
  have := P.algCl_aeval X
  simpa using this

theorem algCl_ofNat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : F) ∈ P.algCl := by
  rw [← map_ofNat (algebraMap C F) n]; exact P.algCl_const _

theorem algCl_of_sq {x : F} (h : x ^ 2 ∈ P.algCl) : x ∈ P.algCl := by
  let _ := P.polyAlgebra
  exact IsAlgebraic.of_pow (R := C[X]) (n := 2) (by norm_num) h

theorem eval₂_mem_algCl (p : C[X][X]) {x : F} (hx : x ∈ P.algCl) : p.eval₂ P.φ x ∈ P.algCl := by
  rw [eval₂_eq_sum_range]
  exact P.algCl.sum_mem fun i _ => P.algCl.mul_mem (P.algCl_aeval _) (P.algCl.pow_mem hx i)

/-- implicit differentiation, up to the algebraic closure. -/
theorem d_eval₂_sub_mem (p : C[X][X]) {x : F} (hx : x ∈ P.algCl) :
    P.d (p.eval₂ P.φ x) - (derivative p).eval₂ P.φ x * P.d x ∈ P.algCl := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : P.d ((p + q).eval₂ P.φ x) - (derivative (p + q)).eval₂ P.φ x * P.d x =
        (P.d (p.eval₂ P.φ x) - (derivative p).eval₂ P.φ x * P.d x) +
        (P.d (q.eval₂ P.φ x) - (derivative q).eval₂ P.φ x * P.d x) := by
      rw [eval₂_add, derivative_add, eval₂_add, map_add]; ring
    rw [e]; exact P.algCl.add_mem hp hq
  | monomial n c =>
    have e : P.d ((monomial n c).eval₂ P.φ x) - (derivative (monomial n c)).eval₂ P.φ x * P.d x =
        aeval P.ξ (derivative c) * x ^ n := by
      rw [eval₂_monomial, derivative_monomial, eval₂_monomial, P.d.leibniz, P.d.leibniz_pow,
        P.φ_apply, P.d_aeval, map_mul, map_natCast]
      simp only [smul_eq_mul, nsmul_eq_mul, P.φ_apply]
      ring
    rw [e]; exact P.algCl.mul_mem (P.algCl_aeval _) (P.algCl.pow_mem hx n)

/-- **The algebraic closure of `C(ξ)` is a differential subfield.** -/
theorem algCl_d {x : F} (hx : x ∈ P.algCl) : P.d x ∈ P.algCl := by
  obtain ⟨p, hp0, hp⟩ := P.mem_algCl_iff.mp hx
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    have key := P.d_eval₂_sub_mem p hx
    rw [hp, map_zero, zero_sub] at key
    by_cases hq : (derivative p).eval₂ P.φ x = 0
    · by_cases hq0 : derivative p = 0
      · exfalso
        have hdeg := Polynomial.derivative_eq_zero.mp hq0
        rw [eq_C_of_natDegree_eq_zero hdeg, eval₂_C] at hp
        have hc : p.coeff 0 = 0 := P.φ_injective (by rw [hp, map_zero])
        apply hp0
        rw [eq_C_of_natDegree_eq_zero hdeg, hc, map_zero]
      · have hlt : (derivative p).natDegree < n := by
          rw [← hn]
          refine natDegree_derivative_lt ?_
          intro h0
          apply hq0
          rw [eq_C_of_natDegree_eq_zero h0, derivative_C]
        exact ih _ hlt _ hq0 hq rfl
    · have h1 : (derivative p).eval₂ P.φ x * P.d x ∈ P.algCl := by
        have := P.algCl.neg_mem key
        simpa using this
      have h2 := P.algCl.mul_mem (P.algCl.inv_mem (P.eval₂_mem_algCl (derivative p) hx)) h1
      rwa [← mul_assoc, inv_mul_cancel₀ hq, one_mul] at h2

end FlowCoeff

namespace FlowPoint

variable {P : FlowCoeff C F} {x₀ : C} (pt : FlowPoint P x₀)

theorem t_eq_aeval : pt.t = aeval P.ξ (X - Polynomial.C x₀) := by
  simp [FlowPoint.t]

theorem v_t_pos : 0 < pt.v pt.t := by
  rw [Valuation.pos_iff]; exact pt.t_ne_zero

/-- a nonzero polynomial in `ξ` is `t ^ j` times a unit. -/
theorem v_aeval_eq_pow {R : C[X]} (hR : R ≠ 0) : ∃ j : ℕ, pt.v (aeval P.ξ R) = pt.v pt.t ^ j := by
  obtain ⟨q, hq, hnd⟩ := R.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hR x₀
  refine ⟨R.rootMultiplicity x₀, ?_⟩
  have hq0 : q.eval x₀ ≠ 0 := by
    intro h
    exact hnd (dvd_iff_isRoot.mpr h)
  have e : aeval P.ξ R = pt.t ^ R.rootMultiplicity x₀ * aeval P.ξ q := by
    conv_lhs => rw [hq]
    rw [map_mul, map_pow, ← pt.t_eq_aeval]
  rw [e, map_mul, map_pow, pt.v_aeval_eq_one hq0, mul_one]

theorem v_eval₂_le (p : C[X][X]) {x : F} (hx : pt.v x ≤ 1) : pt.v (p.eval₂ P.φ x) ≤ 1 := by
  rw [pt.V.valuation_le_one_iff, eval₂_eq_sum_range]
  refine pt.V.toSubring.sum_mem fun i _ => ?_
  refine pt.V.toSubring.mul_mem ?_ (pt.V.toSubring.pow_mem ((pt.V.valuation_le_one_iff _).mp hx) i)
  exact (pt.V.valuation_le_one_iff _).mp (pt.v_aeval_le _)

/-- **A nonzero algebraic function is not flat at a point.** -/
theorem not_flat {x : F} (hx : x ∈ P.algCl) (hx0 : x ≠ 0) :
    ∃ k : ℕ, ¬ pt.v x ≤ pt.v pt.t ^ k := by
  obtain ⟨p, hp0, hp⟩ := P.mem_algCl_iff.mp hx
  obtain ⟨q, hq, hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp0 0
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h
    apply hnd
    rw [map_zero, sub_zero]
    exact X_dvd_iff.mpr h
  have hqx : q.eval₂ P.φ x = 0 := by
    rw [hq, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, map_zero, sub_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hx0)
  have hsplit : aeval P.ξ (q.coeff 0) = -(q.divX.eval₂ P.φ x * x) := by
    have h := congrArg (fun r => r.eval₂ P.φ x) (divX_mul_X_add q)
    simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C] at h
    rw [hqx] at h
    rw [← P.φ_apply]
    linear_combination h
  obtain ⟨j, hj⟩ := pt.v_aeval_eq_pow hq0
  refine ⟨j + 1, fun hle => ?_⟩
  have hx1 : pt.v x ≤ 1 := hle.trans (pow_le_one' pt.v_t.le _)
  have h1 : pt.v pt.t ^ j ≤ pt.v pt.t ^ (j + 1) := by
    rw [← hj, hsplit, Valuation.map_neg, map_mul]
    calc pt.v (q.divX.eval₂ P.φ x) * pt.v x ≤ 1 * pt.v x :=
          mul_le_mul' (pt.v_eval₂_le _ hx1) le_rfl
      _ = pt.v x := one_mul _
      _ ≤ _ := hle
  have hpos : 0 < pt.v pt.t ^ j := pow_pos pt.v_t_pos j
  have h2 : pt.v pt.t ^ (j + 1) < pt.v pt.t ^ j := by
    rw [pow_succ]
    calc pt.v pt.t ^ j * pt.v pt.t < pt.v pt.t ^ j * 1 :=
          mul_lt_mul_of_pos_left pt.v_t hpos
      _ = _ := mul_one _
  exact absurd h1 (not_le.mpr h2)

/-! ## Holomorphic elements and their values -/

/-- `x` and all its derivatives are integral at the point. -/
def Hol (x : F) : Prop := ∀ n : ℕ, Sm pt.v P.d n x

/-- `x` is holomorphic at the point with value `c`. -/
def Val (x : F) (c : C) : Prop := pt.Hol x ∧ pt.v (x - algebraMap C F c) < 1

variable {pt}

theorem Hol.le_one {x : F} (h : pt.Hol x) : pt.v x ≤ 1 := (h 0)

theorem Hol.add {x y : F} (hx : pt.Hol x) (hy : pt.Hol y) : pt.Hol (x + y) :=
  fun n => (hx n).add (hy n)

theorem Hol.neg {x : F} (hx : pt.Hol x) : pt.Hol (-x) := fun n => (hx n).neg

theorem Hol.sub {x y : F} (hx : pt.Hol x) (hy : pt.Hol y) : pt.Hol (x - y) :=
  fun n => (hx n).sub (hy n)

theorem Hol.mul {x y : F} (hx : pt.Hol x) (hy : pt.Hol y) : pt.Hol (x * y) :=
  fun n => (hx n).mul (hy n)

theorem Hol.pow {x : F} (hx : pt.Hol x) (k : ℕ) : pt.Hol (x ^ k) :=
  fun n => (hx n).pow pt.v_const k

theorem Hol.deriv {x : F} (hx : pt.Hol x) : pt.Hol (P.d x) := fun n => (hx (n + 1)).deriv

theorem Hol.inv {x : F} (hx : pt.Hol x) (h1 : pt.v x = 1) : pt.Hol x⁻¹ :=
  fun n => (hx n).inv h1

theorem Hol.sqrt {β B : F} (hβ : β ^ 2 = B) (hB : pt.Hol B) (h1 : pt.v B = 1) : pt.Hol β :=
  fun n => Sm.sqrt pt.v_two pt.v_const hβ (hB n) h1

variable (pt)

theorem hol_const (a : C) : pt.Hol (algebraMap C F a) := fun n => Sm.const pt.v_const a n

theorem hol_aeval (R : C[X]) : pt.Hol (aeval P.ξ R) := fun n => pt.sm_aeval R n

theorem hol_t : pt.Hol pt.t := by rw [pt.t_eq_aeval]; exact pt.hol_aeval _

theorem hol_xi : pt.Hol P.ξ := by
  have := pt.hol_aeval X
  simpa using this

theorem hol_ofNat (n : ℕ) [n.AtLeastTwo] : pt.Hol (OfNat.ofNat n : F) := by
  rw [← map_ofNat (algebraMap C F) n]; exact pt.hol_const _

theorem val_const (a : C) : pt.Val (algebraMap C F a) a :=
  ⟨pt.hol_const a, by rw [sub_self, map_zero]; exact zero_lt_one⟩

theorem val_ofNat (n : ℕ) [n.AtLeastTwo] : pt.Val (OfNat.ofNat n : F) (OfNat.ofNat n) := by
  have := pt.val_const (OfNat.ofNat n)
  rwa [map_ofNat] at this

theorem val_one : pt.Val (1 : F) 1 := by
  have := pt.val_const 1
  rwa [map_one] at this

theorem val_t : pt.Val pt.t 0 := ⟨pt.hol_t, by rw [map_zero, sub_zero]; exact pt.v_t⟩

theorem val_t_mul {y : F} (hy : pt.Hol y) : pt.Val (pt.t * y) 0 :=
  ⟨pt.hol_t.mul hy, by rw [map_zero, sub_zero]; exact pt.v_t_mul_lt hy.le_one⟩

variable {pt}

theorem Val.hol {x : F} {c : C} (h : pt.Val x c) : pt.Hol x := h.1

theorem Val.congr {x : F} {c e : C} (h : pt.Val x c) (he : c = e) : pt.Val x e := he ▸ h

theorem Val.add {x y : F} {c e : C} (hx : pt.Val x c) (hy : pt.Val y e) :
    pt.Val (x + y) (c + e) := by
  refine ⟨hx.1.add hy.1, ?_⟩
  have : x + y - algebraMap C F (c + e) = (x - algebraMap C F c) + (y - algebraMap C F e) := by
    rw [map_add]; ring
  rw [this]
  exact lt_of_le_of_lt (pt.v.map_add _ _) (max_lt hx.2 hy.2)

theorem Val.neg {x : F} {c : C} (hx : pt.Val x c) : pt.Val (-x) (-c) := by
  refine ⟨hx.1.neg, ?_⟩
  have : -x - algebraMap C F (-c) = -(x - algebraMap C F c) := by rw [map_neg]; ring
  rw [this, Valuation.map_neg]
  exact hx.2

theorem Val.sub {x y : F} {c e : C} (hx : pt.Val x c) (hy : pt.Val y e) :
    pt.Val (x - y) (c - e) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hx.add hy.neg

theorem Val.mul {x y : F} {c e : C} (hx : pt.Val x c) (hy : pt.Val y e) :
    pt.Val (x * y) (c * e) := by
  refine ⟨hx.1.mul hy.1, ?_⟩
  have : x * y - algebraMap C F (c * e) =
      (x - algebraMap C F c) * y + algebraMap C F c * (y - algebraMap C F e) := by
    rw [map_mul]; ring
  rw [this]
  refine lt_of_le_of_lt (pt.v.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc pt.v (x - algebraMap C F c) * pt.v y ≤ pt.v (x - algebraMap C F c) * 1 :=
          mul_le_mul' le_rfl hy.1.le_one
      _ = _ := mul_one _
      _ < 1 := hx.2
  · rw [map_mul]
    calc pt.v (algebraMap C F c) * pt.v (y - algebraMap C F e)
          ≤ 1 * pt.v (y - algebraMap C F e) := mul_le_mul' (pt.v_const c) le_rfl
      _ = _ := one_mul _
      _ < 1 := hy.2

theorem Val.pow {x : F} {c : C} (hx : pt.Val x c) (k : ℕ) : pt.Val (x ^ k) (c ^ k) := by
  induction k with
  | zero => simpa using pt.val_one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hx

theorem Val.unit {x : F} {c : C} (hx : pt.Val x c) (hc : c ≠ 0) : pt.v x = 1 := by
  have : x = algebraMap C F c + (x - algebraMap C F c) := by ring
  rw [this, ← pt.v_const_eq_one hc]
  apply Valuation.map_add_eq_of_lt_left
  rw [pt.v_const_eq_one hc]
  exact hx.2

theorem Val.ne_zero {x : F} {c : C} (hx : pt.Val x c) (hc : c ≠ 0) : x ≠ 0 := by
  intro h
  have := hx.unit hc
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem Val.inv {x : F} {c : C} (hx : pt.Val x c) (hc : c ≠ 0) : pt.Val x⁻¹ c⁻¹ := by
  have hu := hx.unit hc
  have hx0 := hx.ne_zero hc
  have hc0 : algebraMap C F c ≠ 0 := by
    intro h
    have := pt.v_const_eq_one hc
    rw [h, map_zero] at this
    exact zero_ne_one this
  refine ⟨hx.1.inv hu, ?_⟩
  have : x⁻¹ - algebraMap C F c⁻¹ = -(x - algebraMap C F c) * x⁻¹ * algebraMap C F c⁻¹ := by
    rw [map_inv₀]; field_simp; ring
  rw [this, map_mul, map_mul, Valuation.map_neg, map_inv₀, hu, inv_one, mul_one]
  calc pt.v (x - algebraMap C F c) * pt.v (algebraMap C F c⁻¹)
        ≤ pt.v (x - algebraMap C F c) * 1 := mul_le_mul' le_rfl (pt.v_const _)
    _ = _ := mul_one _
    _ < 1 := hx.2

theorem Val.div {x y : F} {c e : C} (hx : pt.Val x c) (hy : pt.Val y e) (he : e ≠ 0) :
    pt.Val (x / y) (c / e) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact hx.mul (hy.inv he)

variable (pt)

/-- **Flatness from a regular logarithmic derivative.** If `d a = f a` with `f` holomorphic at
the point and `a = t ^ (k + 1) h` with `h` holomorphic, then `a` is divisible by every power of
`t` (a holomorphic nonvanishing exponential cannot vanish at the point). -/
theorem flat_of_logDeriv {a f : F} (hf : pt.Hol f) (hD : P.d a = f * a) :
    ∀ (j k : ℕ) (h : F), pt.Hol h → a = pt.t ^ (k + 1) * h →
      ∃ h' : F, pt.Hol h' ∧ a = pt.t ^ (k + 1 + j) * h' := by
  intro j
  induction j with
  | zero => intro k h hh ha; exact ⟨h, hh, ha⟩
  | succ j ih =>
    intro k h hh ha
    have hk0 : ((k + 1 : ℕ) : F) ≠ 0 := by
      have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hkc : ((k + 1 : ℕ) : F)⁻¹ = algebraMap C F (((k + 1 : ℕ) : C)⁻¹) := by
      rw [map_inv₀, map_natCast]
    have e1 : P.d a = ((k + 1 : ℕ) : F) * pt.t ^ k * h + pt.t ^ (k + 1) * P.d h := by
      rw [ha, P.d.leibniz, P.d.leibniz_pow, pt.d_t]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
    have e2 : pt.t ^ k * (((k + 1 : ℕ) : F) * h - pt.t * (f * h - P.d h)) = 0 := by
      have := e1.symm.trans hD
      rw [ha] at this
      linear_combination this
    have e3 : h = pt.t * ((f * h - P.d h) * ((k + 1 : ℕ) : F)⁻¹) := by
      have := (mul_eq_zero.mp e2).resolve_left (pow_ne_zero _ pt.t_ne_zero)
      field_simp
      linear_combination this
    have hh' : pt.Hol ((f * h - P.d h) * ((k + 1 : ℕ) : F)⁻¹) := by
      rw [hkc]
      exact ((hf.mul hh).sub hh.deriv).mul (pt.hol_const _)
    obtain ⟨h'', h1, h2⟩ := ih (k + 1) _ hh' (by rw [pow_succ pt.t (k + 1), mul_assoc, ← e3]; exact ha)
    exact ⟨h'', h1, by rw [h2]; ring⟩

/-- Under the hypotheses of `flat_of_logDeriv`, `v a ≤ v t ^ n` for every `n`. -/
theorem flat_of_logDeriv' {a f h : F} (hf : pt.Hol f) (hD : P.d a = f * a) (k : ℕ)
    (hh : pt.Hol h) (ha : a = pt.t ^ (k + 1) * h) (n : ℕ) : pt.v a ≤ pt.v pt.t ^ n := by
  obtain ⟨h', h1, h2⟩ := pt.flat_of_logDeriv hf hD n k h hh ha
  rw [h2, map_mul, map_pow]
  calc pt.v pt.t ^ (k + 1 + n) * pt.v h' ≤ pt.v pt.t ^ (k + 1 + n) * 1 :=
        mul_le_mul' le_rfl h1.le_one
    _ = pt.v pt.t ^ (k + 1 + n) := mul_one _
    _ ≤ pt.v pt.t ^ n := pow_le_pow_right_of_le_one' pt.v_t.le (by omega)

end FlowPoint

end DimTwoTangent
end Saari.EqualMass
