import Saari.EqualMassDimTwo.TangentCriticalAttachedA

/-!
# Equal-Mass (`no_dim_two`): the critical attached triangle in `C((T))` (`0 sorry`)

TeX Section 4.17 (`sec:d2-critical-attached`), at a Puiseux place over `ξ = ∞`: the system `CritAtt.Sys`
(the image of `AttachedCritical` under a `PuiseuxInfty` embedding) is contradictory.
All arguments are order / leading-coefficient comparisons (`CritAtt.Lead`).
-/

namespace Saari.EqualMass
namespace DimTwoTangent
namespace CritAtt

open HahnSeries

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {C : Type*} [Field C] [CharZero C]

local notation "cst" => (HahnSeries.C : C →+* LaurentSeries C)
local notation "∂" => DimTwoFlowBox.laurentDeriv C

/-- The critical attached-triangle system transported to `C((T))`:
`ξ = ξ₀ T^{-e} + …`, `p = s₀ ξ + c₀`, `q = p₀ - p`, `' = dl ξ`. -/
structure Sys (C : Type*) [Field C] [CharZero C] where
  e : ℤ
  he : 0 < e
  ξ : LaurentSeries C
  ξ₀ : C
  hξ₀ : ξ₀ ≠ 0
  hξ : Lead ξ (-e) ξ₀
  s₀ : C
  c₀ : C
  p₀ : C
  w : C
  hs₀ : s₀ ≠ 0
  hw : w ≠ 0
  p : LaurentSeries C
  q : LaurentSeries C
  A : LaurentSeries C
  B : LaurentSeries C
  Z : LaurentSeries C
  x : LaurentSeries C
  y : LaurentSeries C
  s : LaurentSeries C
  t : LaurentSeries C
  hp : p = HahnSeries.C s₀ * ξ + HahnSeries.C c₀
  hq : q = HahnSeries.C p₀ - p
  hA : dd ξ A = -(HahnSeries.C w * t⁻¹ ^ 3)
  hB : dd ξ B = -(HahnSeries.C w * t⁻¹ ^ 3)
  hZ : dd ξ Z = -(p * x⁻¹ ^ 3) - q * y⁻¹ ^ 3
  hx : x ^ 2 = p * A
  hy : y ^ 2 = q * B
  hs : s ^ 2 = (q - p) * (B - A)
  ht : t ^ 2 = HahnSeries.C w * Z
  x0 : x ≠ 0
  y0 : y ≠ 0
  s0 : s ≠ 0
  t0 : t ≠ 0
  hsum : x⁻¹ + y⁻¹ + s⁻¹ + t⁻¹ = 0

namespace Sys

variable (S : Sys C)

/-- The symmetry `(p, A, β₁₂) ↔ (q, B, β₁₃)`. -/
def swap : Sys C where
  e := S.e
  he := S.he
  ξ := S.ξ
  ξ₀ := S.ξ₀
  hξ₀ := S.hξ₀
  hξ := S.hξ
  s₀ := -S.s₀
  c₀ := S.p₀ - S.c₀
  p₀ := S.p₀
  w := S.w
  hs₀ := neg_ne_zero.mpr S.hs₀
  hw := S.hw
  p := S.q
  q := S.p
  A := S.B
  B := S.A
  Z := S.Z
  x := S.y
  y := S.x
  s := S.s
  t := S.t
  hp := by rw [S.hq, S.hp, map_neg, map_sub]; ring
  hq := by rw [S.hq]; ring
  hA := S.hB
  hB := S.hA
  hZ := by rw [S.hZ]; ring
  hx := S.hy
  hy := S.hx
  hs := by rw [S.hs]; ring
  ht := S.ht
  x0 := S.y0
  y0 := S.x0
  s0 := S.s0
  t0 := S.t0
  hsum := by rw [← S.hsum]; ring

theorem hξ' : ∂ S.ξ ≠ 0 := deriv_ne_zero S.he S.hξ₀ S.hξ

theorem lead_p : Lead S.p (-S.e) (S.s₀ * S.ξ₀) :=
  ((S.hξ.const_mul S.s₀).add ((Lead.const S.c₀).mono (by have := S.he; omega))).cast
    S.hp.symm rfl (by ring)

theorem lead_q : Lead S.q (-S.e) (-(S.s₀ * S.ξ₀)) :=
  (((Lead.const S.p₀).mono (by have := S.he; omega)).sub S.lead_p).cast S.hq.symm rfl (by ring)

theorem lead_qp : Lead (S.q - S.p) (-S.e) (-(S.s₀ * S.ξ₀) - S.s₀ * S.ξ₀) :=
  S.lead_q.sub S.lead_p

theorem π0 : S.s₀ * S.ξ₀ ≠ 0 := mul_ne_zero S.hs₀ S.hξ₀

theorem A0 : S.A ≠ 0 := by
  intro h
  have := S.hx
  rw [h, mul_zero] at this
  exact S.x0 (pow_eq_zero_iff two_ne_zero |>.mp this)

theorem B0 : S.B ≠ 0 := S.swap.A0

theorem V0 : S.B - S.A ≠ 0 := by
  intro h
  have := S.hs
  rw [h, mul_zero] at this
  exact S.s0 (pow_eq_zero_iff two_ne_zero |>.mp this)

theorem tinv : S.t⁻¹ = -(S.x⁻¹ + S.y⁻¹ + S.s⁻¹) := eq_neg_of_add_eq_zero_right S.hsum

theorem Z_eq : S.Z = HahnSeries.C S.w⁻¹ * S.t ^ 2 := by
  rw [S.ht, ← mul_assoc, ← map_mul, inv_mul_cancel₀ S.hw, map_one, one_mul]

/-- `V = B - A` is affine in `ξ`: either of order `-e`, or a nonzero constant. -/
theorem lead_V : ∃ (nV : ℤ) (V₀ : C), V₀ ≠ 0 ∧ Lead (S.B - S.A) nV V₀ ∧
    (nV = -S.e ∨ (nV = 0 ∧ S.B - S.A = HahnSeries.C V₀)) := by
  have h0 : dd S.ξ (S.B - S.A) = 0 := by rw [dd_sub, S.hA, S.hB, sub_self]
  obtain ⟨a, b, hab⟩ := eq_affine_of_dd_eq_zero S.hξ' h0
  by_cases ha : a = 0
  · rw [ha, map_zero, zero_mul, zero_add] at hab
    have hb : b ≠ 0 := by
      rintro rfl
      exact S.V0 (by rw [hab, map_zero])
    exact ⟨0, b, hb, hab ▸ Lead.const b, Or.inr ⟨rfl, hab⟩⟩
  · refine ⟨-S.e, a * S.ξ₀, mul_ne_zero ha S.hξ₀, ?_, Or.inl rfl⟩
    exact ((S.hξ.const_mul a).add ((Lead.const b).mono (by have := S.he; omega))).cast
      hab.symm rfl (by ring)

theorem lead_x {nA : ℤ} {A₀ : C} (hA : Lead S.A nA A₀) (hA0 : A₀ ≠ 0) :
    ∃ k β, 2 * k = nA - S.e ∧ β ^ 2 = S.s₀ * S.ξ₀ * A₀ ∧ β ≠ 0 ∧ Lead S.x k β := by
  obtain ⟨k, β, hk, hβ, hβ0, hx⟩ := lead_sqrt S.hx (S.lead_p.mul hA) (mul_ne_zero S.π0 hA0)
  exact ⟨k, β, by omega, hβ, hβ0, hx⟩

theorem lead_y {nB : ℤ} {B₀ : C} (hB : Lead S.B nB B₀) (hB0 : B₀ ≠ 0) :
    ∃ k β, 2 * k = nB - S.e ∧ β ^ 2 = -(S.s₀ * S.ξ₀) * B₀ ∧ β ≠ 0 ∧ Lead S.y k β := by
  obtain ⟨k, β, hk, hβ, hβ0, hx⟩ := lead_sqrt S.hy (S.lead_q.mul hB)
    (mul_ne_zero (neg_ne_zero.mpr S.π0) hB0)
  exact ⟨k, β, by omega, hβ, hβ0, hx⟩

theorem lead_s {nV : ℤ} {V₀ : C} (hV : Lead (S.B - S.A) nV V₀) (hV0 : V₀ ≠ 0) :
    ∃ k β, 2 * k = nV - S.e ∧ β ^ 2 = (-(S.s₀ * S.ξ₀) - S.s₀ * S.ξ₀) * V₀ ∧ β ≠ 0 ∧
      Lead S.s k β := by
  have h2 : -(S.s₀ * S.ξ₀) - S.s₀ * S.ξ₀ ≠ 0 := by
    intro h
    have : (2 : C) * (S.s₀ * S.ξ₀) = 0 := by linear_combination -h
    exact S.π0 ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  obtain ⟨k, β, hk, hβ, hβ0, hx⟩ := lead_sqrt S.hs (S.lead_qp.mul hV) (mul_ne_zero h2 hV0)
  exact ⟨k, β, by omega, hβ, hβ0, hx⟩

end Sys

section Algebra

/-! ### Pure field identities used at the end of each sub-case -/

theorem case2_alg {e n k2 A₀ ξ₀ w β π : C} (he : e ≠ 0) (hξ₀ : ξ₀ ≠ 0) (hw : w ≠ 0)
    (hβ0 : β ≠ 0) (hπ : π ≠ 0) (hA0 : A₀ ≠ 0)
    (hn : 5 * n = -e) (hk : k2 = n - e) (hβ : β ^ 2 = π * A₀)
    (E1 : n * (n + e) * A₀ / (e ^ 2 * ξ₀ ^ 2) = w * β⁻¹ ^ 3)
    (E2 : k2 * (k2 + e) * (w⁻¹ * β ^ 2) / (e ^ 2 * ξ₀ ^ 2) = -(π * β⁻¹ ^ 3)) : False := by
  have hn' : n = -e / 5 := by linear_combination hn / 5
  subst hk
  subst hn'
  rw [hβ] at E2
  field_simp at E1 E2
  have h0 : A₀ * β ^ 3 = 0 := by linear_combination (E1 + E2) / 2
  exact mul_ne_zero hA0 (pow_ne_zero 3 hβ0) h0

theorem case1b_alg {e n m A₀ ξ₀ w β β' σ π : C} (he : e ≠ 0) (hξ₀ : ξ₀ ≠ 0) (hw : w ≠ 0)
    (hβ0 : β ≠ 0) (hβ'0 : β' ≠ 0) (hσ0 : σ ≠ 0) (hπ : π ≠ 0) (hA0 : A₀ ≠ 0)
    (hn : 2 * n = -e) (hm : 4 * m = -(3 * e)) (hβ : β ^ 2 = π * A₀) (hβ' : β' ^ 2 = -π * A₀)
    (hab : β⁻¹ + β'⁻¹ ≠ 0)
    (E1 : n * (n + e) * A₀ / (e ^ 2 * ξ₀ ^ 2) = w * σ⁻¹ ^ 3)
    (E2 : w⁻¹ * (m * (m + e) * ((-σ) ^ 2 * σ ^ 2 * ((σ⁻¹ + σ⁻¹) * -(β⁻¹ + β'⁻¹))) /
      (e ^ 2 * ξ₀ ^ 2)) = -(π * β⁻¹ ^ 3) - -π * β'⁻¹ ^ 3) : False := by
  have hn' : n = -e / 2 := by linear_combination hn / 2
  have hm' : m = -(3 * e) / 4 := by linear_combination hm / 4
  subst hn' hm'
  -- a = β⁻¹, b = β'⁻¹ : b² = -a²
  have hb2 : β'⁻¹ ^ 2 = -(β⁻¹ ^ 2) := by
    rw [inv_pow, inv_pow, hβ, hβ']; field_simp
  have hcube : β⁻¹ ^ 3 - β'⁻¹ ^ 3 = β⁻¹ ^ 2 * (β⁻¹ + β'⁻¹) := by linear_combination -β'⁻¹ * hb2
  have hA : A₀ = (π * β⁻¹ ^ 2)⁻¹ := by rw [inv_pow, hβ]; field_simp
  -- E2 : 3 σ³ (a+b) / (8 w ξ₀²) = -π a² (a+b)
  have E2' : 3 * σ ^ 3 / (8 * w * ξ₀ ^ 2) = -(π * β⁻¹ ^ 2) := by
    apply mul_right_cancel₀ hab
    have : -(π * β⁻¹ ^ 3) - -π * β'⁻¹ ^ 3 = -(π * β⁻¹ ^ 2) * (β⁻¹ + β'⁻¹) := by
      linear_combination -π * hcube
    rw [← this, ← E2]
    field_simp
    ring
  have E1' : σ ^ 3 = -4 * w * ξ₀ ^ 2 * (π * β⁻¹ ^ 2) := by
    rw [hA] at E1
    have hpa : π * β⁻¹ ^ 2 ≠ 0 := mul_ne_zero hπ (pow_ne_zero 2 (inv_ne_zero hβ0))
    field_simp at E1 ⊢
    linear_combination -E1
  rw [E1'] at E2'
  have hpa : π * β⁻¹ ^ 2 ≠ 0 := mul_ne_zero hπ (pow_ne_zero 2 (inv_ne_zero hβ0))
  field_simp at E2'
  norm_num at E2'

theorem cube_ne {a b c : C} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b + c = 0)
    (K : a ^ 2 * b ^ 2 = 2 * c ^ 2 * (a ^ 2 + b ^ 2)) : a ^ 3 ≠ b ^ 3 := by
  intro h
  have hc' : c = -(a + b) := by linear_combination hc
  subst hc'
  have h1 : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have : a = b := by linear_combination h2
    subst this
    have : (15 : C) * a ^ 4 = 0 := by linear_combination -K
    exact ha (pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left (by norm_num)))
  · have : (3 : C) * (a * b) ^ 2 = 0 := by
      linear_combination K + 2 * (a ^ 2 + a * b + b ^ 2) * h2
    exact mul_ne_zero ha hb
      (pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left (by norm_num)))

/-- The reciprocal-sum expansion of the last sub-case, in closed form. -/
theorem recip_alg {π a b c A₀ B₀ V₀ : C} (hπ : π ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc0 : c ≠ 0)
    (hA : π * A₀ * a ^ 2 = 1) (hB : π * B₀ * b ^ 2 = -1) (hV : 2 * π * V₀ * c ^ 2 = -1)
    (hVBA : V₀ = B₀ - A₀) (hc : a + b + c = 0) :
    a ^ 2 * b ^ 2 = 2 * c ^ 2 * (a ^ 2 + b ^ 2) ∧
    V₀ * a / (2 * b * B₀ ^ 2) + a / (4 * V₀ * c) = π * (a ^ 3 - b ^ 3) / (2 * a) := by
  have hA' : A₀ = 1 / (π * a ^ 2) := by field_simp; linear_combination hA
  have hB' : B₀ = -1 / (π * b ^ 2) := by field_simp; linear_combination hB
  have hV' : V₀ = -1 / (2 * π * c ^ 2) := by field_simp; linear_combination hV
  have K : a ^ 2 * b ^ 2 = 2 * c ^ 2 * (a ^ 2 + b ^ 2) := by
    have h := hVBA
    rw [hA', hB', hV'] at h
    field_simp at h
    linear_combination -h
  refine ⟨K, ?_⟩
  rw [hB', hV']
  field_simp
  linear_combination (-4 * b) * K + (-8 * a ^ 2 * c ^ 2) * hc

theorem case3b_alg {e n₁ j2 ξ₀ w π α g a b c A₀ B₀ V₀ : C} (he : e ≠ 0) (hξ₀ : ξ₀ ≠ 0)
    (hw : w ≠ 0) (hπ : π ≠ 0) (hα : α ≠ 0) (hg : g ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc0 : c ≠ 0)
    (hA : π * A₀ * a ^ 2 = 1) (hB : π * B₀ * b ^ 2 = -1) (hV : 2 * π * V₀ * c ^ 2 = -1)
    (hVBA : V₀ = B₀ - A₀) (hc : a + b + c = 0)
    (hn : 4 * n₁ = e) (hj : 2 * j2 = -(3 * e))
    (E1 : n₁ * (n₁ + e) * α / (e ^ 2 * ξ₀ ^ 2) = -(w * g ^ 3))
    (E2 : j2 * (j2 + e) * (w⁻¹ * g⁻¹ ^ 2) / (e ^ 2 * ξ₀ ^ 2) = -(π * (a ^ 3 - b ^ 3)))
    (E3 : g / a = α * (V₀ * a / (2 * b * B₀ ^ 2) + a / (4 * V₀ * c))) : False := by
  obtain ⟨-, hR⟩ := recip_alg hπ ha hb hc0 hA hB hV hVBA hc
  rw [hR] at E3
  have hn' : n₁ = e / 4 := by linear_combination hn / 4
  have hj' : j2 = -(3 * e) / 2 := by linear_combination hj / 2
  subst hn' hj'
  have E3' : π * (a ^ 3 - b ^ 3) = 2 * g / α := by
    field_simp at E3 ⊢
    linear_combination -E3
  rw [E3'] at E2
  field_simp at E1 E2
  have h0 : α = 0 := by linear_combination 2 * E2 - E1
  exact hα h0

end Algebra

namespace Sys

variable (S : Sys C)

/-- **Section `sec:d2-critical-attached`**: the exponent of `A` is strictly smaller than those of `B` and `V`
(orders: `nB < nA`, `nV < nA`). The `12` reciprocal dominates; `r = 0` is impossible, `r = 1/5`
contradicts `r (r + 1) = - r (r - 1)`. -/
theorem case2 {nA nB nV : ℤ} {A₀ B₀ V₀ : C} (hA : Lead S.A nA A₀) (hA0 : A₀ ≠ 0)
    (hB : Lead S.B nB B₀) (hB0 : B₀ ≠ 0) (hV : Lead (S.B - S.A) nV V₀) (hV0 : V₀ ≠ 0)
    (hBA : nB < nA) (hVA : nV < nA) (hnV : -S.e ≤ nV) : False := by
  have he := S.he
  have heC : (S.e : C) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨k, β, hk, hβ, hβ0, hx⟩ := S.lead_x hA hA0
  obtain ⟨k', β', hk', hβ', hβ'0, hy⟩ := S.lead_y hB hB0
  obtain ⟨l, σ, hl, hσ, hσ0, hs⟩ := S.lead_s hV hV0
  have hxi := hx.inv hβ0
  have hyi := hy.inv hβ'0
  have hsi := hs.inv hσ0
  have hti : Lead S.t⁻¹ (-k) (-β⁻¹) :=
    ((hxi.add (hyi.mono (show -k < -k' by omega))).add (hsi.mono (show -k < -l by omega))).neg.cast
      S.tinv.symm rfl (by ring)
  have ht : Lead S.t k (-β) :=
    (hti.inv (neg_ne_zero.mpr (inv_ne_zero hβ0))).cast (inv_inv _) (neg_neg k)
      (by rw [inv_neg, inv_inv])
  have hZl : Lead S.Z (2 * k) (S.w⁻¹ * β ^ 2) :=
    (ht.sq.const_mul S.w⁻¹).cast S.Z_eq.symm rfl (by ring)
  have h1L := Lead.dd S.he S.hξ₀ S.hξ hA
  have h1R : Lead (dd S.ξ S.A) (-3 * k) (S.w * β⁻¹ ^ 3) :=
    (hti.cube.const_mul S.w).neg.cast S.hA.symm (by ring) (by ring)
  have hwβ : S.w * β⁻¹ ^ 3 ≠ 0 := mul_ne_zero S.hw (pow_ne_zero 3 (inv_ne_zero hβ0))
  rcases lt_trichotomy (nA + 2 * S.e) (-3 * k) with h | h | h
  · rcases dd_coeff_eq_zero S.he S.hξ₀ hA0 (h1L.unique (h1R.mono h)) with h0 | h0
    · omega
    · omega
  · have E1 := (h1L.cast rfl h rfl).unique h1R
    have h2L := Lead.dd S.he S.hξ₀ S.hξ hZl
    have h2R : Lead (dd S.ξ S.Z) (-S.e + 3 * -k) (-(S.s₀ * S.ξ₀ * β⁻¹ ^ 3)) :=
      ((S.lead_p.mul hxi.cube).neg.sub
        ((S.lead_q.mul hyi.cube).mono (show -S.e + 3 * -k < -S.e + 3 * -k' by omega))).cast
        S.hZ.symm rfl (by ring)
    have E2 := (h2L.cast rfl (show 2 * k + 2 * S.e = -S.e + 3 * -k by omega) rfl).unique h2R
    have hn : (5 : C) * (nA : C) = -(S.e : C) := by exact_mod_cast (show 5 * nA = -S.e by omega)
    have hk2 : ((2 * k : ℤ) : C) = (nA : C) - (S.e : C) := by exact_mod_cast hk
    exact case2_alg heC S.hξ₀ S.hw hβ0 S.π0 hA0 hn hk2 hβ E1 E2
  · exact h1R.absurd_lt hwβ h1L h

/-- **Section `sec:d2-critical-attached`** (`d = 1`, generalised): if `A`, `B`, `V` all have exponent at least one,
`β₁₄²` has exponent at least two, so `Z''` has exponent `≥ 0`, but the force is `O(p⁻²)`. -/
theorem case3a {nA nB nV : ℤ} {A₀ B₀ V₀ : C} (hA : Lead S.A nA A₀) (hA0 : A₀ ≠ 0)
    (hB : Lead S.B nB B₀) (hB0 : B₀ ≠ 0) (hV : Lead (S.B - S.A) nV V₀) (hV0 : V₀ ≠ 0)
    (hnA : nA ≤ -S.e) (hnB : nB ≤ -S.e) (hnV : nV ≤ -S.e) : False := by
  have he := S.he
  obtain ⟨k, β, hk, hβ, hβ0, hx⟩ := S.lead_x hA hA0
  obtain ⟨k', β', hk', hβ', hβ'0, hy⟩ := S.lead_y hB hB0
  obtain ⟨l, σ, hl, hσ, hσ0, hs⟩ := S.lead_s hV hV0
  have hxi := hx.inv hβ0
  have hyi := hy.inv hβ'0
  have hsi := hs.inv hσ0
  obtain ⟨c1, h1⟩ := hxi.weaken (show S.e ≤ -k by omega)
  obtain ⟨c2, h2⟩ := hyi.weaken (show S.e ≤ -k' by omega)
  obtain ⟨c3, h3⟩ := hsi.weaken (show S.e ≤ -l by omega)
  have hti : Lead S.t⁻¹ S.e (-(c1 + c2 + c3)) := ((h1.add h2).add h3).neg.cast S.tinv.symm rfl rfl
  obtain ⟨j, γ, hγ, ht⟩ := exists_lead S.t0
  have hj : S.e ≤ -j := by
    by_contra hcon
    exact (ht.inv hγ).absurd_lt (inv_ne_zero hγ) hti (by omega)
  have hZl : Lead S.Z (2 * j) (S.w⁻¹ * γ ^ 2) :=
    (ht.sq.const_mul S.w⁻¹).cast S.Z_eq.symm rfl (by ring)
  have h2L := Lead.dd S.he S.hξ₀ S.hξ hZl
  have hne := dd_coeff_ne_zero (n := 2 * j) S.he S.hξ₀
    (mul_ne_zero (inv_ne_zero S.hw) (pow_ne_zero 2 hγ)) (by omega) (by omega)
  obtain ⟨d1, h4⟩ := (S.lead_p.mul hxi.cube).weaken (show 2 * S.e ≤ -S.e + 3 * -k by omega)
  obtain ⟨d2, h5⟩ := (S.lead_q.mul hyi.cube).weaken (show 2 * S.e ≤ -S.e + 3 * -k' by omega)
  have h2R : Lead (dd S.ξ S.Z) (2 * S.e) (-d1 - d2) := (h4.neg.sub h5).cast S.hZ.symm rfl rfl
  exact h2L.absurd_lt hne h2R (by omega)

/-- **Section `sec:d2-critical-attached`**: both `A` and `B` have exponent strictly larger than that of `V`. -/
theorem case1 {n nV : ℤ} {A₀ B₀ V₀ : C} (hA : Lead S.A n A₀) (hA0 : A₀ ≠ 0)
    (hB : Lead S.B n B₀) (hB0 : B₀ ≠ 0) (hV : Lead (S.B - S.A) nV V₀) (hV0 : V₀ ≠ 0)
    (hn : n < nV) (hVd : nV = -S.e ∨ (nV = 0 ∧ S.B - S.A = HahnSeries.C V₀)) : False := by
  have he := S.he
  have heC : (S.e : C) ≠ 0 := by exact_mod_cast he.ne'
  have hBA : A₀ = B₀ := (hB.unique ((hA.add (hV.mono hn)).cast (by ring) rfl (by ring))).symm
  subst hBA
  obtain ⟨k, β, hk, hβ, hβ0, hx⟩ := S.lead_x hA hA0
  obtain ⟨k', β', hk', hβ', hβ'0, hy⟩ := S.lead_y hB hB0
  obtain ⟨l, σ, hl, hσ, hσ0, hs⟩ := S.lead_s hV hV0
  obtain rfl : k = k' := by omega
  have hxi := hx.inv hβ0
  have hyi := hy.inv hβ'0
  have hsi := hs.inv hσ0
  have hkl : -l < -k := by omega
  have hti : Lead S.t⁻¹ (-l) (-σ⁻¹) :=
    (((hxi.mono hkl).add (hyi.mono hkl)).add hsi).neg.cast S.tinv.symm rfl (by ring)
  have ht : Lead S.t l (-σ) :=
    (hti.inv (neg_ne_zero.mpr (inv_ne_zero hσ0))).cast (inv_inv _) (neg_neg l)
      (by rw [inv_neg, inv_inv])
  have h1L := Lead.dd S.he S.hξ₀ S.hξ hA
  have h1R : Lead (dd S.ξ S.A) (-3 * l) (S.w * σ⁻¹ ^ 3) :=
    (hti.cube.const_mul S.w).neg.cast S.hA.symm (by ring) (by ring)
  have hwσ : S.w * σ⁻¹ ^ 3 ≠ 0 := mul_ne_zero S.hw (pow_ne_zero 3 (inv_ne_zero hσ0))
  rcases hVd with hVd | ⟨hV0', hVc⟩
  · rcases lt_trichotomy (n + 2 * S.e) (-3 * l) with h | h | h
    · rcases dd_coeff_eq_zero S.he S.hξ₀ hA0 (h1L.unique (h1R.mono h)) with h0 | h0
      · omega
      · omega
    · omega
    · exact h1R.absurd_lt hwσ h1L h
  · subst hV0'
    -- the correction `Y = β₁₄² - β₂₃²`
    have hab : β⁻¹ + β'⁻¹ ≠ 0 := by
      intro h
      have h1 : β'⁻¹ = -β⁻¹ := by linear_combination h
      have h2 : β' = -β := by rw [← inv_inv β', h1, inv_neg, inv_inv]
      have h3 : (2 : C) * (S.s₀ * S.ξ₀ * A₀) = 0 := by
        rw [h2] at hβ'
        linear_combination hβ' - hβ
      exact mul_ne_zero S.π0 hA0 ((mul_eq_zero.mp h3).resolve_left two_ne_zero)
    have hτ := hxi.add hyi
    have h2στ : Lead (S.s⁻¹ + S.s⁻¹ + (S.x⁻¹ + S.y⁻¹)) (-l) (σ⁻¹ + σ⁻¹) :=
      ((hsi.add hsi).add (hτ.mono hkl)).cast rfl rfl (by ring)
    have Yeq : S.t ^ 2 - S.s ^ 2 =
        S.t ^ 2 * S.s ^ 2 * ((S.s⁻¹ + S.s⁻¹ + (S.x⁻¹ + S.y⁻¹)) * -(S.x⁻¹ + S.y⁻¹)) := by
      have e1 : S.t ^ 2 - S.s ^ 2 =
          S.t ^ 2 * S.s ^ 2 * ((S.s⁻¹ - S.t⁻¹) * (S.s⁻¹ + S.t⁻¹)) := by
        have ht0 := S.t0
        have hs0 := S.s0
        field_simp
        ring
      rw [e1, S.tinv]
      ring
    have hY := ((ht.sq.mul hs.sq).mul (h2στ.mul hτ.neg)).cast Yeq.symm rfl rfl
    have hZeq : S.Z = HahnSeries.C S.w⁻¹ * (S.t ^ 2 - S.s ^ 2) +
        (HahnSeries.C (-(S.w⁻¹ * (S.s₀ + S.s₀) * V₀)) * S.ξ +
          HahnSeries.C (S.w⁻¹ * (S.p₀ - S.c₀ - S.c₀) * V₀)) := by
      rw [S.Z_eq, S.hs, hVc, S.hq, S.hp]
      simp only [map_mul, map_sub, map_neg, map_add]
      ring
    have hddZ : dd S.ξ S.Z = HahnSeries.C S.w⁻¹ * dd S.ξ (S.t ^ 2 - S.s ^ 2) := by
      conv_lhs => rw [hZeq]
      rw [dd_add, dd_const_mul, dd_affine S.hξ', add_zero]
    have h2L := ((Lead.dd S.he S.hξ₀ S.hξ hY).const_mul S.w⁻¹).cast hddZ.symm rfl rfl
    have h2R : Lead (dd S.ξ S.Z) (-S.e + 3 * -k)
        (-(S.s₀ * S.ξ₀ * β⁻¹ ^ 3) - -(S.s₀ * S.ξ₀) * β'⁻¹ ^ 3) :=
      ((S.lead_p.mul hxi.cube).neg.sub (S.lead_q.mul hyi.cube)).cast S.hZ.symm rfl rfl
    have hcY : (-σ) ^ 2 * σ ^ 2 * ((σ⁻¹ + σ⁻¹) * -(β⁻¹ + β'⁻¹)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (neg_ne_zero.mpr hσ0)) (pow_ne_zero 2 hσ0))
        (mul_ne_zero ?_ (neg_ne_zero.mpr hab))
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero (inv_ne_zero hσ0)
    rcases lt_trichotomy (n + 2 * S.e) (-3 * l) with h | h | h
    · rcases dd_coeff_eq_zero S.he S.hξ₀ hA0 (h1L.unique (h1R.mono h)) with h0 | h0
      · omega
      · -- `r = 1 > d = 0`
        have hne := mul_ne_zero (inv_ne_zero S.hw)
          (dd_coeff_ne_zero (n := 2 * l + 2 * l + (-l + -k)) S.he S.hξ₀ hcY (by omega) (by omega))
        exact h2L.absurd_lt hne h2R (by omega)
    · -- `r = 1/2`, `d = 0`
      have E1 := (h1L.cast rfl h rfl).unique h1R
      have E2 := (h2L.cast rfl
        (show 2 * l + 2 * l + (-l + -k) + 2 * S.e = -S.e + 3 * -k by omega) rfl).unique h2R
      have hnC : (2 : C) * (n : C) = -(S.e : C) := by
        exact_mod_cast (show 2 * n = -S.e by omega)
      have hmC : (4 : C) * ((2 * l + 2 * l + (-l + -k) : ℤ) : C) = -(3 * (S.e : C)) := by
        exact_mod_cast (show 4 * (2 * l + 2 * l + (-l + -k)) = -(3 * S.e) by omega)
      exact case1b_alg heC S.hξ₀ S.hw hβ0 hβ'0 hσ0 S.π0 hA0 hnC hmC hβ hβ' hab E1 E2
    · exact h1R.absurd_lt hwσ h1L h

/-- **Section `sec:d2-critical-attached`** (`d = 0`, both exponents `0`): the leading triangle reciprocals cancel,
`β₁₄²` has exponent `3/2`, `A = A₀ + α p^{-1/4} + …`, and the expanded reciprocal sum contradicts
the two force equations (`8/3 ≠ 16/5`). -/
theorem case3b {A₀ B₀ V₀ : C} (hA : Lead S.A 0 A₀) (hA0 : A₀ ≠ 0) (hB : Lead S.B 0 B₀)
    (hB0 : B₀ ≠ 0) (hV0 : V₀ ≠ 0) (hVc : S.B - S.A = HahnSeries.C V₀) : False := by
  have he := S.he
  have heC : (S.e : C) ≠ 0 := by exact_mod_cast he.ne'
  have hπ := S.π0
  have hs₀ := S.hs₀
  have hξ₀ := S.hξ₀
  have hV : Lead (S.B - S.A) 0 V₀ := (Lead.const V₀).cast hVc.symm rfl rfl
  have hVBA : V₀ = B₀ - A₀ := hV.unique (hB.sub hA)
  obtain ⟨k, β, hk, hβ, hβ0, hx⟩ := S.lead_x hA hA0
  obtain ⟨k', β', hk', hβ', hβ'0, hy⟩ := S.lead_y hB hB0
  obtain ⟨l, σ, hl, hσ, hσ0, hs⟩ := S.lead_s hV hV0
  obtain rfl : k = k' := by omega
  obtain rfl : k = l := by omega
  have hxi := hx.inv hβ0
  have hyi := hy.inv hβ'0
  have hsi := hs.inv hσ0
  have hti : Lead S.t⁻¹ (-k) (-(β⁻¹ + β'⁻¹ + σ⁻¹)) :=
    ((hxi.add hyi).add hsi).neg.cast S.tinv.symm rfl rfl
  -- Step 1: the leading reciprocals cancel
  have h1L0 : Lead (dd S.ξ S.A) (2 * S.e) 0 :=
    (Lead.dd S.he S.hξ₀ S.hξ hA).cast rfl (by ring) (by simp)
  have h1R : Lead (dd S.ξ S.A) (-3 * k) (S.w * (β⁻¹ + β'⁻¹ + σ⁻¹) ^ 3) :=
    (hti.cube.const_mul S.w).neg.cast S.hA.symm (by ring) (by ring)
  have hsum0 : β⁻¹ + β'⁻¹ + σ⁻¹ = 0 := by
    have h := (h1L0.mono (show -3 * k < 2 * S.e by omega)).unique h1R
    exact (pow_eq_zero_iff three_ne_zero).mp ((mul_eq_zero.mp h.symm).resolve_left S.hw)
  -- Step 2: `β₁₄` and the `Z''` equation
  obtain ⟨j, γ, hγ, ht⟩ := exists_lead S.t0
  have hti' := ht.inv hγ
  have hti0 : Lead S.t⁻¹ (-k) 0 := hti.cast rfl rfl (by rw [hsum0, neg_zero])
  have hjk : j < k := by
    by_contra hcon
    rcases (not_lt.mp hcon).lt_or_eq with h | h
    · exact hti'.absurd_lt (inv_ne_zero hγ) hti0 (by omega)
    · subst h; exact inv_ne_zero hγ (hti'.unique hti0)
  have hZl : Lead S.Z (2 * j) (S.w⁻¹ * γ ^ 2) :=
    (ht.sq.const_mul S.w⁻¹).cast S.Z_eq.symm rfl (by ring)
  have h2L := Lead.dd S.he S.hξ₀ S.hξ hZl
  have h2Lne := dd_coeff_ne_zero (n := 2 * j) S.he S.hξ₀
    (mul_ne_zero (inv_ne_zero S.hw) (pow_ne_zero 2 hγ)) (by omega) (by omega)
  have h2R : Lead (dd S.ξ S.Z) (-S.e + 3 * -k) (-(S.s₀ * S.ξ₀ * (β⁻¹ ^ 3 - β'⁻¹ ^ 3))) :=
    ((S.lead_p.mul hxi.cube).neg.sub (S.lead_q.mul hyi.cube)).cast S.hZ.symm rfl (by ring)
  have hAa : S.s₀ * S.ξ₀ * A₀ * β⁻¹ ^ 2 = 1 := by
    rw [← hβ]; field_simp
  have hBb : S.s₀ * S.ξ₀ * B₀ * β'⁻¹ ^ 2 = -1 := by
    have h : S.s₀ * S.ξ₀ * B₀ = -β' ^ 2 := by linear_combination hβ'
    rw [h]; field_simp
  have hVc' : 2 * (S.s₀ * S.ξ₀) * V₀ * σ⁻¹ ^ 2 = -1 := by
    have h : 2 * (S.s₀ * S.ξ₀) * V₀ = -σ ^ 2 := by linear_combination hσ
    rw [h]; field_simp
  obtain ⟨K, hR⟩ := recip_alg hπ (inv_ne_zero hβ0) (inv_ne_zero hβ'0) (inv_ne_zero hσ0)
    hAa hBb hVc' hVBA hsum0
  have hcube := cube_ne (inv_ne_zero hβ0) (inv_ne_zero hβ'0) hsum0 K
  have h2Rne : -(S.s₀ * S.ξ₀ * (β⁻¹ ^ 3 - β'⁻¹ ^ 3)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hπ (sub_ne_zero.mpr hcube))
  have hj4 : 2 * j + 2 * S.e = -S.e + 3 * -k := h2L.index_unique h2Lne h2R h2Rne
  have E2 := (h2L.cast rfl hj4 rfl).unique h2R
  -- Step 3: the first correction of `A`
  have h1R' : Lead (dd S.ξ S.A) (-3 * j) (-(S.w * γ⁻¹ ^ 3)) :=
    (hti'.cube.const_mul S.w).neg.cast S.hA.symm (by ring) rfl
  have h1R'ne : -(S.w * γ⁻¹ ^ 3) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero S.hw (pow_ne_zero 3 (inv_ne_zero hγ)))
  have hA1 : Lead (S.A - HahnSeries.C A₀) 0 0 :=
    (hA.sub (Lead.const A₀)).cast rfl rfl (sub_self _)
  have hddA1 : dd S.ξ (S.A - HahnSeries.C A₀) = dd S.ξ S.A := by
    rw [dd_sub, dd_const, sub_zero]
  have hA1ne : S.A - HahnSeries.C A₀ ≠ 0 := by
    intro h
    rw [h, dd_zero] at hddA1
    exact h1R'.ne_zero h1R'ne hddA1.symm
  obtain ⟨n₁, α, hα, hA1l⟩ := exists_lead hA1ne
  have hn1 : 0 < n₁ := by
    by_contra hcon
    rcases (not_lt.mp hcon).lt_or_eq with h | h
    · exact hA1l.absurd_lt hα hA1 h
    · subst h; exact hα (hA1l.unique hA1)
  have h1L' := (Lead.dd S.he S.hξ₀ S.hξ hA1l).cast hddA1 rfl rfl
  have h1L'ne := dd_coeff_ne_zero (n := n₁) S.he S.hξ₀ hα (by omega) (by omega)
  have hn4 : n₁ + 2 * S.e = -3 * j := h1L'.index_unique h1L'ne h1R' h1R'ne
  have E1 := (h1L'.cast rfl hn4 rfl).unique h1R'
  -- Step 4: expansion of the reciprocal sum `1 + β₁₂/β₁₃ + β₁₂/β₂₃ = -β₁₂/β₁₄`
  have hBeq : S.B = S.A + HahnSeries.C V₀ := by rw [← hVc]; ring
  have hRt : Lead (1 + S.x * S.y⁻¹ + S.x * S.s⁻¹) (k + -j) (-(β * γ⁻¹)) := by
    refine (hx.mul hti').neg.cast ?_ rfl rfl
    rw [S.tinv]
    have h := mul_inv_cancel₀ S.x0
    linear_combination h
  have hq0 : S.q ≠ 0 := S.lead_q.ne_zero (neg_ne_zero.mpr hπ)
  have hB0' := S.B0
  have hqp0 : S.q - S.p ≠ 0 := by
    intro h
    have h' := S.hs
    rw [h, zero_mul] at h'
    exact S.s0 ((pow_eq_zero_iff two_ne_zero).mp h')
  have hcB0 : (HahnSeries.C B₀ : LaurentSeries C) ≠ 0 := (map_ne_zero _).mpr hB0
  have hcV0 : (HahnSeries.C V₀ : LaurentSeries C) ≠ 0 := (map_ne_zero _).mpr hV0
  have hc2 : (HahnSeries.C (2 : C) : LaurentSeries C) ≠ 0 := (map_ne_zero _).mpr two_ne_zero
  have hc2' : (HahnSeries.C (2 : C) : LaurentSeries C) = 2 := map_ofNat _ 2
  have h2L0 : (2 : LaurentSeries C) ≠ 0 := hc2' ▸ hc2
  -- the ratio `f = β₁₂/β₁₃`
  have hcf2 : (β * β'⁻¹) ^ 2 = -A₀ / B₀ := by
    rw [mul_pow, inv_pow, hβ, hβ']; field_simp
  have N1 : HahnSeries.C B₀ * (S.p * S.A) + HahnSeries.C A₀ * (S.q * S.B) =
      HahnSeries.C V₀ * S.p * (S.A - HahnSeries.C A₀) + HahnSeries.C (A₀ * S.p₀) * S.B := by
    rw [hBeq, S.hq, hVBA]
    simp only [map_sub, map_mul]
    ring
  have hf2 : (S.x * S.y⁻¹) ^ 2 - HahnSeries.C ((β * β'⁻¹) ^ 2) =
      (HahnSeries.C V₀ * S.p * (S.A - HahnSeries.C A₀) + HahnSeries.C (A₀ * S.p₀) * S.B) /
        (HahnSeries.C B₀ * (S.q * S.B)) := by
    rw [← N1, hcf2, map_div₀, map_neg, mul_pow, inv_pow, S.hx, S.hy]
    field_simp
    ring
  have hNl : Lead (HahnSeries.C V₀ * S.p * (S.A - HahnSeries.C A₀) +
      HahnSeries.C (A₀ * S.p₀) * S.B) (n₁ - S.e) (V₀ * (S.s₀ * S.ξ₀) * α) :=
    ((((Lead.const V₀).mul S.lead_p).mul hA1l).add
      (((Lead.const (A₀ * S.p₀)).mul hB).mono (show 0 + -S.e + n₁ < 0 + 0 by omega))).cast
      rfl (by ring) (by ring)
  have hDl : Lead (HahnSeries.C B₀ * (S.q * S.B)) (-S.e) (B₀ * (-(S.s₀ * S.ξ₀) * B₀)) :=
    ((S.lead_q.mul hB).const_mul B₀).cast rfl (by ring) rfl
  have hDne : B₀ * (-(S.s₀ * S.ξ₀) * B₀) ≠ 0 :=
    mul_ne_zero hB0 (mul_ne_zero (neg_ne_zero.mpr hπ) hB0)
  have hf2l := (hNl.div hDl hDne).cast hf2.symm rfl rfl
  have hcf0 : β * β'⁻¹ + β * β'⁻¹ ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hβ0 (inv_ne_zero hβ'0))
  have hfp : Lead (S.x * S.y⁻¹ + HahnSeries.C (β * β'⁻¹)) 0 (β * β'⁻¹ + β * β'⁻¹) :=
    ((hx.mul hyi).cast rfl (add_neg_cancel k) rfl).add (Lead.const _)
  have hf1eq : S.x * S.y⁻¹ - HahnSeries.C (β * β'⁻¹) =
      ((S.x * S.y⁻¹) ^ 2 - HahnSeries.C ((β * β'⁻¹) ^ 2)) /
        (S.x * S.y⁻¹ + HahnSeries.C (β * β'⁻¹)) := by
    rw [eq_div_iff (hfp.ne_zero hcf0), map_pow]; ring
  have hf1 := (hf2l.div hfp hcf0).cast hf1eq.symm rfl rfl
  -- the ratio `g = β₁₂/β₂₃`
  have hσ' : σ ^ 2 = -2 * (S.s₀ * S.ξ₀ * V₀) := by linear_combination hσ
  have hcg2 : (β * σ⁻¹) ^ 2 = -A₀ / (2 * V₀) := by
    rw [mul_pow, inv_pow, hβ, hσ']; field_simp
  have hsq : S.s ^ 2 = (S.q - S.p) * HahnSeries.C V₀ := by rw [S.hs, hVc]
  have N2 : HahnSeries.C 2 * (S.p * S.A) + HahnSeries.C A₀ * (S.q - S.p) =
      HahnSeries.C 2 * (S.p * (S.A - HahnSeries.C A₀)) + HahnSeries.C (A₀ * S.p₀) := by
    rw [S.hq, hc2']
    simp only [map_mul]
    ring
  have hg2 : (S.x * S.s⁻¹) ^ 2 - HahnSeries.C ((β * σ⁻¹) ^ 2) =
      (HahnSeries.C 2 * (S.p * (S.A - HahnSeries.C A₀)) + HahnSeries.C (A₀ * S.p₀)) /
        (HahnSeries.C 2 * ((S.q - S.p) * HahnSeries.C V₀)) := by
    rw [← N2, hcg2, map_div₀, map_neg, map_mul, mul_pow, inv_pow, S.hx, hsq]
    field_simp
    ring
  have hMl : Lead (HahnSeries.C 2 * (S.p * (S.A - HahnSeries.C A₀)) +
      HahnSeries.C (A₀ * S.p₀)) (n₁ - S.e) (2 * (S.s₀ * S.ξ₀ * α)) :=
    (((S.lead_p.mul hA1l).const_mul 2).add
      ((Lead.const (A₀ * S.p₀)).mono (show -S.e + n₁ < 0 by omega))).cast
      rfl (by ring) (by ring)
  have hD2 : Lead (HahnSeries.C 2 * ((S.q - S.p) * HahnSeries.C V₀)) (-S.e)
      (2 * ((-(S.s₀ * S.ξ₀) - S.s₀ * S.ξ₀) * V₀)) :=
    ((S.lead_qp.mul (Lead.const V₀)).const_mul 2).cast rfl (by ring) rfl
  have hD2ne : 2 * ((-(S.s₀ * S.ξ₀) - S.s₀ * S.ξ₀) * V₀) ≠ 0 := by
    have h : 2 * ((-(S.s₀ * S.ξ₀) - S.s₀ * S.ξ₀) * V₀) = -4 * (S.s₀ * S.ξ₀ * V₀) := by ring
    rw [h]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hπ hV0)
  have hg2l := (hMl.div hD2 hD2ne).cast hg2.symm rfl rfl
  have hcg0 : β * σ⁻¹ + β * σ⁻¹ ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hβ0 (inv_ne_zero hσ0))
  have hgp : Lead (S.x * S.s⁻¹ + HahnSeries.C (β * σ⁻¹)) 0 (β * σ⁻¹ + β * σ⁻¹) :=
    ((hx.mul hsi).cast rfl (add_neg_cancel k) rfl).add (Lead.const _)
  have hg1eq : S.x * S.s⁻¹ - HahnSeries.C (β * σ⁻¹) =
      ((S.x * S.s⁻¹) ^ 2 - HahnSeries.C ((β * σ⁻¹) ^ 2)) /
        (S.x * S.s⁻¹ + HahnSeries.C (β * σ⁻¹)) := by
    rw [eq_div_iff (hgp.ne_zero hcg0), map_pow]; ring
  have hg1 := (hg2l.div hgp hcg0).cast hg1eq.symm rfl rfl
  -- the sum
  have h1cc : β * β'⁻¹ + β * σ⁻¹ = -1 := by
    have h : 1 + β * β'⁻¹ + β * σ⁻¹ = β * (β⁻¹ + β'⁻¹ + σ⁻¹) := by field_simp
    rw [hsum0, mul_zero] at h
    linear_combination h
  have hc1 : (HahnSeries.C (β * β'⁻¹) : LaurentSeries C) + HahnSeries.C (β * σ⁻¹) = -1 := by
    rw [← map_add, h1cc, map_neg, map_one]
  have hRl := (hf1.add hg1).cast
    (show S.x * S.y⁻¹ - HahnSeries.C (β * β'⁻¹) + (S.x * S.s⁻¹ - HahnSeries.C (β * σ⁻¹)) =
      1 + S.x * S.y⁻¹ + S.x * S.s⁻¹ by linear_combination -hc1) rfl rfl
  have E3 := (hRt.cast rfl (show k + -j = n₁ - S.e - -S.e - 0 by omega) rfl).unique hRl
  -- Step 5: the three coefficient identities are incompatible
  have hnC : (4 : C) * (n₁ : C) = (S.e : C) := by exact_mod_cast (show 4 * n₁ = S.e by omega)
  have hjC : (2 : C) * ((2 * j : ℤ) : C) = -(3 * (S.e : C)) := by
    exact_mod_cast (show 2 * (2 * j) = -(3 * S.e) by omega)
  have E2' : ((2 * j : ℤ) : C) * (((2 * j : ℤ) : C) + (S.e : C)) * (S.w⁻¹ * γ⁻¹⁻¹ ^ 2) /
      ((S.e : C) ^ 2 * S.ξ₀ ^ 2) = -(S.s₀ * S.ξ₀ * (β⁻¹ ^ 3 - β'⁻¹ ^ 3)) := by
    rw [inv_inv]; exact E2
  have E3' : γ⁻¹ / β⁻¹ = α * (V₀ * β⁻¹ / (2 * β'⁻¹ * B₀ ^ 2) + β⁻¹ / (4 * V₀ * σ⁻¹)) := by
    field_simp
    field_simp at E3
    linear_combination 2 * E3
  exact case3b_alg heC S.hξ₀ S.hw hπ hα (inv_ne_zero hγ) (inv_ne_zero hβ0) (inv_ne_zero hβ'0)
    (inv_ne_zero hσ0) hAa hBb hVc' hVBA hsum0 hnC hjC E1 E2' E3'

/-- **TeX Section 4.17**: the critical attached-triangle system has no Puiseux branch at
`ξ = ∞`. -/
theorem no_branch (S : Sys C) : False := by
  have he := S.he
  obtain ⟨nA, A₀, hA0, hA⟩ := exists_lead S.A0
  obtain ⟨nB, B₀, hB0, hB⟩ := exists_lead S.B0
  obtain ⟨nV, V₀, hV0, hV, hVd⟩ := S.lead_V
  have hnV : -S.e ≤ nV := by rcases hVd with h | ⟨h, -⟩ <;> omega
  rcases lt_trichotomy nA nB with h | h | h
  · -- `B` has the smaller exponent: apply `case2` to the swapped system
    have hVB : nV < nB := by
      by_contra hcon
      have h1 : Lead S.A nA 0 :=
        ((hB.mono h).sub (hV.mono (show nA < nV by omega))).cast (by ring) rfl (by ring)
      exact hA0 (hA.unique h1)
    exact S.swap.case2 (nA := nB) (nB := nA) (nV := nV) (A₀ := B₀) (B₀ := A₀) (V₀ := -V₀)
      hB hB0 hA hA0 (hV.neg.cast (by simp [swap]) rfl rfl) (neg_ne_zero.mpr hV0) h hVB hnV
  · subst h
    rcases lt_trichotomy nA nV with h | h | h
    · exact S.case1 hA hA0 hB hB0 hV hV0 h hVd
    · subst h
      rcases hVd with h | ⟨h, hVc⟩
      · exact S.case3a hA hA0 hB hB0 hV hV0 h.le h.le h.le
      · subst h
        exact S.case3b hA hA0 hB hB0 hV0 hVc
    · exact hV0 (hV.unique ((hB.mono h).sub (hA.mono h)) |>.trans (sub_zero 0))
  · have hVA : nV < nA := by
      by_contra hcon
      have h1 : Lead S.B nB 0 :=
        ((hA.mono h).add (hV.mono (show nB < nV by omega))).cast (by ring) rfl (by ring)
      exact hB0 (hB.unique h1)
    exact S.case2 hA hA0 hB hB0 hV hV0 h hVA hnV

end Sys

end CritAtt
end DimTwoTangent
end Saari.EqualMass
