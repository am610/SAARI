import Saari.EqualMassDimTwo.TangentCriticalSpec
import Saari.EqualMassDimTwo.TangentAdjacent

/-!
# Equal-Mass (`no_dim_two`, D2.6): exclusion of the critical path system (TeX 4.15)

`PathCriticalAlg.false`: the corrected critical path system has no solution, given Puiseux places
at `ξ = ∞` (`PuiseuxSupply`). The proof is an order / leading-coefficient computation in `C((T))`
(`CritPath.Lead x n c`: `x = c T^n + higher`, `c` possibly zero).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

namespace CritPath

section Calculus

variable {C : Type*} [Field C]

/-- `x = c T^n + (higher order)`; the coefficient `c` may vanish. -/
def Lead (x : LaurentSeries C) (n : ℤ) (c : C) : Prop :=
  (∀ m < n, x.coeff m = 0) ∧ x.coeff n = c

lemma Lead.le_orderTop {x : LaurentSeries C} {n : ℤ} {c : C} (h : Lead x n c) :
    (n : WithTop ℤ) ≤ x.orderTop :=
  HahnSeries.le_orderTop_iff_forall.mpr fun j hj => h.1 j (WithTop.coe_lt_coe.mp hj)

lemma Lead.add {x y : LaurentSeries C} {n : ℤ} {c c' : C} (hx : Lead x n c) (hy : Lead y n c') :
    Lead (x + y) n (c + c') :=
  ⟨fun m hm => by rw [HahnSeries.coeff_add, hx.1 m hm, hy.1 m hm, add_zero],
    by rw [HahnSeries.coeff_add, hx.2, hy.2]⟩

lemma Lead.neg {x : LaurentSeries C} {n : ℤ} {c : C} (hx : Lead x n c) : Lead (-x) n (-c) :=
  ⟨fun m hm => by rw [HahnSeries.coeff_neg, hx.1 m hm, neg_zero],
    by rw [HahnSeries.coeff_neg, hx.2]⟩

lemma Lead.sub {x y : LaurentSeries C} {n : ℤ} {c c' : C} (hx : Lead x n c) (hy : Lead y n c') :
    Lead (x - y) n (c - c') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hx.add hy.neg

lemma Lead.weaken {x : LaurentSeries C} {n m : ℤ} {c : C} (hx : Lead x n c) (hm : m < n) :
    Lead x m 0 :=
  ⟨fun j hj => hx.1 j (hj.trans hm), hx.1 m hm⟩

lemma Lead.ne_zero {x : LaurentSeries C} {n : ℤ} {c : C} (hx : Lead x n c) (hc : c ≠ 0) :
    x ≠ 0 := by
  rintro rfl; exact hc (by rw [← hx.2]; rfl)

/-- A possibly degenerate expansion starts no later than an exact one. -/
lemma Lead.le {x : LaurentSeries C} {n m : ℤ} {c c' : C} (hx : Lead x n c) (hy : Lead x m c')
    (hc' : c' ≠ 0) : n ≤ m := by
  by_contra hlt
  exact hc' (by rw [← hy.2]; exact hx.1 m (not_le.mp hlt))

lemma Lead.lt_of_zero {x : LaurentSeries C} {n m : ℤ} {c' : C} (hx : Lead x n 0)
    (hy : Lead x m c') (hc' : c' ≠ 0) : n < m := by
  rcases (hx.le hy hc').lt_or_eq with h | h
  · exact h
  · subst h; exact absurd (hx.2.symm.trans hy.2).symm hc'

lemma Lead.unique {x : LaurentSeries C} {n m : ℤ} {c c' : C} (hx : Lead x n c) (hy : Lead x m c')
    (hc : c ≠ 0) (hc' : c' ≠ 0) : n = m ∧ c = c' := by
  have h : n = m := le_antisymm (hx.le hy hc') (hy.le hx hc)
  subst h; exact ⟨rfl, hx.2.symm.trans hy.2⟩

lemma Lead.coeff_eq {x : LaurentSeries C} {n : ℤ} {c c' : C} (hx : Lead x n c) (hy : Lead x n c') :
    c = c' := hx.2.symm.trans hy.2

lemma lead_of_ne_zero {x : LaurentSeries C} (hx : x ≠ 0) : ∃ n c, c ≠ 0 ∧ Lead x n c :=
  ⟨x.order, x.coeff x.order, fun h => hx (HahnSeries.coeff_order_eq_zero.mp h),
    fun _ hm => HahnSeries.coeff_eq_zero_of_lt_order hm, rfl⟩

lemma Lead.order_eq {x : LaurentSeries C} {n : ℤ} {c : C} (hx : Lead x n c) (hc : c ≠ 0) :
    x.order = n ∧ x.leadingCoeff = c := by
  have h0 : Lead x x.order (x.coeff x.order) :=
    ⟨fun _ hm => HahnSeries.coeff_eq_zero_of_lt_order hm, rfl⟩
  obtain ⟨e1, e2⟩ := hx.unique h0 hc
    (fun h => hx.ne_zero hc (HahnSeries.coeff_order_eq_zero.mp h))
  exact ⟨e1.symm, by rw [HahnSeries.leadingCoeff_eq, ← e2]⟩

lemma Lead.const (c : C) : Lead (HahnSeries.C c : LaurentSeries C) 0 c :=
  ⟨fun m hm => by rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hm.ne],
    by rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]⟩

lemma Lead.mul {x y : LaurentSeries C} {n m : ℤ} {c c' : C} (hx : Lead x n c) (hy : Lead y m c') :
    Lead (x * y) (n + m) (c * c') := by
  have hle : ((n + m : ℤ) : WithTop ℤ) ≤ (x * y).orderTop := by
    rw [HahnSeries.orderTop_mul, WithTop.coe_add]
    exact add_le_add hx.le_orderTop hy.le_orderTop
  refine ⟨fun j hj => HahnSeries.coeff_eq_zero_of_lt_orderTop
    (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hj) hle), ?_⟩
  by_cases hc : c = 0
  · subst hc
    rw [zero_mul]
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    have h1 : (n : WithTop ℤ) < x.orderTop :=
      lt_of_le_of_ne hx.le_orderTop fun h => HahnSeries.coeff_orderTop_ne h.symm hx.2
    rw [HahnSeries.orderTop_mul, WithTop.coe_add]
    exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top h1 hy.le_orderTop
  by_cases hc' : c' = 0
  · subst hc'
    rw [mul_zero]
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    have h1 : (m : WithTop ℤ) < y.orderTop :=
      lt_of_le_of_ne hy.le_orderTop fun h => HahnSeries.coeff_orderTop_ne h.symm hy.2
    rw [HahnSeries.orderTop_mul, WithTop.coe_add]
    exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top hx.le_orderTop h1
  obtain ⟨e1, e2⟩ := hx.order_eq hc
  obtain ⟨e3, e4⟩ := hy.order_eq hc'
  rw [← e1, ← e2, ← e3, ← e4]
  exact HahnSeries.coeff_mul_order_add_order x y

lemma Lead.pow3 {x : LaurentSeries C} {n : ℤ} {c : C} (hx : Lead x n c) :
    Lead (x ^ 3) (3 * n) (c ^ 3) := by
  have := (hx.mul hx).mul hx
  rw [show x ^ 3 = x * x * x by ring, show 3 * n = n + n + n by ring,
    show c ^ 3 = c * c * c by ring]
  exact this

lemma Lead.one : Lead (1 : LaurentSeries C) 0 1 := by
  have := Lead.const (1 : C); rwa [HahnSeries.C_one] at this

lemma Lead.inv {x : LaurentSeries C} {n : ℤ} {c : C} (hx : Lead x n c) (hc : c ≠ 0) :
    Lead x⁻¹ (-n) c⁻¹ := by
  have hx0 := hx.ne_zero hc
  obtain ⟨m, c', hc', h⟩ := lead_of_ne_zero (inv_ne_zero hx0)
  have h1 := hx.mul h
  rw [mul_inv_cancel₀ hx0] at h1
  obtain ⟨e1, e2⟩ := h1.unique Lead.one (mul_ne_zero hc hc') one_ne_zero
  have hm : m = -n := by omega
  have hcc : c' = c⁻¹ := eq_inv_of_mul_eq_one_right e2
  rw [← hm, ← hcc]; exact h

/-- Square roots: order halves, leading coefficient is a square root. -/
lemma Lead.sqrt {x y : LaurentSeries C} {n : ℤ} {c : C} (hx : Lead x n c) (hc : c ≠ 0)
    (hy : y ^ 2 = x) : ∃ m b, b ≠ 0 ∧ Lead y m b ∧ 2 * m = n ∧ b ^ 2 = c := by
  have hy0 : y ≠ 0 := by
    rintro rfl; exact hx.ne_zero hc (by rw [← hy]; ring)
  obtain ⟨m, b, hb, h⟩ := lead_of_ne_zero hy0
  have h1 := h.mul h
  rw [← pow_two, hy] at h1
  obtain ⟨e1, e2⟩ := h1.unique hx (mul_ne_zero hb hb) hc
  exact ⟨m, b, hb, h, by omega, by rw [pow_two]; exact e2⟩

lemma Lead.deriv {x : LaurentSeries C} {n : ℤ} {c : C} (hx : Lead x n c) :
    Lead (DimTwoFlowBox.laurentDeriv C x) (n - 1) ((n : C) * c) := by
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [DimTwoFlowBox.laurentDeriv_coeff, hx.1 (m + 1) (by omega), mul_zero]
  · rw [DimTwoFlowBox.laurentDeriv_coeff, sub_add_cancel, hx.2]

end Calculus


section Arith

variable {C : Type*} [Field C] [CharZero C]

lemma arithI {ν μ a₀ c₀ π₀ h b₁ b₂ u v w δ₀ : C} (hh : h ≠ 0)
    (hw : w ≠ 0) (ha0 : a₀ ≠ 0) (hπ : π₀ ≠ 0) (ub : u * b₁ = 1) (vb : v * b₂ = 1)
    (hδ : δ₀ * h * w ^ 2 = 1) (q1 : b₁ ^ 2 = π₀ * a₀) (q2 : b₂ ^ 2 = π₀ * c₀) (hac : a₀ = -c₀)
    (cw : -(u + v) = w) (cA : 4 * ν ^ 2 * a₀ * μ ^ 2 = h * w ^ 3)
    (cD : 6 * ν ^ 2 * δ₀ * μ ^ 2 = π₀ * v ^ 3 - π₀ * u ^ 3) : False := by
  have Hu : u ^ 2 * π₀ * a₀ = 1 := by linear_combination (u * b₁ + 1) * ub - u ^ 2 * q1
  have Hv : v ^ 2 * π₀ * c₀ = 1 := by linear_combination (v * b₂ + 1) * vb - v ^ 2 * q2
  have Hv2 : v ^ 2 = -u ^ 2 := by
    have h0 : (v ^ 2 + u ^ 2) * (π₀ * a₀) = 0 := by
      linear_combination Hu - Hv + (v ^ 2 * π₀) * hac
    have := (mul_eq_zero.mp h0).resolve_right (mul_ne_zero hπ ha0)
    linear_combination this
  have cD' : 6 * ν ^ 2 * μ ^ 2 = h * w ^ 2 * π₀ * (v ^ 3 - u ^ 3) := by
    linear_combination (h * w ^ 2) * cD - 6 * ν ^ 2 * μ ^ 2 * hδ
  have k1 : h * w ^ 2 * (v ^ 3 - u ^ 3) = h * w ^ 2 * ((3 / 2) * u ^ 2 * w) := by
    linear_combination (-u ^ 2 * a₀) * cD' + (3 / 2) * u ^ 2 * cA
      - h * w ^ 2 * (v ^ 3 - u ^ 3) * Hu
  have k2 : v ^ 3 - u ^ 3 = (3 / 2) * u ^ 2 * w :=
    mul_left_cancel₀ (mul_ne_zero hh (pow_ne_zero 2 hw)) k1
  have k3 : u ^ 2 * (u + v) = 0 := by linear_combination 2 * k2 - 2 * v * Hv2 - 3 * u ^ 2 * cw
  have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one ub
  have := (mul_eq_zero.mp k3).resolve_left (pow_ne_zero 2 hu)
  exact hw (by rw [← cw, this, neg_zero])

lemma arithIII {ν μ c₀ π₀ h b₂ v w δ₀ : C} (hν : ν ≠ 0) (hμ : μ ≠ 0) (hc0 : c₀ ≠ 0)
    (vb : v * b₂ = 1) (hδ : δ₀ * h * w ^ 2 = 1) (q2 : b₂ ^ 2 = π₀ * c₀) (cw : -v = w)
    (cC : -(4 * ν ^ 2 * c₀ * μ ^ 2) = h * w ^ 3) (cD : 6 * ν ^ 2 * δ₀ * μ ^ 2 = π₀ * v ^ 3) :
    False := by
  subst cw
  have Hv : v ^ 2 * π₀ * c₀ = 1 := by linear_combination (v * b₂ + 1) * vb - v ^ 2 * q2
  have cD' : 6 * ν ^ 2 * μ ^ 2 = h * v ^ 2 * (π₀ * v ^ 3) := by
    linear_combination (h * v ^ 2) * cD - 6 * ν ^ 2 * μ ^ 2 * hδ
  have X : 6 * ν ^ 2 * μ ^ 2 * c₀ = h * v ^ 3 := by
    linear_combination c₀ * cD' + h * v ^ 3 * Hv
  have Y : 2 * (ν ^ 2 * c₀ * μ ^ 2) = 0 := by linear_combination X + cC
  have h2 : (2 : C) ≠ 0 := two_ne_zero
  exact mul_ne_zero h2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hν) hc0) (pow_ne_zero 2 hμ)) Y

lemma arithV {j μ α α' π₀ h b₁ b₂ u v w δ₀ : C} (hj : j ≠ 0) (hμ : μ ≠ 0) (hh : h ≠ 0)
    (hw : w ≠ 0) (ub : u * b₁ = 1) (vb : v * b₂ = 1) (hδ : δ₀ * h * w ^ 2 = 1)
    (huv : u + v = 0) (cA : 5 * j ^ 2 * α * μ ^ 2 = -(h * w ^ 3))
    (cC : 5 * j ^ 2 * α' * μ ^ 2 = h * w ^ 3)
    (cD : 12 * j ^ 2 * δ₀ * μ ^ 2 = π₀ * v ^ 3 - π₀ * u ^ 3)
    (cG : w * b₁ * b₂ * (b₁ - b₂) = -(π₀ * (α - α'))) : False := by
  have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one ub
  have hα : α' = -α := by
    have h0 : (5 * j ^ 2 * μ ^ 2) * (α + α') = 0 := by linear_combination cA + cC
    have h5 : (5 : C) ≠ 0 := by norm_num
    have := (mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (mul_ne_zero h5 (pow_ne_zero 2 hj)) (pow_ne_zero 2 hμ))
    linear_combination this
  have hb : b₂ = -b₁ := by
    have : u * (b₁ + b₂) = u * 0 := by linear_combination ub - vb + b₂ * huv
    linear_combination mul_left_cancel₀ hu this
  have hv : v = -u := by linear_combination huv
  subst hα hb hv
  have G1 : w * b₁ ^ 3 = π₀ * α := by linear_combination (-1 / 2) * cG
  have G2 : w = π₀ * α * u ^ 3 := by
    linear_combination u ^ 3 * G1 - w * (u ^ 2 * b₁ ^ 2 + u * b₁ + 1) * ub
  have cD' : 12 * j ^ 2 * μ ^ 2 = h * w ^ 2 * (π₀ * (-u) ^ 3 - π₀ * u ^ 3) := by
    linear_combination (h * w ^ 2) * cD - 12 * j ^ 2 * μ ^ 2 * hδ
  have Z : 2 * (h * w ^ 3) = 0 := by
    linear_combination -5 * α * cD' + 12 * cA - 10 * h * w ^ 2 * G2
  have h2 : (2 : C) ≠ 0 := two_ne_zero
  exact mul_ne_zero h2 (mul_ne_zero hh (pow_ne_zero 3 hw)) Z

end Arith

section Core

variable {C : Type*} [Field C] {K : Type*} [Field K]

lemma Lead.congr {x : LaurentSeries C} {n n' : ℤ} {c c' : C} (h : Lead x n c) (hn : n = n')
    (hc : c = c') : Lead x n' c' := hn ▸ hc ▸ h

lemma Lead.zero (n : ℤ) : Lead (0 : LaurentSeries C) n 0 := ⟨fun _ _ => rfl, rfl⟩

/-- Abstract Puiseux place at infinity: `ι (D x)` has the expansion of `-(n/e) x / ξ`. -/
structure Place (ι : K →+* LaurentSeries C) (D : K →+ K) (cst : C →+* K) (e : ℤ) (μ : C) :
    Prop where
  he : 0 < e
  hμ : μ ≠ 0
  ι_cst : ∀ c, ι (cst c) = HahnSeries.C c
  D_cst : ∀ c, D (cst c) = 0
  lead_D : ∀ (x : K) (n : ℤ) (c : C), Lead (ι x) n c →
    Lead (ι (D x)) (n + e) (-(n : C) * c * μ)

/-- The critical path system inside the place. -/
structure Sys (ι : K →+* LaurentSeries C) (D : K →+ K) (cst : C →+* K) (e : ℤ)
    (p k a c d β₁ β₂ β₃ : K) (h π₀ : C) : Prop where
  hh : h ≠ 0
  hπ : π₀ ≠ 0
  hp : Lead (ι p) (-e) π₀
  hk : Lead (ι k) (-e) π₀
  hkp : ∃ b, Lead (ι (k - p)) 0 b
  ea : D (D a) = -(cst h * β₃⁻¹ ^ 3)
  ec : D (D c) = cst h * β₃⁻¹ ^ 3
  ed : D (D d) = k * β₂⁻¹ ^ 3 - p * β₁⁻¹ ^ 3
  s1 : β₁ ^ 2 = p * a
  s2 : β₂ ^ 2 = k * c
  s3 : β₃ ^ 2 = cst h * d
  n1 : β₁ ≠ 0
  n2 : β₂ ≠ 0
  n3 : β₃ ≠ 0
  hrec : β₁⁻¹ + β₂⁻¹ + β₃⁻¹ = 0

/-- Leading data of a critical path system. -/
structure Lds (ι : K →+* LaurentSeries C) (D : K →+ K) (e : ℤ)
    (p k a c d β₁ β₂ β₃ : K) (h π₀ : C) (na nc : ℤ) (a₀ c₀ : C)
    (m₁ m₂ m₃ : ℤ) (b₁ b₂ u v w δ₀ : C) : Prop where
  ub : u * b₁ = 1
  vb : v * b₂ = 1
  hw : w ≠ 0
  hδ : δ₀ * h * w ^ 2 = 1
  o1 : 2 * m₁ = na - e
  o2 : 2 * m₂ = nc - e
  q1 : b₁ ^ 2 = π₀ * a₀
  q2 : b₂ ^ 2 = π₀ * c₀
  l1 : Lead (ι β₁) m₁ b₁
  l2 : Lead (ι β₂) m₂ b₂
  i1 : Lead (ι β₁⁻¹) (-m₁) u
  i2 : Lead (ι β₂⁻¹) (-m₂) v
  i3 : Lead (ι β₃⁻¹) (-m₃) w
  fa : Lead (ι (D (D a))) (-3 * m₃) (-(h * w ^ 3))
  fc : Lead (ι (D (D c))) (-3 * m₃) (h * w ^ 3)
  ld : Lead (ι d) (2 * m₃) δ₀
  fk : Lead (ι (k * β₂⁻¹ ^ 3)) (-e - 3 * m₂) (π₀ * v ^ 3)
  fp : Lead (ι (p * β₁⁻¹ ^ 3)) (-e - 3 * m₁) (π₀ * u ^ 3)

variable {ι : K →+* LaurentSeries C} {D : K →+ K} {cst : C →+* K} {e : ℤ} {μ : C}
  {p k a c d β₁ β₂ β₃ : K} {h π₀ : C}

lemma Place.lead_DD (Pl : Place ι D cst e μ) {x : K} {n : ℤ} {c : C} (hx : Lead (ι x) n c) :
    Lead (ι (D (D x))) (n + 2 * e) ((n : C) * ((n + e : ℤ) : C) * c * μ ^ 2) :=
  (Pl.lead_D _ _ _ (Pl.lead_D _ _ _ hx)).congr (by ring) (by push_cast; ring)

/-- The symmetry exchanging the two end pairs. -/
lemma Sys.swap (S : Sys ι D cst e p k a c d β₁ β₂ β₃ h π₀) :
    Sys ι D cst e k p c a (-d) β₂ β₁ β₃ (-h) π₀ where
  hh := neg_ne_zero.mpr S.hh
  hπ := S.hπ
  hp := S.hk
  hk := S.hp
  hkp := by
    obtain ⟨b, hb⟩ := S.hkp
    exact ⟨-b, by rw [← neg_sub, map_neg]; exact hb.neg⟩
  ea := by rw [S.ec, map_neg]; ring
  ec := by rw [S.ea, map_neg]; ring
  ed := by rw [map_neg, map_neg, S.ed]; ring
  s1 := S.s2
  s2 := S.s1
  s3 := by rw [map_neg, neg_mul_neg]; exact S.s3
  n1 := S.n2
  n2 := S.n1
  n3 := S.n3
  hrec := by rw [← S.hrec]; ring

lemma Sys.extract (Pl : Place ι D cst e μ) (S : Sys ι D cst e p k a c d β₁ β₂ β₃ h π₀)
    {na nc : ℤ} {a₀ c₀ : C} (ha : Lead (ι a) na a₀) (ha0 : a₀ ≠ 0) (hc : Lead (ι c) nc c₀)
    (hc0 : c₀ ≠ 0) :
    ∃ m₁ m₂ m₃ b₁ b₂ u v w δ₀,
      Lds ι D e p k a c d β₁ β₂ β₃ h π₀ na nc a₀ c₀ m₁ m₂ m₃ b₁ b₂ u v w δ₀ := by
  obtain ⟨m₁, b₁, hb₁, l1, o1, q1⟩ := (S.hp.mul ha).sqrt (mul_ne_zero S.hπ ha0)
    (show (ι β₁) ^ 2 = ι p * ι a by rw [← map_pow, S.s1, map_mul])
  obtain ⟨m₂, b₂, hb₂, l2, o2, q2⟩ := (S.hk.mul hc).sqrt (mul_ne_zero S.hπ hc0)
    (show (ι β₂) ^ 2 = ι k * ι c by rw [← map_pow, S.s2, map_mul])
  obtain ⟨m₃, b₃, hb₃, l3⟩ := lead_of_ne_zero ((map_ne_zero ι).mpr S.n3)
  have i1 : Lead (ι β₁⁻¹) (-m₁) b₁⁻¹ := by rw [map_inv₀]; exact l1.inv hb₁
  have i2 : Lead (ι β₂⁻¹) (-m₂) b₂⁻¹ := by rw [map_inv₀]; exact l2.inv hb₂
  have i3 : Lead (ι β₃⁻¹) (-m₃) b₃⁻¹ := by rw [map_inv₀]; exact l3.inv hb₃
  have hF : Lead (ι (cst h * β₃⁻¹ ^ 3)) (-3 * m₃) (h * b₃⁻¹ ^ 3) := by
    rw [map_mul, map_pow, Pl.ι_cst]
    exact ((Lead.const h).mul i3.pow3).congr (by ring) rfl
  have hCh : (HahnSeries.C h : LaurentSeries C) ≠ 0 := HahnSeries.C_ne_zero S.hh
  have hd : ι d = ι β₃ * ι β₃ * (HahnSeries.C h)⁻¹ := by
    have h1 : ι β₃ ^ 2 = HahnSeries.C h * ι d := by rw [← map_pow, S.s3, map_mul, Pl.ι_cst]
    rw [← pow_two, h1]; field_simp
  refine ⟨m₁, m₂, m₃, b₁, b₂, b₁⁻¹, b₂⁻¹, b₃⁻¹, b₃ * b₃ * h⁻¹, ?_⟩
  exact
    { ub := inv_mul_cancel₀ hb₁
      vb := inv_mul_cancel₀ hb₂
      hw := inv_ne_zero hb₃
      hδ := by have := S.hh; field_simp
      o1 := by omega
      o2 := by omega
      q1 := q1
      q2 := q2
      l1 := l1
      l2 := l2
      i1 := i1
      i2 := i2
      i3 := i3
      fa := by rw [S.ea, map_neg]; exact hF.neg
      fc := by rw [S.ec]; exact hF
      ld := by
        rw [hd]
        exact ((l3.mul l3).mul ((Lead.const h).inv S.hh)).congr (by ring) rfl
      fk := by
        rw [map_mul, map_pow]
        exact (S.hk.mul i2.pow3).congr (by ring) rfl
      fp := by
        rw [map_mul, map_pow]
        exact (S.hp.mul i1.pow3).congr (by ring) rfl }

lemma Sys.rec3 (S : Sys ι D cst e p k a c d β₁ β₂ β₃ h π₀) {n : ℤ} {u v : C}
    (h1 : Lead (ι β₁⁻¹) n u) (h2 : Lead (ι β₂⁻¹) n v) : Lead (ι β₃⁻¹) n (-(u + v)) := by
  have : β₃⁻¹ = -(β₁⁻¹ + β₂⁻¹) := by linear_combination S.hrec
  rw [this, map_neg, map_add]; exact (h1.add h2).neg

lemma Sys.forceD (S : Sys ι D cst e p k a c d β₁ β₂ β₃ h π₀) {n : ℤ} {x y : C}
    (h1 : Lead (ι (k * β₂⁻¹ ^ 3)) n x) (h2 : Lead (ι (p * β₁⁻¹ ^ 3)) n y) :
    Lead (ι (D (D d))) n (x - y) := by
  rw [S.ed, map_sub]; exact h1.sub h2

end Core

section Cases

variable {C : Type*} [Field C] [CharZero C] {K : Type*} [Field K]
  {ι : K →+* LaurentSeries C} {D : K →+ K} {cst : C →+* K} {e : ℤ} {μ : C}
  {p k a c d β₁ β₂ β₃ : K} {h π₀ : C}

lemma Lds.hδ0 {na nc : ℤ} {a₀ c₀ : C} {m₁ m₂ m₃ : ℤ} {b₁ b₂ u v w δ₀ : C}
    (L : Lds ι D e p k a c d β₁ β₂ β₃ h π₀ na nc a₀ c₀ m₁ m₂ m₃ b₁ b₂ u v w δ₀) : δ₀ ≠ 0 := by
  rintro rfl
  have := L.hδ
  simp at this

/-- Cases 1 and 4 of TeX 4.15: equal growth exponents different from `0` and `1`. -/
theorem case_equal (Pl : Place ι D cst e μ) (S : Sys ι D cst e p k a c d β₁ β₂ β₃ h π₀)
    {n : ℤ} {a₀ c₀ : C} {m₁ m₂ m₃ : ℤ} {b₁ b₂ u v w δ₀ : C}
    (L : Lds ι D e p k a c d β₁ β₂ β₃ h π₀ n n a₀ c₀ m₁ m₂ m₃ b₁ b₂ u v w δ₀)
    (ha : Lead (ι a) n a₀) (ha0 : a₀ ≠ 0) (hc : Lead (ι c) n c₀) (hc0 : c₀ ≠ 0)
    (hn0 : n ≠ 0) (hne : n + e ≠ 0) : False := by
  have hnC : (n : C) ≠ 0 := Int.cast_ne_zero.mpr hn0
  have hneC : ((n + e : ℤ) : C) ≠ 0 := Int.cast_ne_zero.mpr hne
  have hF : h * w ^ 3 ≠ 0 := mul_ne_zero S.hh (pow_ne_zero 3 L.hw)
  obtain ⟨o3, cA⟩ := (Pl.lead_DD ha).unique L.fa
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hnC hneC) ha0) (pow_ne_zero 2 Pl.hμ))
    (neg_ne_zero.mpr hF)
  obtain ⟨-, cC⟩ := (Pl.lead_DD hc).unique L.fc
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hnC hneC) hc0) (pow_ne_zero 2 Pl.hμ)) hF
  have hm : m₂ = m₁ := by have := L.o1; have := L.o2; omega
  have hac : a₀ = -c₀ := by
    have h0 : ((n : C) * ((n + e : ℤ) : C) * μ ^ 2) * (a₀ + c₀) = 0 := by
      linear_combination cA + cC
    have := (mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (mul_ne_zero hnC hneC) (pow_ne_zero 2 Pl.hμ))
    linear_combination this
  have huv : u + v ≠ 0 := by
    intro h0
    have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one L.ub
    have hb : u * (b₁ + b₂) = u * 0 := by linear_combination L.ub - L.vb + b₂ * h0
    have hb' := mul_left_cancel₀ hu hb
    have h1 : π₀ * (a₀ - c₀) = 0 := by linear_combination (b₁ - b₂) * hb' - L.q1 + L.q2
    have h2 := (mul_eq_zero.mp h1).resolve_left S.hπ
    have h3 : (2 : C) * c₀ = 0 := by linear_combination -h2 + hac
    exact mul_ne_zero two_ne_zero hc0 h3
  obtain ⟨o4, cw⟩ := (S.rec3 L.i1 (L.i2.congr (by omega) rfl)).unique L.i3
    (neg_ne_zero.mpr huv) L.hw
  have o1 := L.o1
  obtain rfl : e = -5 * n := by omega
  obtain rfl : m₁ = 3 * n := by omega
  obtain rfl : m₃ = 3 * n := by omega
  subst hm
  have cD := (Pl.lead_DD L.ld).coeff_eq
    (S.forceD (L.fk.congr (by ring) rfl) (L.fp.congr (by ring) rfl))
  refine arithI (ν := (n : C)) (μ := μ) S.hh L.hw ha0 S.hπ L.ub L.vb L.hδ L.q1 L.q2 hac cw ?_ ?_
  · push_cast at cA; linear_combination -cA
  · push_cast at cD; linear_combination cD

/-- Case 2 of TeX 4.15: both growth exponents equal to `1`. -/
theorem case_both_one (Pl : Place ι D cst e μ) (S : Sys ι D cst e p k a c d β₁ β₂ β₃ h π₀)
    {a₀ c₀ : C} {m₁ m₂ m₃ : ℤ} {b₁ b₂ u v w δ₀ : C}
    (L : Lds ι D e p k a c d β₁ β₂ β₃ h π₀ (-e) (-e) a₀ c₀ m₁ m₂ m₃ b₁ b₂ u v w δ₀) : False := by
  have he := Pl.he
  have o1 := L.o1
  have o2 := L.o2
  have hle := (S.rec3 L.i1 (L.i2.congr (by omega) rfl)).le L.i3 L.hw
  have h1 : ((2 * m₃ : ℤ) : C) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have h2 : ((2 * m₃ + e : ℤ) : C) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hle2 := (S.forceD (L.fk.congr (show -e - 3 * m₂ = 2 * e by omega) rfl)
    (L.fp.congr (show -e - 3 * m₁ = 2 * e by omega) rfl)).le (Pl.lead_DD L.ld)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) L.hδ0) (pow_ne_zero 2 Pl.hμ))
  omega

/-- Case 3 of TeX 4.15: different growth exponents (`c` has the smaller one). -/
theorem case_lt (Pl : Place ι D cst e μ) (S : Sys ι D cst e p k a c d β₁ β₂ β₃ h π₀)
    {na nc : ℤ} {a₀ c₀ : C} {m₁ m₂ m₃ : ℤ} {b₁ b₂ u v w δ₀ : C}
    (L : Lds ι D e p k a c d β₁ β₂ β₃ h π₀ na nc a₀ c₀ m₁ m₂ m₃ b₁ b₂ u v w δ₀)
    (ha : Lead (ι a) na a₀) (ha0 : a₀ ≠ 0) (hc : Lead (ι c) nc c₀) (hc0 : c₀ ≠ 0)
    (hlt : na < nc) : False := by
  have he := Pl.he
  have o1 := L.o1
  have o2 := L.o2
  have hF : h * w ^ 3 ≠ 0 := mul_ne_zero S.hh (pow_ne_zero 3 L.hw)
  have hv : v ≠ 0 := left_ne_zero_of_mul_eq_one L.vb
  obtain ⟨o4, cw⟩ := (S.rec3 (L.i1.weaken (show -m₂ < -m₁ by omega)) L.i2).unique L.i3
    (by rw [zero_add]; exact neg_ne_zero.mpr hv) L.hw
  rw [zero_add] at cw
  have hC := Pl.lead_DD hc
  by_cases hn0 : nc = 0
  · have := (hC.congr rfl (by rw [hn0]; simp)).lt_of_zero L.fc hF
    omega
  by_cases hne : nc + e = 0
  · have h1 : (na : C) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have h2 : ((na + e : ℤ) : C) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    obtain ⟨o3, -⟩ := (Pl.lead_DD ha).unique L.fa
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) ha0) (pow_ne_zero 2 Pl.hμ))
      (neg_ne_zero.mpr hF)
    omega
  have hnC : (nc : C) ≠ 0 := Int.cast_ne_zero.mpr hn0
  have hneC : ((nc + e : ℤ) : C) ≠ 0 := Int.cast_ne_zero.mpr hne
  obtain ⟨o3, cC⟩ := hC.unique L.fc
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hnC hneC) hc0) (pow_ne_zero 2 Pl.hμ)) hF
  obtain rfl : e = -5 * nc := by omega
  obtain rfl : m₂ = 3 * nc := by omega
  obtain rfl : m₃ = 3 * nc := by omega
  have cD := (Pl.lead_DD L.ld).coeff_eq
    (S.forceD (L.fk.congr (by ring) rfl)
      (L.fp.weaken (show 2 * (3 * nc) + 2 * (-5 * nc) < -(-5 * nc) - 3 * m₁ by omega)))
  refine arithIII (ν := (nc : C)) (μ := μ) hnC Pl.hμ hc0 L.vb L.hδ L.q2 cw ?_ ?_
  · push_cast at cC; linear_combination cC
  · push_cast at cD; linear_combination cD

/-- Case 5 of TeX 4.15: both end components bounded with nonzero limits. -/
theorem case_bounded (Pl : Place ι D cst e μ) (S : Sys ι D cst e p k a c d β₁ β₂ β₃ h π₀)
    {a₀ c₀ : C} {m₁ m₂ m₃ : ℤ} {b₁ b₂ u v w δ₀ : C}
    (L : Lds ι D e p k a c d β₁ β₂ β₃ h π₀ 0 0 a₀ c₀ m₁ m₂ m₃ b₁ b₂ u v w δ₀)
    (ha : Lead (ι a) 0 a₀) (hc : Lead (ι c) 0 c₀) : False := by
  have he := Pl.he
  have o1 := L.o1
  have o2 := L.o2
  have hF : h * w ^ 3 ≠ 0 := mul_ne_zero S.hh (pow_ne_zero 3 L.hw)
  have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one L.ub
  have o3 := ((Pl.lead_DD ha).congr rfl (by simp)).lt_of_zero L.fa (neg_ne_zero.mpr hF)
  have huv : u + v = 0 := by
    by_contra h0
    obtain ⟨o4, -⟩ := (S.rec3 L.i1 (L.i2.congr (by omega) rfl)).unique L.i3
      (neg_ne_zero.mpr h0) L.hw
    omega
  -- the two limits agree
  have hb : b₁ + b₂ = 0 := by
    have hb : u * (b₁ + b₂) = u * 0 := by linear_combination L.ub - L.vb + b₂ * huv
    exact mul_left_cancel₀ hu hb
  obtain rfl : a₀ = c₀ := by
    have h1 : π₀ * (a₀ - c₀) = 0 := by linear_combination (b₁ - b₂) * hb - L.q1 + L.q2
    have h2 := (mul_eq_zero.mp h1).resolve_left S.hπ
    linear_combination h2
  -- the `d''` balance
  have h1 : ((2 * m₃ : ℤ) : C) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have h2 : ((2 * m₃ + e : ℤ) : C) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hFd : π₀ * v ^ 3 - π₀ * u ^ 3 ≠ 0 := by
    intro h0
    have h3 : (2 : C) * (π₀ * u ^ 3) = 0 := by
      linear_combination -h0 + π₀ * (u ^ 2 - u * v + v ^ 2) * huv
    exact mul_ne_zero two_ne_zero (mul_ne_zero S.hπ (pow_ne_zero 3 hu)) h3
  obtain ⟨o5, cD⟩ := (Pl.lead_DD L.ld).unique
    (S.forceD L.fk (L.fp.congr (show -e - 3 * m₁ = -e - 3 * m₂ by omega) rfl))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) L.hδ0) (pow_ne_zero 2 Pl.hμ)) hFd
  -- first corrections of `a` and `c`
  have corr : ∀ (x : K) (f : C), Lead (ι x) 0 a₀ → Lead (ι (D (D x))) (-3 * m₃) f → f ≠ 0 →
      ∃ (j : ℤ) (α : C), Lead (ι (x - cst a₀)) j α ∧ j + 2 * e = -3 * m₃ ∧
        (j : C) * ((j + e : ℤ) : C) * α * μ ^ 2 = f := by
    intro x f hx hf hf0
    have hx0 : Lead (ι (x - cst a₀)) 0 0 := by
      rw [map_sub, Pl.ι_cst]; exact (hx.sub (Lead.const a₀)).congr rfl (sub_self _)
    have hDD : D (D (x - cst a₀)) = D (D x) := by rw [map_sub, Pl.D_cst, sub_zero]
    have hne : ι (x - cst a₀) ≠ 0 := by
      intro h0
      have h3 := Pl.lead_DD (x := x - cst a₀) (n := -3 * m₃ - 2 * e) (c := 0)
        (by rw [h0]; exact Lead.zero _)
      rw [hDD] at h3
      have := (h3.congr rfl (by simp)).lt_of_zero hf hf0
      omega
    obtain ⟨j, α, hα, hxl⟩ := lead_of_ne_zero hne
    have hj := hx0.lt_of_zero hxl hα
    have h3 := Pl.lead_DD hxl
    rw [hDD] at h3
    have hj1 : (j : C) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hj2 : ((j + e : ℤ) : C) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    obtain ⟨o6, c6⟩ := h3.unique hf
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hj1 hj2) hα) (pow_ne_zero 2 Pl.hμ)) hf0
    exact ⟨j, α, hxl, o6, c6⟩
  obtain ⟨j, α, hxl, o6, cA⟩ := corr a _ ha L.fa (neg_ne_zero.mpr hF)
  obtain ⟨j', α', hyl, o7, cC⟩ := corr c _ hc L.fc hF
  obtain rfl : j = j' := by omega
  -- the reciprocal sum at subleading order
  obtain ⟨b', hB⟩ := S.hkp
  have hN : Lead (ι (p * ((a - cst a₀) - (c - cst a₀)) - (k - p) * c)) (-e + j)
      (π₀ * (α - α') - 0) := by
    rw [map_sub, map_mul, map_sub, map_mul]
    exact ((S.hp.mul (hxl.sub hyl))).sub ((hB.mul hc).weaken (by omega))
  have hid : β₃⁻¹ * β₁ * β₂ * (β₁ - β₂) = -(p * ((a - cst a₀) - (c - cst a₀)) - (k - p) * c) := by
    have h3 : β₃⁻¹ = -(β₁⁻¹ + β₂⁻¹) := by linear_combination S.hrec
    have h4 : p * ((a - cst a₀) - (c - cst a₀)) - (k - p) * c = β₁ ^ 2 - β₂ ^ 2 := by
      rw [S.s1, S.s2]; ring
    rw [h3, h4]
    have := S.n1
    have := S.n2
    field_simp
    ring
  have hG : Lead (ι (β₃⁻¹ * β₁ * β₂ * (β₁ - β₂))) (-m₃ + m₁ + m₂ + m₁) (w * b₁ * b₂ * (b₁ - b₂)) := by
    rw [map_mul, map_mul, map_mul, map_sub]
    exact ((L.i3.mul L.l1).mul L.l2).mul (L.l1.sub (L.l2.congr (by omega) rfl))
  rw [hid, map_neg] at hG
  have cG := (hG.congr (show -m₃ + m₁ + m₂ + m₁ = -e + j by omega) rfl).coeff_eq hN.neg
  obtain rfl : e = 4 * j := by omega
  obtain rfl : m₃ = -3 * j := by omega
  have hjC : (j : C) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  refine arithV (j := (j : C)) (μ := μ) (α := α) (α' := α') (π₀ := π₀) hjC Pl.hμ S.hh L.hw L.ub L.vb L.hδ
    huv ?_ ?_ ?_ ?_
  · push_cast at cA; linear_combination cA
  · push_cast at cC; linear_combination cC
  · push_cast at cD; linear_combination cD
  · linear_combination cG

/-- The critical path system has no solution in a Puiseux place at infinity. -/
theorem core (Pl : Place ι D cst e μ) (S : Sys ι D cst e p k a c d β₁ β₂ β₃ h π₀) : False := by
  have hpa : p * a ≠ 0 := by rw [← S.s1]; exact pow_ne_zero 2 S.n1
  have hkc : k * c ≠ 0 := by rw [← S.s2]; exact pow_ne_zero 2 S.n2
  obtain ⟨na, a₀, ha0, ha⟩ := lead_of_ne_zero ((map_ne_zero ι).mpr (right_ne_zero_of_mul hpa))
  obtain ⟨nc, c₀, hc0, hc⟩ := lead_of_ne_zero ((map_ne_zero ι).mpr (right_ne_zero_of_mul hkc))
  rcases lt_trichotomy na nc with hlt | rfl | hgt
  · obtain ⟨m₁, m₂, m₃, b₁, b₂, u, v, w, δ₀, L⟩ := S.extract Pl ha ha0 hc hc0
    exact case_lt Pl S L ha ha0 hc hc0 hlt
  · obtain ⟨m₁, m₂, m₃, b₁, b₂, u, v, w, δ₀, L⟩ := S.extract Pl ha ha0 hc hc0
    by_cases hn0 : na = 0
    · subst hn0; exact case_bounded Pl S L ha hc
    by_cases hne : na + e = 0
    · obtain rfl : na = -e := by omega
      exact case_both_one Pl S L
    exact case_equal Pl S L ha ha0 hc hc0 hn0 hne
  · obtain ⟨m₁, m₂, m₃, b₁, b₂, u, v, w, δ₀, L⟩ := S.swap.extract Pl hc hc0 ha ha0
    exact case_lt Pl S.swap L hc hc0 ha ha0 hgt

end Cases

end CritPath

section Final

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

namespace CritPath

omit [CharZero C] in
/-- Algebraicity passes to a larger base field. -/
lemma isAlgebraic_of_le {E₁ E₂ : IntermediateField C F} (hle : E₁ ≤ E₂) {x : F}
    (hx : IsAlgebraic E₁ x) : IsAlgebraic E₂ x := by
  obtain ⟨f, hf0, hf⟩ := hx
  refine ⟨f.map (IntermediateField.inclusion hle).toRingHom,
    (Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr hf0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hf

/-- A Puiseux place at infinity is an abstract place. -/
lemma place_of_puiseux {P : FlowCoeff C F} {K : IntermediateField C F} (Q : PuiseuxInfty P K) :
    ∃ x₀ : C, x₀ ≠ 0 ∧ Lead (Q.ι ⟨P.ξ, Q.ξ_mem⟩) (-(Q.e : ℤ)) x₀ ∧
      Place Q.ι
        ({ toFun := fun x => ⟨P.d x, Q.d_mem x x.2⟩
           map_zero' := Subtype.ext (by simp)
           map_add' := fun x y => Subtype.ext (by simp) } : K →+ K)
        (algebraMap C K) (Q.e : ℤ) (((Q.e : ℤ) : C) * (Q.ι ⟨P.ξ, Q.ξ_mem⟩).coeff (-(Q.e : ℤ)))⁻¹ := by
  have he : (0 : ℤ) < Q.e := by exact_mod_cast Q.he
  have heC : ((Q.e : ℤ) : C) ≠ 0 := Int.cast_ne_zero.mpr he.ne'
  have hX : Lead (Q.ι ⟨P.ξ, Q.ξ_mem⟩) (-(Q.e : ℤ)) ((Q.ι ⟨P.ξ, Q.ξ_mem⟩).coeff (-(Q.e : ℤ))) :=
    ⟨fun m hm => HahnSeries.coeff_eq_zero_of_lt_orderTop
      (by rw [Q.ord_ξ]; exact WithTop.coe_lt_coe.mpr hm), rfl⟩
  have hx₀ : (Q.ι ⟨P.ξ, Q.ξ_mem⟩).coeff (-(Q.e : ℤ)) ≠ 0 := HahnSeries.coeff_orderTop_ne Q.ord_ξ
  refine ⟨_, hx₀, hX, ?_⟩
  have hdX := hX.deriv
  have hdX0 : ((-(Q.e : ℤ) : ℤ) : C) * (Q.ι ⟨P.ξ, Q.ξ_mem⟩).coeff (-(Q.e : ℤ)) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hx₀
  exact
    { he := he
      hμ := inv_ne_zero (mul_ne_zero heC hx₀)
      ι_cst := Q.ι_C
      D_cst := fun c => Subtype.ext (by simp)
      lead_D := fun x n c hx => by
        have key := Q.ι_d x
        have hne := hdX.ne_zero hdX0
        have e1 : Q.ι ⟨P.d x, Q.d_mem x x.2⟩ = DimTwoFlowBox.laurentDeriv C (Q.ι x) *
            (DimTwoFlowBox.laurentDeriv C (Q.ι ⟨P.ξ, Q.ξ_mem⟩))⁻¹ :=
          (eq_mul_inv_iff_mul_eq₀ hne).mpr key
        show Lead (Q.ι ⟨P.d x, Q.d_mem x x.2⟩) _ _
        rw [e1]
        refine (hx.deriv.mul (hdX.inv hdX0)).congr (by ring) ?_
        push_cast
        rw [neg_mul, inv_neg]
        ring }

end CritPath

/-- **Exclusion of the critical path system** (TeX Section 4.15), given Puiseux places at
`ξ = ∞`. -/
theorem PathCriticalAlg.false {P : FlowCoeff C F} (hS : PuiseuxSupply P)
    (H : PathCriticalAlg P) : False := by
  classical
  obtain ⟨p, k, a, c, d, β₁, β₂, β₃, h, b, hh, -, hdp, hddp, hk, ea, ec, ed, s1, s2, s3, n1, n2,
    n3, hrec, halg⟩ := H
  obtain ⟨s, t, hp⟩ := P.exists_aff hddp
  rw [aeval_aff] at hp
  have hs : s ≠ 0 := by
    rintro rfl
    apply hdp
    rw [hp]; simp
  have hξE : P.ξ ∈ IntermediateField.adjoin C {P.ξ} :=
    IntermediateField.mem_adjoin_simple_self C P.ξ
  have hpE : p ∈ IntermediateField.adjoin C {P.ξ} := by
    rw [hp]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) hξE)
      (IntermediateField.algebraMap_mem _ _)
  have hkE : k ∈ IntermediateField.adjoin C {P.ξ} := by
    rw [hk]; exact add_mem hpE (IntermediateField.algebraMap_mem _ _)
  have haE : IsAlgebraic (IntermediateField.adjoin C {P.ξ}) a :=
    CritPath.isAlgebraic_of_le (IntermediateField.adjoin_simple_le_iff.mpr hpE) halg
  have hAE : a + c ∈ IntermediateField.adjoin C {P.ξ} := by
    have h0 : P.d (P.d (a + c)) = 0 := by rw [map_add, map_add, ea, ec]; ring
    obtain ⟨s', t', hA⟩ := P.exists_aff h0
    rw [hA]; exact aeval_mem_adjoin_xi P _
  have hcE : IsAlgebraic (IntermediateField.adjoin C {P.ξ}) c := by
    have := (isAlgebraic_algebraMap
      (⟨a + c, hAE⟩ : IntermediateField.adjoin C {P.ξ}) (A := F)).sub haE
    simpa using this
  have hb1 : IsAlgebraic (IntermediateField.adjoin C {P.ξ}) β₁ := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [s1]
    exact (isAlgebraic_algebraMap (⟨p, hpE⟩ : IntermediateField.adjoin C {P.ξ}) (A := F)).mul haE
  have hb2 : IsAlgebraic (IntermediateField.adjoin C {P.ξ}) β₂ := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [s2]
    exact (isAlgebraic_algebraMap (⟨k, hkE⟩ : IntermediateField.adjoin C {P.ξ}) (A := F)).mul hcE
  obtain ⟨K, hK, ⟨Q⟩⟩ := hS {a, c, β₁, β₂} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [haE, hcE, hb1, hb2])
  have haK : a ∈ K := hK a (by simp)
  have hcK : c ∈ K := hK c (by simp)
  have h1K : β₁ ∈ K := hK β₁ (by simp)
  have h2K : β₂ ∈ K := hK β₂ (by simp)
  have hpK : p ∈ K := by
    rw [hp]; exact add_mem (mul_mem (K.algebraMap_mem _) Q.ξ_mem) (K.algebraMap_mem _)
  have hkK : k ∈ K := by rw [hk]; exact add_mem hpK (K.algebraMap_mem _)
  have h3K : β₃ ∈ K := by
    have e3 : β₃ = (-(β₁⁻¹ + β₂⁻¹))⁻¹ := by
      rw [eq_comm, inv_eq_iff_eq_inv]; linear_combination -hrec
    rw [e3]; exact K.inv_mem (K.neg_mem (K.add_mem (K.inv_mem h1K) (K.inv_mem h2K)))
  have hhF : algebraMap C F h ≠ 0 := (_root_.map_ne_zero _).mpr hh
  have hdK : d ∈ K := by
    have e4 : d = (algebraMap C F h)⁻¹ * β₃ ^ 2 := by rw [s3]; field_simp
    rw [e4]; exact K.mul_mem (K.inv_mem (K.algebraMap_mem _)) (pow_mem h3K 2)
  obtain ⟨x₀, hx₀, hX, Pl⟩ := CritPath.place_of_puiseux Q
  have hpL : CritPath.Lead (Q.ι ⟨p, hpK⟩) (-(Q.e : ℤ)) (s * x₀) := by
    have e5 : (⟨p, hpK⟩ : K) = algebraMap C K s * ⟨P.ξ, Q.ξ_mem⟩ + algebraMap C K t :=
      Subtype.ext hp
    rw [e5, map_add, map_mul, Q.ι_C, Q.ι_C]
    have he : (0 : ℤ) < Q.e := by exact_mod_cast Q.he
    exact (((CritPath.Lead.const s).mul hX).add
      ((CritPath.Lead.const t).weaken (by omega))).congr (by ring) (by ring)
  have hkp : (⟨k, hkK⟩ : K) - ⟨p, hpK⟩ = algebraMap C K b :=
    Subtype.ext (by show k - p = algebraMap C F b; rw [hk]; ring)
  have hkpL : CritPath.Lead (Q.ι ((⟨k, hkK⟩ : K) - ⟨p, hpK⟩)) 0 b := by
    rw [hkp, Q.ι_C]; exact CritPath.Lead.const b
  have hkL : CritPath.Lead (Q.ι ⟨k, hkK⟩) (-(Q.e : ℤ)) (s * x₀) := by
    have e6 : (⟨k, hkK⟩ : K) = ⟨p, hpK⟩ + ((⟨k, hkK⟩ : K) - ⟨p, hpK⟩) := by ring
    have he : (0 : ℤ) < Q.e := by exact_mod_cast Q.he
    rw [e6, map_add]
    exact (hpL.add (hkpL.weaken (by omega))).congr rfl (by ring)
  refine CritPath.core Pl (p := ⟨p, hpK⟩) (k := ⟨k, hkK⟩) (a := ⟨a, haK⟩) (c := ⟨c, hcK⟩)
    (d := ⟨d, hdK⟩) (β₁ := ⟨β₁, h1K⟩) (β₂ := ⟨β₂, h2K⟩) (β₃ := ⟨β₃, h3K⟩) (h := h)
    (π₀ := s * x₀) ?_
  exact
    { hh := hh
      hπ := mul_ne_zero hs hx₀
      hp := hpL
      hk := hkL
      hkp := ⟨b, hkpL⟩
      ea := Subtype.ext (by simpa using ea)
      ec := Subtype.ext (by simpa using ec)
      ed := Subtype.ext (by simpa using ed)
      s1 := Subtype.ext (by simpa using s1)
      s2 := Subtype.ext (by simpa using s2)
      s3 := Subtype.ext (by simpa using s3)
      n1 := fun h0 => n1 (congrArg Subtype.val h0)
      n2 := fun h0 => n2 (congrArg Subtype.val h0)
      n3 := fun h0 => n3 (congrArg Subtype.val h0)
      hrec := Subtype.ext (by simpa using hrec) }

end Final

end DimTwoTangent
end Saari.EqualMass
