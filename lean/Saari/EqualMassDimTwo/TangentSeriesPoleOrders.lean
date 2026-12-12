import Saari.EqualMassDimTwo.TangentSeriesInfiniteModel

/-!
# Equal-Mass (`no_dim_two`): order analysis at a star of poles (`0 sorry`)

Pure Laurent-series part of TeX Section 4.9, `sec:d2-tangent-star` (frame orders at a star of three
maximal poles), in `F((z))`:

* `Ord.Ex`, `Ord.Ge`: exact order / lower bound of the `z`-order, with their calculus;
* `Ord.star_types`: with generic (pairwise distinct) leading star squares, the triangle shares one
  circular coordinate (the polar type is well defined);
* `Ord.typeA_orders`, `Ord.common_order`: orders of the two columns; the three triangle zeros have
  a common order `s` (potential + ultrametric inequality);
* `Ord.frame_orders`: orders of the columns in the frame of the star centre;
* `Ord.frame_regular`: the angular and kinetic forms of that frame are regular;
* `TangentPoleModel.star_ratio_const_of_orders`: from the frame orders of a pole model, the divided
  decomposition of `exists_starCore`, and constancy of the leading star length ratios.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset

namespace Ord

section Basic

variable {F : Type*} [Field F]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F
local notation "ev" => PowerSeries.constantCoeff (R := F)

/-- exact `z`-order. -/
def Ex (x : LaurentSeries F) (k : ℤ) : Prop := x.orderTop = ((k : ℤ) : WithTop ℤ)

/-- lower bound of the `z`-order. -/
def Ge (x : LaurentSeries F) (k : ℤ) : Prop := ((k : ℤ) : WithTop ℤ) ≤ x.orderTop

theorem Ex.ne_zero {x : LaurentSeries F} {k : ℤ} (h : Ex x k) : x ≠ 0 := by
  rintro rfl
  rw [Ex, HahnSeries.orderTop_zero] at h
  exact WithTop.coe_ne_top h.symm

theorem Ex.ge {x : LaurentSeries F} {k : ℤ} (h : Ex x k) : Ge x k := le_of_eq h.symm

theorem Ge.mono {x : LaurentSeries F} {k l : ℤ} (h : Ge x k) (hl : l ≤ k) : Ge x l :=
  le_trans (by exact_mod_cast hl) h

theorem Ex.le_of_ge {x : LaurentSeries F} {k l : ℤ} (h : Ex x k) (h' : Ge x l) : l ≤ k := by
  rw [Ge, h] at h'
  exact_mod_cast h'

theorem Ex.unique {x : LaurentSeries F} {k l : ℤ} (h : Ex x k) (h' : Ex x l) : k = l := by
  rw [Ex, h] at h'
  exact_mod_cast h'

theorem ex_of_ne_zero {x : LaurentSeries F} (h : x ≠ 0) : ∃ k : ℤ, Ex x k :=
  ⟨x.order, (HahnSeries.order_eq_orderTop_of_ne_zero h).symm⟩

theorem Ge.zero (k : ℤ) : Ge (0 : LaurentSeries F) k := by
  rw [Ge, HahnSeries.orderTop_zero]; exact le_top

theorem Ex.mul {x y : LaurentSeries F} {k l : ℤ} (hx : Ex x k) (hy : Ex y l) :
    Ex (x * y) (k + l) := by
  rw [Ex, HahnSeries.orderTop_mul, hx, hy]; rfl

theorem Ge.mul {x y : LaurentSeries F} {k l : ℤ} (hx : Ge x k) (hy : Ge y l) :
    Ge (x * y) (k + l) := by
  rw [Ge, HahnSeries.orderTop_mul]
  exact le_trans (le_of_eq (WithTop.coe_add k l)) (add_le_add hx hy)

theorem Ge.add {x y : LaurentSeries F} {k : ℤ} (hx : Ge x k) (hy : Ge y k) : Ge (x + y) k :=
  le_trans (le_min hx hy) HahnSeries.min_orderTop_le_orderTop_add

theorem Ge.neg {x : LaurentSeries F} {k : ℤ} (hx : Ge x k) : Ge (-x) k := by
  rw [Ge, HahnSeries.orderTop_neg]; exact hx

theorem Ex.neg {x : LaurentSeries F} {k : ℤ} (hx : Ex x k) : Ex (-x) k := by
  rw [Ex, HahnSeries.orderTop_neg]; exact hx

theorem Ge.sub {x y : LaurentSeries F} {k : ℤ} (hx : Ge x k) (hy : Ge y k) : Ge (x - y) k := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem Ex.one : Ex (1 : LaurentSeries F) 0 := by
  rw [Ex, HahnSeries.orderTop_one]; rfl

theorem Ex.inv {x : LaurentSeries F} {k : ℤ} (hx : Ex x k) : Ex x⁻¹ (-k) := by
  obtain ⟨j, hj⟩ := ex_of_ne_zero (inv_ne_zero hx.ne_zero)
  have h := (hx.mul hj)
  rw [mul_inv_cancel₀ hx.ne_zero] at h
  have := Ex.one.unique h
  rw [show -k = j by omega]
  exact hj

theorem Ex.div {x y : LaurentSeries F} {k l : ℤ} (hx : Ex x k) (hy : Ex y l) :
    Ex (x / y) (k - l) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]; exact hx.mul hy.inv

theorem Ex.add_of_gt {x y : LaurentSeries F} {k : ℤ} (hx : Ex x k) (hy : Ge y (k + 1)) :
    Ex (x + y) k := by
  rw [Ex, HahnSeries.orderTop_add_eq_left, hx]
  rw [hx]
  exact lt_of_lt_of_le (by exact_mod_cast (lt_add_one k)) hy

theorem Ex.sub_of_gt {x y : LaurentSeries F} {k : ℤ} (hx : Ex x k) (hy : Ge y (k + 1)) :
    Ex (x - y) k := by
  rw [sub_eq_add_neg]; exact hx.add_of_gt hy.neg

theorem Ex.pow_two {x : LaurentSeries F} {k : ℤ} (hx : Ex x k) : Ex (x ^ 2) (2 * k) := by
  rw [sq, two_mul]; exact hx.mul hx

theorem Ge.ofPS (g : PowerSeries F) : Ge (ofPS g) 0 :=
  (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨g, rfl⟩

theorem Ge.exists_ofPS {x : LaurentSeries F} (h : Ge x 0) : ∃ g : PowerSeries F, x = ofPS g :=
  (zero_le_orderTop_iff_exists_powerSeries x).mp h

theorem Ex.ofPS {g : PowerSeries F} (h : ev g ≠ 0) : Ex (ofPS g) 0 := by
  refine le_antisymm ?_ (Ge.ofPS g)
  have h1 : (ofPS g).coeff 0 ≠ 0 := by rwa [coeff_zero_ofPowerSeries]
  exact_mod_cast HahnSeries.orderTop_le_of_coeff_ne_zero h1

theorem single_nat (k : ℕ) :
    (HahnSeries.single (k : ℤ) (1 : F) : LaurentSeries F) = ofPS (PowerSeries.X ^ k) :=
  (HahnSeries.ofPowerSeries_X_pow k).symm

theorem Ex.single (k : ℤ) : Ex (HahnSeries.single k (1 : F) : LaurentSeries F) k :=
  HahnSeries.orderTop_single one_ne_zero

theorem Ge.ofPS_of_ev {g : PowerSeries F} (h : ev g = 0) : Ge (ofPS g) 1 := by
  obtain ⟨g', rfl⟩ := PowerSeries.X_dvd_iff.mpr h
  rw [map_mul, HahnSeries.ofPowerSeries_X]
  have := (Ex.single (F := F) 1).ge.mul (Ge.ofPS g')
  simpa using this

theorem ev_eq_zero_of_ge {g : PowerSeries F} (h : Ge (ofPS g) 1) : ev g = 0 := by
  by_contra h0
  have := (Ex.ofPS h0).le_of_ge h
  omega

theorem ev_ne_zero_of_ex {g : PowerSeries F} (h : Ex (ofPS g) 0) : ev g ≠ 0 := by
  intro h0
  have := h.le_of_ge (Ge.ofPS_of_ev h0)
  omega

/-- a regular series of order `≥ k` is divisible by `z^k`. -/
theorem Ge.exists_X_pow {g : PowerSeries F} {k : ℕ} (h : Ge (ofPS g) (k : ℤ)) :
    ∃ g' : PowerSeries F, g = PowerSeries.X ^ k * g' := by
  have hd : PowerSeries.X ^ k ∣ g := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    have h1 : (ofPS g).coeff (n : ℤ) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hn) h)
    rwa [HahnSeries.ofPowerSeries_apply_coeff] at h1
  exact hd

theorem Ge.exists_single_mul {x : LaurentSeries F} {k : ℤ} (h : Ge x k) :
    ∃ g : PowerSeries F, HahnSeries.single (-k) (1 : F) * x = ofPS g := by
  have := (Ex.single (F := F) (-k)).ge.mul h
  rw [neg_add_cancel] at this
  exact this.exists_ofPS

theorem Ex.natCast [CharZero F] (n : ℕ) (hn : n ≠ 0) : Ex ((n : LaurentSeries F)) 0 := by
  have h : ((n : LaurentSeries F)) = ofPS (PowerSeries.C (n : F)) := by
    rw [map_natCast, map_natCast]
  rw [h]
  exact Ex.ofPS (by rw [PowerSeries.constantCoeff_C]; exact_mod_cast hn)

theorem Ex.ofNat [CharZero F] (n : ℕ) [n.AtLeastTwo] : Ex ((OfNat.ofNat n : LaurentSeries F)) 0 := by
  have := Ex.natCast (F := F) n (by have := Nat.AtLeastTwo.prop (n := n); omega)
  rw [← Nat.cast_ofNat (R := LaurentSeries F)]; exact this

variable {C : Type*} [Field C] [Algebra C F]

theorem Ge.serD (d : Derivation C F F) {x : LaurentSeries F} {k : ℤ} (h : Ge x k) :
    Ge (serD d x) k := by
  rw [Ge, HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [coeff_serD, HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le hj h), map_zero]

end Basic

section Star

variable {F : Type*} [Field F]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F
local notation "ev" => PowerSeries.constantCoeff (R := F)

theorem Ex.cast {x : LaurentSeries F} {k l : ℤ} (h : Ex x k) (e : k = l) : Ex x l := e ▸ h

theorem Ge.exists_X_pow_mul {x : LaurentSeries F} {k : ℕ} (h : Ge x (k : ℤ)) :
    ∃ g : PowerSeries F, x = ofPS (PowerSeries.X ^ k * g) := by
  obtain ⟨g, rfl⟩ := (h.mono (Int.natCast_nonneg k)).exists_ofPS
  obtain ⟨g', rfl⟩ := h.exists_X_pow
  exact ⟨g', rfl⟩

/-- One triangle edge `{0, i}` at a star: the ratio `t = a/a0` of the plus differences is a unit,
congruent to `1` or to the ratio `λ` of the star squares. -/
theorem type_edge {a0 a b0 b : LaurentSeries F} {ν : ℤ} (h0 : Ex (a0 * b0) ν) (h : Ex (a * b) ν)
    (t : Ge ((a0 - a) * (b0 - b)) (ν + 1)) :
    ∃ T Λ : PowerSeries F, ofPS T = a / a0 ∧ ofPS Λ = (a * b) / (a0 * b0) ∧ ev Λ ≠ 0 ∧
      ev T ≠ 0 ∧ (1 - ev T) * (ev T - ev Λ) = 0 := by
  have ha0 : a0 ≠ 0 := left_ne_zero_of_mul h0.ne_zero
  have hb0 : b0 ≠ 0 := right_ne_zero_of_mul h0.ne_zero
  have ha : a ≠ 0 := left_ne_zero_of_mul h.ne_zero
  have hlam : Ex ((a * b) / (a0 * b0)) 0 := (h.div h0).cast (by omega)
  have hth : Ge ((a0 - a) * (b0 - b) / (a0 * b0)) 1 := by
    rw [div_eq_mul_inv]
    exact (t.mul h0.inv.ge).mono (by omega)
  have hid : ((a0 - a) * (b0 - b) / (a0 * b0)) * (a / a0) =
      (1 - a / a0) * (a / a0 - (a * b) / (a0 * b0)) := by
    field_simp
  obtain ⟨k, hk⟩ := ex_of_ne_zero (div_ne_zero ha ha0)
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hlt | heq | hgt
    · have e1 : Ex (1 - a / a0) k := by
        have : Ex (-(a / a0) + 1) k := hk.neg.add_of_gt (Ex.one.ge.mono (by omega))
        rwa [neg_add_eq_sub] at this
      have e2 : Ex (a / a0 - a * b / (a0 * b0)) k := hk.sub_of_gt (hlam.ge.mono (by omega))
      have e3 := e1.mul e2
      rw [← hid] at e3
      have := e3.le_of_ge (hth.mul hk.ge)
      omega
    · exact heq
    · have e1 : Ex (1 - a / a0) 0 := Ex.one.sub_of_gt (hk.ge.mono (by omega))
      have e2 : Ex (a / a0 - a * b / (a0 * b0)) 0 := by
        have : Ex (-(a * b / (a0 * b0)) + a / a0) 0 :=
          hlam.neg.add_of_gt (hk.ge.mono (by omega))
        rwa [neg_add_eq_sub] at this
      have e3 := e1.mul e2
      rw [← hid] at e3
      have := e3.le_of_ge (hth.mul hk.ge)
      omega
  subst hk0
  obtain ⟨T, hT⟩ := hk.ge.exists_ofPS
  obtain ⟨Λ, hΛ⟩ := hlam.ge.exists_ofPS
  obtain ⟨Θ, hΘ⟩ := (hth.mono (by omega : (0 : ℤ) ≤ 1)).exists_ofPS
  have hΘ0 : ev Θ = 0 := ev_eq_zero_of_ge (hΘ ▸ hth)
  have hid' : Θ * T = (1 - T) * (T - Λ) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)
    simp only [map_mul, map_sub, map_one]
    rw [← hΘ, ← hT, ← hΛ]
    exact hid
  have he := congrArg ev hid'
  simp only [map_mul, map_sub, map_one, hΘ0, zero_mul] at he
  exact ⟨T, Λ, hT.symm, hΛ.symm, ev_ne_zero_of_ex (hΛ ▸ hlam), ev_ne_zero_of_ex (hT ▸ hk),
    he.symm⟩

/-- **Polar type at a star** (TeX Section `sec:d2-tangent-star`): if the leading star squares
`α_i β_i` are pairwise distinct at leading order (here: `ζ₀ ≠ ζ₁`, `ζ₀ ≠ ζ₂`), then the triangle
shares the plus coordinate or the minus coordinate at leading order. -/
theorem star_types {α0 α1 α2 β0 β1 β2 : LaurentSeries F} {ν : ℤ}
    (h0 : Ex (α0 * β0) ν) (h1 : Ex (α1 * β1) ν) (h2 : Ex (α2 * β2) ν)
    (t01 : Ge ((α0 - α1) * (β0 - β1)) (ν + 1)) (t02 : Ge ((α0 - α2) * (β0 - β2)) (ν + 1))
    (t12 : Ge ((α1 - α2) * (β1 - β2)) (ν + 1))
    (g01 : Ex (α0 * β0 - α1 * β1) ν) (g02 : Ex (α0 * β0 - α2 * β2) ν) :
    (Ge (α1 / α0 - 1) 1 ∧ Ge (α2 / α0 - 1) 1) ∨ (Ge (β1 / β0 - 1) 1 ∧ Ge (β2 / β0 - 1) 1) := by
  have ha0 : α0 ≠ 0 := left_ne_zero_of_mul h0.ne_zero
  have hb0 : β0 ≠ 0 := right_ne_zero_of_mul h0.ne_zero
  have ha1 : α1 ≠ 0 := left_ne_zero_of_mul h1.ne_zero
  have hb1 : β1 ≠ 0 := right_ne_zero_of_mul h1.ne_zero
  have ha2 : α2 ≠ 0 := left_ne_zero_of_mul h2.ne_zero
  have hb2 : β2 ≠ 0 := right_ne_zero_of_mul h2.ne_zero
  obtain ⟨T1, Λ1, hT1, hΛ1, l1, e1, q1⟩ := type_edge h0 h1 t01
  obtain ⟨T2, Λ2, hT2, hΛ2, l2, e2, q2⟩ := type_edge h0 h2 t02
  have n1 : ev Λ1 ≠ 1 := by
    have e : (1 : LaurentSeries F) - α1 * β1 / (α0 * β0) = (α0 * β0 - α1 * β1) / (α0 * β0) := by
      field_simp
    have h : Ex (ofPS (1 - Λ1)) 0 := by
      rw [map_sub, map_one, hΛ1, e]
      exact (g01.div h0).cast (by omega)
    intro h1'
    exact ev_ne_zero_of_ex h (by rw [map_sub, map_one, h1', sub_self])
  have n2 : ev Λ2 ≠ 1 := by
    have e : (1 : LaurentSeries F) - α2 * β2 / (α0 * β0) = (α0 * β0 - α2 * β2) / (α0 * β0) := by
      field_simp
    have h : Ex (ofPS (1 - Λ2)) 0 := by
      rw [map_sub, map_one, hΛ2, e]
      exact (g02.div h0).cast (by omega)
    intro h1'
    exact ev_ne_zero_of_ex h (by rw [map_sub, map_one, h1', sub_self])
  -- the cross edge
  have hth : Ge ((α1 - α2) * (β1 - β2) / (α0 * β0)) 1 := by
    rw [div_eq_mul_inv]
    exact (t12.mul h0.inv.ge).mono (by omega)
  obtain ⟨Θ, hΘ⟩ := (hth.mono (by omega : (0 : ℤ) ≤ 1)).exists_ofPS
  have hΘ0 : ev Θ = 0 := ev_eq_zero_of_ge (hΘ ▸ hth)
  have hid : ((α1 - α2) * (β1 - β2) / (α0 * β0)) * (α1 / α0) * (α2 / α0) =
      (α1 / α0 - α2 / α0) * ((α1 * β1) / (α0 * β0) * (α2 / α0) -
        (α2 * β2) / (α0 * β0) * (α1 / α0)) := by
    field_simp
  have hid' : Θ * T1 * T2 = (T1 - T2) * (Λ1 * T2 - Λ2 * T1) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)
    simp only [map_mul, map_sub]
    rw [← hΘ, hT1, hT2, hΛ1, hΛ2]
    exact hid
  have he := congrArg ev hid'
  simp only [map_mul, map_sub, hΘ0, zero_mul] at he
  have s1 : ev T1 = 1 ∨ ev T1 = ev Λ1 := by
    rcases mul_eq_zero.mp q1 with h | h
    · exact Or.inl (sub_eq_zero.mp h).symm
    · exact Or.inr (sub_eq_zero.mp h)
  have s2 : ev T2 = 1 ∨ ev T2 = ev Λ2 := by
    rcases mul_eq_zero.mp q2 with h | h
    · exact Or.inl (sub_eq_zero.mp h).symm
    · exact Or.inr (sub_eq_zero.mp h)
  have smallA : ∀ {T : PowerSeries F} {x : LaurentSeries F}, ofPS T = x → ev T = 1 →
      Ge (x - 1) 1 := by
    intro T x hT h
    rw [← hT, ← map_one ofPS, ← map_sub]
    exact Ge.ofPS_of_ev (by rw [map_sub, map_one, h, sub_self])
  have smallB : ∀ {T Λ : PowerSeries F} {x y w : LaurentSeries F}, ofPS T = x → ofPS Λ = y →
      ev T ≠ 0 → ev T = ev Λ → w - 1 = (y - x) * x⁻¹ → Ge (w - 1) 1 := by
    intro T Λ x y w hT hΛ hne h hw
    rw [hw, ← hT, ← hΛ, ← map_sub]
    exact ((Ge.ofPS_of_ev (by rw [map_sub, h, sub_self])).mul (Ex.ofPS hne).inv.ge).mono
      (by omega)
  rcases s1 with a1 | b1 <;> rcases s2 with a2 | b2
  · exact Or.inl ⟨smallA hT1 a1, smallA hT2 a2⟩
  · exfalso
    rw [a1, b2] at he
    have : (1 - ev Λ2) * (ev Λ2 * (ev Λ1 - 1)) = 0 := by linear_combination -he
    rcases mul_eq_zero.mp this with h | h
    · exact n2 (sub_eq_zero.mp h).symm
    · rcases mul_eq_zero.mp h with h | h
      · exact l2 h
      · exact n1 (sub_eq_zero.mp h)
  · exfalso
    rw [b1, a2] at he
    have : (ev Λ1 - 1) * (ev Λ1 * (1 - ev Λ2)) = 0 := by linear_combination -he
    rcases mul_eq_zero.mp this with h | h
    · exact n1 (sub_eq_zero.mp h)
    · rcases mul_eq_zero.mp h with h | h
      · exact l1 h
      · exact n2 (sub_eq_zero.mp h).symm
  · refine Or.inr ⟨smallB hT1 hΛ1 e1 b1 ?_, smallB hT2 hΛ2 e2 b2 ?_⟩
    · field_simp
    · field_simp

theorem diff_exact {ai aj bi bj : LaurentSeries F} {a ν : ℤ} (hi : Ex ai a) (hj : Ex aj a)
    (zj : Ex (aj * bj) ν) (g : Ex (ai * bi - aj * bj) ν) (d : Ge (ai - aj) (a + 1)) :
    Ex (bi - bj) (ν - a) := by
  have hi0 := hi.ne_zero
  have hj0 := hj.ne_zero
  have e : bi - bj = ((ai * bi - aj * bj) * aj - (aj * bj) * (ai - aj)) / (ai * aj) := by
    field_simp
    ring
  rw [e]
  have h1 : Ex ((ai * bi - aj * bj) * aj - (aj * bj) * (ai - aj)) (ν + a) :=
    (g.mul hj).sub_of_gt ((zj.ge.mul d).mono (by omega))
  exact (h1.div (hi.mul hj)).cast (by omega)

/-- **Orders of the two columns in type A** (the triangle shares the `α`-coordinate). -/
theorem typeA_orders {α0 α1 α2 β0 β1 β2 : LaurentSeries F} {ν : ℤ}
    (h0 : Ex (α0 * β0) ν) (h1 : Ex (α1 * β1) ν) (h2 : Ex (α2 * β2) ν)
    (g01 : Ex (α0 * β0 - α1 * β1) ν) (g02 : Ex (α0 * β0 - α2 * β2) ν)
    (g12 : Ex (α1 * β1 - α2 * β2) ν)
    (hA1 : Ge (α1 / α0 - 1) 1) (hA2 : Ge (α2 / α0 - 1) 1) :
    ∃ a : ℤ, Ex α0 a ∧ Ex α1 a ∧ Ex α2 a ∧
      Ge (α0 - α1) (a + 1) ∧ Ge (α0 - α2) (a + 1) ∧ Ge (α1 - α2) (a + 1) ∧
      Ex (β0 - β1) (ν - a) ∧ Ex (β0 - β2) (ν - a) ∧ Ex (β1 - β2) (ν - a) ∧
      Ex β0 (ν - a) ∧ Ex β1 (ν - a) ∧ Ex β2 (ν - a) := by
  have ha0 : α0 ≠ 0 := left_ne_zero_of_mul h0.ne_zero
  obtain ⟨a, ha⟩ := ex_of_ne_zero ha0
  have d01 : Ge (α0 - α1) (a + 1) := by
    have e : α0 - α1 = -(α0 * (α1 / α0 - 1)) := by field_simp; ring
    rw [e]; exact (ha.ge.mul hA1).neg
  have d02 : Ge (α0 - α2) (a + 1) := by
    have e : α0 - α2 = -(α0 * (α2 / α0 - 1)) := by field_simp; ring
    rw [e]; exact (ha.ge.mul hA2).neg
  have d12 : Ge (α1 - α2) (a + 1) := by
    have e : α1 - α2 = (α0 - α2) - (α0 - α1) := by ring
    rw [e]; exact d02.sub d01
  have e1 : Ex α1 a := by
    have e : α1 = α0 - (α0 - α1) := by ring
    rw [e]; exact ha.sub_of_gt d01
  have e2 : Ex α2 a := by
    have e : α2 = α0 - (α0 - α2) := by ring
    rw [e]; exact ha.sub_of_gt d02
  have f0 : Ex β0 (ν - a) := by
    have := h0.div ha
    rwa [mul_div_cancel_left₀ _ ha0] at this
  have f1 : Ex β1 (ν - a) := by
    have := h1.div e1
    rwa [mul_div_cancel_left₀ _ e1.ne_zero] at this
  have f2 : Ex β2 (ν - a) := by
    have := h2.div e2
    rwa [mul_div_cancel_left₀ _ e2.ne_zero] at this
  exact ⟨a, ha, e1, e2, d01, d02, d12, diff_exact ha e1 h1 g01 d01, diff_exact ha e2 h2 g02 d02,
    diff_exact e1 e2 h2 g12 d12, f0, f1, f2⟩

theorem ultra {x y w : LaurentSeries F} {kx ky kw : ℤ} (hx : Ex x kx) (hy : Ex y ky)
    (hw : Ex w kw) (e : w = x + y) : kx ≤ kw ∨ ky ≤ kw := by
  by_contra h
  push Not at h
  have := hw.le_of_ge (e ▸ (hx.ge.mono (by omega : kw + 1 ≤ kx)).add (hy.ge.mono (by omega)))
  omega

theorem pot3 {x y w : LaurentSeries F} {kx ky kw : ℤ} (hx : Ex x kx) (hy : Ex y ky)
    (hw : Ex w kw) (hs : Ge (x + (y + w)) 0) : ¬(kx < ky ∧ kx < kw ∧ kx < 0) := by
  rintro ⟨h1, h2, h3⟩
  have := (hx.add_of_gt ((hy.ge.mono (by omega)).add (hw.ge.mono (by omega)))).le_of_ge hs
  omega

/-- **Common zero order of the triangle** (TeX Section `sec:d2-tangent-star`): potential (the largest pole of the
triangle reciprocals occurs twice) and the ultrametric inequality for the three differences. -/
theorem common_order {α0 α1 α2 β0 β1 β2 ρ01 ρ02 ρ12 : LaurentSeries F} {b : ℤ}
    (d01 : Ex (β0 - β1) b) (d02 : Ex (β0 - β2) b) (d12 : Ex (β1 - β2) b)
    (r01 : ρ01 ^ 2 * ((α0 - α1) * (β0 - β1)) = 1) (r02 : ρ02 ^ 2 * ((α0 - α2) * (β0 - β2)) = 1)
    (r12 : ρ12 ^ 2 * ((α1 - α2) * (β1 - β2)) = 1)
    (hpot : Ge (ρ01 + ρ02 + ρ12) 0) (hz : ¬(Ge ρ01 0 ∧ Ge ρ02 0 ∧ Ge ρ12 0)) :
    ∃ s : ℤ, 0 < s ∧ Ex ρ01 (-s) ∧ Ex ρ02 (-s) ∧ Ex ρ12 (-s) ∧
      Ex (α0 - α1) (2 * s - b) ∧ Ex (α0 - α2) (2 * s - b) ∧ Ex (α1 - α2) (2 * s - b) := by
  have n01 : ρ01 ≠ 0 := by rintro rfl; simp at r01
  have n02 : ρ02 ≠ 0 := by rintro rfl; simp at r02
  have n12 : ρ12 ≠ 0 := by rintro rfl; simp at r12
  have m01 : α0 - α1 ≠ 0 := by intro h; rw [h] at r01; simp at r01
  have m02 : α0 - α2 ≠ 0 := by intro h; rw [h] at r02; simp at r02
  have m12 : α1 - α2 ≠ 0 := by intro h; rw [h] at r12; simp at r12
  obtain ⟨r1, hr1⟩ := ex_of_ne_zero n01
  obtain ⟨r2, hr2⟩ := ex_of_ne_zero n02
  obtain ⟨r3, hr3⟩ := ex_of_ne_zero n12
  obtain ⟨k1, hk1⟩ := ex_of_ne_zero m01
  obtain ⟨k2, hk2⟩ := ex_of_ne_zero m02
  obtain ⟨k3, hk3⟩ := ex_of_ne_zero m12
  have c1 : 0 = 2 * r1 + (k1 + b) := by
    have := hr1.pow_two.mul (hk1.mul d01)
    rw [r01] at this
    exact Ex.one.unique this
  have c2 : 0 = 2 * r2 + (k2 + b) := by
    have := hr2.pow_two.mul (hk2.mul d02)
    rw [r02] at this
    exact Ex.one.unique this
  have c3 : 0 = 2 * r3 + (k3 + b) := by
    have := hr3.pow_two.mul (hk3.mul d12)
    rw [r12] at this
    exact Ex.one.unique this
  have u2 := ultra hk1 hk3 hk2 (by ring)
  have u1 := ultra hk2 hk3.neg hk1 (by ring)
  have u3 := ultra hk2 hk1.neg hk3 (by ring)
  have p1 := pot3 hr1 hr2 hr3 (by rw [← add_assoc]; exact hpot)
  have p2 := pot3 hr2 hr1 hr3 (by
    have e : ρ02 + (ρ01 + ρ12) = ρ01 + ρ02 + ρ12 := by ring
    rw [e]; exact hpot)
  have p3 := pot3 hr3 hr1 hr2 (by
    have e : ρ12 + (ρ01 + ρ02) = ρ01 + ρ02 + ρ12 := by ring
    rw [e]; exact hpot)
  have hneg : r1 < 0 ∨ r2 < 0 ∨ r3 < 0 := by
    by_contra h
    push Not at h
    exact hz ⟨hr1.ge.mono h.1, hr2.ge.mono h.2.1, hr3.ge.mono h.2.2⟩
  have hall : r1 = r2 ∧ r2 = r3 ∧ r1 < 0 := by omega
  obtain ⟨rfl, rfl, hlt⟩ := hall
  exact ⟨-r1, by omega, hr1.cast (by omega), hr2.cast (by omega), hr3.cast (by omega),
    hk1.cast (by omega), hk2.cast (by omega), hk3.cast (by omega)⟩

variable [CharZero F]

/-- **Orders in the frame of the star centre** (TeX Section `sec:d2-tangent-star`). `A3, B3` are the circular
coordinates of the star centre (the centre of mass is at the origin), `α_i, β_i` the coordinates
of the triangle bodies relative to it; the frame is normalised by `A3 ↦ 1`. -/
theorem frame_orders {α0 α1 α2 β0 β1 β2 A3 B3 : LaurentSeries F} {a b t : ℤ}
    (hab : a + b ≤ 0) (ht : 0 < t)
    (e0 : Ex α0 a) (_e1 : Ex α1 a) (_e2 : Ex α2 a)
    (f0 : Ex β0 b) (f1 : Ex β1 b) (f2 : Ex β2 b)
    (d01 : Ex (α0 - α1) (t - b)) (d02 : Ex (α0 - α2) (t - b)) (d12 : Ex (α1 - α2) (t - b))
    (c01 : Ex (β0 - β1) b) (c02 : Ex (β0 - β2) b) (c12 : Ex (β1 - β2) b)
    (hA : α0 + α1 + α2 = -4 * A3) (hB : β0 + β1 + β2 = -4 * B3)
    (hin : A3 * B3 + (A3 + α0) * (B3 + β0) + (A3 + α1) * (B3 + β1) + (A3 + α2) * (B3 + β2) = 1) :
    Ex A3 a ∧ Ge (A3 * B3) 0 ∧
      Ge ((A3 + α0) / A3) 0 ∧
      Ge ((A3 + α0) / A3 - (A3 + α1) / A3) (t - b - a) ∧
      Ge ((A3 + α0) / A3 - (A3 + α2) / A3) (t - b - a) ∧
      Ge (A3 * (B3 + β0)) (a + b) ∧ Ge (A3 * (B3 + β1)) (a + b) ∧ Ge (A3 * (B3 + β2)) (a + b) := by
  have h3 := Ex.ofNat (F := F) 3
  have h4 := Ex.ofNat (F := F) 4
  have o1 : Ex A3 a := by
    have e : A3 = (3 * α0 - (α0 - α1) - (α0 - α2)) / (-4) := by
      rw [eq_div_iff (neg_ne_zero.mpr h4.ne_zero)]
      linear_combination -hA
    rw [e]
    exact ((((h3.mul e0).cast (by omega : (0 : ℤ) + a = a)).sub_of_gt
      (d01.ge.mono (by omega))).sub_of_gt (d02.ge.mono (by omega))).div h4.neg |>.cast (by omega)
  have hA3 := o1.ne_zero
  have o5 : Ge (A3 * B3) 0 := by
    have e4 : 4 * (A3 * B3) = 3 - (α0 - α1) * (β0 - β1) - (α0 - α2) * (β0 - β2) -
        (α1 - α2) * (β1 - β2) := by
      linear_combination 3 * hin + (-(β0 + β1 + β2) - 3 * B3) * hA + A3 * hB
    have e : A3 * B3 = (4 * (A3 * B3)) / 4 := by rw [mul_div_cancel_left₀ _ h4.ne_zero]
    rw [e, e4, div_eq_mul_inv]
    have g : Ge (3 - (α0 - α1) * (β0 - β1) - (α0 - α2) * (β0 - β2) - (α1 - α2) * (β1 - β2)) 0 :=
      ((h3.ge.sub ((d01.mul c01).ge.mono (by omega))).sub ((d02.mul c02).ge.mono (by omega))).sub
        ((d12.mul c12).ge.mono (by omega))
    exact (g.mul h4.inv.ge).mono (by omega)
  refine ⟨o1, o5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact ((o1.ge.add e0.ge).mul o1.inv.ge).mono (by omega)
  · have e : (A3 + α0) / A3 - (A3 + α1) / A3 = (α0 - α1) / A3 := by field_simp; ring
    rw [e]; exact (d01.div o1).ge
  · have e : (A3 + α0) / A3 - (A3 + α2) / A3 = (α0 - α2) / A3 := by field_simp; ring
    rw [e]; exact (d02.div o1).ge
  · rw [mul_add]; exact (o5.mono hab).add (o1.mul f0).ge
  · rw [mul_add]; exact (o5.mono hab).add (o1.mul f1).ge
  · rw [mul_add]; exact (o5.mono hab).add (o1.mul f2).ge

variable {C : Type*} [Field C] [Algebra C F]

/-- **Regularity of the angular and kinetic forms** of the frame of the star centre (TeX Section `sec:d2-tangent-star`):
`c` is the regular column (`c 3 = 1`, small triangle differences), `dd` the polar
column. -/
theorem frame_regular (d : Derivation C F F) (c dd : Fin 4 → LaurentSeries F) {k : ℤ}
    (hc3 : c 3 = 1) (hcs : ∑ i, c i = 0) (hds : ∑ i, dd i = 0) (hc0 : Ge (c 0) 0)
    (hc01 : Ge (c 0 - c 1) k) (hc02 : Ge (c 0 - c 2) k)
    (hd0 : Ge (dd 0) (-k)) (hd1 : Ge (dd 1) (-k)) (hd2 : Ge (dd 2) (-k)) (hd3 : Ge (dd 3) 0) :
    Ge (∑ i, (c i * serD d (dd i) - dd i * serD d (c i))) 0 ∧
      Ge (∑ i, serD d (c i) * serD d (dd i)) 0 := by
  have h3 := Ex.ofNat (F := F) 3
  have dc3 : serD d (c 3) = 0 := by rw [hc3, Derivation.map_one_eq_zero]
  have hcs' := congrArg (serD d) hcs
  have hds' := congrArg (serD d) hds
  rw [Fin.sum_univ_four] at hcs' hds'
  simp only [map_add, map_zero, dc3, add_zero] at hcs' hds'
  have g0 : Ge (serD d (c 0)) k := by
    have e : serD d (c 0) = (serD d (c 0 - c 1) + serD d (c 0 - c 2)) / 3 := by
      rw [eq_div_iff h3.ne_zero, map_sub, map_sub]
      linear_combination hcs'
    rw [e, div_eq_mul_inv]
    exact ((((hc01.serD d).add (hc02.serD d)).mul h3.inv.ge)).mono (by omega)
  have g1 : Ge (serD d (c 1)) k := by
    have e : serD d (c 1) = serD d (c 0) - serD d (c 0 - c 1) := by rw [map_sub]; ring
    rw [e]; exact g0.sub (hc01.serD d)
  have g2 : Ge (serD d (c 2)) k := by
    have e : serD d (c 2) = serD d (c 0) - serD d (c 0 - c 2) := by rw [map_sub]; ring
    rw [e]; exact g0.sub (hc02.serD d)
  constructor
  · have e : ∑ i, (c i * serD d (dd i) - dd i * serD d (c i)) =
        serD d (dd 3) - c 0 * serD d (dd 3) - (c 0 - c 1) * serD d (dd 1) -
          (c 0 - c 2) * serD d (dd 2) - dd 0 * serD d (c 0) - dd 1 * serD d (c 1) -
            dd 2 * serD d (c 2) := by
      rw [Fin.sum_univ_four, dc3, hc3]
      linear_combination (c 0) * hds'
    rw [e]
    exact (((((((hd3.serD d).sub ((hc0.mul (hd3.serD d)).mono (by omega))).sub
      ((hc01.mul (hd1.serD d)).mono (by omega))).sub
      ((hc02.mul (hd2.serD d)).mono (by omega))).sub
      ((hd0.mul g0).mono (by omega))).sub ((hd1.mul g1).mono (by omega))).sub
      ((hd2.mul g2).mono (by omega)))
  · rw [Fin.sum_univ_four, dc3, zero_mul, add_zero]
    exact (((g0.mul (hd0.serD d)).mono (by omega)).add
      ((g1.mul (hd1.serD d)).mono (by omega))).add ((g2.mul (hd2.serD d)).mono (by omega))

end Star

section Frame

variable {F : Type*} [Field F] [CharZero F]

/-- Frame of the star centre (body `3`): the column `A` is regular after division by `A 3`, with
triangle differences of order `≥ 2s + 2n`; the column `B` has poles of order at most `2n`. -/
def StarFrame (A B : Fin 4 → LaurentSeries F) (s n : ℕ) : Prop :=
  A 3 ≠ 0 ∧ Ge (A 0 / A 3) 0 ∧ Ge (A 0 / A 3 - A 1 / A 3) ((2 * s + 2 * n : ℕ) : ℤ) ∧
    Ge (A 0 / A 3 - A 2 / A 3) ((2 * s + 2 * n : ℕ) : ℤ) ∧
    Ge (A 3 * B 0) (-((2 * n : ℕ) : ℤ)) ∧ Ge (A 3 * B 1) (-((2 * n : ℕ) : ℤ)) ∧
    Ge (A 3 * B 2) (-((2 * n : ℕ) : ℤ)) ∧ Ge (A 3 * B 3) 0

omit [CharZero F] in
theorem star_sq {A B : Fin 4 → LaurentSeries F} {ρ : Fin 6 → LaurentSeries F}
    (hZ : ∀ e, ρ e ^ 2 * ((A (sqDistPair e).2 - A (sqDistPair e).1) *
      (B (sqDistPair e).2 - B (sqDistPair e).1)) = 1) :
    (A 0 - A 3) * (B 0 - B 3) = (ρ 2)⁻¹ ^ 2 ∧ (A 1 - A 3) * (B 1 - B 3) = (ρ 4)⁻¹ ^ 2 ∧
    (A 2 - A 3) * (B 2 - B 3) = (ρ 5)⁻¹ ^ 2 ∧
    ((A 0 - A 3) - (A 1 - A 3)) * ((B 0 - B 3) - (B 1 - B 3)) = (ρ 0)⁻¹ ^ 2 ∧
    ((A 0 - A 3) - (A 2 - A 3)) * ((B 0 - B 3) - (B 2 - B 3)) = (ρ 1)⁻¹ ^ 2 ∧
    ((A 1 - A 3) - (A 2 - A 3)) * ((B 1 - B 3) - (B 2 - B 3)) = (ρ 3)⁻¹ ^ 2 := by
  have key : ∀ r x : LaurentSeries F, r ^ 2 * x = 1 → x = r⁻¹ ^ 2 := by
    intro r x h
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_right h
  have h0 : ρ 0 ^ 2 * ((A 1 - A 0) * (B 1 - B 0)) = 1 := hZ 0
  have h1 : ρ 1 ^ 2 * ((A 2 - A 0) * (B 2 - B 0)) = 1 := hZ 1
  have h2 : ρ 2 ^ 2 * ((A 3 - A 0) * (B 3 - B 0)) = 1 := hZ 2
  have h3 : ρ 3 ^ 2 * ((A 2 - A 1) * (B 2 - B 1)) = 1 := hZ 3
  have h4 : ρ 4 ^ 2 * ((A 3 - A 1) * (B 3 - B 1)) = 1 := hZ 4
  have h5 : ρ 5 ^ 2 * ((A 3 - A 2) * (B 3 - B 2)) = 1 := hZ 5
  exact ⟨key _ _ (by linear_combination h2), key _ _ (by linear_combination h4),
    key _ _ (by linear_combination h5), key _ _ (by linear_combination h0),
    key _ _ (by linear_combination h1), key _ _ (by linear_combination h3)⟩

theorem star_frame_aux {A B : Fin 4 → LaurentSeries F} {ρ : Fin 6 → LaurentSeries F} {n : ℕ}
    (hA : ∑ i, A i = 0) (hB : ∑ i, B i = 0) (hI : ∑ i, A i * B i = 1)
    (hZ : ∀ e, ρ e ^ 2 * ((A (sqDistPair e).2 - A (sqDistPair e).1) *
      (B (sqDistPair e).2 - B (sqDistPair e).1)) = 1)
    (hU : Ge (∑ e, ρ e) 0)
    (h2 : Ex (ρ 2) n) (h4 : Ex (ρ 4) n) (h5 : Ex (ρ 5) n)
    (hz : ¬(Ge (ρ 0) 0 ∧ Ge (ρ 1) 0 ∧ Ge (ρ 3) 0))
    (g01 : Ex ((ρ 2)⁻¹ ^ 2 - (ρ 4)⁻¹ ^ 2) (-(2 * (n : ℤ))))
    (g02 : Ex ((ρ 2)⁻¹ ^ 2 - (ρ 5)⁻¹ ^ 2) (-(2 * (n : ℤ))))
    (g12 : Ex ((ρ 4)⁻¹ ^ 2 - (ρ 5)⁻¹ ^ 2) (-(2 * (n : ℤ))))
    (hA1 : Ge ((A 1 - A 3) / (A 0 - A 3) - 1) 1) (hA2 : Ge ((A 2 - A 3) / (A 0 - A 3) - 1) 1) :
    ∃ s : ℕ, 0 < s ∧ Ex (ρ 0) (-(s : ℤ)) ∧ Ex (ρ 1) (-(s : ℤ)) ∧ Ex (ρ 3) (-(s : ℤ)) ∧
      StarFrame A B s n := by
  obtain ⟨q0, q1, q2, -, -, -⟩ := star_sq hZ
  have z0 : Ex ((A 0 - A 3) * (B 0 - B 3)) (-(2 * (n : ℤ))) := by
    rw [q0]; exact h2.inv.pow_two.cast (by ring)
  have z1 : Ex ((A 1 - A 3) * (B 1 - B 3)) (-(2 * (n : ℤ))) := by
    rw [q1]; exact h4.inv.pow_two.cast (by ring)
  have z2 : Ex ((A 2 - A 3) * (B 2 - B 3)) (-(2 * (n : ℤ))) := by
    rw [q2]; exact h5.inv.pow_two.cast (by ring)
  have G01 : Ex ((A 0 - A 3) * (B 0 - B 3) - (A 1 - A 3) * (B 1 - B 3)) (-(2 * (n : ℤ))) := by
    rw [q0, q1]; exact g01
  have G02 : Ex ((A 0 - A 3) * (B 0 - B 3) - (A 2 - A 3) * (B 2 - B 3)) (-(2 * (n : ℤ))) := by
    rw [q0, q2]; exact g02
  have G12 : Ex ((A 1 - A 3) * (B 1 - B 3) - (A 2 - A 3) * (B 2 - B 3)) (-(2 * (n : ℤ))) := by
    rw [q1, q2]; exact g12
  obtain ⟨a, ea0, ea1, ea2, -, -, -, c01, c02, c12, f0, f1, f2⟩ :=
    typeA_orders z0 z1 z2 G01 G02 G12 hA1 hA2
  have k0 : ρ 0 ^ 2 * ((A 1 - A 0) * (B 1 - B 0)) = 1 := hZ 0
  have k1 : ρ 1 ^ 2 * ((A 2 - A 0) * (B 2 - B 0)) = 1 := hZ 1
  have k3 : ρ 3 ^ 2 * ((A 2 - A 1) * (B 2 - B 1)) = 1 := hZ 3
  have r01 : ρ 0 ^ 2 * (((A 0 - A 3) - (A 1 - A 3)) * ((B 0 - B 3) - (B 1 - B 3))) = 1 := by
    linear_combination k0
  have r02 : ρ 1 ^ 2 * (((A 0 - A 3) - (A 2 - A 3)) * ((B 0 - B 3) - (B 2 - B 3))) = 1 := by
    linear_combination k1
  have r12 : ρ 3 ^ 2 * (((A 1 - A 3) - (A 2 - A 3)) * ((B 1 - B 3) - (B 2 - B 3))) = 1 := by
    linear_combination k3
  have hpot : Ge (ρ 0 + ρ 1 + ρ 3) 0 := by
    have e : ρ 0 + ρ 1 + ρ 3 = (∑ e, ρ e) - ρ 2 - ρ 4 - ρ 5 := by
      rw [Fin.sum_univ_six]; ring
    rw [e]
    exact ((hU.sub (h2.ge.mono (by omega))).sub (h4.ge.mono (by omega))).sub
      (h5.ge.mono (by omega))
  obtain ⟨s, hs, o0, o1, o3, d01, d02, d12⟩ := common_order c01 c02 c12 r01 r02 r12 hpot hz
  rw [Fin.sum_univ_four] at hA hB hI
  have hsA : (A 0 - A 3) + (A 1 - A 3) + (A 2 - A 3) = -4 * A 3 := by linear_combination hA
  have hsB : (B 0 - B 3) + (B 1 - B 3) + (B 2 - B 3) = -4 * B 3 := by linear_combination hB
  have hin : A 3 * B 3 + (A 3 + (A 0 - A 3)) * (B 3 + (B 0 - B 3)) +
      (A 3 + (A 1 - A 3)) * (B 3 + (B 1 - B 3)) + (A 3 + (A 2 - A 3)) * (B 3 + (B 2 - B 3)) = 1 := by
    linear_combination hI
  obtain ⟨o, oAB, x0, x01, x02, y0, y1, y2⟩ := frame_orders (a := a) (b := -(2 * (n : ℤ)) - a)
    (t := 2 * s) (by omega) (by omega) ea0 ea1 ea2 f0 f1 f2 d01 d02 d12 c01 c02 c12 hsA hsB hin
  have eA0 : A 3 + (A 0 - A 3) = A 0 := by ring
  have eA1 : A 3 + (A 1 - A 3) = A 1 := by ring
  have eA2 : A 3 + (A 2 - A 3) = A 2 := by ring
  have eB0 : B 3 + (B 0 - B 3) = B 0 := by ring
  have eB1 : B 3 + (B 1 - B 3) = B 1 := by ring
  have eB2 : B 3 + (B 2 - B 3) = B 2 := by ring
  rw [eA0] at x0
  rw [eA0, eA1] at x01
  rw [eA0, eA2] at x02
  rw [eB0] at y0
  rw [eB1] at y1
  rw [eB2] at y2
  exact ⟨s.toNat, by omega, o0.cast (by omega), o1.cast (by omega), o3.cast (by omega),
    o.ne_zero, x0, x01.mono (by push_cast; omega), x02.mono (by push_cast; omega),
    y0.mono (by push_cast; omega), y1.mono (by push_cast; omega), y2.mono (by push_cast; omega),
    oAB⟩

/-- **Frame of the star centre** (TeX Section `sec:d2-tangent-star`) for generic leading star squares: the three
triangle reciprocals have a common pole order `s > 0`, and one of the two circular columns is the
regular column of a `StarFrame`. -/
theorem star_frame {A B : Fin 4 → LaurentSeries F} {ρ : Fin 6 → LaurentSeries F} {n : ℕ}
    (hA : ∑ i, A i = 0) (hB : ∑ i, B i = 0) (hI : ∑ i, A i * B i = 1)
    (hZ : ∀ e, ρ e ^ 2 * ((A (sqDistPair e).2 - A (sqDistPair e).1) *
      (B (sqDistPair e).2 - B (sqDistPair e).1)) = 1)
    (hU : Ge (∑ e, ρ e) 0)
    (h2 : Ex (ρ 2) n) (h4 : Ex (ρ 4) n) (h5 : Ex (ρ 5) n)
    (t0 : Ge (ρ 0)⁻¹ (-(n : ℤ) + 1)) (t1 : Ge (ρ 1)⁻¹ (-(n : ℤ) + 1))
    (t3 : Ge (ρ 3)⁻¹ (-(n : ℤ) + 1))
    (hz : ¬(Ge (ρ 0) 0 ∧ Ge (ρ 1) 0 ∧ Ge (ρ 3) 0))
    (g01 : Ex ((ρ 2)⁻¹ ^ 2 - (ρ 4)⁻¹ ^ 2) (-(2 * (n : ℤ))))
    (g02 : Ex ((ρ 2)⁻¹ ^ 2 - (ρ 5)⁻¹ ^ 2) (-(2 * (n : ℤ))))
    (g12 : Ex ((ρ 4)⁻¹ ^ 2 - (ρ 5)⁻¹ ^ 2) (-(2 * (n : ℤ)))) :
    ∃ s : ℕ, 0 < s ∧ Ex (ρ 0) (-(s : ℤ)) ∧ Ex (ρ 1) (-(s : ℤ)) ∧ Ex (ρ 3) (-(s : ℤ)) ∧
      (StarFrame A B s n ∨ StarFrame B A s n) := by
  obtain ⟨q0, q1, q2, q01, q02, q12⟩ := star_sq hZ
  have z0 : Ex ((A 0 - A 3) * (B 0 - B 3)) (-(2 * (n : ℤ))) := by
    rw [q0]; exact h2.inv.pow_two.cast (by ring)
  have z1 : Ex ((A 1 - A 3) * (B 1 - B 3)) (-(2 * (n : ℤ))) := by
    rw [q1]; exact h4.inv.pow_two.cast (by ring)
  have z2 : Ex ((A 2 - A 3) * (B 2 - B 3)) (-(2 * (n : ℤ))) := by
    rw [q2]; exact h5.inv.pow_two.cast (by ring)
  have G01 : Ex ((A 0 - A 3) * (B 0 - B 3) - (A 1 - A 3) * (B 1 - B 3)) (-(2 * (n : ℤ))) := by
    rw [q0, q1]; exact g01
  have G02 : Ex ((A 0 - A 3) * (B 0 - B 3) - (A 2 - A 3) * (B 2 - B 3)) (-(2 * (n : ℤ))) := by
    rw [q0, q2]; exact g02
  have T01 : Ge (((A 0 - A 3) - (A 1 - A 3)) * ((B 0 - B 3) - (B 1 - B 3)))
      (-(2 * (n : ℤ)) + 1) := by
    rw [q01, sq]; exact (t0.mul t0).mono (by omega)
  have T02 : Ge (((A 0 - A 3) - (A 2 - A 3)) * ((B 0 - B 3) - (B 2 - B 3)))
      (-(2 * (n : ℤ)) + 1) := by
    rw [q02, sq]; exact (t1.mul t1).mono (by omega)
  have T12 : Ge (((A 1 - A 3) - (A 2 - A 3)) * ((B 1 - B 3) - (B 2 - B 3)))
      (-(2 * (n : ℤ)) + 1) := by
    rw [q12, sq]; exact (t3.mul t3).mono (by omega)
  rcases star_types z0 z1 z2 T01 T02 T12 G01 G02 with ⟨hA1, hA2⟩ | ⟨hB1, hB2⟩
  · obtain ⟨s, h⟩ := star_frame_aux hA hB hI hZ hU h2 h4 h5 hz g01 g02 g12 hA1 hA2
    exact ⟨s, h.1, h.2.1, h.2.2.1, h.2.2.2.1, Or.inl h.2.2.2.2⟩
  · have hZ' : ∀ e, ρ e ^ 2 * ((B (sqDistPair e).2 - B (sqDistPair e).1) *
        (A (sqDistPair e).2 - A (sqDistPair e).1)) = 1 := fun e => by
      rw [mul_comm (B _ - B _)]; exact hZ e
    have hI' : ∑ i, B i * A i = 1 := (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans hI
    obtain ⟨s, h⟩ := star_frame_aux hB hA hI' hZ' hU h2 h4 h5 hz g01 g02 g12 hB1 hB2
    exact ⟨s, h.1, h.2.1, h.2.2.1, h.2.2.2.1, Or.inr h.2.2.2.2⟩

end Frame

end Ord

section StarRatio

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F
local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

open _root_.Saari.EqualMass.DimTwoTangent.Ord

omit [CharZero C] [Algebra C F] in
theorem Ord.Ge.exists_single_nat {x : LaurentSeries F} {k : ℕ} (h : Ge x (-(k : ℤ))) :
    ∃ g : PowerSeries F, HahnSeries.single (k : ℤ) (1 : F) * x = ofPS g := by
  have := (Ex.single (F := F) (k : ℤ)).ge.mul h
  rw [add_neg_cancel] at this
  exact this.exists_ofPS

/-- **Star of three maximal poles from the frame orders** (TeX Sections 4.9-4.10). For a pole
model whose plus column has poles of order `≤ 2n` at the triangle and is regular at the star
centre `3`, whose minus column is regular with triangle differences of order `≥ 2s + 2n`, with
triangle reciprocals of order `≥ -s` and star reciprocals of order `≥ n`: the leading coefficients
of the three star reciprocals have constant ratios. -/
theorem TangentPoleModel.star_ratio_const_of_orders {P : FlowCoeff C F} {m : ℤ}
    (T : TangentPoleModel P m) {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hE : CriticalStarExclusion P)
    (hp0 : Ge (T.p 0) (-((2 * n : ℕ) : ℤ))) (hp1 : Ge (T.p 1) (-((2 * n : ℕ) : ℤ)))
    (hp2 : Ge (T.p 2) (-((2 * n : ℕ) : ℤ))) (hp3 : Ge (T.p 3) 0)
    (hq0 : Ge (T.q 0) 0) (hq01 : Ge (T.q 0 - T.q 1) ((2 * s + 2 * n : ℕ) : ℤ))
    (hq02 : Ge (T.q 0 - T.q 2) ((2 * s + 2 * n : ℕ) : ℤ))
    (hr0 : Ge (T.rr 0) (-(s : ℤ))) (hr1 : Ge (T.rr 1) (-(s : ℤ))) (hr3 : Ge (T.rr 3) (-(s : ℤ)))
    (hx2 : Ge (T.rr 2) (n : ℤ)) (hx4 : Ge (T.rr 4) (n : ℤ)) (hx5 : Ge (T.rr 5) (n : ℤ)) :
    ∃ xx : Fin 3 → PowerSeries F, T.rr 2 = ofPS (z ^ n * xx 0) ∧ T.rr 4 = ofPS (z ^ n * xx 1) ∧
      T.rr 5 = ofPS (z ^ n * xx 2) ∧ ∀ i j, P.d (ev (xx i) / ev (xx j)) = 0 := by
  have h3 : (3 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 3
  obtain ⟨c3, hc3⟩ : ∃ c3 : PowerSeries F, (3 : PowerSeries F) * c3 = 1 :=
    ⟨PowerSeries.C (3⁻¹ : F), by
      rw [← map_ofNat (PowerSeries.C (R := F)) 3, ← map_mul, mul_inv_cancel₀ h3, map_one]⟩
  obtain ⟨G0, hG0⟩ := hp0.exists_single_nat
  obtain ⟨G1, hG1⟩ := hp1.exists_single_nat
  obtain ⟨G2, hG2⟩ := hp2.exists_single_nat
  obtain ⟨g3, hg3⟩ := hp3.exists_ofPS
  obtain ⟨h0, hh0⟩ := hq0.exists_ofPS
  obtain ⟨e1, he1⟩ := hq01.exists_X_pow_mul
  obtain ⟨e2, he2⟩ := hq02.exists_X_pow_mul
  obtain ⟨s0, hs0⟩ := hr0.exists_single_nat
  obtain ⟨s1, hs1⟩ := hr1.exists_single_nat
  obtain ⟨s3, hs3⟩ := hr3.exists_single_nat
  obtain ⟨x2, hx2'⟩ := hx2.exists_X_pow_mul
  obtain ⟨x4, hx4'⟩ := hx4.exists_X_pow_mul
  obtain ⟨x5, hx5'⟩ := hx5.exists_X_pow_mul
  have hG : G0 + G1 + G2 + z ^ (2 * n) * g3 = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)
    have sp := T.hp_sum
    rw [Fin.sum_univ_four] at sp
    rw [map_add, map_add, map_add, map_mul, ← hG0, ← hG1, ← hG2, ← hg3, map_zero,
      ← single_natCast_eq]
    linear_combination HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : F) * sp
  obtain ⟨a, b, hab, hzero⟩ : ∃ a b : ℕ, (a : ℤ) + 2 * m = b + 3 * s ∧ (a = 0 ∨ b = 0) := by
    rcases le_total (2 * m) (3 * (s : ℤ)) with h | h
    · exact ⟨(3 * (s : ℤ) - 2 * m).toNat, 0, by
        have := Int.toNat_of_nonneg (sub_nonneg.mpr h); push_cast; omega, Or.inr rfl⟩
    · exact ⟨0, (2 * m - 3 * (s : ℤ)).toNat, by
        have := Int.toNat_of_nonneg (sub_nonneg.mpr h); push_cast; omega, Or.inl rfl⟩
  have hPs : (G0 + z ^ (2 * n) * (c3 * g3)) + (G1 + z ^ (2 * n) * (c3 * g3)) +
      (G2 + z ^ (2 * n) * (c3 * g3)) = 0 := by
    linear_combination hG + z ^ (2 * n) * g3 * hc3
  have hMs : c3 * (e1 + e2) + (c3 * (e1 + e2) - e1) + (c3 * (e1 + e2) - e2) = 0 := by
    linear_combination (e1 + e2) * hc3
  have ep : ∀ G : PowerSeries F, z ^ (2 * n) * (-(c3 * g3)) + (G + z ^ (2 * n) * (c3 * g3)) = G :=
    fun G => by ring
  have hq1 : T.q 1 = ofPS (h0 - z ^ (2 * s + 2 * n) * (c3 * (e1 + e2)) +
      z ^ (2 * s + 2 * n) * (c3 * (e1 + e2) - e1)) := by
    have e : T.q 1 = T.q 0 - (T.q 0 - T.q 1) := by ring
    rw [e, he1, hh0, ← map_sub]
    congr 1; ring
  have hq2 : T.q 2 = ofPS (h0 - z ^ (2 * s + 2 * n) * (c3 * (e1 + e2)) +
      z ^ (2 * s + 2 * n) * (c3 * (e1 + e2) - e2)) := by
    have e : T.q 2 = T.q 0 - (T.q 0 - T.q 2) := by ring
    rw [e, he2, hh0, ← map_sub]
    congr 1; ring
  have hq0' : T.q 0 = ofPS (h0 - z ^ (2 * s + 2 * n) * (c3 * (e1 + e2)) +
      z ^ (2 * s + 2 * n) * (c3 * (e1 + e2))) := by
    rw [hh0]; congr 1; ring
  refine ⟨![x2, x4, x5], hx2', hx4', hx5', ?_⟩
  exact T.star_lengths_const hn hs hab hzero hE (-(c3 * g3))
    (h0 - z ^ (2 * s + 2 * n) * (c3 * (e1 + e2)))
    ![G0 + z ^ (2 * n) * (c3 * g3), G1 + z ^ (2 * n) * (c3 * g3), G2 + z ^ (2 * n) * (c3 * g3)]
    ![c3 * (e1 + e2), c3 * (e1 + e2) - e1, c3 * (e1 + e2) - e2] ![s0, s1, s3] ![x2, x4, x5]
    hPs hMs (by rw [hG0]; exact congrArg _ (ep G0).symm) (by rw [hG1]; exact congrArg _ (ep G1).symm)
    (by rw [hG2]; exact congrArg _ (ep G2).symm) hq0' hq1 hq2 hs0 hs1 hs3 hx2' hx4' hx5'

end StarRatio

end DimTwoTangent
end Saari.EqualMass
