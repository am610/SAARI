import SaariVerification.FiniteClosedFiveZeroFalse
import SaariVerification.FiniteAlternatingPathCritical
import SaariVerification.FiniteLaurentNewtonianRelabel
import SaariVerification.LaurentPowerSeriesLeading

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 5400 in
set_option maxHeartbeats 21800000 in
/-- The exact inertial five-zero chart gives the relative Laurent
system once its maximal nontrue edge has been placed at 02. -/
theorem closed_five_zero_false_of_ordered_lengths {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (hN : 0 < N) (a : K) (ha : a ≠ 0) (I J U : k) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let f := HahnSeries.ofPowerSeries ℤ K
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      EdgeMask.ofCoordinates (ρ (S.x 0)) (ρ (S.x 1)) (ρ (S.x 2)) (ρ (S.x 3)) =
        ⟨true, false, true, false, true, false⟩ →
      EdgeMask.ofCoordinates (ρ (S.y 0)) (ρ (S.y 1)) (ρ (S.y 2)) (ρ (S.y 3)) =
        ⟨true, true, false, true, false, false⟩ →
      (f (S.length 1 2)).order ≤ (f (S.length 0 2)).order →
      (f (S.length 0 3)).order ≤ (f (S.length 0 2)).order →
      (f (S.length 1 3)).order ≤ (f (S.length 0 2)).order → False := by
  intro L t f ρ D S hMaskX hMaskY hNsort hDsort hEsort
  let F := K⟦X⟧
  let z := (PowerSeries.X : F)
  have hx01 : ρ (S.x 0) = ρ (S.x 1) := of_decide_eq_true (congrArg EdgeMask.e12 hMaskX)
  have hx03 : ρ (S.x 0) = ρ (S.x 3) := of_decide_eq_true (congrArg EdgeMask.e14 hMaskX)
  have hx13 : ρ (S.x 1) = ρ (S.x 3) := of_decide_eq_true (congrArg EdgeMask.e24 hMaskX)
  have hx02 : ρ (S.x 0) ≠ ρ (S.x 2) := of_decide_eq_false (congrArg EdgeMask.e13 hMaskX)
  have hx12 : ρ (S.x 1) ≠ ρ (S.x 2) := of_decide_eq_false (congrArg EdgeMask.e23 hMaskX)
  have hx23 : ρ (S.x 2) ≠ ρ (S.x 3) := of_decide_eq_false (congrArg EdgeMask.e34 hMaskX)
  have hy01 : ρ (S.y 0) = ρ (S.y 1) := of_decide_eq_true (congrArg EdgeMask.e12 hMaskY)
  have hy02 : ρ (S.y 0) = ρ (S.y 2) := of_decide_eq_true (congrArg EdgeMask.e13 hMaskY)
  have hy12 : ρ (S.y 1) = ρ (S.y 2) := of_decide_eq_true (congrArg EdgeMask.e23 hMaskY)
  have hy03 : ρ (S.y 0) ≠ ρ (S.y 3) := of_decide_eq_false (congrArg EdgeMask.e14 hMaskY)
  have hy13 : ρ (S.y 1) ≠ ρ (S.y 3) := of_decide_eq_false (congrArg EdgeMask.e24 hMaskY)
  have hy23 : ρ (S.y 2) ≠ ρ (S.y 3) := of_decide_eq_false (congrArg EdgeMask.e34 hMaskY)
  let r : Fin 5 → F := ![S.length 0 1, S.length 0 2, S.length 1 2, S.length 0 3, S.length 1 3]
  let p (v : Fin 4 → F) (i : Fin 3) := v i.succ - v 0
  let x := p S.x
  let y := p S.y
  have hS (i j : Fin 4) : ρ (S.length i j) ^ 2 =
      (ρ (S.x i) - ρ (S.x j)) * (ρ (S.y i) - ρ (S.y j)) := by
    simpa only [map_pow, map_mul, map_sub] using congrArg ρ (S.length_sq i j).symm
  have hNZ (i : Fin 5) : r i ≠ 0 := by
    fin_cases i
    · exact S.length_ne_zero 0 1 (by decide)
    · exact S.length_ne_zero 0 2 (by decide)
    · exact S.length_ne_zero 1 2 (by decide)
    · exact S.length_ne_zero 0 3 (by decide)
    · exact S.length_ne_zero 1 3 (by decide)
  have hZeros (i : Fin 5) : ρ (r i) = 0 := by
    apply (pow_eq_zero_iff (by decide : 2 ≠ (0 : ℕ))).mp
    fin_cases i
    · change ρ (S.length 0 1) ^ 2 = 0; rw [hS, hx01, sub_self, zero_mul]
    · change ρ (S.length 0 2) ^ 2 = 0; rw [hS, hy02, sub_self, mul_zero]
    · change ρ (S.length 1 2) ^ 2 = 0; rw [hS, hy12, sub_self, mul_zero]
    · change ρ (S.length 0 3) ^ 2 = 0; rw [hS, hx03, sub_self, zero_mul]
    · change ρ (S.length 1 3) ^ 2 = 0; rw [hS, hx13, sub_self, zero_mul]
  have hFactor (v : F) (hv : v ≠ 0) (hzero : ρ v = 0) :
      ∃ (j : ℕ) (u : Fˣ), 0 < j ∧ v = z ^ j * (u : F) := by
    obtain ⟨j, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hv (PowerSeries.X_irreducible (R := K))
    refine ⟨j, u, ?_, h.trans (mul_comm _ _)⟩
    by_contra! he
    rw [h, show j = 0 by omega, pow_zero, mul_one] at hzero
    exact (u.map ρ.toMonoidHom).ne_zero hzero
  choose n u hn hr using fun i => hFactor (r i) (hNZ i) (hZeros i)
  let s := n 0
  let m := n 1
  let n' := n 2
  let d := n 3
  let e := n 4
  have hr₁ : r 1 = z ^ m * (u 1 : F) := hr 1
  have hr₂ : r 2 = z ^ n' * (u 2 : F) := hr 2
  have hr₃ : r 3 = z ^ d * (u 3 : F) := hr 3
  have hr₄ : r 4 = z ^ e * (u 4 : F) := hr 4
  have hSq (i j : Fin 3) : (x i - x j) * (y i - y j) = S.length i.succ j.succ ^ 2 := by
    change (S.x i.succ - S.x 0 - (S.x j.succ - S.x 0)) *
      (S.y i.succ - S.y 0 - (S.y j.succ - S.y 0)) = _
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, S.length_sq]
  have hSqBase (i : Fin 3) : x i * y i = S.length 0 i.succ ^ 2 := by
    change (S.x i.succ - S.x 0) * (S.y i.succ - S.y 0) = _
    rw [S.length_sq, S.length_symm i.succ 0]
  have hSq₀ : x 0 * y 0 = r 0 ^ 2 := hSqBase 0
  have hSq₁ : x 1 * y 1 = r 1 ^ 2 := hSqBase 1
  have hSq₂ : (x 1 - x 0) * (y 1 - y 0) = r 2 ^ 2 := by
    have h := hSq 1 0
    change _ = S.length 2 1 ^ 2 at h
    rwa [S.length_symm 2 1] at h
  have hSq₃ : y 2 * x 2 = r 3 ^ 2 := (mul_comm _ _).trans (hSqBase 2)
  have hSq₄ : (y 2 - y 0) * (x 2 - x 0) = r 4 ^ 2 := by
    rw [mul_comm]
    have h := hSq 2 0
    change _ = S.length 3 1 ^ 2 at h
    rwa [S.length_symm 3 1] at h
  have hXY : x 0 * y 0 ≠ 0 := by rw [hSq₀]; exact pow_ne_zero 2 (hNZ 0)
  have hx₀ : ρ (x 0) = 0 := by change ρ (S.x 1 - S.x 0) = 0; rw [map_sub, hx01, sub_self]
  have hy₀ : ρ (y 0) = 0 := by change ρ (S.y 1 - S.y 0) = 0; rw [map_sub, hy01, sub_self]
  obtain ⟨a', ua, ha', hXa⟩ := hFactor (x 0) (left_ne_zero_of_mul hXY) hx₀
  obtain ⟨b', ub, hb', hYb⟩ := hFactor (y 0) (right_ne_zero_of_mul hXY) hy₀
  have hUnit (v : F) (h : ρ v ≠ 0) : IsUnit v :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)
  have hX₁ : IsUnit (x 1) := hUnit _ (by change ρ (S.x 2 - S.x 0) ≠ 0; rw [map_sub]; exact sub_ne_zero.mpr hx02.symm)
  have hXD : IsUnit (x 1 - x 0) := hUnit _ (by
    change ρ ((S.x 2 - S.x 0) - (S.x 1 - S.x 0)) ≠ 0
    rw [sub_sub_sub_cancel_right, map_sub]
    exact sub_ne_zero.mpr hx12.symm)
  have hY₂ : IsUnit (y 2) := hUnit _ (by change ρ (S.y 3 - S.y 0) ≠ 0; rw [map_sub]; exact sub_ne_zero.mpr hy03.symm)
  have hYD : IsUnit (y 2 - y 0) := hUnit _ (by
    change ρ ((S.y 3 - S.y 0) - (S.y 1 - S.y 0)) ≠ 0
    rw [sub_sub_sub_cancel_right, map_sub]
    exact sub_ne_zero.mpr hy13.symm)
  obtain ⟨v₁, hv₁, _⟩ := path_small_factor (z := z) (s := m) (x 1) (y 1) hX₁ (u 1) (by rw [← hr₁]; exact hSq₁)
  obtain ⟨v₂, hv₂, _⟩ := path_small_factor (z := z) (s := n') (x 1 - x 0) (y 1 - y 0) hXD (u 2)
    (by rw [← hr₂]; exact hSq₂)
  obtain ⟨v₃, hv₃, _⟩ := path_small_factor (z := z) (s := d) (y 2) (x 2) hY₂ (u 3) (by rw [← hr₃]; exact hSq₃)
  obtain ⟨v₄, hv₄, _⟩ := path_small_factor (z := z) (s := e) (y 2 - y 0) (x 2 - x 0) hYD (u 4)
    (by rw [← hr₄]; exact hSq₄)
  let X := f ∘ x
  let Y := f ∘ y
  let R := f ∘ r
  let α : Fin 3 → K := ![ρ (ua : F), ρ (x 1), ρ (v₃ : F)]
  let c : Fin 3 → K := ![ρ (ub : F), ρ (v₁ : F), ρ (y 2)]
  let β (i : Fin 5) := ρ (u i : F)
  have hβ (i : Fin 5) : β i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  have hα (i : Fin 3) : α i ≠ 0 := by
    fin_cases i
    · exact (ua.map ρ.toMonoidHom).ne_zero
    · exact (hX₁.map ρ).ne_zero
    · exact (v₃.map ρ.toMonoidHom).ne_zero
  have hc (i : Fin 3) : c i ≠ 0 := by
    fin_cases i
    · exact (ub.map ρ.toMonoidHom).ne_zero
    · exact (v₁.map ρ.toMonoidHom).ne_zero
    · exact (hY₂.map ρ).ne_zero
  have hMon (j : ℕ) (v : F) : LaurentTermAt (f (z ^ j * v)) (j : ℤ) (ρ v) := by
    have he := laurent_zpow_mul_powerSeries_coeff (K := K) (j : ℤ) v
    have hz : f z = t := PowerSeries.coe_X
    rw [map_mul f, map_pow f, hz, ← zpow_natCast]
    exact ⟨(LaurentTermAt.of_coeffs he.1).lower, he.2⟩
  have hReg (v : F) : LaurentTermAt (f v) 0 (ρ v) := by
    simpa only [pow_zero, one_mul, Nat.cast_zero] using hMon 0 v
  have hX₀' : LaurentTermAt (X 0) (a' : ℤ) (α 0) := by
    change LaurentTermAt (f (x 0)) _ _
    rw [hXa]
    exact hMon _ _
  have hX₂' : LaurentTermAt (X 2) (2 * (d : ℤ)) (α 2) := by
    change LaurentTermAt (f (x 2)) _ _
    rw [hv₃]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hMon (2 * d) (v₃ : F)
  have hXD' : LaurentTermAt (X 2 - X 0) (2 * (e : ℤ)) (ρ (v₄ : F)) := by
    change LaurentTermAt (f (x 2) - f (x 0)) _ _
    rw [← map_sub f, hv₄]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hMon (2 * e) (v₄ : F)
  have hY₀' : LaurentTermAt (Y 0) (b' : ℤ) (c 0) := by
    change LaurentTermAt (f (y 0)) _ _
    rw [hYb]
    exact hMon _ _
  have hY₁' : LaurentTermAt (Y 1) (2 * (m : ℤ)) (c 1) := by
    change LaurentTermAt (f (y 1)) _ _
    rw [hv₁]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hMon (2 * m) (v₁ : F)
  have hYD' : LaurentTermAt (Y 1 - Y 0) (2 * (n' : ℤ)) (ρ (v₂ : F)) := by
    change LaurentTermAt (f (y 1) - f (y 0)) _ _
    rw [← map_sub f, hv₂]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hMon (2 * n') (v₂ : F)
  have hR (i : Fin 5) : LaurentTermAt (R i) (n i : ℤ) (β i) := by
    change LaurentTermAt (f (r i)) _ _
    rw [hr i]
    exact hMon _ _
  have hL₀ : X 0 * Y 0 = R 0 ^ 2 := by
    change f (x 0) * f (y 0) = f (r 0) ^ 2
    rw [← map_mul f, hSq₀, map_pow f]
  have hL₁ : X 1 * Y 1 = R 1 ^ 2 := by
    change f (x 1) * f (y 1) = f (r 1) ^ 2
    rw [← map_mul f, hSq₁, map_pow f]
  have hTrue : (a' : ℤ) + (b' : ℤ) = 2 * (s : ℤ) := by
    have h := hX₀'.mul hY₀'
    rw [hL₀] at h
    exact (h.compare (hR 0).sq (mul_ne_zero (hα 0) (hc 0)) (pow_ne_zero 2 (hβ 0))).1
  have hSort (i : Fin 5) (hi : (R i).order ≤ (R 1).order) : (n i : ℤ) ≤ (m : ℤ) := by
    rwa [(hR i).order_eq (hβ i), (hR 1).order_eq (hβ 1)] at hi
  have hOut : IsUnit (S.length 2 3) := hUnit _ (by
    intro he
    have h := hS 2 3
    rw [he, zero_pow (by decide : 2 ≠ (0 : ℕ))] at h
    exact mul_ne_zero (sub_ne_zero.mpr hx23) (sub_ne_zero.mpr hy23) h.symm)
  let uE := hOut.unit
  let P₀ : F := algebraMap k F U - (↑uE⁻¹ : F)
  have hP₀ : f P₀ = ∑ i, (R i)⁻¹ := by
    have hp := S.potential
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hp ⊢
    change (f (r 0))⁻¹ + ((f (r 1))⁻¹ + ((f (r 3))⁻¹ +
      ((f (r 2))⁻¹ + ((f (r 4))⁻¹ + (f (S.length 2 3))⁻¹)))) = algebraMap k L U at hp
    dsimp only [P₀]
    simp only [map_sub f, map_units_inv, show (uE : F) = S.length 2 3 from hOut.unit_spec]
    change algebraMap k L U - (f (S.length 2 3))⁻¹ =
      (f (r 0))⁻¹ + ((f (r 1))⁻¹ + ((f (r 2))⁻¹ + ((f (r 3))⁻¹ + (f (r 4))⁻¹)))
    linear_combination -hp
  let W (i j : Fin 4) := (f (S.length i j))⁻¹
  let ext (v : Fin 4 → F) : Fin 3 → F :=
    ![0, (v 3 - v 2) * (↑uE⁻¹ : F) ^ 3, (v 2 - v 3) * (↑uE⁻¹ : F) ^ 3]
  have hW (i j : Fin 4) : W i j = W j i := congrArg (fun v : F => (f v)⁻¹) (S.length_symm i j)
  have hRel (v : Fin 4 → F)
      (hv : ∀ i, D (D (f (v i))) = ∑ j, (f (v j) - f (v i)) * W i j ^ 3) (i : Fin 3) :
      D (D (f (p v i))) = fiveZeroRelativeForce (f ∘ p v) (fun j => (R j)⁻¹ ^ 3) i + f (ext v i) := by
    let E : Fin 3 → L := ![0, (f (v 3) - f (v 2)) * W 2 3 ^ 3, (f (v 2) - f (v 3)) * W 2 3 ^ 3]
    let w : Fin 5 → L := ![W 0 1 ^ 3, W 0 2 ^ 3, W 1 2 ^ 3, W 0 3 ^ 3, W 1 3 ^ 3]
    let q (j : Fin 3) := f (v j.succ) - f (v 0)
    have h : D (D (q i)) = fiveZeroRelativeForce q w i + E i :=
      five_zero_exact_relative_acceleration D (f ∘ v) W hW hv i
    have hq : q = f ∘ p v := by funext j; exact (map_sub f (v j.succ) (v 0)).symm
    have hw : w = fun j => (R j)⁻¹ ^ 3 := by funext j; fin_cases j <;> rfl
    have hE : E = f ∘ ext v := by
      have hU : f (↑uE⁻¹ : F) = W 2 3 := by rw [map_units_inv, hOut.unit_spec]
      funext j
      fin_cases j
      · change 0 = f 0; rw [map_zero f]
      · change (f (v 3) - f (v 2)) * W 2 3 ^ 3 = f ((v 3 - v 2) * (↑uE⁻¹ : F) ^ 3)
        rw [map_mul f, map_sub f, map_pow f, hU]
      · change (f (v 2) - f (v 3)) * W 2 3 ^ 3 = f ((v 2 - v 3) * (↑uE⁻¹ : F) ^ 3)
        rw [map_mul f, map_sub f, map_pow f, hU]
    rw [hq, hw, hE] at h
    exact h
  let C : ClosedFiveZeroTerms k K := {
    N := N
    timeFactor := a
    time_positive := by exact_mod_cast hN
    time_nonzero := ha
    a := a'
    b := b'
    s := s
    m := m
    n := n'
    d := d
    e := e
    a_positive := by exact_mod_cast ha'
    b_positive := by exact_mod_cast hb'
    s_positive := by exact_mod_cast hn 0
    m_positive := by exact_mod_cast hn 1
    n_positive := by exact_mod_cast hn 2
    d_positive := by exact_mod_cast hn 3
    e_positive := by exact_mod_cast hn 4
    n_le_m := hSort 2 hNsort
    d_le_m := hSort 3 hDsort
    e_le_m := hSort 4 hEsort
    true_orders := hTrue
    X := X
    Y := Y
    EX := f ∘ ext S.x
    EY := f ∘ ext S.y
    r := R
    x := α
    y := c
    xu := ρ (v₄ : F)
    yu := ρ (v₂ : F)
    β := β
    x_nonzero := hα
    y_nonzero := hc
    xu_nonzero := (v₄.map ρ.toMonoidHom).ne_zero
    yu_nonzero := (v₂.map ρ.toMonoidHom).ne_zero
    β_nonzero := hβ
    X₀ := hX₀'
    X₁ := hReg (x 1)
    X₂ := hX₂'
    Xdiff := hXD'
    Y₀ := hY₀'
    Y₁ := hY₁'
    Y₂ := hReg (y 2)
    Ydiff := hYD'
    length_term := by intro i; fin_cases i; exact hR 0; exact hR 1; exact hR 2; exact hR 3; exact hR 4
    regular_EX := fun i => ⟨(hReg _).lower, rfl⟩
    regular_EY := fun i => ⟨(hReg _).lower, rfl⟩
    true_square := hL₀
    matched_square := hL₁
    potential := by rw [← hP₀]; exact ⟨(hReg P₀).lower, rfl⟩
    force_plus := hRel S.x S.acceleration_x
    force_minus := hRel S.y S.acceleration_y
  }
  exact C.impossible

set_option maxRecDepth 4600 in
set_option maxHeartbeats 10300000 in
/-- Relabeling the true pair and, if necessary, exchanging the two
circular columns puts a maximal nontrue edge in the required position. -/
theorem closed_five_zero_false {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (hN : 0 < N) (a : K) (ha : a ≠ 0) (I J U : k) (π : Equiv.Perm (Fin 4)) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      EdgeMask.ofCoordinates (ρ (S.x (π 0))) (ρ (S.x (π 1))) (ρ (S.x (π 2))) (ρ (S.x (π 3))) =
        ⟨true, false, true, false, true, false⟩ →
      EdgeMask.ofCoordinates (ρ (S.y (π 0))) (ρ (S.y (π 1))) (ρ (S.y (π 2))) (ρ (S.y (π 3))) =
        ⟨true, true, false, true, false, false⟩ → False := by
  intro t ρ D S hx hy
  let T := S.reindex π
  let f := HahnSeries.ofPowerSeries ℤ K
  let o : Fin 4 → ℤ := ![(f (T.length 0 2)).order, (f (T.length 1 2)).order,
    (f (T.length 0 3)).order, (f (T.length 1 3)).order]
  let O := Finset.univ.image o
  have hO : O.Nonempty := ⟨o 0, Finset.mem_image_of_mem o (Finset.mem_univ 0)⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem O hO)
  have hMax (j : Fin 4) : o j ≤ o i := by
    rw [hi]
    exact Finset.le_max' O _ (Finset.mem_image_of_mem o (Finset.mem_univ j))
  let p : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let q : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let xp : EdgeMask := ⟨true, false, true, false, true, false⟩
  let yp : EdgeMask := ⟨true, true, false, true, false, false⟩
  let mask (v : Fin 4 → K⟦X⟧) := EdgeMask.ofCoordinates (ρ (v 0)) (ρ (v 1)) (ρ (v 2)) (ρ (v 3))
  have hX : mask T.x = xp := hx
  have hY : mask T.y = yp := hy
  have hRel (v : Fin 4 → K⟦X⟧) (σ : Equiv.Perm (Fin 4)) : mask (v ∘ σ) = (mask v).relabel σ :=
    (EdgeMask.relabel_ofCoordinates (ρ ∘ v) σ).symm
  fin_cases i
  · exact closed_five_zero_false_of_ordered_lengths N hN a ha I J U T hX hY (hMax 1) (hMax 2) (hMax 3)
  · let T' := T.reindex p
    have hX' : mask T'.x = xp := by change mask (T.x ∘ p) = xp; rw [hRel, hX]; rfl
    have hY' : mask T'.y = yp := by change mask (T.y ∘ p) = yp; rw [hRel, hY]; rfl
    exact closed_five_zero_false_of_ordered_lengths N hN a ha I J U T' hX' hY' (hMax 0) (hMax 3) (hMax 2)
  · let T' := (T.reindex q).exchange_columns
    have hX' : mask T'.x = xp := by change mask (T.y ∘ q) = xp; rw [hRel, hY]; rfl
    have hY' : mask T'.y = yp := by change mask (T.x ∘ q) = yp; rw [hRel, hX]; rfl
    exact closed_five_zero_false_of_ordered_lengths N hN a ha I (-J) U T' hX' hY' (hMax 3) (hMax 0) (hMax 1)
  · let T' := (T.reindex (p.trans q)).exchange_columns
    have hX' : mask T'.x = xp := by change mask (T.y ∘ p.trans q) = xp; rw [hRel, hY]; rfl
    have hY' : mask T'.y = yp := by change mask (T.x ∘ p.trans q) = yp; rw [hRel, hX]; rfl
    exact closed_five_zero_false_of_ordered_lengths N hN a ha I (-J) U T' hX' hY' (hMax 2) (hMax 1) (hMax 0)

end

end SaariVerification.FiniteLaurentNewtonianSystem
