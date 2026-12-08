import SaariVerification.FiniteClosedTrueAttachedFalse
import SaariVerification.FiniteAlternatingPathCritical
import SaariVerification.FiniteLaurentNewtonianRelabel
import SaariVerification.FiniteTransverseAttachedSmallForce
import SaariVerification.LaurentPowerSeriesLeading

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 5100 in
set_option maxHeartbeats 19800000 in
/-- Transport the true-pair attached exclusion from signed length
orders to the original chart, with the two nontrue inner edges ordered. -/
theorem closed_true_attached_false_of_ordered_lengths {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (hN : 0 < N) (a : K) (ha : a ≠ 0) (I J U : k) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let f := HahnSeries.ofPowerSeries ℤ K
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      EdgeMask.ofCoordinates (ρ (S.x 0)) (ρ (S.x 1)) (ρ (S.x 2)) (ρ (S.x 3)) =
        ⟨true, false, false, false, false, true⟩ →
      EdgeMask.ofCoordinates (ρ (S.y 0)) (ρ (S.y 1)) (ρ (S.y 2)) (ρ (S.y 3)) =
        ⟨false, false, false, true, true, true⟩ →
      (f (S.length 1 3)).order ≤ (f (S.length 1 2)).order → False := by
  intro L t f ρ D S hMaskX hMaskY hSorted
  let F := K⟦X⟧
  let z := (PowerSeries.X : F)
  let g : F →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have hx01 : ρ (S.x 0) = ρ (S.x 1) := of_decide_eq_true (congrArg EdgeMask.e12 hMaskX)
  have hx23 : ρ (S.x 2) = ρ (S.x 3) := of_decide_eq_true (congrArg EdgeMask.e34 hMaskX)
  have hx12 : ρ (S.x 1) ≠ ρ (S.x 2) := of_decide_eq_false (congrArg EdgeMask.e23 hMaskX)
  have hx13 : ρ (S.x 1) ≠ ρ (S.x 3) := of_decide_eq_false (congrArg EdgeMask.e24 hMaskX)
  have hx02 : ρ (S.x 0) ≠ ρ (S.x 2) := of_decide_eq_false (congrArg EdgeMask.e13 hMaskX)
  have hx03 : ρ (S.x 0) ≠ ρ (S.x 3) := of_decide_eq_false (congrArg EdgeMask.e14 hMaskX)
  have hy12 : ρ (S.y 1) = ρ (S.y 2) := of_decide_eq_true (congrArg EdgeMask.e23 hMaskY)
  have hy13 : ρ (S.y 1) = ρ (S.y 3) := of_decide_eq_true (congrArg EdgeMask.e24 hMaskY)
  have hy23 : ρ (S.y 2) = ρ (S.y 3) := of_decide_eq_true (congrArg EdgeMask.e34 hMaskY)
  have hy01 : ρ (S.y 0) ≠ ρ (S.y 1) := of_decide_eq_false (congrArg EdgeMask.e12 hMaskY)
  have hy02 : ρ (S.y 0) ≠ ρ (S.y 2) := of_decide_eq_false (congrArg EdgeMask.e13 hMaskY)
  have hy03 : ρ (S.y 0) ≠ ρ (S.y 3) := of_decide_eq_false (congrArg EdgeMask.e14 hMaskY)
  let r : Fin 4 → F := ![S.length 2 3, S.length 1 2, S.length 1 3, S.length 0 1]
  let p (v : Fin 4 → F) : Fin 3 → F := ![v 3 - v 2, v 1 - v 2, v 0 - v 1]
  let x := p S.x
  let y := p S.y
  have hS (i j : Fin 4) : ρ (S.length i j) ^ 2 =
      (ρ (S.x i) - ρ (S.x j)) * (ρ (S.y i) - ρ (S.y j)) := by
    simpa only [map_pow, map_mul, map_sub] using congrArg ρ (S.length_sq i j).symm
  have hNZ (i : Fin 4) : r i ≠ 0 := by
    fin_cases i
    · exact S.length_ne_zero 2 3 (by decide)
    · exact S.length_ne_zero 1 2 (by decide)
    · exact S.length_ne_zero 1 3 (by decide)
    · exact S.length_ne_zero 0 1 (by decide)
  have hZeros (i : Fin 4) : ρ (r i) = 0 := by
    apply (pow_eq_zero_iff (by decide : 2 ≠ (0 : ℕ))).mp
    fin_cases i
    · change ρ (S.length 2 3) ^ 2 = 0; rw [hS, hx23, sub_self, zero_mul]
    · change ρ (S.length 1 2) ^ 2 = 0; rw [hS, hy12, sub_self, mul_zero]
    · change ρ (S.length 1 3) ^ 2 = 0; rw [hS, hy13, sub_self, mul_zero]
    · change ρ (S.length 0 1) ^ 2 = 0; rw [hS, hx01, sub_self, zero_mul]
  have hFactor (v : F) (hv : v ≠ 0) (hzero : ρ v = 0) :
      ∃ (j : ℕ) (u : Fˣ), 0 < j ∧ v = z ^ j * (u : F) := by
    obtain ⟨j, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hv (PowerSeries.X_irreducible (R := K))
    refine ⟨j, u, ?_, h.trans (mul_comm _ _)⟩
    by_contra! he
    have h0 : j = 0 := by omega
    rw [h, h0, pow_zero, mul_one] at hzero
    exact (u.map ρ.toMonoidHom).ne_zero hzero
  choose n u hn hr using fun i => hFactor (r i) (hNZ i) (hZeros i)
  let s := n 0
  let m := n 1
  let n' := n 2
  let d := n 3
  have hSq₀ : x 0 * y 0 = r 0 ^ 2 := by
    change (S.x 3 - S.x 2) * (S.y 3 - S.y 2) = S.length 2 3 ^ 2
    rw [S.length_sq, S.length_symm 3 2]
  have hSq₁ : x 1 * y 1 = r 1 ^ 2 := S.length_sq 1 2
  have hSq₂ : (x 1 - x 0) * (y 1 - y 0) = r 2 ^ 2 := by
    change ((S.x 1 - S.x 2) - (S.x 3 - S.x 2)) * ((S.y 1 - S.y 2) - (S.y 3 - S.y 2)) = S.length 1 3 ^ 2
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, S.length_sq]
  have hSq₃ : y 2 * x 2 = r 3 ^ 2 := (mul_comm _ _).trans (S.length_sq 0 1)
  have hXY : x 0 * y 0 ≠ 0 := hSq₀ ▸ pow_ne_zero 2 (hNZ 0)
  have hx₀ : ρ (x 0) = 0 := by change ρ (S.x 3 - S.x 2) = 0; rw [map_sub, hx23, sub_self]
  have hy₀ : ρ (y 0) = 0 := by change ρ (S.y 3 - S.y 2) = 0; rw [map_sub, hy23, sub_self]
  obtain ⟨a', ua, ha', hXa⟩ := hFactor (x 0) (left_ne_zero_of_mul hXY) hx₀
  obtain ⟨b', ub, hb', hYb⟩ := hFactor (y 0) (right_ne_zero_of_mul hXY) hy₀
  have hUnit (v : F) (h : ρ v ≠ 0) : IsUnit v :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)
  have hX₁ : IsUnit (x 1) := hUnit _ (by change ρ (S.x 1 - S.x 2) ≠ 0; rw [map_sub]; exact sub_ne_zero.mpr hx12)
  have hX₁₀ : IsUnit (x 1 - x 0) := hUnit _ (by
    change ρ ((S.x 1 - S.x 2) - (S.x 3 - S.x 2)) ≠ 0
    rw [sub_sub_sub_cancel_right, map_sub]
    exact sub_ne_zero.mpr hx13)
  have hY₂ : IsUnit (y 2) := hUnit _ (by change ρ (S.y 0 - S.y 1) ≠ 0; rw [map_sub]; exact sub_ne_zero.mpr hy01)
  obtain ⟨v₁, hv₁, _⟩ := path_small_factor (z := z) (s := m) (x 1) (y 1) hX₁ (u 1)
    (by rw [← hr 1]; exact hSq₁)
  obtain ⟨v₂, hv₂, _⟩ := path_small_factor (z := z) (s := n') (x 1 - x 0) (y 1 - y 0) hX₁₀ (u 2)
    (by rw [← hr 2]; exact hSq₂)
  obtain ⟨vA, hvA, _⟩ := path_small_factor (z := z) (s := d) (y 2) (x 2) hY₂ (u 3)
    (by rw [← hr 3]; exact hSq₃)
  let X := f ∘ x
  let Y := f ∘ y
  let R := f ∘ r
  let α : Fin 3 → K := ![ρ (ua : F), ρ (x 1), ρ (vA : F)]
  let c : Fin 3 → K := ![ρ (ub : F), ρ (v₁ : F), ρ (y 2)]
  let β (i : Fin 4) := ρ (u i : F)
  have hβ (i : Fin 4) : β i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  have hα (i : Fin 3) : α i ≠ 0 := by
    fin_cases i
    · exact (ua.map ρ.toMonoidHom).ne_zero
    · exact (hX₁.map ρ).ne_zero
    · exact (vA.map ρ.toMonoidHom).ne_zero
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
    rw [hvA]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hMon (2 * d) (vA : F)
  have hY₀' : LaurentTermAt (Y 0) (b' : ℤ) (c 0) := by
    change LaurentTermAt (f (y 0)) _ _
    rw [hYb]
    exact hMon _ _
  have hY₁' : LaurentTermAt (Y 1) (2 * (m : ℤ)) (c 1) := by
    change LaurentTermAt (f (y 1)) _ _
    rw [hv₁]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hMon (2 * m) (v₁ : F)
  have hYD : LaurentTermAt (Y 1 - Y 0) (2 * (n' : ℤ)) (ρ (v₂ : F)) := by
    change LaurentTermAt (f (y 1) - f (y 0)) _ _
    rw [← map_sub f, hv₂]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hMon (2 * n') (v₂ : F)
  have hR (i : Fin 4) : LaurentTermAt (R i) (n i : ℤ) (β i) := by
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
  have hSort : (n' : ℤ) ≤ (m : ℤ) := by
    change (f (r 2)).order ≤ (f (r 1)).order at hSorted
    change (R 2).order ≤ (R 1).order at hSorted
    simpa only [(hR 2).order_eq (hβ 2), (hR 1).order_eq (hβ 1)] using hSorted
  have hOut₀ : IsUnit (S.length 0 2) := hUnit _ (by
    intro he
    have h := hS 0 2
    rw [he, zero_pow (by decide : 2 ≠ (0 : ℕ))] at h
    exact mul_ne_zero (sub_ne_zero.mpr hx02) (sub_ne_zero.mpr hy02) h.symm)
  have hOut₁ : IsUnit (S.length 0 3) := hUnit _ (by
    intro he
    have h := hS 0 3
    rw [he, zero_pow (by decide : 2 ≠ (0 : ℕ))] at h
    exact mul_ne_zero (sub_ne_zero.mpr hx03) (sub_ne_zero.mpr hy03) h.symm)
  let e : Fin 2 → Fˣ := ![hOut₀.unit, hOut₁.unit]
  let P₀ : F := algebraMap k F U - ((↑(e 0)⁻¹ : F) + (↑(e 1)⁻¹ : F))
  have hP₀ : f P₀ = ∑ i, (R i)⁻¹ := by
    have hp := S.potential
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hp
    change (f (r 3))⁻¹ + ((f (S.length 0 2))⁻¹ + ((f (S.length 0 3))⁻¹ +
      ((f (r 1))⁻¹ + ((f (r 2))⁻¹ + (f (r 0))⁻¹)))) = algebraMap k L U at hp
    rw [Fin.sum_univ_four]
    dsimp only [P₀]
    simp only [map_sub f, map_add f, map_units_inv]
    have he₀ : (e 0 : F) = S.length 0 2 := hOut₀.unit_spec
    have he₁ : (e 1 : F) = S.length 0 3 := hOut₁.unit_spec
    rw [he₀, he₁]
    change algebraMap k L U - ((f (S.length 0 2))⁻¹ + (f (S.length 0 3))⁻¹) =
      (f (r 0))⁻¹ + (f (r 1))⁻¹ + (f (r 2))⁻¹ + (f (r 3))⁻¹
    linear_combination -hp
  let W (i j : Fin 4) := (f (S.length i j))⁻¹
  let r' : Fin 4 → F := ![r 1, r 2, r 0, r 3]
  let ext (v : Fin 4 → F) := attachedTriangleExteriorForce v (fun i => (↑(e i)⁻¹ : F) ^ 3)
  let ext' (v : Fin 4 → F) : Fin 3 → F := ![ext v 1 - ext v 0, -ext v 0, ext v 2]
  have hW (i j : Fin 4) : W i j = W j i := congrArg (fun v : F => (f v)⁻¹) (S.length_symm i j)
  have hRel (v : Fin 4 → F)
      (hv : ∀ i, D (D (f (v i))) = ∑ j, (f (v j) - f (v i)) * W i j ^ 3) (i : Fin 3) :
      D (D (f (p v i))) = trueAttachedTriangleForce (f ∘ p v) (fun j => (R j)⁻¹ ^ 3) i + f (ext' v i) := by
    have h := attached_triangle_exact_relative_accelerations g D v r' e W hW rfl rfl rfl rfl
      (congrArg (fun v => (f v)⁻¹) hOut₀.unit_spec.symm)
      (congrArg (fun v => (f v)⁻¹) hOut₁.unit_spec.symm) hv
    let q : Fin 3 → L := ![-f (p v 1), f (p v 0) - f (p v 1), f (p v 2)]
    have hQ : q = f ∘ attachedTriangleDifferences v := by
      funext j
      fin_cases j
      · change -(f (v 1 - v 2)) = f (v 2 - v 1)
        rw [map_sub f, map_sub f, neg_sub]
      · change f (v 3 - v 2) - f (v 1 - v 2) = f (v 3 - v 1)
        rw [← map_sub f, sub_sub_sub_cancel_right]
      · rfl
    have hFw : (fun i => (f (r' i))⁻¹ ^ 3) = (![ (R 1)⁻¹ ^ 3, (R 2)⁻¹ ^ 3, (R 0)⁻¹ ^ 3, (R 3)⁻¹ ^ 3] : Fin 4 → L) := by
      funext i
      fin_cases i <;> rfl
    have hRaw : ∀ j, D (D ((f ∘ attachedTriangleDifferences v) j)) =
        attachedTriangleRelativeForce (f ∘ attachedTriangleDifferences v) (fun l => (f (r' l))⁻¹ ^ 3) j + f (ext v j) := h
    rw [← hQ, hFw] at hRaw
    have he := true_attached_relative_acceleration D (f ∘ p v) (f ∘ ext v) (fun i => (R i)⁻¹ ^ 3) hRaw i
    have hMap : (![f (ext v 1) - f (ext v 0), -f (ext v 0), f (ext v 2)] : Fin 3 → L) i = f (ext' v i) := by
      fin_cases i
      · change f (ext v 1) - f (ext v 0) = f (ext v 1 - ext v 0); rw [map_sub f]
      · change -f (ext v 0) = f (-ext v 0); rw [map_neg f]
      · rfl
    change D (D (f (p v i))) = trueAttachedTriangleForce (f ∘ p v) (fun j => (R j)⁻¹ ^ 3) i +
      (![f (ext v 1) - f (ext v 0), -f (ext v 0), f (ext v 2)] : Fin 3 → L) i at he
    rwa [hMap] at he
  let C : ClosedTrueAttachedTerms k K := {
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
    a_positive := by exact_mod_cast ha'
    b_positive := by exact_mod_cast hb'
    s_positive := by exact_mod_cast hn 0
    m_positive := by exact_mod_cast hn 1
    n_positive := by exact_mod_cast hn 2
    d_positive := by exact_mod_cast hn 3
    n_le_m := hSort
    true_orders := hTrue
    X := X
    Y := Y
    E := f ∘ ext' S.x
    H := f ∘ ext' S.y
    r := R
    x := α
    y := c
    yz := ρ (v₂ : F)
    β := β
    x_nonzero := hα
    y_nonzero := hc
    yz_nonzero := (v₂.map ρ.toMonoidHom).ne_zero
    β_nonzero := hβ
    X₀ := hX₀'
    X₁ := hReg (x 1)
    X₂ := hX₂'
    Y₀ := hY₀'
    Y₁ := hY₁'
    Y₂ := hReg (y 2)
    Ydiff := hYD
    length_term := by intro i; fin_cases i; exact hR 0; exact hR 1; exact hR 2; exact hR 3
    regular_E := fun i => ⟨(hReg _).lower, rfl⟩
    regular_H := fun i => ⟨(hReg _).lower, rfl⟩
    true_square := hL₀
    matched_square := hL₁
    potential := by rw [← hP₀]; exact ⟨(hReg P₀).lower, rfl⟩
    force_plus := hRel S.x S.acceleration_x
    force_minus := hRel S.y S.acceleration_y
  }
  exact C.impossible

set_option maxHeartbeats 7000000 in
/-- Swapping the two members of the true pair preserves both residue
partitions and orders the two nontrue triangle lengths. -/
theorem closed_true_attached_triangle_false {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] [DecidableEq K]
    (N : ℕ) (hN : 0 < N) (a : K) (ha : a ≠ 0) (I J U : k) (p : Equiv.Perm (Fin 4)) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      EdgeMask.ofCoordinates (ρ (S.x (p 0))) (ρ (S.x (p 1))) (ρ (S.x (p 2))) (ρ (S.x (p 3))) =
        ⟨true, false, false, false, false, true⟩ →
      EdgeMask.ofCoordinates (ρ (S.y (p 0))) (ρ (S.y (p 1))) (ρ (S.y (p 2))) (ρ (S.y (p 3))) =
        ⟨false, false, false, true, true, true⟩ → False := by
  intro L t ρ D S hX hY
  let T := S.reindex p
  let f := HahnSeries.ofPowerSeries ℤ K
  by_cases h : (f (T.length 1 3)).order ≤ (f (T.length 1 2)).order
  · exact closed_true_attached_false_of_ordered_lengths N hN a ha I J U T hX hY h
  let π : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let T' := T.reindex π
  have hx : ρ (T.x 2) = ρ (T.x 3) := of_decide_eq_true (congrArg EdgeMask.e34 hX)
  have hy : ρ (T.y 2) = ρ (T.y 3) := (of_decide_eq_true (congrArg EdgeMask.e23 hY)).symm.trans
    (of_decide_eq_true (congrArg EdgeMask.e24 hY))
  have hR (v : Fin 4 → K⟦X⟧) (hv : ρ (v 2) = ρ (v 3)) (i : Fin 4) :
      ρ (v (π i)) = ρ (v i) := by
    fin_cases i
    · rfl
    · rfl
    · exact hv.symm
    · exact hv
  have hX' : EdgeMask.ofCoordinates (ρ (T'.x 0)) (ρ (T'.x 1)) (ρ (T'.x 2)) (ρ (T'.x 3)) =
      ⟨true, false, false, false, false, true⟩ := by
    change EdgeMask.ofCoordinates (ρ (T.x (π 0))) (ρ (T.x (π 1))) (ρ (T.x (π 2))) (ρ (T.x (π 3))) = _
    simpa only [hR T.x hx] using hX
  have hY' : EdgeMask.ofCoordinates (ρ (T'.y 0)) (ρ (T'.y 1)) (ρ (T'.y 2)) (ρ (T'.y 3)) =
      ⟨false, false, false, true, true, true⟩ := by
    change EdgeMask.ofCoordinates (ρ (T.y (π 0))) (ρ (T.y (π 1))) (ρ (T.y (π 2))) (ρ (T.y (π 3))) = _
    simpa only [hR T.y hy] using hY
  exact closed_true_attached_false_of_ordered_lengths N hN a ha I J U T' hX' hY' (le_of_not_ge h)

end

end SaariVerification.FiniteLaurentNewtonianSystem
