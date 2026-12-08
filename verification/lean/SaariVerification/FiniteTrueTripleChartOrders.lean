import SaariVerification.FiniteTrueTripleRelativeProfile
import SaariVerification.FiniteTriangleCenteredDynamics
import SaariVerification.FiniteTransverseTriangleBodyResonance
import SaariVerification.FiniteLaurentNewtonianSystem
import SaariVerification.LaurentPowerSeriesLeading
import SaariVerification.InfinityPairedStarGauge

namespace SaariVerification.FiniteLaurentNewtonianSystem

open scoped BigOperators LaurentSeries PowerSeries

set_option maxRecDepth 4200 in
set_option maxHeartbeats 12200000 in
/-- In a monomial finite Laurent chart, a true triple separated from
the fourth body has equal circular and signed-length orders and a
cube-root profile. -/
theorem true_triple_inner_profile
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (hN : 0 < N) (a : K) (ha : a ≠ 0) (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let ρ := PowerSeries.constantCoeff K
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      (∀ i : Fin 3, ρ (S.x i.succ) = ρ (S.x 1)) →
      (∀ i : Fin 3, ρ (S.y i.succ) = ρ (S.y 1)) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      let f := HahnSeries.ofPowerSeries ℤ K
      let R := f ∘ (![S.length 1 2, S.length 2 3, S.length 3 1] : Fin 3 → K⟦X⟧)
      let X := f ∘ triangleCircularDifferences (S.x ∘ Fin.succ)
      let Y := f ∘ triangleCircularDifferences (S.y ∘ Fin.succ)
      3 * (R 0).order = 2 * (N : ℤ) ∧ (∀ i, (R i).order = (R 0).order ∧
        (X i).order = (R 0).order ∧ (Y i).order = (R 0).order ∧
        (R i).leadingCoeff ^ 3 = (R 0).leadingCoeff ^ 3) ∧
      ∃ g : K, g ≠ 0 ∧ ∀ i, (Y i).leadingCoeff = g * (X i).leadingCoeff := by
  intro t D ρ S hx hy hExt f
  letI : Module k K⸨X⸩ := Algebra.toModule
  let A := K⟦X⟧
  let L := K⸨X⸩
  let r : Fin 3 → A := ![S.length 1 2, S.length 2 3, S.length 3 1]
  let R := f ∘ r
  let X₀ : Fin 3 → A := triangleCircularDifferences (S.x ∘ Fin.succ)
  let Y₀ : Fin 3 → A := triangleCircularDifferences (S.y ∘ Fin.succ)
  let X := f ∘ X₀
  let Y := f ∘ Y₀
  let W (i j : Fin 4) := (f (S.length i j))⁻¹
  let e (j : Fin 3) := (hExt j).unit
  have he (j : Fin 3) : (e j : A) = S.length 0 j.succ := (hExt j).unit_spec
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  have hR₀ (i : Fin 3) : r i ≠ 0 := by
    fin_cases i
    · exact S.length_ne_zero 1 2 (by decide)
    · exact S.length_ne_zero 2 3 (by decide)
    · exact S.length_ne_zero 3 1 (by decide)
  have hSq (i : Fin 3) : X₀ i * Y₀ i = r i ^ 2 := by
    fin_cases i
    · exact (S.length_sq 2 1).trans (congrArg (fun u : A => u ^ 2) (S.length_symm 2 1))
    · exact (S.length_sq 3 2).trans (congrArg (fun u : A => u ^ 2) (S.length_symm 3 2))
    · exact (S.length_sq 1 3).trans (congrArg (fun u : A => u ^ 2) (S.length_symm 1 3))
  have hReg (u : A) : LaurentTermAt (f u) 0 (ρ u) := by
    obtain ⟨hLT, hCoeff⟩ := laurent_zpow_mul_powerSeries_coeff (K := K) 0 u
    simp only [zpow_zero, one_mul] at hLT hCoeff
    exact ⟨(LaurentTermAt.of_coeffs hLT).lower, hCoeff⟩
  have hPos (u : A) (hu : u ≠ 0) (h : ρ u = 0) : 0 < (f u).order :=
    (h ▸ hReg u).strict_of_zero ((map_ne_zero_iff f hf).mpr hu)
  have hNX (i : Fin 3) : X₀ i ≠ 0 := left_ne_zero_of_mul ((hSq i).trans_ne (pow_ne_zero 2 (hR₀ i)))
  have hNY (i : Fin 3) : Y₀ i ≠ 0 := right_ne_zero_of_mul ((hSq i).trans_ne (pow_ne_zero 2 (hR₀ i)))
  have hZX (i : Fin 3) : ρ (X₀ i) = 0 := by
    have h₂ : ρ (S.x 2) = ρ (S.x 1) := hx 1
    have h₃ : ρ (S.x 3) = ρ (S.x 1) := hx 2
    fin_cases i
    · change ρ (S.x 2 - S.x 1) = 0
      rw [map_sub, h₂, sub_self]
    · change ρ (S.x 3 - S.x 2) = 0
      rw [map_sub, h₃, h₂, sub_self]
    · change ρ (S.x 1 - S.x 3) = 0
      rw [map_sub, h₃, sub_self]
  have hZY (i : Fin 3) : ρ (Y₀ i) = 0 := by
    have h₂ : ρ (S.y 2) = ρ (S.y 1) := hy 1
    have h₃ : ρ (S.y 3) = ρ (S.y 1) := hy 2
    fin_cases i
    · change ρ (S.y 2 - S.y 1) = 0
      rw [map_sub, h₂, sub_self]
    · change ρ (S.y 3 - S.y 2) = 0
      rw [map_sub, h₃, h₂, sub_self]
    · change ρ (S.y 1 - S.y 3) = 0
      rw [map_sub, h₃, sub_self]
  let p (i : Fin 3) := (X i).order
  let q (i : Fin 3) := (Y i).order
  let s (i : Fin 3) := (R i).order
  have hp (i : Fin 3) : 0 < p i := hPos (X₀ i) (hNX i) (hZX i)
  have hq (i : Fin 3) : 0 < q i := hPos (Y₀ i) (hNY i) (hZY i)
  have hSquared (i : Fin 3) : p i + q i = 2 * s i ∧
      (X i).leadingCoeff * (Y i).leadingCoeff = (R i).leadingCoeff ^ 2 := by
    have h : X i * Y i = R i ^ 2 := by
      change f (X₀ i) * f (Y₀ i) = f (r i) ^ 2
      rw [← map_mul f, hSq, map_pow f]
    have hN (u : A) (h : u ≠ 0) : (f u).leadingCoeff ≠ 0 :=
      HahnSeries.leadingCoeff_ne_iff.mpr ((map_ne_zero_iff f hf).mpr h)
    have hLead := (LaurentTermAt.of_series (X i)).mul (LaurentTermAt.of_series (Y i))
    rw [h] at hLead
    exact (hLead.compare (LaurentTermAt.of_series (R i)).sq
      (mul_ne_zero (hN _ (hNX i)) (hN _ (hNY i))) (pow_ne_zero 2 (hN _ (hR₀ i))))
  have hPot : LaurentTermAt (∑ i, (R i)⁻¹) 0 ((∑ i, (R i)⁻¹).coeff 0) := by
    let V : A := algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A)
    have hV : f V = ∑ i, (R i)⁻¹ := by
      have h := S.potential
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      change (f (S.length 0 1))⁻¹ + ((f (S.length 0 2))⁻¹ + ((f (S.length 0 3))⁻¹ +
        ((R 0)⁻¹ + ((f (S.length 1 3))⁻¹ + (R 1)⁻¹)))) = _ at h
      rw [← S.length_symm 3 1] at h
      change (f (S.length 0 1))⁻¹ + ((f (S.length 0 2))⁻¹ + ((f (S.length 0 3))⁻¹ +
        ((R 0)⁻¹ + ((R 2)⁻¹ + (R 1)⁻¹)))) = _ at h
      rw [show f V = f (algebraMap k A U) - ∑ i : Fin 3, (f (S.length 0 i.succ))⁻¹ by
        simp only [V, map_sub f, map_sum f, map_units_inv, he]]
      simp only [Fin.sum_univ_three]
      change algebraMap k L U - ((f (S.length 0 1))⁻¹ + (f (S.length 0 2))⁻¹ +
        (f (S.length 0 3))⁻¹) = (R 0)⁻¹ + (R 1)⁻¹ + (R 2)⁻¹
      linear_combination -h
    rw [← hV]
    exact ⟨(hReg V).lower, rfl⟩
  let ext (P : Fin 4 → A) (i : Fin 3) := (P 0 - P i.succ) * (↑(e i)⁻¹ : A) ^ 3
  have hF (P : Fin 4 → A)
      (hP : ∀ i, D (D (f (P i))) = ∑ j, (f (P j) - f (P i)) * W i j ^ 3)
      (i : Fin 3) :
      D (D (f (triangleCircularDifferences (P ∘ Fin.succ) i))) =
        (∑ j, HahnSeries.C (relative_triangle_force_weight i j : K) *
          (f (triangleCircularDifferences (P ∘ Fin.succ) j) * (R j)⁻¹ ^ 3)) +
        f (triangleCircularDifferences (ext P) i) := by
    have ht (j : Fin 3) : D (D (f (P j.succ))) =
        triangleWeightedForce (fun i => (R i)⁻¹ ^ 3) (fun i : Fin 3 => f (P i.succ)) j +
          f (ext P j) := by
      have h := finite_triangle_inner_acceleration D (f ∘ P) W
        (fun i j => congrArg (fun u : A => (f u)⁻¹) (S.length_symm i j))
        (fun i => (R i)⁻¹) rfl rfl rfl hP j
      simpa only [Function.comp_apply, ext, map_mul, map_sub, map_pow, map_units_inv, he,
        W, S.length_symm j.succ 0] using h
    have hDiff := triangle_body_force_cyclic_difference (fun i => (R i)⁻¹ ^ 3)
      (f ∘ P ∘ Fin.succ) i
    have hMap (j : Fin 3) : f (triangleCircularDifferences (P ∘ Fin.succ) j) =
        triangleCircularDifferences (f ∘ P ∘ Fin.succ) j := by
      fin_cases j <;> exact map_sub f _ _
    simp_rw [hMap]
    rw [← triangleCyclicWeightedForce_eq_relative_sum, ← hDiff]
    rw [show (f ∘ P ∘ Fin.succ) = (fun j : Fin 3 => f (P j.succ)) from rfl]
    fin_cases i
    · change D (D (f (P (1 : Fin 3).succ) - f (P (0 : Fin 3).succ))) = _ + f (ext P 1 - ext P 0)
      rw [map_sub D, map_sub D, ht 1, ht 0, map_sub f]
      change _ = (_ - _) + _
      abel
    · change D (D (f (P (2 : Fin 3).succ) - f (P (1 : Fin 3).succ))) = _ + f (ext P 2 - ext P 1)
      rw [map_sub D, map_sub D, ht 2, ht 1, map_sub f]
      change _ = (_ - _) + _
      abel
    · change D (D (f (P (0 : Fin 3).succ) - f (P (2 : Fin 3).succ))) = _ + f (ext P 0 - ext P 2)
      rw [map_sub D, map_sub D, ht 0, ht 2, map_sub f]
      change _ = (_ - _) + _
      abel
  have hc : LaurentTermAt (t ^ (-(N : ℤ)) * HahnSeries.C a) (-(N : ℤ)) a := by
    rw [show t ^ (-(N : ℤ)) = HahnSeries.single (-(N : ℤ)) 1 from (RatFunc.single_zpow _).symm]
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
    exact ⟨HahnSeries.orderTop_single_le, HahnSeries.coeff_single_same _ _⟩
  have hDx (i : Fin 3) : LaurentTermAt (D (D (X i))) (p i - 2 * (N : ℤ))
      ((a ^ 2 * (p i : K) * ((p i : K) - (N : K))) * (X i).leadingCoeff) := by
    have h := (((LaurentTermAt.of_series (X i)).derivative_over (k := k) hc).derivative_over (k := k) hc)
    convert h using 1 <;> simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg] <;> ring
  have hDy (i : Fin 3) : LaurentTermAt (D (D (Y i))) (q i - 2 * (N : ℤ))
      ((a ^ 2 * (q i : K) * ((q i : K) - (N : K))) * (Y i).leadingCoeff) := by
    have h := (((LaurentTermAt.of_series (Y i)).derivative_over (k := k) hc).derivative_over (k := k) hc)
    convert h using 1 <;> simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg] <;> ring
  have hLeadNZ (u : A) (hu : u ≠ 0) : (f u).leadingCoeff ≠ 0 :=
    HahnSeries.leadingCoeff_ne_iff.mpr ((map_ne_zero_iff f hf).mpr hu)
  have hZero (P : Fin 4 → A) : ∑ i, f (triangleCircularDifferences (P ∘ Fin.succ) i) = 0 := by
    rw [← map_sum f, triangle_circular_differences_sum_zero, map_zero]
  exact true_triple_profile_of_relative_forces (N : ℤ) (by exact_mod_cast hN)
    a ha p q s hp hq (fun i => (hSquared i).1) X Y R (fun i => D (D (X i))) (fun i => D (D (Y i)))
    (f ∘ triangleCircularDifferences (ext S.x)) (f ∘ triangleCircularDifferences (ext S.y))
    (fun i => (X i).leadingCoeff) (fun i => (Y i).leadingCoeff) (fun i => (R i).leadingCoeff)
    (fun i => hLeadNZ _ (hNX i)) (fun i => hLeadNZ _ (hNY i)) (fun i => hLeadNZ _ (hR₀ i))
    (fun i => LaurentTermAt.of_series _) (fun i => LaurentTermAt.of_series _) (fun i => LaurentTermAt.of_series _)
    (fun i => (hSquared i).2.symm) (hZero S.x) (hZero S.y) hPot (by simpa only [Int.cast_natCast] using hDx)
    (by simpa only [Int.cast_natCast] using hDy) (fun i => ⟨(hReg _).lower, rfl⟩)
    (fun i => ⟨(hReg _).lower, rfl⟩) (hF S.x S.acceleration_x) (hF S.y S.acceleration_y)

/-- A finite isolated true triple has a common order for its
three inner lengths. -/
theorem true_triple_inner_length_orders
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (hN : 0 < N) (a : K) (ha : a ≠ 0) (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let ρ := PowerSeries.constantCoeff K
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      (∀ i : Fin 3, ρ (S.x i.succ) = ρ (S.x 1)) →
      (∀ i : Fin 3, ρ (S.y i.succ) = ρ (S.y 1)) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      let f := HahnSeries.ofPowerSeries ℤ K
      (f (S.length 1 2)).order = (f (S.length 2 3)).order ∧
        (f (S.length 2 3)).order = (f (S.length 3 1)).order := by
  intro t D ρ S hx hy hExt f
  have h := (true_triple_inner_profile N hN a ha I J U S hx hy hExt).2.1
  exact ⟨(h 1).1.symm, (h 1).1.trans (h 2).1.symm⟩

end SaariVerification.FiniteLaurentNewtonianSystem
