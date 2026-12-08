import SaariVerification.InfinityPairedStarExterior
import SaariVerification.InfinityPairedStarInertia
import SaariVerification.InfinityPairedStarForce
import SaariVerification.FiniteTriangleCriticalShape

namespace SaariVerification.LaurentCircularNewtonianSystem

open scoped BigOperators LaurentSeries

variable {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]

/-- The inner reciprocal opposite each exterior edge. -/
def innerOppositeReciprocal
    {D : K⸨X⸩ → K⸨X⸩} {I J U : K}
    (T : LaurentCircularNewtonianSystem K D I J U) : Fin 3 → K⸨X⸩ :=
  ![T.w 2 3, T.w 1 3, T.w 1 2]

set_option maxHeartbeats 9300000 in
/-- The exterior and triangle inertia coefficients exclude a smaller
third pole on a logarithmic-time star with positive paired potentials. -/
theorem paired_star_common_pole_order
    (c : K⸨X⸩) (c₀ : K) (hc : LaurentTermAt c 0 c₀) (hc₀ : c₀ ≠ 0)
    (n : ℤ) (hn : 0 < n) {I J U : K}
    (T : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation ℂ K K)) I J U)
    (x : Fin 4 → K) (hX : ∀ i, LaurentTermAt (T.x i) (-(2 * n)) (x i))
    (hx₀ : x 0 = 0) (hx₁ : x 1 ≠ 0) (hy₀ : T.y 0 = 1)
    (hY : ∀ i : Fin 3, LaurentTermAt (T.y i.succ) 0 (-1 / 3 : K))
    (hω : LaurentTermAt T.angularRate 0 0)
    (hW : ∀ a b, LaurentTermAt (T.w a b) 0 ((T.w a b).coeff 0))
    (hPositive : ∀ i : Fin 3, 0 < (T.w 0 i.succ).order)
    (hMax₀ : (T.w 0 1).order = n) (hMax₁ : (T.w 0 2).order = n)
    (hMax₂ : (T.w 0 3).order ≤ n)
    (C : Fin 3 → ℝ) (hC : ∀ i, 0 < C i)
    (hPair : ∀ i : Fin 3, T.w 0 i.succ + T.innerOppositeReciprocal i =
      HahnSeries.C (algebraMap ℂ K (C i : ℂ))) :
    let v (i : Fin 3) := (T.w 0 i.succ).coeff n
    (∀ i : Fin 3, (T.w 0 i.succ).order = n) ∧
      (∀ i, (T.innerOppositeReciprocal i).coeff 0 = algebraMap ℂ K (C i : ℂ)) ∧
      LaurentTermAt T.angularRate (3 * n) (T.angularRate.coeff (3 * n)) ∧
      ((n : K) * c₀) ^ 2 * (∑ j, (2 : K) * v j / (algebraMap ℂ K (C j : ℂ)) ^ 3) =
        3 * (∑ j, v j) := by
  intro V
  let p := -(2 * n)
  let s (i : Fin 3) := T.w 0 i.succ
  let w := T.innerOppositeReciprocal
  let cMap : ℝ →+* K := (algebraMap ℂ K).comp Complex.ofRealHom
  let B (i : Fin 3) := cMap (C i)
  have hB (i : Fin 3) : B i ≠ 0 := (map_ne_zero_iff cMap cMap.injective).mpr (hC i).ne'
  have hNr (i : Fin 3) : s i ≠ 0 := T.reciprocal_nonzero _ _ (Fin.succ_ne_zero i).symm
  have hN := hPositive 2
  let m := (s 2).order
  have hm : 0 < m := hN
  have hmn : m ≤ n := hMax₂
  have hS (i : Fin 3) : LaurentTermAt (s i) m ((s i).coeff m) := by
    apply (LaurentTermAt.of_series (s i)).weaken
    fin_cases i
    · change m ≤ (T.w 0 1).order
      rwa [hMax₀]
    · change m ≤ (T.w 0 2).order
      rwa [hMax₁]
    · exact le_rfl
  let v (i : Fin 3) := (s i).coeff m
  have hResidue (i : Fin 3) : (w i).coeff 0 = B i := by
    have h := congrArg (fun u : K⸨X⸩ => u.coeff 0) (hPair i)
    change ((s i) + (w i)).coeff 0 = (HahnSeries.C (B i)).coeff 0 at h
    simpa only [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_same,
      ((hS i).earlier hm).coeff, zero_add] using h
  have hw01 : (T.w 1 2).coeff 0 = B 2 := hResidue 2
  have hw12 : (T.w 2 3).coeff 0 = B 0 := hResidue 0
  have hw02 : (T.w 1 3).coeff 0 = B 1 := hResidue 1
  have hWInner (i j : Fin 3) (hij : i ≠ j) : (T.w i.succ j.succ).coeff 0 ≠ 0 := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact hw01.symm ▸ hB 2
      | exact hw12.symm ▸ hB 0
      | exact hw02.symm ▸ hB 1
      | rw [T.symmetric]; first | exact hw01.symm ▸ hB 2 | exact hw12.symm ▸ hB 0 | exact hw02.symm ▸ hB 1
  let X (i : Fin 3) := T.x i.succ + T.x 0 / 3
  let Y (i : Fin 3) := T.y i.succ + 1 / 3
  obtain ⟨hXc, hYc, _, hCX, hCY, hI, hX₀⟩ := T.paired_star_centered_geometry p x
    hX hx₀ hx₁ hy₀ hW hWInner
  have hYReg (i : Fin 4) : LaurentTermAt (T.y i) 0 ((T.y i).coeff 0) := by
    refine Fin.cases ?_ (fun j => ⟨(hY j).lower, rfl⟩) i
    rw [hy₀]
    have h := LaurentTermAt.const (1 : K)
    rw [HahnSeries.single_zero_one] at h
    exact ⟨h.lower, rfl⟩
  have hOut (i : Fin 4) : LaurentTermAt (T.w 0 i) m ((T.w 0 i).coeff m) := by
    refine Fin.cases ?_ (fun j => hS j) i
    rw [T.diagonal]
    exact LaurentTermAt.of_coeffs (fun _ _ => HahnSeries.coeff_zero)
  have hωm := T.exterior_gauge_angular_order (k := ℂ) c m hm c₀ hc hc₀ hy₀ hω hYReg hOut
  have hAcc := T.paired_star_exterior_plus_acceleration c c₀ hc m hm hX₀ hy₀ hY hωm v hS
  have hSquare (i : Fin 3) : (w i)⁻¹ ^ 2 = triangleEdgeProduct X Y (i + 1) := by
    fin_cases i
    · change (T.w 2 3)⁻¹ ^ 2 = (X 2 - X 1) * (Y 2 - Y 1)
      simp only [X, Y, add_sub_add_right_eq_sub]
      simpa only [T.symmetric 3 2] using (T.square 3 2 (by decide)).symm
    · change (T.w 1 3)⁻¹ ^ 2 = (X 0 - X 2) * (Y 0 - Y 2)
      simp only [X, Y, add_sub_add_right_eq_sub]
      exact (T.square 1 3 (by decide)).symm
    · change (T.w 1 2)⁻¹ ^ 2 = (X 1 - X 0) * (Y 1 - Y 0)
      simp only [X, Y, add_sub_add_right_eq_sub]
      simpa only [T.symmetric 2 1] using (T.square 2 1 (by decide)).symm
  have hInertia : (∑ i, (w i)⁻¹ ^ 2) + HahnSeries.C (4 : K) * T.x 0 = HahnSeries.C (3 * I) := by
    have hS := triangle_centered_sum_edge_products X Y hCX
    have hI' : (∑ i, X i * Y i) + (4 / 3) * T.x 0 = HahnSeries.C I := hI
    have hEquiv := Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (triangleEdgeProduct X Y)
    simp_rw [hSquare]
    change (∑ i, triangleEdgeProduct X Y ((Equiv.addRight (1 : Fin 3)) i)) + _ = _
    rw [hEquiv]
    rw [hS, map_mul, map_ofNat, map_ofNat]
    have hThree : (3 : K⸨X⸩) ≠ 0 := by
      rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 3]
      exact (map_ne_zero_iff (HahnSeries.C (Γ := ℤ) (R := K))
        (HahnSeries.C (Γ := ℤ) (R := K)).injective).mpr (by norm_num)
    linear_combination (norm := (field_simp [hThree]; ring)) 3 * hI'
  have hCompare := paired_star_inertia_first_coefficient (k := ℂ) m hm c (T.x 0) c₀ ((T.x 0).coeff 0)
    (3 * I) hc hc₀ hX₀ s w v B hB hS hPair hInertia hAcc
  have hmEq : m = n := by
    apply le_antisymm hmn
    apply Classical.byContradiction
    intro hNot
    have hLt : m < n := lt_of_not_ge hNot
    have hV₀ : v 0 = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      change m < (T.w 0 1).order
      rwa [hMax₀]
    have hV₁ : v 1 = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      change m < (T.w 0 2).order
      rwa [hMax₁]
    have hV₂ : v 2 ≠ 0 := HahnSeries.coeff_order_ne_zero (hNr 2)
    simp only [Fin.sum_univ_three, hV₀, hV₁, mul_zero, zero_div, zero_add] at hCompare
    let C' : Fin 3 → ℝ := ![C 2, C 0, C 1]
    let x' : Fin 3 → K := x ∘ Fin.succ
    let y' : Fin 3 → K := fun i => (Y i).coeff (-p)
    obtain ⟨hEV, _⟩ := T.paired_star_inner_force_multipliers c c₀ hc p m
      (by dsimp only [p]; omega) hm x' y' (cMap ∘ C') (fun i => hX i.succ) hX₀ hYc hYReg hωm hS
      hW hw01 hw12 hw02
    have hxNe : x' ≠ 0 := fun h => hx₁ (congrFun h 0)
    have hxCenter : ∑ i, x' i = 0 := by
      have h := LaurentTermAt.finset_sum Finset.univ (fun i _ => hXc i)
      have hXsum : (∑ i, X i) = 0 := hCX
      rw [hXsum] at h
      exact h.coeff.symm.trans (by simp)
    have hPos (i : Fin 3) : 0 < C' i := by
      fin_cases i
      · exact hC 2
      · exact hC 0
      · exact hC 1
    have hForce (i : Fin 3) :
        triangleWeightedForce (fun j => algebraMap ℂ K ((C' j ^ 3 : ℝ) : ℂ)) x' i =
          (((2 * n : ℤ) : K) * c₀) ^ 2 * x' i := by
      change triangleWeightedForce (fun j => cMap (C' j ^ 3)) x' i =
        (((2 * n : ℤ) : K) * c₀) ^ 2 * x' i
      rw [show (fun j => cMap (C' j ^ 3)) = (fun j => (cMap (C' j)) ^ 3) from
        funext (fun j => map_pow cMap _ _)]
      simpa only [Function.comp_apply, p, Int.cast_neg, neg_mul, neg_sq] using hEV i
    have hDiv : ((m : K) * c₀) ^ 2 *
        ((2 : K) * v 2 / (3 * algebraMap ℂ K ((C' 0 ^ 3 : ℝ) : ℂ))) = v 2 := by
      have hThree : (3 : K) ≠ 0 := by norm_num
      change ((m : K) * c₀) ^ 2 * ((2 : K) * v 2 / (3 * cMap (C 2 ^ 3))) = v 2
      rw [map_pow cMap]
      change ((m : K) * c₀) ^ 2 * ((2 : K) * v 2 / (cMap (C 2)) ^ 3) =
        3 * v 2 at hCompare
      field_simp [hThree, show cMap (C 2) ≠ 0 from hB 2] at hCompare ⊢
      linear_combination hCompare
    exact mixed_pole_orders_false_of_inertia_coefficients C' hPos 0 n m hm c₀ (v 2) hV₂
      x' hxNe hxCenter hForce hDiv
  have hv (i : Fin 3) : v i = V i := by
    change (s i).coeff m = (s i).coeff n
    rw [hmEq]
  refine ⟨?_, hResidue, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hMax₀
    · exact hMax₁
    · exact hmEq
  · simpa only [hmEq] using hωm
  · simpa only [hmEq, hv] using hCompare

end SaariVerification.LaurentCircularNewtonianSystem
