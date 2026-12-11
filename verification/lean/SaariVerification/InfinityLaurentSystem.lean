import SaariVerification.FourEdgeLabeling
import SaariVerification.InfinityLaurentNewtonForce

namespace SaariVerification

open scoped LaurentSeries BigOperators

/-- Four-body Newton equations in a circular frame over a Laurent field. -/
structure LaurentCircularNewtonianSystem (K : Type*) [Field K]
    (D : K⸨X⸩ → K⸨X⸩) (I J U : K) where
  x : Fin 4 → K⸨X⸩
  y : Fin 4 → K⸨X⸩
  w : Fin 4 → Fin 4 → K⸨X⸩
  angularRate : K⸨X⸩
  symmetric : ∀ i j, w i j = w j i
  diagonal : ∀ i, w i i = 0
  reciprocal_nonzero : ∀ i j, i ≠ j → w i j ≠ 0
  square : ∀ i j, i ≠ j → (x i - x j) * (y i - y j) = (w i j)⁻¹ ^ 2
  acceleration_x : ∀ i,
    let P (z : K⸨X⸩) := D z + angularRate * z
    P (P (x i)) = ∑ j, (x j - x i) * w i j ^ 3
  acceleration_y : ∀ i,
    let M (z : K⸨X⸩) := D z + (-angularRate) * z
    M (M (y i)) = ∑ j, (y j - y i) * w i j ^ 3
  centered_x : ∑ i, x i = 0
  centered_y : ∑ i, y i = 0
  moment : ∑ i, x i * y i = HahnSeries.single 0 I
  angular :
    (∑ i, (x i * (D (y i) + (-angularRate) * y i) - (D (x i) + angularRate * x i) * y i)) =
      HahnSeries.single 0 J
  potential : (∑ e, w (fourPairs e).1 (fourPairs e).2) = HahnSeries.single 0 U

namespace LaurentCircularNewtonianSystem

variable {K : Type*} [Field K] {D : K⸨X⸩ → K⸨X⸩} {I J U : K}

/-- Signed length of an unordered edge. -/
noncomputable def edge (S : LaurentCircularNewtonianSystem K D I J U) (e : Fin 6) : K⸨X⸩ :=
  (S.w (fourPairs e).1 (fourPairs e).2)⁻¹

/-- The equations are equivariant under permutation of body labels. -/
noncomputable def relabel (S : LaurentCircularNewtonianSystem K D I J U) (σ : Equiv.Perm (Fin 4)) :
    LaurentCircularNewtonianSystem K D I J U where
  x := S.x ∘ σ
  y := S.y ∘ σ
  w := fun i j => S.w (σ i) (σ j)
  angularRate := S.angularRate
  symmetric i j := S.symmetric (σ i) (σ j)
  diagonal i := S.diagonal (σ i)
  reciprocal_nonzero i j hij := S.reciprocal_nonzero (σ i) (σ j) (σ.injective.ne hij)
  square i j hij := S.square (σ i) (σ j) (σ.injective.ne hij)
  acceleration_x i := (S.acceleration_x (σ i)).trans
    (Equiv.sum_comp σ (fun j => (S.x j - S.x (σ i)) * S.w (σ i) j ^ 3)).symm
  acceleration_y i := (S.acceleration_y (σ i)).trans
    (Equiv.sum_comp σ (fun j => (S.y j - S.y (σ i)) * S.w (σ i) j ^ 3)).symm
  centered_x := (Equiv.sum_comp σ S.x).trans S.centered_x
  centered_y := (Equiv.sum_comp σ S.y).trans S.centered_y
  moment := (Equiv.sum_comp σ (fun i => S.x i * S.y i)).trans S.moment
  angular := (Equiv.sum_comp σ (fun i => S.x i * (D (S.y i) + (-S.angularRate) * S.y i) -
    (D (S.x i) + S.angularRate * S.x i) * S.y i)).trans S.angular
  potential := by
    convert (Equiv.sum_comp (fourEdgeOrder σ)
      (fun e => S.w (fourPairs e).1 (fourPairs e).2)).trans S.potential using 1
    apply Finset.sum_congr rfl
    intro e _
    rcases fourPairs_fourEdgeOrder σ e with he | he
    · rw [he]
    · rw [he, S.symmetric]

theorem edge_relabel (S : LaurentCircularNewtonianSystem K D I J U)
    (σ : Equiv.Perm (Fin 4)) (e : Fin 6) : (S.relabel σ).edge e = S.edge (fourEdgeOrder σ e) := by
  unfold edge
  change (S.w (σ (fourPairs e).1) (σ (fourPairs e).2))⁻¹ = _
  rcases fourPairs_fourEdgeOrder σ e with he | he
  · rw [he]
  · rw [he, S.symmetric]

set_option maxHeartbeats 2300000 in
/-- At a zero of a signed length, the largest reciprocal pole gives a
common lower bound and a nontrivial leading reciprocal sum. -/
theorem maximal_reciprocal_pole (S : LaurentCircularNewtonianSystem K D I J U)
    (hPole : ∃ e, ((S.edge e)⁻¹).order < 0) :
    ∃ s : ℤ, 0 < s ∧
      (∀ i l, LaurentTermAt (S.w i l) (-s) ((S.w i l).coeff (-s))) ∧
      (∃ e, (S.w (fourPairs e).1 (fourPairs e).2).coeff (-s) ≠ 0) ∧
      (∑ e, (S.w (fourPairs e).1 (fourPairs e).2).coeff (-s)) = 0 := by
  classical
  let W (e : Fin 6) := S.w (fourPairs e).1 (fourPairs e).2
  obtain ⟨e₀, _, hMin⟩ := Finset.exists_min_image Finset.univ (fun e => (W e).order) Finset.univ_nonempty
  let q := (W e₀).order
  let s := -q
  have hMin' (e : Fin 6) : q ≤ (W e).order := hMin e (Finset.mem_univ e)
  obtain ⟨e, he⟩ := hPole
  have he' : (W e).order < 0 := by simpa only [edge, inv_inv, W] using he
  have hq : q < 0 := lt_of_le_of_lt (hMin' e) he'
  have hs : 0 < s := neg_pos.mpr hq
  have hEq : -s = q := neg_neg q
  have hTerm (i l : Fin 4) : LaurentTermAt (S.w i l) (-s) ((S.w i l).coeff (-s)) := by
    rw [hEq]
    apply LaurentTermAt.of_coeffs
    intro j hj
    rcases NewtonianTrajectory.fourPairs_exhaustive i l with hil | ⟨e, he | he⟩
    · subst l
      rw [S.diagonal, HahnSeries.coeff_zero]
    · have h : S.w i l = W e := by simp only [W, he]
      rw [h]
      exact HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le (hMin' e))
    · have h : S.w i l = W e := by rw [S.symmetric i l]; simp only [W, he]
      rw [h]
      exact HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le (hMin' e))
  have hDistinct : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
  refine ⟨s, hs, hTerm, ⟨e₀, ?_⟩, ?_⟩
  · rw [hEq]
    exact HahnSeries.coeff_order_ne_zero (S.reciprocal_nonzero _ _ (hDistinct e₀))
  · have h := LaurentTermAt.finset_sum Finset.univ (fun e _ => hTerm (fourPairs e).1 (fourPairs e).2)
    rw [S.potential, hEq] at h
    rw [hEq]
    exact h.coeff.symm.trans (HahnSeries.coeff_single_of_ne (ne_of_lt hq))

/-- Exchanging the circular coordinates reverses the angular quantities. -/
noncomputable def exchange (S : LaurentCircularNewtonianSystem K D I J U) :
    LaurentCircularNewtonianSystem K D I (-J) U where
  x := S.y
  y := S.x
  w := S.w
  angularRate := -S.angularRate
  symmetric := S.symmetric
  diagonal := S.diagonal
  reciprocal_nonzero := S.reciprocal_nonzero
  square i j hij := (mul_comm _ _).trans (S.square i j hij)
  acceleration_x := S.acceleration_y
  acceleration_y i := by simpa only [neg_neg] using S.acceleration_x i
  centered_x := S.centered_y
  centered_y := S.centered_x
  moment := by simpa only [mul_comm] using S.moment
  angular := by
    simp only [neg_neg]
    have he := congrArg Neg.neg S.angular
    change -(∑ i, (S.x i * (D (S.y i) + (-S.angularRate) * S.y i) -
      (D (S.x i) + S.angularRate * S.x i) * S.y i)) = -HahnSeries.single 0 J at he
    have hNeg : -(HahnSeries.single 0 J : K⸨X⸩) = HahnSeries.single 0 (-J) := by
      apply HahnSeries.ext
      funext q
      by_cases h : q = 0 <;> simp [HahnSeries.coeff_single, h]
    rw [← Finset.sum_neg_distrib, hNeg] at he
    convert he using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  potential := S.potential

end LaurentCircularNewtonianSystem

end SaariVerification
