import SaariVerification.InfinityStarLaurent

namespace SaariVerification.LaurentCircularNewtonianSystem

open scoped LaurentSeries BigOperators

variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]

set_option maxHeartbeats 5500000 in
private theorem ordered_star_false
    (c : K⸨X⸩) (p j : ℤ) (hp : p < 0) (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K} (hI : I ≠ 0)
    (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (x y : Fin 4 → K) (r : Fin 6 → K)
    (hX : ∀ a, LaurentTermAt (S.x a) p (x a)) (hY : ∀ a, LaurentTermAt (S.y a) p (y a))
    (hR : ∀ e, LaurentTermAt (S.edge e) p (r e))
    (hSupport : ∀ e, r e ≠ 0 ↔ e ∈ ({0, 1, 2} : Finset (Fin 6)))
    (hPole : ∃ e, ((S.edge e)⁻¹).order < 0) : False := by
  have hCX : ∑ a, x a = 0 := by
    have h := LaurentTermAt.finset_sum Finset.univ (fun a _ => hX a)
    rw [S.centered_x] at h
    exact h.coeff.symm.trans (by simp)
  have hCY : ∑ a, y a = 0 := by
    have h := LaurentTermAt.finset_sum Finset.univ (fun a _ => hY a)
    rw [S.centered_y] at h
    exact h.coeff.symm.trans (by simp)
  have hMI : ∑ a, x a * y a = 0 := by
    have h := LaurentTermAt.finset_sum Finset.univ (fun a _ => (hX a).mul (hY a))
    rw [S.moment] at h
    exact h.coeff.symm.trans (HahnSeries.coeff_single_of_ne (by omega))
  have hDistinct : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
  have hSq (e : Fin 6) : let a := (fourPairs e).1; let b := (fourPairs e).2
      (x a - x b) * (y a - y b) = r e ^ 2 := by
    intro a b
    have h := ((hX a).sub (hX b)).mul ((hY a).sub (hY b))
    rw [S.square a b (hDistinct e), ← two_mul] at h
    exact h.coeff.symm.trans (hR e).sq.coeff
  have hOut (i : Fin 3) : (x 0 - x i.succ) * (y 0 - y i.succ) ≠ 0 := by
    let e := i.castLE (by decide : 3 ≤ 6)
    have he : e ∈ ({0, 1, 2} : Finset (Fin 6)) := by fin_cases i <;> decide
    have h := (hSq e).trans_ne (pow_ne_zero 2 ((hSupport e).mpr he))
    fin_cases i <;> exact h
  have hInner (a b : Fin 3) : (x a.succ - x b.succ) * (y a.succ - y b.succ) = 0 := by
    have hz (e : Fin 6) (he : e ∉ ({0, 1, 2} : Finset (Fin 6))) : r e = 0 :=
      not_ne_iff.mp (fun h => he ((hSupport e).mp h))
    have h₃ := hSq 3
    have h₄ := hSq 4
    have h₅ := hSq 5
    rw [hz 3 (by decide), zero_pow (by decide)] at h₃
    rw [hz 4 (by decide), zero_pow (by decide)] at h₄
    rw [hz 5 (by decide), zero_pow (by decide)] at h₅
    have hSwap (i l : Fin 4) : (x l - x i) * (y l - y i) = (x i - x l) * (y i - y l) := by ring
    fin_cases a <;> fin_cases b <;>
      first | exact (mul_eq_zero.mpr (Or.inl (sub_self _))) | exact h₃ | exact h₄ | exact h₅ |
        exact (hSwap _ _).trans h₃ | exact (hSwap _ _).trans h₄ | exact (hSwap _ _).trans h₅
  have hOuter (i : Fin 3) : LaurentTermAt (S.w 0 i.succ) (-p) ((S.w 0 i.succ).coeff (-p)) := by
    let e := i.castLE (by decide : 3 ≤ 6)
    have he : e ∈ ({0, 1, 2} : Finset (Fin 6)) := by fin_cases i <;> decide
    have h : LaurentTermAt ((S.edge e)⁻¹) (-p) (((S.edge e)⁻¹).coeff (-p)) := by
      have hLead := (hR e).inv ((hSupport e).mpr he)
      exact hLead.coeff.symm ▸ hLead
    fin_cases i <;> simpa only [edge, inv_inv] using h
  rcases infinity_star_leading_circular_columns x y hCX hCY hMI hOut hInner with
    ⟨w, hw, hx₀, hy₀, hMain⟩ | ⟨w, hw, hy₀, hx₀, hMain⟩
  · exact infinity_oriented_star_laurent_false (k := k) c p j hp hc hc₀ hI S
      x y hX hY hx₀ w hw hy₀ hMain hOuter hPole
  · exact infinity_oriented_star_laurent_false (k := k) c p j hp hc hc₀ hI S.exchange
      y x hY hX hy₀ w hw hx₀ hMain hOuter hPole

set_option maxHeartbeats 5000000 in
/-- A transverse Laurent chart whose maximal poles form a star has no zero signed length. -/
theorem star_maximal_poles_false
    (c : K⸨X⸩) (p j : ℤ) (hp : p < 0) (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K} (hI : I ≠ 0)
    (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (x y : Fin 4 → K) (r : Fin 6 → K)
    (hX : ∀ a, LaurentTermAt (S.x a) p (x a)) (hY : ∀ a, LaurentTermAt (S.y a) p (y a))
    (hR : ∀ e, LaurentTermAt (S.edge e) p (r e))
    (E : Finset (Fin 6)) (hSupport : ∀ e, r e ≠ 0 ↔ e ∈ E)
    (hSize : E.card = 3) (a : Fin 4) (hStar : ∀ e ∈ E, (fourPairs e).1 = a ∨ (fourPairs e).2 = a)
    (hPole : ∃ e, ((S.edge e)⁻¹).order < 0) : False := by
  obtain ⟨σ, _, hLabels⟩ := star_four_edges_reindexed E hSize a hStar
  let T := S.relabel σ
  let r' := r ∘ fourEdgeOrder σ
  have hT (e : Fin 6) : LaurentTermAt (T.edge e) p (r' e) := by
    rw [show T.edge e = S.edge (fourEdgeOrder σ e) from S.edge_relabel σ e]
    exact hR _
  obtain ⟨e, he⟩ := hPole
  let e' := (fourEdgeOrder σ).symm e
  have he' : T.edge e' = S.edge e := by rw [S.edge_relabel, (fourEdgeOrder σ).apply_symm_apply]
  exact ordered_star_false (k := k) c p j hp hc hc₀ hI T (x ∘ σ) (y ∘ σ) r'
    (fun i => hX (σ i)) (fun i => hY (σ i)) hT (fun e => (hSupport _).trans (hLabels e))
    ⟨e', he' ▸ he⟩

end SaariVerification.LaurentCircularNewtonianSystem
