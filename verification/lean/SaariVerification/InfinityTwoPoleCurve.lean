import SaariVerification.AdjacentBoundaryLabeling
import SaariVerification.InfinityAdjacentTwoPoleLaurent
import SaariVerification.InfinityComplementaryTwoPoleLaurent
import SaariVerification.InfinityLaurentSystem

namespace SaariVerification

open scoped LaurentSeries BigOperators

namespace LaurentCircularNewtonianSystem

variable {K : Type*} [Field K]

private theorem symmetric_matrix_from_upper (β : Fin 4 → Fin 4 → K)
    (hSym : ∀ i j, β i j = β j i) (hDiag : ∀ i, β i i = 0) :
    β = ![![0, β 0 1, β 0 2, β 0 3], ![β 0 1, 0, β 1 2, β 1 3],
      ![β 0 2, β 1 2, 0, β 2 3], ![β 0 3, β 1 3, β 2 3, 0]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | exact hDiag _ | rfl | exact hSym _ _

private theorem matrix_nonzero_on_edge (β : Fin 4 → Fin 4 → K)
    (h : ∃ e, β (fourPairs e).1 (fourPairs e).2 ≠ 0) :
    β 0 1 ≠ 0 ∨ β 0 2 ≠ 0 ∨ β 0 3 ≠ 0 ∨ β 1 2 ≠ 0 ∨ β 1 3 ≠ 0 ∨ β 2 3 ≠ 0 := by
  obtain ⟨e, he⟩ := h
  fin_cases e
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he))))

variable {k : Type*} [Field k] [CharZero K] [Algebra k K]

set_option maxHeartbeats 3500000 in
private theorem ordered_two_poles_false
    (c : K⸨X⸩) (p j : ℤ) (hp : p < 0) (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K} (hI : I ≠ 0)
    (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (x y : Fin 4 → K) (r : Fin 6 → K)
    (hX : ∀ a, LaurentTermAt (S.x a) p (x a)) (hY : ∀ a, LaurentTermAt (S.y a) p (y a))
    (hR : ∀ a, LaurentTermAt (S.edge a) p (r a))
    (hR₀ : r 0 ≠ 0)
    (hSupport : (∀ a, a ≠ 0 → (r a ≠ 0 ↔ a = 1)) ∨ (∀ a, a ≠ 0 → (r a ≠ 0 ↔ a = 5)))
    (hPole : ∃ e, ((S.edge e)⁻¹).order < 0) : False := by
  classical
  obtain ⟨s, hs, hβ, hNonzero, hReciprocalSum⟩ := S.maximal_reciprocal_pole hPole
  let β (a b : Fin 4) := (S.w a b).coeff (-s)
  have hβSym (a b : Fin 4) : β a b = β b a := congrArg (fun w : K⸨X⸩ => w.coeff (-s)) (S.symmetric a b)
  have hβDiag (a : Fin 4) : β a a = 0 := by
    change (S.w a a).coeff (-s) = 0
    rw [S.diagonal, HahnSeries.coeff_zero]
  have hβMat := symmetric_matrix_from_upper β hβSym hβDiag
  have hDistinct : ∀ a : Fin 6, (fourPairs a).1 ≠ (fourPairs a).2 := by decide
  have hβAny := matrix_nonzero_on_edge β hNonzero
  have hβZero (e : Fin 6) (he : r e ≠ 0) : β (fourPairs e).1 (fourPairs e).2 = 0 := by
    have h := ((hR e).inv he).earlier (show -s < -p by omega)
    simpa only [edge, inv_inv] using h.coeff
  have hβ₀₁ : β 0 1 = 0 := hβZero 0 hR₀
  have hPot : β 0 1 + β 0 2 + β 0 3 + β 1 2 + β 1 3 + β 2 3 = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hReciprocalSum
    change β 0 1 + (β 0 2 + (β 0 3 + (β 1 2 + (β 1 3 + β 2 3)))) = 0 at hReciprocalSum
    linear_combination hReciprocalSum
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
  have hSq (e : Fin 6) : let a := (fourPairs e).1; let b := (fourPairs e).2
      (x a - x b) * (y a - y b) = r e ^ 2 := by
    intro a b
    have h := ((hX a).sub (hX b)).mul ((hY a).sub (hY b))
    rw [S.square a b (hDistinct e), ← two_mul] at h
    exact h.coeff.symm.trans (hR e).sq.coeff
  have hSqNZ (e : Fin 6) (h : r e ≠ 0) :
      (x (fourPairs e).1 - x (fourPairs e).2) * (y (fourPairs e).1 - y (fourPairs e).2) ≠ 0 :=
    (hSq e).trans_ne (pow_ne_zero 2 h)
  have hSqZero (e : Fin 6) (h : r e = 0) :
      (x (fourPairs e).1 - x (fourPairs e).2) * (y (fourPairs e).1 - y (fourPairs e).2) = 0 := by
    simpa only [h, zero_pow (by decide : 2 ≠ 0)] using hSq e
  rcases hSupport with hAdj | hComp
  · have hβ₀₂ : β 0 2 = 0 := hβZero 1 ((hAdj 1 (by decide)).mpr rfl)
    have hSum : β 0 3 + β 1 2 + β 1 3 + β 2 3 = 0 := by simpa only [hβ₀₁, hβ₀₂, add_zero, zero_add] using hPot
    have hAny : β 0 3 ≠ 0 ∨ β 1 2 ≠ 0 ∨ β 1 3 ≠ 0 ∨ β 2 3 ≠ 0 := by
      simpa only [hβ₀₁, hβ₀₂, ne_self_iff_false, false_or] using hβAny
    have hElim {J' : K} (T : LaurentCircularNewtonianSystem K
        (scaledLaurentEuler c (0 : Derivation k K K)) I J' U) (hW : T.w = S.w)
        (v w : K) (hv : v ≠ 0) (hw : w ≠ 0)
        (hx : ∀ a, LaurentTermAt (T.x a) p (![0, v, -v, 0] a))
        (hy : ∀ a, LaurentTermAt (T.y a) p (![-3 * w, w, w, w] a)) : False := by
      apply infinity_adjacent_two_poles_laurent_false (k := k) c T.angularRate p j s hp hs hc hc₀
        T.x T.y T.w v w (β 0 3) (β 1 2) (β 1 3) (β 2 3) hv hw hAny hSum hx hy
        _ T.square T.acceleration_x T.acceleration_y
      have he : β = ![![0, 0, 0, β 0 3], ![0, 0, β 1 2, β 1 3],
        ![0, β 1 2, 0, β 2 3], ![β 0 3, β 1 3, β 2 3, 0]] := by
        simpa only [hβ₀₁, hβ₀₂] using hβMat
      rw [hW, ← he]
      exact hβ
    have hZero (e : Fin 6) (h0 : e ≠ 0) (h1 : e ≠ 1) :=
      hSqZero e (not_ne_iff.mp (fun he => h1 ((hAdj e h0).mp he)))
    rcases infinity_adjacent_two_poles_leading_shape x y hCX hCY hMI (hSqNZ 0 hR₀)
      (hZero 2 (by decide) (by decide)) (hZero 3 (by decide) (by decide))
      (hZero 4 (by decide) (by decide)) (hZero 5 (by decide) (by decide)) with
      ⟨v, w, hv, hw, hEx, hEy⟩ | ⟨v, w, hv, hw, hEy, hEx⟩
    · exact hElim S rfl v w hv hw (hEx ▸ hX) (hEy ▸ hY)
    · exact hElim S.exchange rfl v w hv hw (hEy ▸ hY) (hEx ▸ hX)
  · have hβ₂₃ : β 2 3 = 0 := hβZero 5 ((hComp 5 (by decide)).mpr rfl)
    have hSum : β 0 2 + β 0 3 + β 1 2 + β 1 3 = 0 := by simpa only [hβ₀₁, hβ₂₃, add_zero, zero_add] using hPot
    have hAny : β 0 2 ≠ 0 ∨ β 0 3 ≠ 0 ∨ β 1 2 ≠ 0 ∨ β 1 3 ≠ 0 := by
      simpa only [hβ₀₁, hβ₂₃, ne_self_iff_false, false_or, or_false] using hβAny
    have hElim {J' : K} (T : LaurentCircularNewtonianSystem K
        (scaledLaurentEuler c (0 : Derivation k K K)) I J' U) (hW : T.w = S.w)
        (v w : K) (hv : v ≠ 0) (hw : w ≠ 0)
        (hx : ∀ a, LaurentTermAt (T.x a) p (![v, -v, v, -v] a))
        (hy : ∀ a, LaurentTermAt (T.y a) p (![w, -w, -w, w] a)) : False := by
      apply infinity_complementary_two_poles_laurent_false (k := k) c T.angularRate p j s hp hs hc hc₀
        T.x T.y T.w v w (β 0 2) (β 0 3) (β 1 2) (β 1 3) hv hw hAny hSum
        T.centered_x T.centered_y I J' hI T.moment hx hy _ T.square T.acceleration_x T.acceleration_y T.angular
      have he : β = ![![0, 0, β 0 2, β 0 3], ![0, 0, β 1 2, β 1 3],
        ![β 0 2, β 1 2, 0, 0], ![β 0 3, β 1 3, 0, 0]] := by
        simpa only [hβ₀₁, hβ₂₃] using hβMat
      rw [hW, ← he]
      exact hβ
    have hZero (e : Fin 6) (h0 : e ≠ 0) (h5 : e ≠ 5) :=
      hSqZero e (not_ne_iff.mp (fun he => h5 ((hComp e h0).mp he)))
    rcases infinity_complementary_two_poles_leading_shape x y hCX hCY
      (hSqNZ 0 hR₀) (hSqNZ 5 ((hComp 5 (by decide)).mpr rfl))
      (hZero 1 (by decide) (by decide)) (hZero 2 (by decide) (by decide))
      (hZero 3 (by decide) (by decide)) (hZero 4 (by decide) (by decide)) with
      ⟨v, w, hv, hw, hEx, hEy⟩ | ⟨v, w, hv, hw, hEy, hEx⟩
    · exact hElim S rfl v w hv hw (hEx ▸ hX) (hEy ▸ hY)
    · exact hElim S.exchange rfl v w hv hw (hEy ▸ hY) (hEx ▸ hX)

set_option maxHeartbeats 5000000 in
/-- On a transverse Laurent chart with exactly two maximal poles, all signed lengths have nonpositive order. -/
theorem two_maximal_poles_false
    (c : K⸨X⸩) (p j : ℤ) (hp : p < 0) (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K} (hI : I ≠ 0)
    (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (x y : Fin 4 → K) (r : Fin 6 → K)
    (hX : ∀ i, LaurentTermAt (S.x i) p (x i)) (hY : ∀ i, LaurentTermAt (S.y i) p (y i))
    (hR : ∀ i, LaurentTermAt (S.edge i) p (r i))
    (a b : Fin 6) (hab : a ≠ b) (ha : r a ≠ 0)
    (hRests : ∀ e, e ≠ a → (r e ≠ 0 ↔ e = b))
    (hPole : ∃ e, ((S.edge e)⁻¹).order < 0) : False := by
  have hApply (σ : Equiv.Perm (Fin 4)) (l : Fin 6) (hFirst : fourEdgeOrder σ 0 = a)
      (hSecond : fourEdgeOrder σ l = b) (hl : l = 1 ∨ l = 5) : False := by
    let T := S.relabel σ
    let r' := r ∘ fourEdgeOrder σ
    have hSupport (e : Fin 6) (he : e ≠ 0) : r' e ≠ 0 ↔ e = l := by
      have he' : fourEdgeOrder σ e ≠ a := hFirst ▸ (fourEdgeOrder σ).injective.ne he
      change r (fourEdgeOrder σ e) ≠ 0 ↔ _
      rw [hRests _ he', ← hSecond, (fourEdgeOrder σ).injective.eq_iff]
    have hT (e : Fin 6) : LaurentTermAt (T.edge e) p (r' e) := by
      rw [show T.edge e = S.edge (fourEdgeOrder σ e) from S.edge_relabel σ e]
      exact hR _
    have hT₀ : r' 0 ≠ 0 := by change r (fourEdgeOrder σ 0) ≠ 0; rwa [hFirst]
    have hPole' : ∃ e, ((T.edge e)⁻¹).order < 0 := by
      obtain ⟨e, he⟩ := hPole
      let e' := (fourEdgeOrder σ).symm e
      refine ⟨e', ?_⟩
      have he' : T.edge e' = S.edge e := by rw [S.edge_relabel, (fourEdgeOrder σ).apply_symm_apply]
      rw [← he'] at he
      exact he
    exact ordered_two_poles_false (k := k) c p j hp hc hc₀ hI T (x ∘ σ) (y ∘ σ) r'
      (fun i => hX (σ i)) (fun i => hY (σ i)) hT hT₀
      (hl.elim (fun h => Or.inl (h ▸ hSupport)) (fun h => Or.inr (h ▸ hSupport))) hPole'
  by_cases hAdj : (fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
    (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2
  · obtain ⟨σ, ha, hb⟩ := adjacent_four_edges_reindexed a b hab hAdj
    exact hApply σ 1 ha hb (Or.inl rfl)
  · obtain ⟨σ, ha, hb⟩ := complementary_four_edges_reindexed a b hAdj
    exact hApply σ 5 ha hb (Or.inr rfl)

end LaurentCircularNewtonianSystem

end SaariVerification
