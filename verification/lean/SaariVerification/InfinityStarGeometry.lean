import SaariVerification.FiniteBoundaryGraph
import SaariVerification.FourEdgeLabeling
import SaariVerification.InfinityStarCircularColumns

namespace SaariVerification

open scoped BigOperators

/-- A star with three edges can be labeled so that bodies 1, 2 and 3
are its leaves and the outer edges occur first in `fourPairs`. -/
theorem star_four_edges_reindexed (S : Finset (Fin 6)) (hSize : S.card = 3) (c : Fin 4)
    (hStar : ∀ e ∈ S, (fourPairs e).1 = c ∨ (fourPairs e).2 = c) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = c ∧
      ∀ e, fourEdgeOrder σ e ∈ S ↔ e ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  let σ := Equiv.swap (0 : Fin 4) c
  let τ := fourEdgeOrder σ
  let T : Finset (Fin 6) := {0, 1, 2}
  have hσ : σ 0 = c := Equiv.swap_apply_left _ _
  have hIncident : ∀ e : Fin 6, ((fourPairs e).1 = 0 ∨ (fourPairs e).2 = 0) ↔ e ∈ T := by
    change ∀ e : Fin 6, ((fourPairs e).1 = 0 ∨ (fourPairs e).2 = 0) ↔ e ∈ ({0, 1, 2} : Finset (Fin 6))
    decide
  have hSubset : S ⊆ T.map τ.toEmbedding := by
    intro a ha
    let e := τ.symm a
    have he : τ e = a := τ.apply_symm_apply _
    have h := hStar (τ e) (he.symm ▸ ha)
    have hEnds : (fourPairs e).1 = 0 ∨ (fourPairs e).2 = 0 := by
      rcases fourPairs_fourEdgeOrder σ e with hOrder | hOrder
      · rw [show fourPairs (τ e) = _ from hOrder, ← hσ] at h
        exact h.imp (fun he => σ.injective he) (fun he => σ.injective he)
      · rw [show fourPairs (τ e) = _ from hOrder, ← hσ] at h
        exact (h.imp (fun he => σ.injective he) (fun he => σ.injective he)).symm
    exact Finset.mem_map.mpr ⟨e, (hIncident e).mp hEnds, he⟩
  have hEq := Finset.eq_of_subset_of_card_le hSubset (by rw [Finset.card_map, hSize]; decide)
  refine ⟨σ, hσ, fun e => ?_⟩
  change τ e ∈ S ↔ e ∈ T
  rw [hEq]
  exact Finset.mem_map' τ.toEmbedding

set_option maxHeartbeats 2100000 in
/-- On a star with varying normalized signed distances, the large
circular coordinates are pairwise distinct. An equality and centering
would leave the three pole squares in the fixed ratio `1, 1, -2`. -/
theorem infinity_star_large_column_injective {k F : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F]
    (x u : Fin 3 → F) (scale : F) (hCenter : (∑ i, x i) = 0)
    (hSquare : ∀ i, u i ^ 2 = scale * x i) (pivot : Fin 3) (hPivot : u pivot = 1)
    (hVar : ∃ i, u i ∉ (algebraMap k F).range) : Function.Injective x := by
  let f := algebraMap k F
  letI : CharZero F := Algebra.charZero_of_charZero k F
  intro a b hab
  by_contra hne
  have hThird : ∀ a b : Fin 3, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c, hca, hcb⟩ := hThird a b hne
  have hCover : ∀ a b c i : Fin 3, a ≠ b → c ≠ a → c ≠ b → i = a ∨ i = b ∨ i = c := by decide
  have hUniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
    ext i
    simpa only [Finset.mem_univ, iff_true, Finset.mem_insert, Finset.mem_singleton] using hCover a b c i hne hca hcb
  have hSum : x a + x b + x c = 0 := by
    have h := hCenter
    rw [← hUniv, Finset.sum_insert (by simp [hne, hca.symm]),
      Finset.sum_insert (by simpa only [Finset.mem_singleton] using hcb.symm), Finset.sum_singleton] at h
    simpa only [add_assoc] using h
  have hC : x c = f (-2) * x a := by
    rw [map_neg, map_ofNat]
    linear_combination hSum + hab
  have hMultiple (i : Fin 3) : ∃ d : k, d ≠ 0 ∧ x i = f d * x a := by
    rcases hCover a b c i hne hca hcb with rfl | rfl | rfl
    · exact ⟨1, one_ne_zero, by rw [map_one, one_mul]⟩
    · exact ⟨1, one_ne_zero, by rw [map_one, one_mul, hab]⟩
    · exact ⟨-2, by norm_num, hC⟩
  obtain ⟨d, hd, hD⟩ := hMultiple pivot
  have hNorm : scale * x a = f d⁻¹ := by
    have he := hSquare pivot
    rw [hPivot, one_pow, hD, ← mul_left_comm (f d) scale (x a)] at he
    have hdF : f d ≠ 0 := (map_ne_zero f).mpr hd
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using he.symm)
  obtain ⟨i, hi⟩ := hVar
  apply hi
  apply in_groundField_of_square_in_groundField
  obtain ⟨e, _, hE⟩ := hMultiple i
  exact ⟨e * d⁻¹, by rw [map_mul, hSquare, hE, mul_left_comm, hNorm]⟩

set_option maxHeartbeats 4000000 in
/-- For a labeled star in a projective chart with a curve image, one
circular column is constant on the inner triangle and the other
has three distinct nonzero entries there. -/
theorem infinity_star_normalized_columns {k F : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F]
    (x y : Fin 4 → F) (u : Fin 6 → F) (scale : F) (hScale : scale ≠ 0)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0) (hI : (∑ i, x i * y i) = 0)
    (hSquare : ∀ e, let i := (fourPairs e).1; let j := (fourPairs e).2
      u e ^ 2 = scale * ((x i - x j) * (y i - y j)))
    (hOuter : ∀ e : Fin 6, e.val < 3 → u e ≠ 0)
    (hInner : ∀ e : Fin 6, 3 ≤ e.val → u e = 0)
    (pivot : Fin 3) (hPivot : u (pivot.castLE (by decide : 3 ≤ 6)) = 1)
    (hVar : ∃ e, u e ∉ (algebraMap k F).range) :
    let Star (a b : Fin 4 → F) :=
      ∃ w : F, w ≠ 0 ∧ a 0 = 0 ∧ b 0 = -3 * w ∧
        (∀ i : Fin 3, b i.succ = w ∧ a i.succ ≠ 0) ∧ Function.Injective (a ∘ Fin.succ)
    Star x y ∨ Star y x := by
  intro Star
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let l (i : Fin 3) := u (i.castLE (by decide : 3 ≤ 6))
  have hCross (i : Fin 3) : fourPairs (i.castLE (by decide : 3 ≤ 6)) = (0, i.succ) := by
    fin_cases i <;> rfl
  have hOuterSq (i : Fin 3) : l i ^ 2 = scale * ((x 0 - x i.succ) * (y 0 - y i.succ)) := by
    have h := hSquare (i.castLE (by decide : 3 ≤ 6))
    dsimp only at h
    rw [hCross] at h
    exact h
  have hOut (i : Fin 3) : (x 0 - x i.succ) * (y 0 - y i.succ) ≠ 0 := by
    apply right_ne_zero_of_mul
    rw [← hOuterSq]
    exact pow_ne_zero 2 (hOuter _ i.isLt)
  have hInnerSq (i j : Fin 3) : (x i.succ - x j.succ) * (y i.succ - y j.succ) = 0 := by
    by_cases h : i = j
    · rw [h, sub_self, zero_mul]
    have hEdge : ∀ i j : Fin 3, i ≠ j → ∃ e : Fin 6, 3 ≤ e.val ∧
        (fourPairs e = (i.succ, j.succ) ∨ fourPairs e = (j.succ, i.succ)) := by decide
    obtain ⟨e, he, hPair⟩ := hEdge i j h
    have hEq := hSquare e
    dsimp only at hEq
    rw [hInner e he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hEq
    have hz := (mul_eq_zero.mp hEq.symm).resolve_left hScale
    rcases hPair with hPair | hPair
    · simpa only [hPair] using hz
    · rw [hPair] at hz
      linear_combination hz
  have hMove : ∃ i, l i ∉ (algebraMap k F).range := by
    obtain ⟨e, he⟩ := hVar
    have he' : e.val < 3 := by
      by_contra! h
      exact he ⟨0, (map_zero _).trans (hInner e h).symm⟩
    exact ⟨⟨e.val, he'⟩, he⟩
  have hOrient (a b : Fin 4 → F) (ha : (∑ i, a i) = 0)
      (haSq : ∀ i : Fin 3, l i ^ 2 = scale * ((a 0 - a i.succ) * (b 0 - b i.succ)))
      (h : ∃ w : F, w ≠ 0 ∧ a 0 = 0 ∧ b 0 = -3 * w ∧
        (∀ i : Fin 3, b i.succ = w ∧ a i.succ ≠ 0)) : Star a b := by
    obtain ⟨w, hw, h₀, h₁, hLeaves⟩ := h
    refine ⟨w, hw, h₀, h₁, hLeaves, ?_⟩
    apply infinity_star_large_column_injective (k := k) (a ∘ Fin.succ) l (scale * (4 * w)) _ _ pivot hPivot hMove
    · rw [Fin.sum_univ_succ, h₀, zero_add] at ha
      exact ha
    · intro i
      change l i ^ 2 = scale * (4 * w) * a i.succ
      rw [haSq, h₀, h₁, (hLeaves i).1]
      ring
  rcases infinity_star_leading_circular_columns x y hx hy hI hOut hInnerSq with h | h
  · exact Or.inl (hOrient x y hx hOuterSq h)
  · exact Or.inr (hOrient y x hy (fun i => by simpa only [mul_comm (y 0 - y i.succ)] using hOuterSq i) h)

end SaariVerification
