import SaariVerification.FiniteTrueTripleLeadingBalance
import SaariVerification.InfinityLaurentNewtonForce
import SaariVerification.FiniteTransverseTriangleExactResonance

namespace SaariVerification

open scoped BigOperators LaurentSeries

noncomputable def relative_triangle_force_weight {K : Type*} [Field K]
    (i j : Fin 3) : K := if i = j then -2 else 1

private theorem relative_triangle_force_weight_ne_zero {K : Type*} [Field K] [CharZero K]
    (i j : Fin 3) : (relative_triangle_force_weight i j : K) ≠ 0 := by
  by_cases h : i = j <;> simp [relative_triangle_force_weight, h]

/-- The cyclic triangle force is the sum of the three weighted edge
terms, with coefficient minus two on the body's own relative edge. -/
theorem triangleCyclicWeightedForce_eq_relative_sum {K : Type*} [Field K]
    (w x : Fin 3 → K⸨X⸩) (i : Fin 3) :
    triangleCyclicWeightedForce w x i =
      ∑ j, HahnSeries.C (relative_triangle_force_weight i j : K) * (x j * w j) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i
  rw [Fin.sum_univ_three]
  rcases hi with rfl | rfl | rfl
  · change -(w 0 * x 0 + w 0 * x 0) + w 1 * x 1 + w 2 * x 2 = _
    simp (disch := decide) only [relative_triangle_force_weight, if_pos, if_neg,
      map_neg, map_ofNat, map_one, one_mul]
    ring
  · change -(w 1 * x 1 + w 1 * x 1) + w 2 * x 2 + w 0 * x 0 = _
    simp (disch := decide) only [relative_triangle_force_weight, if_pos, if_neg,
      map_neg, map_ofNat, map_one, one_mul]
    ring
  · change -(w 2 * x 2 + w 2 * x 2) + w 0 * x 0 + w 1 * x 1 = _
    simp (disch := decide) only [relative_triangle_force_weight, if_pos, if_neg,
      map_neg, map_ofNat, map_one, one_mul]
    ring

set_option maxHeartbeats 3400000 in
private theorem true_triple_dominant_force_term
    {K : Type*} [Field K] [CharZero K]
    (p s : Fin 3 → ℤ) (P R F E : Fin 3 → K⸨X⸩) (v β : Fin 3 → K)
    (hP : ∀ i, LaurentTermAt (P i) (p i) (v i))
    (hR : ∀ i, LaurentTermAt (R i) (s i) (β i))
    (hβ : ∀ i, β i ≠ 0)
    (hE : ∀ i, LaurentTermAt (E i) 0 ((E i).coeff 0))
    (hForce : ∀ i, F i =
      (∑ j, HahnSeries.C (relative_triangle_force_weight i j : K) * (P j * (R j)⁻¹ ^ 3)) + E i)
    (d : Fin 3) (hNeg : p d - 3 * s d < 0)
    (hStrict : ∀ j, j ≠ d → p d - 3 * s d < p j - 3 * s j) (i : Fin 3) :
    LaurentTermAt (F i) (p d - 3 * s d) (relative_triangle_force_weight i d * (v d * (β d)⁻¹ ^ 3)) := by
  classical
  have hTerm (j : Fin 3) : LaurentTermAt
      (HahnSeries.C (relative_triangle_force_weight i j : K) * (P j * (R j)⁻¹ ^ 3))
      (p j - 3 * s j) (relative_triangle_force_weight i j * (v j * (β j)⁻¹ ^ 3)) := by
    have h := (LaurentTermAt.const (relative_triangle_force_weight i j : K)).mul
      ((hP j).mul ((hR j).inv (hβ j)).cube)
    rw [zero_add, show p j + 3 * -s j = p j - 3 * s j by omega] at h
    exact h
  let f (j : Fin 3) := if j = d then relative_triangle_force_weight i d * (v d * (β d)⁻¹ ^ 3) else 0
  have hAt (j : Fin 3) : LaurentTermAt
      (HahnSeries.C (relative_triangle_force_weight i j : K) * (P j * (R j)⁻¹ ^ 3))
      (p d - 3 * s d) (f j) := by
    by_cases hj : j = d
    · subst j
      simpa only [f, if_pos rfl] using hTerm d
    · simpa only [f, if_neg hj] using (hTerm j).earlier (hStrict j hj)
  have h := (LaurentTermAt.finset_sum Finset.univ (fun j _ => hAt j)).add ((hE i).earlier hNeg)
  rw [← hForce i, add_zero] at h
  have hf : (∑ j, f j) = relative_triangle_force_weight i d * (v d * (β d)⁻¹ ^ 3) := by
    simp [f]
  rwa [hf] at h

set_option maxHeartbeats 6700000 in
/-- A true triple cannot have two equal largest length orders and a
third strictly smaller order. The input formulas are the cyclic
relative Newton equations with regular exterior terms. -/
theorem true_triple_two_maximal_orders_false
    {K : Type*} [Field K] [CharZero K] (N : ℤ) (hN : 0 < N)
    (a : K) (ha : a ≠ 0)
    (p q s : Fin 3 → ℤ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hOrders : ∀ i, p i + q i = 2 * s i) (hMax : s 0 = s 1) (hLess : s 2 < s 0)
    (X Y R F G E H : Fin 3 → K⸨X⸩) (x y β : Fin 3 → K)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (hX : ∀ i, LaurentTermAt (X i) (p i) (x i)) (hY : ∀ i, LaurentTermAt (Y i) (q i) (y i))
    (hR : ∀ i, LaurentTermAt (R i) (s i) (β i))
    (hSX : ∑ i, X i = 0) (hSY : ∑ i, Y i = 0)
    (hdX : ∀ i, LaurentTermAt (F i) (p i - 2 * N) ((a ^ 2 * (p i : K) * ((p i : K) - (N : K))) * x i))
    (hdY : ∀ i, LaurentTermAt (G i) (q i - 2 * N) ((a ^ 2 * (q i : K) * ((q i : K) - (N : K))) * y i))
    (hE : ∀ i, LaurentTermAt (E i) 0 ((E i).coeff 0))
    (hH : ∀ i, LaurentTermAt (H i) 0 ((H i).coeff 0))
    (hFX : ∀ i, F i =
      (∑ j, HahnSeries.C (relative_triangle_force_weight i j : K) * (X j * (R j)⁻¹ ^ 3)) + E i)
    (hFY : ∀ i, G i =
      (∑ j, HahnSeries.C (relative_triangle_force_weight i j : K) * (Y j * (R j)⁻¹ ^ 3)) + H i) : False := by
  have hMinP (i : Fin 3) := triangle_circular_orders_no_unique_minimum X p x hx hX hSX i
  have hMinQ (i : Fin 3) := triangle_circular_orders_no_unique_minimum Y q y hy hY hSY i
  have hPair := true_triple_two_maximal_orders_opposite p q hMinP hMinQ
    (show p 0 + q 0 = p 1 + q 1 by rw [hOrders, hOrders, hMax])
    (show p 2 + q 2 < p 0 + q 0 by rw [hOrders, hOrders]; omega)
  have hContr (i j : Fin 3)
      (hP : p i < p j) (hQ : q j < q i)
      (hPStrict : ∀ k, k ≠ i → p i - 3 * s i < p k - 3 * s k)
      (hQStrict : ∀ k, k ≠ j → q j - 3 * s j < q k - 3 * s k) : False := by
    have hsP := hOrders i
    have hsQ := hOrders j
    have hu (k l : Fin 3) :
        relative_triangle_force_weight k l * (x l * (β l)⁻¹ ^ 3) ≠ 0 :=
      mul_ne_zero (relative_triangle_force_weight_ne_zero k l) (mul_ne_zero (hx l)
        (pow_ne_zero 3 (inv_ne_zero (hβ l))))
    have hv (k l : Fin 3) :
        relative_triangle_force_weight k l * (y l * (β l)⁻¹ ^ 3) ≠ 0 :=
      mul_ne_zero (relative_triangle_force_weight_ne_zero k l) (mul_ne_zero (hy l)
        (pow_ne_zero 3 (inv_ne_zero (hβ l))))
    have hD₀ := true_triple_dominant_force_term p s X R F E x β hX hR hβ hE hFX i
      (by have := hq i; have := hp i; omega) hPStrict
    have hD₁ := true_triple_dominant_force_term q s Y R G H y β hY hR hβ hH hFY j
      (by have := hp j; have := hq j; omega) hQStrict
    have hpN := true_triple_shared_acceleration_order_resonance N (p i) (p j) (p i - 3 * s i)
      (hp i) hP a (x i) (x j) _ _ ha (hx i) (hu i i) (hu j i) (F i) (F j)
      (hdX i) (hdX j) (hD₀ i) (hD₀ j)
    have hqN := true_triple_shared_acceleration_order_resonance N (q j) (q i) (q j - 3 * s j)
      (hq j) hQ a (y j) (y i) _ _ ha (hy j) (hv j j) (hv i j) (G j) (G i)
      (hdY j) (hdY i) (hD₁ j) (hD₁ i)
    have hBound := (hdX i).index_le_of (hD₀ i) (hu i i)
    omega
  rcases hPair with ⟨hP, hQ, hp₂, hq₂⟩ | ⟨hP, hQ, hp₂, hq₂⟩
  · apply hContr 0 1 hP hQ
    · intro k hk
      fin_cases k
      · exact (hk rfl).elim
      · change p 0 - 3 * s 0 < p 1 - 3 * s 1
        omega
      · change p 0 - 3 * s 0 < p 2 - 3 * s 2
        omega
    · intro k hk
      fin_cases k
      · change q 1 - 3 * s 1 < q 0 - 3 * s 0
        omega
      · exact (hk rfl).elim
      · change q 1 - 3 * s 1 < q 2 - 3 * s 2
        omega
  · apply hContr 1 0 hP hQ
    · intro k hk
      fin_cases k
      · change p 1 - 3 * s 1 < p 0 - 3 * s 0
        omega
      · exact (hk rfl).elim
      · change p 1 - 3 * s 1 < p 2 - 3 * s 2
        omega
    · intro k hk
      fin_cases k
      · exact (hk rfl).elim
      · change q 0 - 3 * s 0 < q 1 - 3 * s 1
        omega
      · change q 0 - 3 * s 0 < q 2 - 3 * s 2
        omega

set_option maxHeartbeats 6200000 in
/-- Regular total reciprocal potential and the cyclic Newton
equations make all three true-triple length orders equal. -/
theorem true_triple_common_length_order_of_relative_forces
    {K : Type*} [Field K] [CharZero K] (N : ℤ) (hN : 0 < N)
    (a : K) (ha : a ≠ 0)
    (p q s : Fin 3 → ℤ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hOrders : ∀ i, p i + q i = 2 * s i)
    (X Y R F G E H : Fin 3 → K⸨X⸩) (x y β : Fin 3 → K)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (hX : ∀ i, LaurentTermAt (X i) (p i) (x i)) (hY : ∀ i, LaurentTermAt (Y i) (q i) (y i))
    (hR : ∀ i, LaurentTermAt (R i) (s i) (β i))
    (hSX : ∑ i, X i = 0) (hSY : ∑ i, Y i = 0)
    (hPotential : LaurentTermAt (∑ i, (R i)⁻¹) 0 ((∑ i, (R i)⁻¹).coeff 0))
    (hdX : ∀ i, LaurentTermAt (F i) (p i - 2 * N) ((a ^ 2 * (p i : K) * ((p i : K) - (N : K))) * x i))
    (hdY : ∀ i, LaurentTermAt (G i) (q i - 2 * N) ((a ^ 2 * (q i : K) * ((q i : K) - (N : K))) * y i))
    (hE : ∀ i, LaurentTermAt (E i) 0 ((E i).coeff 0))
    (hH : ∀ i, LaurentTermAt (H i) 0 ((H i).coeff 0))
    (hFX : ∀ i, F i =
      (∑ j, HahnSeries.C (relative_triangle_force_weight i j : K) * (X j * (R j)⁻¹ ^ 3)) + E i)
    (hFY : ∀ i, G i =
      (∑ j, HahnSeries.C (relative_triangle_force_weight i j : K) * (Y j * (R j)⁻¹ ^ 3)) + H i) :
    ∀ i, s i = s 0 := by
  classical
  have hMax (i : Fin 3) : ¬ (∀ j, j ≠ i → s j < s i) := by
    intro hi
    have hs : 0 < s i := by have := hp i; have := hq i; have := hOrders i; omega
    have h := (hPotential.earlier (neg_lt_zero.mpr hs)).coeff
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => (((hR j).inv (hβ j)).earlier (neg_lt_neg (hi j hj))).coeff),
      ((hR i).inv (hβ i)).coeff] at h
    exact inv_ne_zero (hβ i) h
  have h₀ : ¬ (s 1 < s 0 ∧ s 2 < s 0) := by
    rintro ⟨h1, h2⟩
    apply hMax 0
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact h1
    · exact h2
  have h₁ : ¬ (s 0 < s 1 ∧ s 2 < s 1) := by
    rintro ⟨h0, h2⟩
    apply hMax 1
    intro j hj
    fin_cases j
    · exact h0
    · exact (hj rfl).elim
    · exact h2
  have h₂ : ¬ (s 0 < s 2 ∧ s 1 < s 2) := by
    rintro ⟨h0, h1⟩
    apply hMax 2
    intro j hj
    fin_cases j
    · exact h0
    · exact h1
    · exact (hj rfl).elim
  have hBad (σ : Equiv.Perm (Fin 3)) (hEq : s (σ 0) = s (σ 1))
      (hLt : s (σ 2) < s (σ 0)) : False := by
    have hRelabel {V D Q : Fin 3 → K⸨X⸩}
        (h : ∀ i, D i =
          (∑ j, HahnSeries.C (relative_triangle_force_weight i j : K) * (V j * (R j)⁻¹ ^ 3)) + Q i)
        (i : Fin 3) : D (σ i) = (∑ j, HahnSeries.C (relative_triangle_force_weight i j : K) *
          (V (σ j) * (R (σ j))⁻¹ ^ 3)) + Q (σ i) := by
      rw [h]
      congr 1
      rw [← Equiv.sum_comp σ]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Function.comp_apply, relative_triangle_force_weight, σ.injective.eq_iff]
    exact true_triple_two_maximal_orders_false N hN a ha (p ∘ σ) (q ∘ σ) (s ∘ σ)
      (fun i => hp _) (fun i => hq _) (fun i => hOrders _) hEq hLt
      (X ∘ σ) (Y ∘ σ) (R ∘ σ) (F ∘ σ) (G ∘ σ) (E ∘ σ) (H ∘ σ)
      (x ∘ σ) (y ∘ σ) (β ∘ σ) (fun i => hx _) (fun i => hy _) (fun i => hβ _)
      (fun i => hX _) (fun i => hY _) (fun i => hR _) ((Equiv.sum_comp σ X).trans hSX)
      ((Equiv.sum_comp σ Y).trans hSY) (fun i => hdX _) (fun i => hdY _) (fun i => hE _)
      (fun i => hH _) (hRelabel hFX) (hRelabel hFY)
  have hAll : s 1 = s 0 ∧ s 2 = s 0 := by
    rcases (show (s 1 = s 0 ∧ s 2 = s 0) ∨ (s 0 = s 1 ∧ s 2 < s 0) ∨
        (s 0 = s 2 ∧ s 1 < s 0) ∨ (s 1 = s 2 ∧ s 0 < s 1) by omega) with h | h | h | h
    · exact h
    · exact (hBad (Equiv.refl _) h.1 h.2).elim
    · exact (hBad (Equiv.swap 1 2) h.1 h.2).elim
    · exact (hBad (Equiv.addRight 1) h.1 h.2).elim
  intro i
  fin_cases i
  · rfl
  · exact hAll.1
  · exact hAll.2

end SaariVerification
