import SaariVerification.TrueTripleCoefficientTable

namespace SaariVerification.TrueTripleCoefficientTable

open scoped BigOperators

variable {K : Type*} [Field K]

/-- Agreement of two coefficient streams up to and including one degree. -/
structure AgreeThrough (T U : TrueTripleCoefficientTable K) (n : ℕ) : Prop where
  x : ∀ i j, j ≤ n → T.x i j = U.x i j
  y : ∀ i j, j ≤ n → T.y i j = U.y i j
  p : ∀ j, j ≤ n → T.p j = U.p j
  q : ∀ j, j ≤ n → T.q j = U.q j
  innerCube : ∀ i j, j ≤ n → T.innerCube i j = U.innerCube i j
  outerCube : ∀ i j, j ≤ n → T.outerCube i j = U.outerCube i j

theorem convolution_congr {j : ℕ} {s t s' t' : ℕ → K}
    (hs : ∀ l ≤ j, s l = s' l) (ht : ∀ l ≤ j, t l = t' l) :
    powerSeriesConvolutionCoeff s t j = powerSeriesConvolutionCoeff s' t' j := by
  apply Finset.sum_congr rfl
  intro l hl
  have h := Finset.mem_range.mp hl
  rw [hs l (by omega), ht (j - l) (Nat.sub_le _ _)]

theorem cubeNext_congr {s t b c : ℕ → K} (n : ℕ)
    (hs : ∀ j ≤ n + 1, s j = t j) (hb : ∀ j ≤ n, b j = c j) : cubeNext s b n = cubeNext t c n := by
  unfold cubeNext
  rw [hs 0 (Nat.zero_le _)]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [hs (i + 1) (by omega), hb (n - i) (Nat.sub_le _ _)]

theorem edge_congr {x y : Fin 3 → ℕ → K} {j : ℕ}
    (h : ∀ i, x i j = y i j) (i : Fin 3) : edge x i j = edge y i j := by
  unfold edge
  rw [show (fun l => x l j) = (fun l => y l j) from funext h]

theorem separation_congr {p q : ℕ → K} {x y : Fin 3 → ℕ → K} {j : ℕ}
    (hp : p j = q j) (h : ∀ i, x i (j - 2) = y i (j - 2)) (i : Fin 3) :
    separation p x i j = separation q y i j := by
  simp only [separation, hp, h]

theorem lowerForce_congr {T U : TrueTripleCoefficientTable K} {n : ℕ}
    (h : AgreeThrough T U n) {p q : ℕ → K} {x y x' y' : Fin 3 → ℕ → K}
    (hp : ∀ j ≤ n, p j = q j) (hx : ∀ i j, j ≤ n → x i j = x' i j)
    (hy : ∀ i j, j ≤ n → y i j = y' i j) (i : Fin 3) :
    T.lowerForce p x y n i = U.lowerForce q x' y' n i := by
  unfold lowerForce
  dsimp only
  have hf : innerLowerForce x y T.innerCube n i = innerLowerForce x' y' U.innerCube n i := by
    unfold innerLowerForce
    congr 1
    funext e
    let X := edge x e
    let X' := edge x' e
    let Y := edge y e
    let Y' := edge y' e
    let B := T.innerCube e
    let B' := U.innerCube e
    let S := powerSeriesConvolutionCoeff X Y
    let S' := powerSeriesConvolutionCoeff X' Y'
    have hX (j : ℕ) (hj : j ≤ n) : X j = X' j := edge_congr (fun l => hx l j hj) e
    have hY (j : ℕ) (hj : j ≤ n) : Y j = Y' j := edge_congr (fun l => hy l j hj) e
    have hB : ∀ j ≤ n, B j = B' j := h.innerCube e
    have hS (j : ℕ) (hj : j ≤ n) : S j = S' j :=
      convolution_congr (fun l hl => hX l (hl.trans hj)) (fun l hl => hY l (hl.trans hj))
    have h₁ : (∑ l ∈ Finset.range n, X (l + 1) * B (n - l)) =
        ∑ l ∈ Finset.range n, X' (l + 1) * B' (n - l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have ha := Finset.mem_range.mp hl
      rw [hX _ (by omega), hB _ (Nat.sub_le _ _)]
    have h₂ : (∑ l ∈ Finset.range n, X (l + 1) * Y (n - l)) =
        ∑ l ∈ Finset.range n, X' (l + 1) * Y' (n - l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have ha := Finset.mem_range.mp hl
      rw [hX _ (by omega), hY _ (Nat.sub_le _ _)]
    have h₃ : (∑ l ∈ Finset.range n, (2 * ((n : K) + 1) + ((l : K) + 1)) * S (l + 1) * B (n - l)) =
        ∑ l ∈ Finset.range n, (2 * ((n : K) + 1) + ((l : K) + 1)) * S' (l + 1) * B' (n - l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have ha := Finset.mem_range.mp hl
      rw [hS _ (by omega), hB _ (Nat.sub_le _ _)]
    dsimp only at ⊢
    dsimp only [X, X', Y, Y', S, S', B, B'] at hX hB hS h₁ h₂ h₃
    rw [h₁, h₂, h₃, hX 0 (Nat.zero_le _), hB 0 (Nat.zero_le _), hS 0 (Nat.zero_le _)]
  rw [hf]
  have hG (e : Fin 3) : T.outerForce (separation p x) e (n + 1 - 4) =
      U.outerForce (separation q x') e (n + 1 - 4) := by
    apply convolution_congr
    · intro j hj
      have hj' : j ≤ n := by omega
      exact separation_congr (hp j hj') (fun l => hx l _ ((Nat.sub_le _ _).trans hj')) e
    · intro j hj
      exact h.outerCube e j (by omega)
  simp only [outerMeanForce, hG]

theorem outerMeanForce_congr {T U : TrueTripleCoefficientTable K} {n : ℕ}
    (h : AgreeThrough T U n) {p q : ℕ → K} {x y : Fin 3 → ℕ → K}
    (hp : ∀ j ≤ n, p j = q j) (hx : ∀ i j, j ≤ n → x i j = y i j) :
    T.outerMeanForce (separation p x) (n + 1 - 6) = U.outerMeanForce (separation q y) (n + 1 - 6) := by
  unfold outerMeanForce
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply convolution_congr
  · intro j hj
    have hj' : j ≤ n := by omega
    exact separation_congr (hp j hj') (fun l => hx l _ ((Nat.sub_le _ _).trans hj')) i
  · intro j hj
    exact h.outerCube i j (by omega)

set_option maxHeartbeats 12000000 in
/-- The leading and resonant coefficients uniquely determine a table
satisfying the Newtonian recurrence. -/
theorem recurrence_unique [CharZero K] (T U : TrueTripleCoefficientTable K)
    (hT : T.SatisfiesRecurrence) (hU : U.SatisfiesRecurrence) (hZero : AgreeThrough T U 0)
    (h₂ : ∀ i, T.x i 2 = U.x i 2 ∧ T.y i 2 = U.y i 2)
    (h₃ : T.p 3 = U.p 3 ∧ T.q 3 = U.q 3) (n : ℕ) : AgreeThrough T U n := by
  induction n with
  | zero => exact hZero
  | succ n h =>
    have hXY (i : Fin 3) : T.x i (n + 1) = U.x i (n + 1) ∧ T.y i (n + 1) = U.y i (n + 1) := by
      by_cases he : n + 1 = 2
      · rw [he]; exact h₂ i
      obtain ⟨hTx, hTy⟩ := hT.innerPosition n he i
      obtain ⟨hUx, hUy⟩ := hU.innerPosition n he i
      have hF := lowerForce_congr h h.p h.x h.y i
      have hG := lowerForce_congr h h.q h.y h.x i
      rw [hF, hG, ← hUx] at hTx
      rw [hF, hG, ← hUy] at hTy
      constructor
      · linear_combination hTx + hTy
      · linear_combination hTx - hTy
    have hPQ : T.p (n + 1) = U.p (n + 1) ∧ T.q (n + 1) = U.q (n + 1) := by
      by_cases he : n + 1 = 3
      · rw [he]; exact h₃
      obtain ⟨htp, htq⟩ := hT.outerPosition n he
      obtain ⟨hup, huq⟩ := hU.outerPosition n he
      rw [outerMeanForce_congr h h.p h.x, ← hup] at htp
      rw [outerMeanForce_congr h h.q h.y, ← huq] at htq
      exact ⟨htp, htq⟩
    have extend {f g : ℕ → K} (hl : ∀ j ≤ n, f j = g j) (hn : f (n + 1) = g (n + 1)) :
        ∀ j ≤ n + 1, f j = g j := by
      intro j hj
      obtain hlt | he := Nat.lt_or_eq_of_le hj
      · exact hl j (by omega)
      · rwa [he]
    have hx (i : Fin 3) := extend (h.x i) (hXY i).1
    have hy (i : Fin 3) := extend (h.y i) (hXY i).2
    have hp := extend h.p hPQ.1
    have hq := extend h.q hPQ.2
    refine ⟨hx, hy, hp, hq, fun i => extend (h.innerCube i) ?_, fun i => extend (h.outerCube i) ?_⟩
    · rw [hT.innerInverse, hU.innerInverse]
      apply cubeNext_congr n _ (h.innerCube i)
      intro j hj
      exact convolution_congr (fun l hl => edge_congr (fun e => hx e l (hl.trans hj)) i)
        (fun l hl => edge_congr (fun e => hy e l (hl.trans hj)) i)
    · rw [hT.outerInverse, hU.outerInverse]
      apply cubeNext_congr n _ (h.outerCube i)
      intro j hj
      exact convolution_congr (fun l hl => separation_congr (hp l (hl.trans hj))
        (fun e => hx e _ ((Nat.sub_le _ _).trans (hl.trans hj))) i)
        (fun l hl => separation_congr (hq l (hl.trans hj))
          (fun e => hy e _ ((Nat.sub_le _ _).trans (hl.trans hj))) i)

end SaariVerification.TrueTripleCoefficientTable
