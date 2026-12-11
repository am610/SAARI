import SaariVerification.FiniteAttachedTriangleAffineFactors

/-!
The three large affine factors have distinct roots. This prevents
an affine attachment from pairing with one triangle square while the
remaining two triangle squares agree.
-/

namespace SaariVerification

open Polynomial

/-- The triangle's three large factors when its first factor is the
affine coordinate, with constant sum of the first two factors. -/
noncomputable def attachedTriangleLargeFactors {K : Type*} [Field K] (s : K) : Fin 3 → K[X] :=
  ![X, C s - X, C s - 2 * X]

/-- The three roots of the large affine triangle factors. -/
def attachedTriangleRoots {K : Type*} [Field K] (s : K) : Fin 3 → K :=
  ![0, s, s / 2]

private def attachedTriangleSlopes {K : Type*} [Field K] : Fin 3 → K :=
  ![1, -1, -2]

private theorem attached_triangle_large_factorization {K : Type*} [Field K] [CharZero K]
    (s : K) (i : Fin 3) :
    attachedTriangleLargeFactors s i =
      C (attachedTriangleSlopes i) * (X - C (attachedTriangleRoots s i)) := by
  fin_cases i
  · simp [attachedTriangleLargeFactors, attachedTriangleRoots, attachedTriangleSlopes]
  · change C s - X = C (-1 : K) * (X - C s)
    simp only [C_neg, C_1, neg_mul, one_mul, neg_sub]
  · change C s - 2 * X = C (-2 : K) * (X - C (s / 2))
    have hScalar : (-2 : K) * (s / 2) = -s := by ring
    rw [mul_sub, ← C_mul, hScalar]
    simp only [C_neg, map_ofNat]
    ring

private theorem attached_triangle_root_injective {K : Type*} [Field K] [CharZero K]
    (s : K) (hs : s ≠ 0) : Function.Injective (attachedTriangleRoots s) := by
  have hHalf : s / 2 ≠ 0 := div_ne_zero hs (by norm_num)
  have hDistinct : s ≠ s / 2 := by
    intro he
    have h := (eq_div_iff (by norm_num : (2 : K) ≠ 0)).mp he
    exact hs (by linear_combination h)
  intro i j he
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hs he).elim
    | exact (hs he.symm).elim
    | exact (hHalf he).elim
    | exact (hHalf he.symm).elim
    | exact (hDistinct he).elim
    | exact (hDistinct he.symm).elim

private theorem attached_triangle_slope_ne_zero {K : Type*} [Field K] [CharZero K]
    (i : Fin 3) : (attachedTriangleSlopes i : K) ≠ 0 := by
  fin_cases i <;> norm_num [attachedTriangleSlopes]

theorem attached_triangle_large_factor_ne_zero {K : Type*} [Field K] [CharZero K]
    (s : K) (i : Fin 3) : attachedTriangleLargeFactors s i ≠ 0 := by
  rw [attached_triangle_large_factorization]
  exact mul_ne_zero (C_ne_zero.mpr (attached_triangle_slope_ne_zero i)) (X_sub_C_ne_zero _)

theorem attached_triangle_large_factor_degree {K : Type*} [Field K] [CharZero K]
    (s : K) (i : Fin 3) : (attachedTriangleLargeFactors s i).natDegree = 1 := by
  rw [attached_triangle_large_factorization,
    natDegree_mul (C_ne_zero.mpr (attached_triangle_slope_ne_zero i)) (X_sub_C_ne_zero _),
    natDegree_C, natDegree_X_sub_C, zero_add]

theorem attached_triangle_large_factor_eval_ne_zero {K : Type*} [Field K] [CharZero K]
    (s : K) (hs : s ≠ 0) (i j : Fin 3) (hij : i ≠ j) :
    (attachedTriangleLargeFactors s i).eval (attachedTriangleRoots s j) ≠ 0 := by
  rw [attached_triangle_large_factorization, eval_mul, eval_sub, eval_C, eval_X, eval_C]
  exact mul_ne_zero (attached_triangle_slope_ne_zero i)
    (sub_ne_zero.mpr fun he => hij ((attached_triangle_root_injective s hs he).symm))

theorem attached_triangle_large_factor_root {K : Type*} [Field K] [CharZero K]
    (s : K) (i : Fin 3) : (attachedTriangleLargeFactors s i).IsRoot (attachedTriangleRoots s i) := by
  change (attachedTriangleLargeFactors s i).eval (attachedTriangleRoots s i) = 0
  rw [attached_triangle_large_factorization, eval_mul, eval_sub, eval_C, eval_X, eval_C,
    sub_self, mul_zero]

private theorem attached_triangle_large_factor_difference {K : Type*} [Field K]
    (s : K) : attachedTriangleLargeFactors s 2 = attachedTriangleLargeFactors s 1 - attachedTriangleLargeFactors s 0 := by
  change C s - 2 * X = (C s - X) - X
  ring

set_option maxHeartbeats 3800000 in
/-- Equal squares in two opposite reciprocal pairs are impossible in
the strictly delayed affine attached-triangle system. -/
theorem attached_triangle_affine_pairing_false {K : Type*} [Field K] [CharZero K]
    (s : K) (hs : s ≠ 0) (A : Fin 3 → K[X]) (Z : K[X])
    (hAnz : ∀ i, A i ≠ 0) (hADeg : ∀ i, (A i).natDegree ≤ 1) (hZDeg : Z.natDegree ≤ 1)
    (hSmall : A 2 = A 1 - A 0) :
    let L := attachedTriangleLargeFactors s
    let P (i : Fin 3) := L i * A i
    (P 0 = Z ∧ P 1 = P 2) ∨ (P 1 = Z ∧ P 0 = P 2) ∨ (P 2 = Z ∧ P 0 = P 1) → False := by
  intro L P hPair
  have hLne (i : Fin 3) : L i ≠ 0 := attached_triangle_large_factor_ne_zero s i
  have hLdeg (i : Fin 3) : (L i).natDegree = 1 := attached_triangle_large_factor_degree s i
  have hConst (i : Fin 3) (hi : P i = Z) : (A i).natDegree = 0 :=
    factor_remaining_constant_of_affine_product (L i) (A i) Z (hLne i) (hAnz i) (hLdeg i) hZDeg hi
  have hExchange (i j : Fin 3) (hij : i ≠ j) (he : P i = P j) :
      ∃ c : K, c ≠ 0 ∧ A i = C c * L j ∧ A j = C c * L i :=
    affine_equal_products_exchange_factors (L i) (L j) (A i) (A j)
      (attachedTriangleRoots s j) (hLne j) (hAnz i)
      (le_of_eq (hLdeg j)) (hADeg i) (attached_triangle_large_factor_eval_ne_zero s hs i j hij)
      (attached_triangle_large_factor_root s j) he
  have hNonconstant (i : Fin 3) (c : K) (hc : c ≠ 0) (he : A i = C c * L i) :
      (A i).natDegree = 1 := by
    rw [he, natDegree_mul (C_ne_zero.mpr hc) (hLne i), natDegree_C, hLdeg i, zero_add]
  have hLine : L 2 = L 1 - L 0 := attached_triangle_large_factor_difference s
  rcases hPair with ⟨h₀, he⟩ | ⟨h₁, he⟩ | ⟨h₂, he⟩
  · obtain ⟨c, hc, hA₁, hA₂⟩ := hExchange 1 2 (by decide) he
    have hA₀ : A 0 = C (-c) * L 0 := by
      rw [C_neg]
      linear_combination hSmall + hA₁ - hA₂ + C c * hLine
    exact Nat.zero_ne_one ((hConst 0 h₀).symm.trans (hNonconstant 0 (-c) (neg_ne_zero.mpr hc) hA₀))
  · obtain ⟨c, hc, hA₀, hA₂⟩ := hExchange 0 2 (by decide) he
    have hA₁ : A 1 = C c * L 1 := by
      linear_combination -hSmall + hA₀ + hA₂ + C c * hLine
    exact Nat.zero_ne_one ((hConst 1 h₁).symm.trans (hNonconstant 1 c hc hA₁))
  · obtain ⟨c, hc, hA₀, hA₁⟩ := hExchange 0 1 (by decide) he
    have hA₂ : A 2 = C (-c) * L 2 := by
      rw [C_neg]
      linear_combination hSmall - hA₀ + hA₁ + C c * hLine
    exact Nat.zero_ne_one ((hConst 2 h₂).symm.trans (hNonconstant 2 (-c) (neg_ne_zero.mpr hc) hA₂))

set_option maxHeartbeats 4600000 in
/-- If all four affine products share a rational square class, the
attachment is constant and each triangle product is a scalar square
of its own large affine factor. -/
theorem attached_triangle_affine_common_square_shape {K : Type*} [Field K] [CharZero K]
    (s : K) (hs : s ≠ 0) (A : Fin 3 → K[X]) (Z : K[X])
    (hAnz : ∀ i, A i ≠ 0) (hADeg : ∀ i, (A i).natDegree ≤ 1) (hZ : Z ≠ 0)
    (hZDeg : Z.natDegree ≤ 1) :
    let L := attachedTriangleLargeFactors s
    let P (i : Fin 3) := L i * A i
    (∀ i, IsSquare (algebraMap K[X] (RatFunc K) (P i) / algebraMap K[X] (RatFunc K) Z)) →
    Z.natDegree = 0 ∧ ∀ i, ∃ c : K, c ≠ 0 ∧ A i = C c * L i := by
  intro L P hSquare
  let r := attachedTriangleRoots s
  have hLne (i : Fin 3) : L i ≠ 0 := attached_triangle_large_factor_ne_zero s i
  have hLdeg (i : Fin 3) : (L i).natDegree ≤ 1 := (attached_triangle_large_factor_degree s i).le
  have hLR (i : Fin 3) : (L i).IsRoot (r i) := attached_triangle_large_factor_root s i
  have hPne (i : Fin 3) : P i ≠ 0 := mul_ne_zero (hLne i) (hAnz i)
  have hParity (i : Fin 3) (x : K) : (P i).rootMultiplicity x % 2 = Z.rootMultiplicity x % 2 :=
    root_multiplicity_parity_of_rational_square_ratio (P i) Z (hPne i) hZ x (hSquare i)
  have hProportional (i : Fin 3) (hNotRoot : ¬ Z.IsRoot (r i)) :
      ∃ c : K, c ≠ 0 ∧ A i = C c * L i := by
    have hAt := hParity i (r i)
    have hFactor : (P i).rootMultiplicity (r i) = 1 + (A i).rootMultiplicity (r i) := by
      change (L i * A i).rootMultiplicity (r i) = _
      rw [rootMultiplicity_mul (mul_ne_zero (hLne i) (hAnz i)),
        affine_polynomial_root_multiplicity_one (L i) (r i) (hLne i) (hLdeg i) (hLR i)]
    have hARoot : (A i).IsRoot (r i) := by
      by_contra hBad
      rw [hFactor, rootMultiplicity_eq_zero hBad, rootMultiplicity_eq_zero hNotRoot] at hAt
      omega
    exact affine_polynomial_root_proportional (A i) (L i) (r i) (hAnz i) (hLne i)
      (hADeg i) (hLdeg i) hARoot (hLR i)
  have hZConst : Z.natDegree = 0 := by
    by_contra hNotConst
    obtain ⟨a, b, hAff⟩ := exists_eq_X_add_C_of_natDegree_le_one hZDeg
    have ha : a ≠ 0 := by
      intro he
      exact hNotConst (by simp only [hAff, he, C_0, zero_mul, zero_add, natDegree_C])
    let x := -b / a
    have hAX : a * x + b = 0 := by
      dsimp only [x]
      field_simp [ha]
      ring
    have hZFac : Z = C a * (X - C x) := by
      rw [hAff, mul_sub, ← C_mul, show a * x = -b from eq_neg_of_add_eq_zero_left hAX, C_neg,
        sub_neg_eq_add]
    have hZR : Z.IsRoot x := by
      change Z.eval x = 0
      simp only [hZFac, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero]
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, r i ≠ x := by
      by_cases h : r 0 = x
      · exact ⟨1, fun he => by
          have hEq := attached_triangle_root_injective s hs (h.trans he.symm)
          exact (by decide : (0 : Fin 3) ≠ 1) hEq⟩
      · exact ⟨0, h⟩
    have hNotRoot : ¬Z.IsRoot (r i) := by
      change Z.eval (r i) ≠ 0
      rw [hZFac, eval_mul, eval_C, eval_sub, eval_X, eval_C]
      exact mul_ne_zero ha (sub_ne_zero.mpr hi)
    obtain ⟨c, hc, hAeq⟩ := hProportional i hNotRoot
    have hNoL : (L i).eval x ≠ 0 := by
      change (attachedTriangleLargeFactors s i).eval x ≠ 0
      rw [attached_triangle_large_factorization, eval_mul, eval_sub, eval_C, eval_X, eval_C]
      exact mul_ne_zero (attached_triangle_slope_ne_zero i) (sub_ne_zero.mpr hi.symm)
    have hAt := hParity i x
    have hNotRootP : ¬ (P i).IsRoot x := by
      change (L i * A i).eval x ≠ 0
      rw [hAeq, eval_mul, eval_mul, eval_C]
      exact mul_ne_zero hNoL (mul_ne_zero hc hNoL)
    rw [rootMultiplicity_eq_zero hNotRootP,
      affine_polynomial_root_multiplicity_one Z x hZ hZDeg hZR] at hAt
    omega
  refine ⟨hZConst, fun i => hProportional i ?_⟩
  change Z.eval (r i) ≠ 0
  have hEq := eq_C_of_natDegree_eq_zero hZConst
  rw [hEq, eval_C]
  intro he
  exact hZ (by rw [hEq, he, C_0])

end SaariVerification
