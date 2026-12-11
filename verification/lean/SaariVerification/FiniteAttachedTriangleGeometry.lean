import SaariVerification.FiniteBoundaryLabeling
import SaariVerification.FiniteTriangleCenteredInvariants

/-!
For the attached-triangle graph the triangle uses bodies 1, 2, 3
and the attached edge joins bodies 0 and 1.
-/

namespace SaariVerification

open scoped BigOperators

/-- The six signed lengths split into the three triangle lengths,
the attached length, and the two exterior unit lengths. -/
theorem attached_triangle_reindexed_data {F : Type*} [Field F] [DecidableEq F]
    (order : Equiv.Perm (Fin 4)) (X Y : Fin 4 → F) (r : Fin 6 → F)
    (hSq : ∀ e, r e ^ 2 =
      (X (fourPairs e).1 - X (fourPairs e).2) * (Y (fourPairs e).1 - Y (fourPairs e).2))
    (hX : EdgeMask.ofCoordinates (X (order 0)) (X (order 1)) (X (order 2)) (X (order 3)) =
      ⟨true, false, false, false, false, false⟩)
    (hY : EdgeMask.ofCoordinates (Y (order 0)) (Y (order 1)) (Y (order 2)) (Y (order 3)) =
      ⟨false, false, false, true, true, true⟩) :
    X (order 0) = X (order 1) ∧ Y (order 1) = Y (order 2) ∧ Y (order 1) = Y (order 3) ∧
    X (order 1) ≠ X (order 2) ∧ X (order 1) ≠ X (order 3) ∧ X (order 2) ≠ X (order 3) ∧
    Y (order 0) ≠ Y (order 1) ∧
    (∀ a : Fin 4, r (fourEdgeOrder order (![3, 4, 5, 0] a)) = 0) ∧
    (∀ a : Fin 2, r (fourEdgeOrder order (![1, 2] a)) ≠ 0) := by
  have x₀₁ : X (order 0) = X (order 1) := of_decide_eq_true (congrArg EdgeMask.e12 hX)
  have x₁₂ : X (order 1) ≠ X (order 2) := of_decide_eq_false (congrArg EdgeMask.e23 hX)
  have x₁₃ : X (order 1) ≠ X (order 3) := of_decide_eq_false (congrArg EdgeMask.e24 hX)
  have x₂₃ : X (order 2) ≠ X (order 3) := of_decide_eq_false (congrArg EdgeMask.e34 hX)
  have y₀₁ : Y (order 0) ≠ Y (order 1) := of_decide_eq_false (congrArg EdgeMask.e12 hY)
  have y₁₂ : Y (order 1) = Y (order 2) := of_decide_eq_true (congrArg EdgeMask.e23 hY)
  have y₁₃ : Y (order 1) = Y (order 3) := of_decide_eq_true (congrArg EdgeMask.e24 hY)
  have h (a : Fin 6) := circular_length_equations_reindexed order X Y r hSq a
  refine ⟨x₀₁, y₁₂, y₁₃, x₁₂, x₁₃, x₂₃, y₀₁, ?_, ?_⟩
  · intro a
    apply (pow_eq_zero_iff (n := 2) (by decide)).mp
    fin_cases a
    · exact (h 3).trans (by rw [show (fourPairs 3).1 = 1 from rfl,
        show (fourPairs 3).2 = 2 from rfl, y₁₂, sub_self, mul_zero])
    · exact (h 4).trans (by rw [show (fourPairs 4).1 = 1 from rfl,
        show (fourPairs 4).2 = 3 from rfl, y₁₃, sub_self, mul_zero])
    · exact (h 5).trans (by rw [show (fourPairs 5).1 = 2 from rfl,
        show (fourPairs 5).2 = 3 from rfl, ← y₁₂, y₁₃, sub_self, mul_zero])
    · exact (h 0).trans (by rw [show (fourPairs 0).1 = 0 from rfl,
        show (fourPairs 0).2 = 1 from rfl, x₀₁, sub_self, zero_mul])
  · intro a
    apply (pow_ne_zero_iff (n := 2) (by decide)).mp
    fin_cases a
    · change r (fourEdgeOrder order 1) ^ 2 ≠ 0
      rw [h 1]
      exact mul_ne_zero (sub_ne_zero.mpr (x₀₁.trans_ne x₁₂))
        (sub_ne_zero.mpr (y₁₂ ▸ y₀₁))
    · change r (fourEdgeOrder order 2) ^ 2 ≠ 0
      rw [h 2]
      exact mul_ne_zero (sub_ne_zero.mpr (x₀₁.trans_ne x₁₃))
        (sub_ne_zero.mpr (y₁₃ ▸ y₀₁))

/-- The limiting inertia is proportional to the product of the
attached separation with the sum of the two large triangle differences. -/
theorem attached_triangle_inertia_and_exterior_squares {F : Type*} [Field F] [CharZero F]
    (X Y : Fin 4 → F) (hX : ∑ i, X i = 0)
    (hX₀ : X 0 = X 1) (hY₂ : Y 1 = Y 2) (hY₃ : Y 1 = Y 3) :
    let p := X 2 - X 1
    let q := X 3 - X 1
    let w := Y 0 - Y 1
    w * (p + q) = -4 * (∑ i, X i * Y i) ∧
    (X 0 - X 2) * (Y 0 - Y 2) = -p * w ∧
    (X 0 - X 3) * (Y 0 - Y 3) = -q * w := by
  intro p q w
  have hCenter : X 1 + X 1 + X 2 + X 3 = 0 := by simpa only [Fin.sum_univ_four, hX₀] using hX
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    dsimp only [w, p, q]
    rw [hX₀, ← hY₂, ← hY₃]
    linear_combination (Y 0 + 3 * Y 1) * hCenter
  · dsimp only [p, w]
    rw [hX₀, ← hY₂]
    ring
  · dsimp only [q, w]
    rw [hX₀, ← hY₃]
    ring

/-- Affine limiting positions and variable exterior lengths force
the two triangle coordinates to have opposite nonzero constant rates. -/
theorem attached_triangle_affine_residue_geometry {k F : Type*} [Field k] [Field F] [CharZero F]
    [Algebra k F] (D : Derivation k F F) (p q w : F)
    (hP : D (D p) = 0) (hQ : D (D q) = 0) (hW : D (D w) = 0)
    (I : k) (hI : I ≠ 0) (hProduct : w * (p + q) = -4 * algebraMap k F I)
    (r s : F) (hr : r ≠ 0) (hs : s ≠ 0) (hrSq : r ^ 2 = -p * w) (hsSq : s ^ 2 = -q * w)
    (hMove : D r ≠ 0 ∨ D s ≠ 0) :
    w ≠ 0 ∧ p + q ≠ 0 ∧ D w = 0 ∧ D (p + q) = 0 ∧ D p ≠ 0 ∧ D q = -D p := by
  have hNz : w * (p + q) ≠ 0 :=
    hProduct.trans_ne (mul_ne_zero (by norm_num) ((map_ne_zero (algebraMap k F)).mpr hI))
  have hw : w ≠ 0 := (mul_ne_zero_iff.mp hNz).1
  have hpq : p + q ≠ 0 := (mul_ne_zero_iff.mp hNz).2
  have hBoth : D (D (p + q)) = 0 := by rw [map_add, map_add, hP, hQ, add_zero]
  have hConst : D (w * (p + q)) = 0 := by
    have hf : D (-4 : F) = 0 := by rw [map_neg, show D (4 : F) = 0 from D.map_natCast 4, neg_zero]
    rw [hProduct, D.leibniz, hf, D.map_algebraMap, smul_zero, smul_zero, add_zero]
  obtain ⟨hw₀, hpq₀⟩ := derivation_affine_pair_of_constant_product D w (p + q)
    hw hpq hW hBoth hConst
  have hDQ : D q = -D p := by
    rw [map_add] at hpq₀
    exact eq_neg_of_add_eq_zero_right hpq₀
  refine ⟨hw, hpq, hw₀, hpq₀, ?_, hDQ⟩
  intro hDp
  have hDq : D q = 0 := by rw [hDQ, hDp, neg_zero]
  have hZero (r p : F) (hr : r ≠ 0) (hSq : r ^ 2 = -p * w) (hp : D p = 0) : D r = 0 := by
    have he := congrArg D hSq
    simp only [D.leibniz, D.leibniz_pow, map_neg, hw₀, hp, neg_zero, smul_zero, add_zero,
      Nat.reduceSub, pow_one, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at he
    have hz : (2 : F) * r * D r = 0 := by
      simp only [mul_zero, add_zero] at he
      linear_combination he
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hr)
  exact hMove.elim (fun hn => hn (hZero r p hr hrSq hDp)) (fun hn => hn (hZero s q hs hsSq hDq))

end SaariVerification
