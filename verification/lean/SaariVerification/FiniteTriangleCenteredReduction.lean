import SaariVerification.FiniteTriangleOrders
import SaariVerification.FiniteTriangleForce

/-!
Centered circular coordinates of a finite nontrue triangle in a
centered configuration of four bodies, with body zero exterior.
-/
namespace SaariVerification

open scoped BigOperators

/-- The three oriented differences in cyclic order around a triangle. -/
def triangleCircularDifferences {A : Type*} [Sub A] (p : Fin 3 → A) : Fin 3 → A :=
  ![p 1 - p 0, p 2 - p 1, p 0 - p 2]

/-- A signed squared length is the product of its two circular differences. -/
theorem triangle_edge_product_eq_circular_differences {A : Type*} [Ring A]
    (x y : Fin 3 → A) (i : Fin 3) :
    triangleEdgeProduct x y i = triangleCircularDifferences x i * triangleCircularDifferences y i := by
  fin_cases i <;> rfl

/-- The three cyclic differences sum to zero. -/
theorem triangle_circular_differences_sum_zero {A : Type*} [CommRing A]
    (x : Fin 3 → A) : ∑ i, triangleCircularDifferences x i = 0 := by
  rw [Fin.sum_univ_three]
  change (x 1 - x 0) + (x 2 - x 1) + (x 0 - x 2) = 0
  ring

/-- If the three inner differences are divisible by `a`, then each
    coordinate relative to the inner center is divisible by `a`. -/
theorem triangle_centered_column_dvd {k A : Type*} [Field k] [CharZero k]
    [CommRing A] [Algebra k A] (a : A) (p : Fin 4 → A) (hp : ∑ i, p i = 0)
    (h₁ : a ∣ p (Fin.succ 1) - p (Fin.succ 0))
    (h₂ : a ∣ p (Fin.succ 0) - p (Fin.succ 2)) :
    ∀ i : Fin 3, a ∣ p i.succ + algebraMap k A (3 : k)⁻¹ * p 0 := by
  let c := algebraMap k A (3 : k)⁻¹
  have hc : 3 * c = 1 := by
    rw [show (3 : A) = algebraMap k A 3 from (map_ofNat (algebraMap k A) 3).symm,
      ← map_mul, mul_inv_cancel₀ (by norm_num : (3 : k) ≠ 0), map_one]
  have hD (i : Fin 3) : a ∣ p i.succ - p (Fin.succ 0) := by
    fin_cases i
    · change a ∣ p (Fin.succ 0) - p (Fin.succ 0)
      rw [sub_self]
      exact dvd_zero a
    · exact h₁
    · rw [← neg_sub]
      exact dvd_neg.mpr h₂
  have hSum : a ∣ (∑ i : Fin 3, (p i.succ - p (Fin.succ 0))) :=
    Finset.dvd_sum (fun i _ => hD i)
  rw [Fin.sum_univ_succ, Fin.sum_univ_three] at hp
  have hEq (i : Fin 3) : p i.succ + c * p 0 =
      (p i.succ - p (Fin.succ 0)) - c * (∑ j : Fin 3, (p j.succ - p (Fin.succ 0))) := by
    rw [Fin.sum_univ_three]
    linear_combination c * hp - p (Fin.succ 0) * hc
  intro i
  rw [hEq]
  exact dvd_sub (hD i) (dvd_mul_of_dvd_right hSum c)

set_option maxHeartbeats 1700000 in
/-- The common order of the internal signed lengths gives an exact
    factor of `z^(2*n)` in the centered small circular column. The
    original four-body columns are recovered by adding the centers. -/
theorem finite_nontrue_triangle_centered_coordinates {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] (f : A →+* F) (hf : Function.Injective f)
    {z : A} (hz : Irreducible z) (X Y : Fin 4 → A)
    (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (r : Fin 3 → A) (hNonzero : ∀ i, r i ≠ 0)
    (hZero : ∀ i, IsLocalRing.residue A (r i) = 0)
    (hLarge : ∀ i j : Fin 3, i ≠ j → IsUnit (X i.succ - X j.succ))
    (hLengths : ∀ i, r i ^ 2 = triangleEdgeProduct (X ∘ Fin.succ) (Y ∘ Fin.succ) i)
    (hPotential : (∑ i, (f (r i))⁻¹) ∈ f.range) :
    let wPlus := algebraMap k A (3 : k)⁻¹ * X 0
    let wMinus := algebraMap k A (3 : k)⁻¹ * Y 0
    ∃ (n : ℕ) (u : Fin 3 → Aˣ) (x y : Fin 3 → A), 0 < n ∧
      (∀ i, r i = z ^ n * (u i : A)) ∧
      (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
      X = Fin.cons (α := fun _ => A) (3 * wPlus) (fun j => x j - wPlus) ∧
      Y = Fin.cons (α := fun _ => A) (3 * wMinus) (fun j => z ^ (2 * n) * y j - wMinus) ∧
      ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i := by
  intro wPlus wMinus
  let c := algebraMap k A (3 : k)⁻¹
  have hc : 3 * c = 1 := by
    rw [show (3 : A) = algebraMap k A 3 from (map_ofNat (algebraMap k A) 3).symm,
      ← map_mul, mul_inv_cancel₀ (by norm_num : (3 : k) ≠ 0), map_one]
  have hUnit (i : Fin 3) : IsUnit (triangleCircularDifferences (X ∘ Fin.succ) i) := by
    fin_cases i
    · exact hLarge 1 0 (by decide)
    · exact hLarge 2 1 (by decide)
    · exact hLarge 0 2 (by decide)
  let H (i : Fin 3) := (hUnit i).unit
  have hH (i : Fin 3) : (H i : A) = triangleCircularDifferences (X ∘ Fin.succ) i :=
    (hUnit i).unit_spec
  let S := triangleCircularDifferences (Y ∘ Fin.succ)
  have hSq (i : Fin 3) : (H i : A) * S i = r i ^ 2 := by
    rw [hH, hLengths, triangle_edge_product_eq_circular_differences]
  obtain ⟨n, hn, u, hu⟩ := finite_nontrue_triangle_signed_lengths_common_order f hf hz r S H
    hNonzero hZero hSq (triangle_circular_differences_sum_zero _) hPotential
  have hz₂ : z ^ (2 * n) ≠ 0 := pow_ne_zero _ hz.ne_zero
  have hS (i : Fin 3) : z ^ (2 * n) ∣ S i := by
    refine ⟨(↑(H i)⁻¹ : A) * (u i : A) ^ 2, ?_⟩
    apply mul_left_cancel₀ (H i).ne_zero
    rw [hSq, hu, mul_pow, ← pow_mul, Nat.mul_comm n 2, mul_left_comm (H i : A),
      ← mul_assoc (H i : A), Units.mul_inv, one_mul]
  let x (i : Fin 3) := X i.succ + wPlus
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice
    (triangle_centered_column_dvd (k := k) (z ^ (2 * n)) Y hY (hS 0) (hS 2))
  change ∀ i : Fin 3, Y i.succ + wMinus = z ^ (2 * n) * y i at hy
  have hCenter (p : Fin 4 → A) (hp : ∑ i, p i = 0) :
      ∑ i : Fin 3, (p i.succ + c * p 0) = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_three] at hp
    rw [Fin.sum_univ_three]
    linear_combination hp + p 0 * hc
  have hySum : ∑ i, y i = 0 := by
    apply mul_left_cancel₀ hz₂
    rw [mul_zero, Finset.mul_sum]
    simp only [← hy]
    exact hCenter Y hY
  have hOuter (p : Fin 4 → A) : p 0 = 3 * (c * p 0) := by
    rw [← mul_assoc, hc, one_mul]
  have hXrep : X = Fin.cons (α := fun _ => A) (3 * wPlus) (fun j => x j - wPlus) := by
    apply funext
    refine Fin.cases (hOuter X) (fun i => ?_)
    simp only [Fin.cons_succ, x, add_sub_cancel_right]
  have hYrep : Y = Fin.cons (α := fun _ => A) (3 * wMinus) (fun j => z ^ (2 * n) * y j - wMinus) := by
    apply funext
    refine Fin.cases (hOuter Y) (fun i => ?_)
    simp only [Fin.cons_succ, ← hy, add_sub_cancel_right]
  have hLargeDiff (i : Fin 3) : triangleCircularDifferences (X ∘ Fin.succ) i =
      triangleCircularDifferences x i := by
    fin_cases i <;> simp [triangleCircularDifferences, x]
  have hSmallDiff (i : Fin 3) : S i = z ^ (2 * n) * triangleCircularDifferences y i := by
    have hDiff (i j : Fin 3) : Y i.succ - Y j.succ = z ^ (2 * n) * (y i - y j) := by
      rw [mul_sub, ← hy, ← hy, add_sub_add_right_eq_sub]
    fin_cases i
    · exact hDiff 1 0
    · exact hDiff 2 1
    · exact hDiff 0 2
  refine ⟨n, u, x, y, Nat.pos_of_ne_zero hn, hu, hCenter X hX, hySum, hXrep, hYrep, fun i => ?_⟩
  apply mul_left_cancel₀ hz₂
  have he := hLengths i
  rw [hu, mul_pow, ← pow_mul, Nat.mul_comm n 2, triangle_edge_product_eq_circular_differences,
    hLargeDiff, ← show S i = triangleCircularDifferences (Y ∘ Fin.succ) i from rfl, hSmallDiff,
    mul_left_comm] at he
  rw [triangle_edge_product_eq_circular_differences]
  exact he

end SaariVerification
