import SaariVerification.CoefficientListReplay
import SaariVerification.PolynomialSampleReplay
import Mathlib.Algebra.Field.ZMod

namespace SaariVerification

open Polynomial
open scoped BigOperators

/-- The monic equation for the second leading reciprocal of a normalized
noncubic triangle. -/
noncomputable def triangleProfilePolynomial (independent : Bool) : ℤ[X] :=
  if independent then polynomialOfCoefficients ([1, 6, 13, 10, -5, -14, -13, -14, -5, 10, 13, 6] ++ [1])
  else polynomialOfCoefficients ([1, 3, -2, -9, -2, 3] ++ [1])

theorem triangleProfilePolynomial_monic (independent : Bool) : (triangleProfilePolynomial independent).Monic := by
  cases independent <;> unfold triangleProfilePolynomial <;> simp only [Bool.false_eq_true, if_false, if_true]
  all_goals exact leadingCoeff_polynomialOfCoefficients_append _ (by decide : (1 : ℤ) ≠ 0)

theorem triangleProfilePolynomial_natDegree (independent : Bool) :
    (triangleProfilePolynomial independent).natDegree = if independent then 12 else 6 := by
  cases independent
  · change (polynomialOfCoefficients ([1, 3, -2, -9, -2, 3] ++ [1] : List ℤ)).natDegree = 6
    apply le_antisymm (natDegree_polynomialOfCoefficients_le _ _ (by decide))
    apply le_natDegree_of_ne_zero
    rw [coeff_polynomialOfCoefficients]
    decide
  · change (polynomialOfCoefficients ([1, 6, 13, 10, -5, -14, -13, -14, -5, 10, 13, 6] ++ [1] : List ℤ)).natDegree = 12
    apply le_antisymm (natDegree_polynomialOfCoefficients_le _ _ (by decide))
    apply le_natDegree_of_ne_zero
    rw [coeff_polynomialOfCoefficients]
    decide

set_option maxHeartbeats 6150000 in
theorem eval₂_triangleProfilePolynomial {K : Type*} [CommRing K] (f : ℤ →+* K)
    (independent : Bool) (r : K) :
    let A := 1 + r + r ^ 2
    let B := r * (1 + r)
    (triangleProfilePolynomial independent).eval₂ f r =
      if independent then (A ^ 3 - 4 * B ^ 2) ^ 2 - 7 * B ^ 4 else A ^ 3 - 8 * B ^ 2 := by
  intro A B
  rw [← eval_map]
  cases independent <;>
    simp [triangleProfilePolynomial, map_polynomialOfCoefficients, eval_polynomialOfCoefficients,
      hornerCoefficients, A, B] <;> ring

/-- The six roots of the proportional profile in the field of order 29. -/
def proportionalProfileResidues : Fin 6 → ZMod 29 := ![4, 5, 6, 22, 23, 24]

/-- The twelve roots of the independent profile in the field of order 389. -/
def independentProfileResidues : Fin 12 → ZMod 389 := ![50, 55, 61, 69, 98, 131, 257, 290, 319, 327, 333, 338]

private theorem monic_eq_product_of_distinct_roots {F : Type*} [Field F] (P : F[X]) (n : ℕ)
    (hP : P.Monic) (hDegree : P.natDegree = n) (r : Fin n → F) (hInj : Function.Injective r)
    (hRoots : ∀ i, P.eval (r i) = 0) : P = ∏ i, (X - C (r i)) := by
  classical
  let s := Finset.univ.image r
  have hSize : s.card = n := by
    change (Finset.univ.image r).card = n
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  have hSub : s.val ⊆ P.roots := by
    intro x hx
    change x ∈ s at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Polynomial.mem_roots hP.ne_zero).mpr (hRoots i)
  have hLe : s.val ≤ P.roots := Finset.val_le_iff_val_subset.mpr hSub
  have hCard : P.roots.card = P.natDegree := by
    have hLower : n ≤ P.roots.card := by simpa only [← hSize] using Multiset.card_le_card hLe
    exact (Polynomial.card_roots' P).antisymm (hDegree.symm ▸ hLower)
  have hEq : s.val = P.roots := Multiset.eq_of_le_of_card_le hLe (by rw [hCard, hDegree, ← hSize]; rfl)
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP hCard, ← hEq]
  change (∏ x ∈ Finset.univ.image r, (X - C x)) = ∏ i, (X - C (r i))
  rw [Finset.prod_image]
  exact fun a _ b _ h => hInj h

private theorem triangleProfilePolynomial_map_degree {F : Type*} [Field F]
    (f : ℤ →+* F) (b : Bool) :
    ((triangleProfilePolynomial b).map f).natDegree = if b then 12 else 6 := by
  rw [natDegree_map_of_leadingCoeff_ne_zero, triangleProfilePolynomial_natDegree]
  rw [(triangleProfilePolynomial_monic b).leadingCoeff, map_one]
  exact one_ne_zero

theorem proportionalProfilePolynomial_split :
    (triangleProfilePolynomial false).map (Int.castRingHom (ZMod 29)) =
      ∏ i, (X - C (proportionalProfileResidues i)) := by
  letI : Fact (Nat.Prime 29) := ⟨by decide⟩
  apply monic_eq_product_of_distinct_roots _ 6 ((triangleProfilePolynomial_monic false).map _)
    (triangleProfilePolynomial_map_degree _ false) proportionalProfileResidues
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact ((by decide : _ ≠ _) h).elim
  · intro i
    rw [eval_map, eval₂_triangleProfilePolynomial]
    fin_cases i <;> decide +kernel

theorem independentProfilePolynomial_split :
    (triangleProfilePolynomial true).map (Int.castRingHom (ZMod 389)) =
      ∏ i, (X - C (independentProfileResidues i)) := by
  letI : Fact (Nat.Prime 389) := ⟨by norm_num⟩
  apply monic_eq_product_of_distinct_roots _ 12 ((triangleProfilePolynomial_monic true).map _)
    (triangleProfilePolynomial_map_degree _ true) independentProfileResidues
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact ((by decide : _ ≠ _) h).elim
  · intro i
    rw [eval_map, eval₂_triangleProfilePolynomial]
    fin_cases i <;> decide +kernel

end SaariVerification
