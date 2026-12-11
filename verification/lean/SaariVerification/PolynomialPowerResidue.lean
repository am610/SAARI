import SaariVerification.CoefficientListReplay
import Mathlib.Algebra.Polynomial.RingDivision

namespace SaariVerification

open Polynomial
open scoped BigOperators

private theorem powerResidue_isCoprime {F : Type*} [Field F] (b : ℕ) {s t : F} (hst : s ≠ t) :
    IsCoprime ((X : F[X]) ^ b - C s) (X ^ b - C t) := by
  have h : (s - t)⁻¹ * (s - t) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hst)
  refine ⟨-C (s - t)⁻¹, C (s - t)⁻¹, ?_⟩
  calc
    _ = C (s - t)⁻¹ * (C s - C t) := by ring
    _ = 1 := by rw [← map_sub, ← map_mul, h, map_one]

/-- Check a large univariate polynomial identity using small, coprime
monic moduli with a fixed power of the variable. -/
theorem polynomial_eq_of_power_residue_divisibility {F : Type*} [Field F]
    (P Q : F[X]) (b n : ℕ) (s : Finset F) (hb : 0 < b) (hn : n < b * s.card)
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (hDvd : ∀ a ∈ s, (X ^ b - C a : F[X]) ∣ P - Q) : P = Q := by
  classical
  have hCommon := Finset.prod_dvd_of_coprime
    (s := fun a : F => (X ^ b - C a : F[X])) (t := s)
    (fun _ _ _ _ h => powerResidue_isCoprime b h) hDvd
  have hDegree (a : F) : ((X ^ b - C a) : F[X]).natDegree = b := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [hb]) , natDegree_X_pow]
  have hNonzero (a : F) : (X ^ b - C a : F[X]) ≠ 0 := by
    intro h
    have h' := hDegree a
    rw [h, natDegree_zero] at h'
    omega
  have hSum : (∏ a ∈ s, (X ^ b - C a : F[X])).natDegree = b * s.card := by
    rw [natDegree_prod _ _ (fun a _ => hNonzero a)]
    simp only [hDegree, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  by_cases hDiff : P - Q = 0
  · exact sub_eq_zero.mp hDiff
  · exfalso
    have hBound := natDegree_le_of_dvd hCommon hDiff
    rw [hSum] at hBound
    exact (not_le_of_gt hn) (hBound.trans ((natDegree_sub_le _ _).trans (max_le hP hQ)))

theorem polynomialOfCoefficients_append {R : Type*} [CommRing R] (a b : List R) :
    polynomialOfCoefficients (a ++ b) = polynomialOfCoefficients a + X ^ a.length * polynomialOfCoefficients b := by
  induction a with
  | nil => simp [polynomialOfCoefficients]
  | cons c a ih =>
    simp only [List.cons_append, List.length_cons, polynomialOfCoefficients, ih, pow_succ]
    ring

private theorem hornerCoefficients_of_flatten {R : Type*} [CommRing R] (b : ℕ)
    (blocks : List (List R)) (hLength : ∀ row ∈ blocks, row.length = b) :
    hornerCoefficients (X ^ b : R[X]) (blocks.map polynomialOfCoefficients) = polynomialOfCoefficients blocks.flatten := by
  induction blocks with
  | nil => rfl
  | cons row blocks ih =>
    simp only [List.flatten_cons, List.map_cons, hornerCoefficients, polynomialOfCoefficients_append,
      hLength row (List.mem_cons_self ..), ih (fun x hx => hLength x (List.mem_cons_of_mem _ hx))]

private theorem sub_dvd_hornerCoefficients_sub {R : Type*} [CommRing R] (x y : R) (cs : List R) :
    x - y ∣ hornerCoefficients x cs - hornerCoefficients y cs := by
  induction cs with
  | nil => simp [hornerCoefficients]
  | cons c cs ih =>
    simp only [hornerCoefficients]
    rw [show c + x * hornerCoefficients x cs - (c + y * hornerCoefficients y cs) =
      (x - y) * hornerCoefficients x cs + y * (hornerCoefficients x cs - hornerCoefficients y cs) by ring]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

/-- Replacing one fixed power by a residue value gives a representative
modulo the corresponding monic polynomial. -/
theorem polynomialOfCoefficients_blocks_reduce {F : Type*} [Field F]
    (b : ℕ) (a : F) (blocks : List (List F)) (hLength : ∀ row ∈ blocks, row.length = b) :
    (X ^ b - C a : F[X]) ∣ polynomialOfCoefficients blocks.flatten -
      hornerCoefficients (C a) (blocks.map polynomialOfCoefficients) := by
  rw [← hornerCoefficients_of_flatten b blocks hLength]
  exact sub_dvd_hornerCoefficients_sub _ _ _

theorem polynomialOfCoefficients_zero_replicate {F : Type*} [CommRing F] (b : ℕ) :
    polynomialOfCoefficients (List.replicate b (0 : F)) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [List.replicate_succ, polynomialOfCoefficients, ih]

private theorem polynomialOfCoefficients_zipWith_affine {F : Type*} [CommRing F] (a : F)
    (xs ys : List F) (h : xs.length = ys.length) :
    polynomialOfCoefficients (List.zipWith (fun x y => x + a * y) xs ys) =
      polynomialOfCoefficients xs + C a * polynomialOfCoefficients ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [polynomialOfCoefficients]
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ_inj] at h
      simp only [List.zipWith_cons_cons, polynomialOfCoefficients, ih _ h, map_add, map_mul]
      ring

/-- Evaluate fixed-width groups of coefficients at the replacement for
one power of the variable. -/
def powerResidueCoefficients {F : Type*} [CommRing F] (a : F) (b : ℕ) : List (List F) → List F
  | [] => List.replicate b 0
  | row :: rows => List.zipWith (fun x y => x + a * y) row (powerResidueCoefficients a b rows)

private theorem powerResidueCoefficients_length {F : Type*} [CommRing F] (a : F) (b : ℕ)
    (blocks : List (List F)) (hl : ∀ row ∈ blocks, row.length = b) :
    (powerResidueCoefficients a b blocks).length = b := by
  induction blocks with
  | nil => simp [powerResidueCoefficients]
  | cons row rows ih =>
    simp only [powerResidueCoefficients, List.length_zipWith, hl row List.mem_cons_self,
      ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), min_self]

theorem polynomialOfCoefficients_powerResidueCoefficients {F : Type*} [CommRing F] (a : F) (b : ℕ)
    (blocks : List (List F)) (hl : ∀ row ∈ blocks, row.length = b) :
    polynomialOfCoefficients (powerResidueCoefficients a b blocks) =
      hornerCoefficients (C a) (blocks.map polynomialOfCoefficients) := by
  induction blocks with
  | nil => simp [powerResidueCoefficients, hornerCoefficients, polynomialOfCoefficients_zero_replicate]
  | cons row rows ih =>
    have hTail (r) (hr : r ∈ rows) := hl r (List.mem_cons_of_mem _ hr)
    have he := (hl row List.mem_cons_self).trans (powerResidueCoefficients_length a b rows hTail).symm
    rw [powerResidueCoefficients, polynomialOfCoefficients_zipWith_affine a _ _ he, ih hTail,
      List.map_cons, hornerCoefficients]

/-- Reduce each operand before verifying a product at one modulus. -/
theorem powerResidue_dvd_mul_sub {F : Type*} [Field F] (b : ℕ) (a : F)
    (left right output : List (List F))
    (hl : ∀ row ∈ left, row.length = b) (hr : ∀ row ∈ right, row.length = b)
    (ho : ∀ row ∈ output, row.length = b)
    (h : (X ^ b - C a : F[X]) ∣ polynomialOfCoefficients (powerResidueCoefficients a b left) *
      polynomialOfCoefficients (powerResidueCoefficients a b right) -
        polynomialOfCoefficients (powerResidueCoefficients a b output)) :
    (X ^ b - C a : F[X]) ∣ polynomialOfCoefficients left.flatten * polynomialOfCoefficients right.flatten -
      polynomialOfCoefficients output.flatten := by
  let d : F[X] := X ^ b - C a
  let L := polynomialOfCoefficients left.flatten
  let R := polynomialOfCoefficients right.flatten
  let U := polynomialOfCoefficients output.flatten
  let l := polynomialOfCoefficients (powerResidueCoefficients a b left)
  let r := polynomialOfCoefficients (powerResidueCoefficients a b right)
  let u := polynomialOfCoefficients (powerResidueCoefficients a b output)
  have hL : d ∣ L - l := by
    change d ∣ polynomialOfCoefficients left.flatten - polynomialOfCoefficients (powerResidueCoefficients a b left)
    rw [polynomialOfCoefficients_powerResidueCoefficients a b left hl]
    exact polynomialOfCoefficients_blocks_reduce b a left hl
  have hR : d ∣ R - r := by
    change d ∣ polynomialOfCoefficients right.flatten - polynomialOfCoefficients (powerResidueCoefficients a b right)
    rw [polynomialOfCoefficients_powerResidueCoefficients a b right hr]
    exact polynomialOfCoefficients_blocks_reduce b a right hr
  have hU : d ∣ U - u := by
    change d ∣ polynomialOfCoefficients output.flatten - polynomialOfCoefficients (powerResidueCoefficients a b output)
    rw [polynomialOfCoefficients_powerResidueCoefficients a b output ho]
    exact polynomialOfCoefficients_blocks_reduce b a output ho
  change d ∣ L * R - U
  rw [show L * R - U = (L - l) * R + l * (R - r) - (U - u) + (l * r - u) by ring]
  exact dvd_add (dvd_sub (dvd_add (dvd_mul_of_dvd_left hL _) (dvd_mul_of_dvd_right hR _)) hU) h

theorem polynomialOfCoefficients_powerResidueModulus {F : Type*} [CommRing F] (a : F) (b : ℕ) (hb : 0 < b) :
    polynomialOfCoefficients (-a :: (List.replicate (b - 1) 0 ++ [1])) = X ^ b - C a := by
  cases b with
  | zero => omega
  | succ b =>
    simp only [Nat.succ_sub_one, polynomialOfCoefficients, polynomialOfCoefficients_append,
      polynomialOfCoefficients_zero_replicate, List.length_replicate, map_neg, map_one, mul_zero, add_zero,
      zero_add, mul_one, pow_succ, sub_eq_add_neg]
    ring

end SaariVerification
