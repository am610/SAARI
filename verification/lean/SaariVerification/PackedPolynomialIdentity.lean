import SaariVerification.PackedAdjoinRootDivisibility
import Mathlib.Algebra.Field.ZMod

namespace SaariVerification

open Polynomial

/-- Decode fixed-width signed coefficient digits from a certificate block.
Even digits represent nonnegative integers and odd digits represent negative integers. -/
def decodeCoefficientBlock (radix : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, code =>
    let digit := code % radix
    let value := digit / 2
    (if digit % 2 = 0 then (value : ℤ) else -(value : ℤ) - 1) ::
      decodeCoefficientBlock radix n (code / radix)

private theorem hornerCoefficients_append (x : ℤ) (a b : List ℤ) :
    hornerCoefficients x (a ++ b) =
      hornerCoefficients x a + x ^ a.length * hornerCoefficients x b := by
  induction a with
  | nil => simp [hornerCoefficients]
  | cons c a ih =>
    simp only [List.cons_append, List.length_cons, hornerCoefficients, ih, pow_succ]
    ring

/-- Evaluate each coefficient block at a moderate size, then combine the values. -/
def hornerCoefficientBlocks (x : ℤ) : List (List ℤ) → ℤ
  | [] => 0
  | row :: rows => hornerCoefficients x row + x ^ row.length * hornerCoefficientBlocks x rows

theorem hornerCoefficientBlocks_eq (x : ℤ) (rows : List (List ℤ)) :
    hornerCoefficientBlocks x rows = hornerCoefficients x rows.flatten := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [List.flatten_cons, hornerCoefficients_append, hornerCoefficientBlocks, ih]

private def evaluateBlocks (x : ℤ) : List (ℤ × ℕ) → ℤ
  | [] => 0
  | a :: as => a.1 + x ^ a.2 * evaluateBlocks x as

private def mergeBlockPairs (x : ℤ) : List (ℤ × ℕ) → List (ℤ × ℕ)
  | a :: b :: as => (a.1 + x ^ a.2 * b.1, a.2 + b.2) :: mergeBlockPairs x as
  | as => as

private theorem evaluateBlocks_mergeBlockPairs (x : ℤ) : ∀ as,
    evaluateBlocks x (mergeBlockPairs x as) = evaluateBlocks x as
  | [] => rfl
  | [_] => rfl
  | a :: b :: as => by
    simp only [mergeBlockPairs, evaluateBlocks, evaluateBlocks_mergeBlockPairs x as, pow_add]
    ring

private def evaluateBlocksByPairs (x : ℤ) : ℕ → List (ℤ × ℕ) → ℤ
  | 0, as => evaluateBlocks x as
  | _ + 1, [] => 0
  | _ + 1, [a] => a.1
  | n + 1, a :: b :: as => evaluateBlocksByPairs x n (mergeBlockPairs x (a :: b :: as))

private theorem evaluateBlocksByPairs_eq (x : ℤ) (n : ℕ) (as : List (ℤ × ℕ)) :
    evaluateBlocksByPairs x n as = evaluateBlocks x as := by
  induction n generalizing as with
  | zero => rfl
  | succ n ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      cases as with
      | nil => simp [evaluateBlocksByPairs, evaluateBlocks]
      | cons b as => rw [evaluateBlocksByPairs, ih, evaluateBlocks_mergeBlockPairs]

/-- Merge neighboring coefficient blocks in successive passes. This
avoids multiplying an increasingly long integer by one block at a time. -/
def hornerCoefficientBlocksBalanced (x : ℤ) (blocks : List (List ℤ)) : ℤ :=
  evaluateBlocksByPairs x (blocks.length.log2 + 1)
    (blocks.map fun block => (hornerCoefficients x block, block.length))

theorem hornerCoefficientBlocksBalanced_eq (x : ℤ) (blocks : List (List ℤ)) :
    hornerCoefficientBlocksBalanced x blocks = hornerCoefficientBlocks x blocks := by
  rw [hornerCoefficientBlocksBalanced, evaluateBlocksByPairs_eq]
  induction blocks with
  | nil => rfl
  | cons block blocks ih =>
    simp only [List.map_cons, evaluateBlocks, hornerCoefficientBlocks, ih]

/-- Polynomial expressions whose evaluation and coefficient bounds
can be checked by integer arithmetic. -/
inductive BivariateIdentityExpr where
  | rows (values : List (List ℤ))
  | blocks (values : List (List (List ℤ)))
  | add (a b : BivariateIdentityExpr)
  | mul (a b : BivariateIdentityExpr)
  | pow (a : BivariateIdentityExpr) (n : ℕ)

namespace BivariateIdentityExpr

noncomputable def polynomial : BivariateIdentityExpr → ℤ[X][X]
  | .rows values => bivariateOfCoefficientRows values
  | .blocks values => bivariateOfCoefficientRows (values.map List.flatten)
  | .add a b => a.polynomial + b.polynomial
  | .mul a b => a.polynomial * b.polynomial
  | .pow a n => a.polynomial ^ n

def degreeBound : BivariateIdentityExpr → ℕ
  | .rows values => values.length - 1
  | .blocks values => values.length - 1
  | .add a b => max a.degreeBound b.degreeBound
  | .mul a b => a.degreeBound + b.degreeBound
  | .pow a n => n * a.degreeBound

def coefficientBound : BivariateIdentityExpr → ℕ
  | .rows values => coefficientRowsAbsSum values
  | .blocks values => coefficientRowsAbsSum (values.map List.flatten)
  | .add a b => a.coefficientBound + b.coefficientBound
  | .mul a b => a.coefficientBound * b.coefficientBound
  | .pow a n => a.coefficientBound ^ n

def packedValue (step : ℕ) (base : ℤ) : BivariateIdentityExpr → ℤ
  | .rows values => packedRowsValue step base values
  | .blocks values => hornerCoefficients base (values.map (hornerCoefficientBlocks (base ^ step)))
  | .add a b => packedValue step base a + packedValue step base b
  | .mul a b => packedValue step base a * packedValue step base b
  | .pow a n => packedValue step base a ^ n

theorem natDegree_polynomial_le (e : BivariateIdentityExpr) : e.polynomial.natDegree ≤ e.degreeBound := by
  induction e with
  | rows values => exact natDegree_coefficientRows_le values
  | blocks values => simpa only [polynomial, degreeBound, List.length_map] using
      natDegree_coefficientRows_le (values.map List.flatten)
  | add a b ha hb => exact (natDegree_add_le _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact natDegree_mul_le.trans (Nat.add_le_add ha hb)
  | pow a n ha => exact natDegree_pow_le_of_le n ha

theorem coefficientAbsSum_pack_polynomial_le (step : ℕ) (e : BivariateIdentityExpr) :
    coefficientAbsSum (packBivariate step e.polynomial) ≤ e.coefficientBound := by
  induction e with
  | rows values => exact packed_coefficientRowsAbsSum_le step values
  | blocks values => exact packed_coefficientRowsAbsSum_le step (values.map List.flatten)
  | add a b ha hb =>
    simp only [polynomial, map_add, coefficientBound]
    exact (coefficientAbsSum_add_le _ _).trans (Nat.add_le_add ha hb)
  | mul a b ha hb =>
    simp only [polynomial, map_mul, coefficientBound]
    exact (coefficientAbsSum_mul_le _ _).trans (Nat.mul_le_mul ha hb)
  | pow a n ha =>
    simp only [polynomial, map_pow, coefficientBound]
    exact (coefficientAbsSum_pow_le _ _).trans (Nat.pow_le_pow_left ha n)

theorem eval_polynomial_eq_packedValue (step : ℕ) (base : ℤ) (e : BivariateIdentityExpr) :
    e.polynomial.eval₂ (evalRingHom (base ^ step)) base = e.packedValue step base := by
  induction e with
  | rows values => exact eval_bivariateOfCoefficientRows_packed step base values
  | blocks values =>
    simp only [packedValue, polynomial, eval_bivariateOfCoefficientRows_packed, packedRowsValue,
      List.map_map, Function.comp_def]
    rw [show hornerCoefficientBlocks (base ^ step) =
      fun blocks => hornerCoefficients (base ^ step) blocks.flatten from
      funext (hornerCoefficientBlocks_eq _)]
  | add a b ha hb => simp only [polynomial, eval₂_add, ha, hb, packedValue]
  | mul a b ha hb => simp only [polynomial, eval₂_mul, ha, hb, packedValue]
  | pow a n ha => simp only [polynomial, eval₂_pow, ha, packedValue]

theorem polynomial_eq_of_packed (a b : BivariateIdentityExpr) (step : ℕ) (base : ℤ)
    (hBase : base ≠ 0) (hA : a.degreeBound < step) (hB : b.degreeBound < step)
    (hBound : a.coefficientBound + b.coefficientBound < base.natAbs)
    (hValue : a.packedValue step base = b.packedValue step base) : a.polynomial = b.polynomial :=
  bivariate_eq_of_packed_eval step (by omega) base hBase a.polynomial b.polynomial
    (a.natDegree_polynomial_le.trans_lt hA) (b.natDegree_polynomial_le.trans_lt hB)
    (lt_of_le_of_lt (Nat.add_le_add (coefficientAbsSum_pack_polynomial_le step a)
      (coefficientAbsSum_pack_polynomial_le step b)) hBound)
    (by simpa only [eval_polynomial_eq_packedValue] using hValue)

private def withCarry (p : ℕ) (b carry : BivariateIdentityExpr) : BivariateIdentityExpr :=
  .add b (.mul (.rows [[(p : ℤ)]]) carry)

/-- A packed equality with an integer carry verifies a bivariate
polynomial identity in the residue field. -/
theorem map_polynomial_eq_of_packed (p : ℕ) (a b carry : BivariateIdentityExpr)
    (step : ℕ) (base : ℤ) (hBase : base ≠ 0)
    (hA : a.degreeBound < step) (hB : b.degreeBound < step) (hCarry : carry.degreeBound < step)
    (hBound : a.coefficientBound + (b.coefficientBound + p * carry.coefficientBound) < base.natAbs)
    (hValue : a.packedValue step base =
      b.packedValue step base + (p : ℤ) * carry.packedValue step base) :
    a.polynomial.map (mapRingHom (Int.castRingHom (ZMod p))) =
      b.polynomial.map (mapRingHom (Int.castRingHom (ZMod p))) := by
  have hd : (withCarry p b carry).degreeBound < step := by
    simpa [withCarry, degreeBound] using max_lt hB hCarry
  have hBound' : a.coefficientBound + (withCarry p b carry).coefficientBound < base.natAbs := by
    simpa [withCarry, coefficientBound, coefficientRowsAbsSum] using hBound
  have hv : a.packedValue step base = (withCarry p b carry).packedValue step base := by
    simpa only [withCarry, packedValue, packedRowsValue, List.map_cons, List.map_nil, hornerCoefficients,
      mul_zero, add_zero] using hValue
  have he := polynomial_eq_of_packed a (withCarry p b carry) step base hBase hA hd hBound' hv
  have hc : (withCarry p b carry).polynomial = b.polynomial + C (C (p : ℤ)) * carry.polynomial := by
    simp [withCarry, polynomial, bivariateOfCoefficientRows, polynomialOfCoefficients]
  have hp : Int.castRingHom (ZMod p) (p : ℤ) = 0 := by rw [map_natCast, ZMod.natCast_self]
  rw [he, hc, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom,
    Polynomial.map_C, hp, map_zero, map_zero, zero_mul, add_zero]

noncomputable def reduce (e : BivariateIdentityExpr) (p : ℕ) : (ZMod p)[X][X] :=
  e.polynomial.map (mapRingHom (Int.castRingHom (ZMod p)))

@[simp] theorem reduce_add (p : ℕ) (a b : BivariateIdentityExpr) :
    (a.add b).reduce p = a.reduce p + b.reduce p := Polynomial.map_add _

@[simp] theorem reduce_mul (p : ℕ) (a b : BivariateIdentityExpr) :
    (a.mul b).reduce p = a.reduce p * b.reduce p := Polynomial.map_mul _

@[simp] theorem reduce_pow (p : ℕ) (a : BivariateIdentityExpr) (n : ℕ) :
    (a.pow n).reduce p = a.reduce p ^ n := Polynomial.map_pow _ _

theorem reduce_rows_coeff (p : ℕ) (rows : List (List ℤ)) (i : ℕ) :
    ((.rows rows : BivariateIdentityExpr).reduce p).coeff i =
      (polynomialOfCoefficients (rows.getD i [])).map (Int.castRingHom (ZMod p)) := by
  simp only [reduce, polynomial, coeff_map, coeff_bivariateOfCoefficientRows, coe_mapRingHom]

theorem reduce_rows_natDegree_le (p : ℕ) (rows : List (List ℤ)) :
    ((.rows rows : BivariateIdentityExpr).reduce p).natDegree ≤ rows.length - 1 :=
  natDegree_map_le.trans (natDegree_coefficientRows_le _)

theorem reduce_natDegree_le (p : ℕ) (e : BivariateIdentityExpr) :
    (e.reduce p).natDegree ≤ e.degreeBound :=
  natDegree_map_le.trans e.natDegree_polynomial_le

@[simp] theorem reduce_rows_singleton (p : ℕ) (a : List ℤ) :
    (.rows [a] : BivariateIdentityExpr).reduce p =
      C ((polynomialOfCoefficients a).map (Int.castRingHom (ZMod p))) := by
  simp [reduce, polynomial, bivariateOfCoefficientRows, polynomialOfCoefficients]

theorem reduce_blocks (p : ℕ) (values : List (List (List ℤ))) :
    (.blocks values : BivariateIdentityExpr).reduce p = (.rows (values.map List.flatten) : BivariateIdentityExpr).reduce p := rfl

theorem reduce_eq_of_packed (p : ℕ) (a b carry : BivariateIdentityExpr)
    (step : ℕ) (base : ℤ) (hBase : base ≠ 0)
    (hA : a.degreeBound < step) (hB : b.degreeBound < step) (hCarry : carry.degreeBound < step)
    (hBound : a.coefficientBound + (b.coefficientBound + p * carry.coefficientBound) < base.natAbs)
    (hValue : a.packedValue step base =
      b.packedValue step base + (p : ℤ) * carry.packedValue step base) :
    a.reduce p = b.reduce p :=
  map_polynomial_eq_of_packed p a b carry step base hBase hA hB hCarry hBound hValue

/-- Verify a polynomial identity in an integral profile ring by checking
an integer identity with a multiple of its defining polynomial. -/
theorem map_eq_of_profile_packed (profile : List ℤ) (a b carry : BivariateIdentityExpr)
    (step : ℕ) (base : ℤ) (hBase : base ≠ 0)
    (hA : a.degreeBound < step) (hB : b.degreeBound < step) (hCarry : carry.degreeBound < step)
    (hBound : a.coefficientBound +
      (b.coefficientBound + (profile.map Int.natAbs).sum * carry.coefficientBound) < base.natAbs)
    (hValue : a.packedValue step base = b.packedValue step base +
      hornerCoefficients (base ^ step) profile * carry.packedValue step base) :
    a.polynomial.map (AdjoinRoot.mk (polynomialOfCoefficients profile)) =
      b.polynomial.map (AdjoinRoot.mk (polynomialOfCoefficients profile)) := by
  let rhs : BivariateIdentityExpr := .add b (.mul (.rows [profile]) carry)
  have hDeg : rhs.degreeBound < step := by
    simpa only [rhs, degreeBound, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, zero_add]
      using max_lt hB hCarry
  have hNorm : a.coefficientBound + rhs.coefficientBound < base.natAbs := by
    simpa only [rhs, degreeBound, coefficientBound, coefficientRowsAbsSum, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero] using hBound
  have hReplay : a.packedValue step base = rhs.packedValue step base := by
    simpa only [rhs, packedValue, packedRowsValue, List.map_cons, List.map_nil, hornerCoefficients,
      mul_zero, add_zero] using hValue
  have h := polynomial_eq_of_packed a rhs step base hBase hA hDeg hNorm hReplay
  have he : rhs.polynomial = b.polynomial + C (polynomialOfCoefficients profile) * carry.polynomial := by
    simp [rhs, polynomial, bivariateOfCoefficientRows, polynomialOfCoefficients]
  rw [h, he, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    AdjoinRoot.mk_self, map_zero, zero_mul, add_zero]

end BivariateIdentityExpr

/-- Check one product after reduction, with each integer coefficient list
stored in blocks. Power checks can reduce after each multiplication. -/
theorem modular_multiply_of_packed (p : ℕ) (a b c carry : List (List ℤ)) (base : ℤ)
    (hBase : base ≠ 0)
    (hBound : coefficientRowsAbsSum a * coefficientRowsAbsSum b +
      (coefficientRowsAbsSum c + p * coefficientRowsAbsSum carry) < base.natAbs)
    (hValue : hornerCoefficientBlocks base a * hornerCoefficientBlocks base b =
      hornerCoefficientBlocks base c + (p : ℤ) * hornerCoefficientBlocks base carry) :
    let scalar := fun xs : List (List ℤ) =>
      (polynomialOfCoefficients xs.flatten).map (Int.castRingHom (ZMod p))
    scalar a * scalar b = scalar c := by
  open BivariateIdentityExpr in
  have hBound' : (.mul (.blocks [a]) (.blocks [b]) : BivariateIdentityExpr).coefficientBound +
      ((.blocks [c] : BivariateIdentityExpr).coefficientBound +
        p * (.blocks [carry] : BivariateIdentityExpr).coefficientBound) < base.natAbs := by
    simpa only [coefficientBound, List.map_cons, List.map_nil, coefficientRowsAbsSum,
      List.sum_cons, List.sum_nil, Nat.add_zero, List.map_flatten, List.sum_flatten, List.map_map,
      Function.comp_def] using hBound
  open BivariateIdentityExpr in
  have hValue' : (.mul (.blocks [a]) (.blocks [b]) : BivariateIdentityExpr).packedValue 1 base =
      (.blocks [c] : BivariateIdentityExpr).packedValue 1 base +
        (p : ℤ) * (.blocks [carry] : BivariateIdentityExpr).packedValue 1 base := by
    simpa only [packedValue, List.map_cons, List.map_nil, hornerCoefficients, pow_one, mul_zero, add_zero]
      using hValue
  open BivariateIdentityExpr in
  have h := reduce_eq_of_packed p (.mul (.blocks [a]) (.blocks [b])) (.blocks [c]) (.blocks [carry])
    1 base hBase (by simp [degreeBound]) (by simp [degreeBound]) (by simp [degreeBound]) hBound' hValue'
  have he := congrArg (fun x : (ZMod p)[X][X] => x.eval 0) h
  simpa only [BivariateIdentityExpr.reduce_mul, BivariateIdentityExpr.reduce_blocks,
    List.map_cons, List.map_nil, BivariateIdentityExpr.reduce_rows_singleton, eval_mul, eval_C] using he

theorem modular_multiply_of_packed_balanced (p : ℕ) (a b c carry : List (List ℤ)) (base : ℤ)
    (hBase : base ≠ 0)
    (hBound : coefficientRowsAbsSum a * coefficientRowsAbsSum b +
      (coefficientRowsAbsSum c + p * coefficientRowsAbsSum carry) < base.natAbs)
    (hValue : hornerCoefficientBlocksBalanced base a * hornerCoefficientBlocksBalanced base b =
      hornerCoefficientBlocksBalanced base c + (p : ℤ) * hornerCoefficientBlocksBalanced base carry) :
    let scalar := fun xs : List (List ℤ) =>
      (polynomialOfCoefficients xs.flatten).map (Int.castRingHom (ZMod p))
    scalar a * scalar b = scalar c :=
  modular_multiply_of_packed p a b c carry base hBase hBound
    (by simpa only [hornerCoefficientBlocksBalanced_eq] using hValue)

/-- The evaluation, length and coefficient norm of one small block.
The proofs can be checked locally before combining a whole polynomial. -/
structure EvaluatedCoefficientBlock (base : ℤ) where
  coefficients : List ℤ
  value : ℤ
  length : ℕ
  norm : ℕ
  value_eq : hornerCoefficients base coefficients = value
  length_eq : coefficients.length = length
  norm_eq : (coefficients.map Int.natAbs).sum = norm

namespace EvaluatedCoefficientBlock

def coefficientLists {base : ℤ} (blocks : List (EvaluatedCoefficientBlock base)) : List (List ℤ) :=
  blocks.map EvaluatedCoefficientBlock.coefficients

def evaluatedValue {base : ℤ} (blocks : List (EvaluatedCoefficientBlock base)) : ℤ :=
  evaluateBlocksByPairs base (blocks.length.log2 + 1) (blocks.map fun b => (b.value, b.length))

def coefficientNorm {base : ℤ} (blocks : List (EvaluatedCoefficientBlock base)) : ℕ :=
  (blocks.map EvaluatedCoefficientBlock.norm).sum

theorem evaluatedValue_eq {base : ℤ} (blocks : List (EvaluatedCoefficientBlock base)) :
    evaluatedValue blocks = hornerCoefficientBlocks base (coefficientLists blocks) := by
  rw [evaluatedValue, evaluateBlocksByPairs_eq]
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
    simp only [coefficientLists, List.map_cons, evaluateBlocks, hornerCoefficientBlocks, b.value_eq, b.length_eq]
    exact congrArg (b.value + base ^ b.length * ·) ih

/-- Use an explicit number of balancing passes for kernel evaluation. -/
def evaluatedValueWithDepth {base : ℤ} (passes : ℕ) (blocks : List (EvaluatedCoefficientBlock base)) : ℤ :=
  evaluateBlocksByPairs base passes (blocks.map fun b => (b.value, b.length))

theorem evaluatedValueWithDepth_eq {base : ℤ} (passes : ℕ) (blocks : List (EvaluatedCoefficientBlock base)) :
    evaluatedValueWithDepth passes blocks = hornerCoefficientBlocks base (coefficientLists blocks) := by
  rw [← evaluatedValue_eq, evaluatedValue, evaluatedValueWithDepth,
    evaluateBlocksByPairs_eq, evaluateBlocksByPairs_eq]

theorem coefficientNorm_eq {base : ℤ} (blocks : List (EvaluatedCoefficientBlock base)) :
    coefficientNorm blocks = coefficientRowsAbsSum (coefficientLists blocks) := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
    simpa only [coefficientNorm, coefficientLists, coefficientRowsAbsSum, List.map_cons, List.sum_cons, b.norm_eq]
      using congrArg (b.norm + ·) ih

end EvaluatedCoefficientBlock

open EvaluatedCoefficientBlock in
theorem modular_multiply_of_evaluated_blocks (p : ℕ) (base : ℤ)
    (a b c carry : List (EvaluatedCoefficientBlock base)) (hBase : base ≠ 0)
    (hBound : coefficientNorm a * coefficientNorm b + (coefficientNorm c + p * coefficientNorm carry) < base.natAbs)
    (hValue : evaluatedValue a * evaluatedValue b = evaluatedValue c + (p : ℤ) * evaluatedValue carry) :
    let scalar := fun xs : List (EvaluatedCoefficientBlock base) =>
      (polynomialOfCoefficients (coefficientLists xs).flatten).map (Int.castRingHom (ZMod p))
    scalar a * scalar b = scalar c :=
  modular_multiply_of_packed p (coefficientLists a) (coefficientLists b) (coefficientLists c) (coefficientLists carry)
    base hBase (by simpa only [coefficientNorm_eq] using hBound)
    (by simpa only [evaluatedValue_eq] using hValue)

end SaariVerification
