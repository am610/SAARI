import SaariVerification.PackedPolynomialIdentity

namespace SaariVerification

open EvaluatedCoefficientBlock

/-- A bivariate expression with local certificates for the value and
coefficient norm of each stored block. -/
inductive EvaluatedBivariateIdentity (step : ℕ) (base : ℤ) where
  | rows (values : List (List (EvaluatedCoefficientBlock (base ^ step))))
  | add (a b : EvaluatedBivariateIdentity step base)
  | mul (a b : EvaluatedBivariateIdentity step base)
  | pow (a : EvaluatedBivariateIdentity step base) (n : ℕ)

namespace EvaluatedBivariateIdentity

variable {step : ℕ} {base : ℤ}

def expression : EvaluatedBivariateIdentity step base → BivariateIdentityExpr
  | .rows values => .blocks (values.map coefficientLists)
  | .add a b => .add a.expression b.expression
  | .mul a b => .mul a.expression b.expression
  | .pow a n => .pow a.expression n

def value : EvaluatedBivariateIdentity step base → ℤ
  | .rows values => hornerCoefficients base (values.map (evaluatedValueWithDepth 16))
  | .add a b => a.value + b.value
  | .mul a b => a.value * b.value
  | .pow a n => a.value ^ n

def bound : EvaluatedBivariateIdentity step base → ℕ
  | .rows values => (values.map coefficientNorm).sum
  | .add a b => a.bound + b.bound
  | .mul a b => a.bound * b.bound
  | .pow a n => a.bound ^ n

theorem value_eq (a : EvaluatedBivariateIdentity step base) : a.value = a.expression.packedValue step base := by
  induction a with
  | rows values =>
    simp only [value, expression, BivariateIdentityExpr.packedValue, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro x _
    exact evaluatedValueWithDepth_eq 16 x
  | add a b ha hb => simp only [value, expression, BivariateIdentityExpr.packedValue, ha, hb]
  | mul a b ha hb => simp only [value, expression, BivariateIdentityExpr.packedValue, ha, hb]
  | pow a n ha => simp only [value, expression, BivariateIdentityExpr.packedValue, ha]

private theorem coefficientRowsAbsSum_flatten (rows : List (List ℤ)) :
    (rows.flatten.map Int.natAbs).sum = coefficientRowsAbsSum rows := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, ih, coefficientRowsAbsSum,
      List.map_cons, List.sum_cons]

theorem bound_eq (a : EvaluatedBivariateIdentity step base) : a.bound = a.expression.coefficientBound := by
  induction a with
  | rows values =>
    simp only [bound, expression, BivariateIdentityExpr.coefficientBound, coefficientRowsAbsSum,
      List.map_map, Function.comp_def, coefficientNorm_eq]
    congr 1
    apply List.map_congr_left
    intro x _
    exact (coefficientNorm_eq x).trans (coefficientRowsAbsSum_flatten _).symm
  | add a b ha hb => simp only [bound, expression, BivariateIdentityExpr.coefficientBound, ha, hb]
  | mul a b ha hb => simp only [bound, expression, BivariateIdentityExpr.coefficientBound, ha, hb]
  | pow a n ha => simp only [bound, expression, BivariateIdentityExpr.coefficientBound, ha]

theorem reduce_eq (p : ℕ) (a b carry : EvaluatedBivariateIdentity step base) (hBase : base ≠ 0)
    (ha : a.expression.degreeBound < step) (hb : b.expression.degreeBound < step)
    (hc : carry.expression.degreeBound < step)
    (hBound : a.bound + (b.bound + p * carry.bound) < base.natAbs)
    (hValue : a.value = b.value + (p : ℤ) * carry.value) :
    a.expression.reduce p = b.expression.reduce p :=
  BivariateIdentityExpr.reduce_eq_of_packed p a.expression b.expression carry.expression step base hBase ha hb hc
    (by simpa only [bound_eq] using hBound) (by simpa only [value_eq] using hValue)

end EvaluatedBivariateIdentity

end SaariVerification
