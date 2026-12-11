import SaariVerification.FiniteTriangleAngularPackedRows
import SaariVerification.PolynomialBivariateInterpolation

namespace SaariVerification.QuadraticJetReplay

open Polynomial BivariateIdentityExpr

noncomputable def value {K : Type*} [Field K] (a q : K) (e : BivariateIdentityExpr) : K :=
  e.polynomial.eval₂ (eval₂RingHom (Int.castRingHom K) a) q

@[simp] theorem value_rows {K : Type*} [Field K] (a q : K) (cs : List (List ℤ)) :
    value a q (.rows cs) = (triangleAngularExactRow a cs).eval q := by
  rw [value, ← eval_map, polynomial, bivariateOfCoefficientRows, map_polynomialOfCoefficients,
    List.map_map, triangleAngularExactRow]
  rfl

@[simp] theorem value_add {K : Type*} [Field K] (a q : K) (x y : BivariateIdentityExpr) :
    value a q (.add x y) = value a q x + value a q y := eval₂_add _ _
@[simp] theorem value_mul {K : Type*} [Field K] (a q : K) (x y : BivariateIdentityExpr) :
    value a q (.mul x y) = value a q x * value a q y := eval₂_mul _ _
@[simp] theorem value_pow {K : Type*} [Field K] (a q : K) (x : BivariateIdentityExpr) (n : ℕ) :
    value a q (.pow x n) = value a q x ^ n := eval₂_pow _ _ _
@[simp] theorem value_scalar {K : Type*} [Field K] (a q : K) (w : ℤ) :
    value a q (.rows [[w]]) = (w : K) := by
  rw [value_rows]
  simp only [triangleAngularExactRow, List.map_cons, List.map_nil, polynomialOfCoefficients,
    mul_zero, add_zero, eval₂_C, eval_C, Int.coe_castRingHom]

/-- Evaluate an array of slope-polynomial coefficient rows at an integer scale. -/
def atScale (h : ℤ) : List (List (List ℤ)) → BivariateIdentityExpr
  | [] => .rows []
  | r::rs => .add (.rows r) (.mul (.rows [[h]]) (atScale h rs))

noncomputable def scalePolynomial {K : Type*} [Field K] (a q : K) (rows : List (List (List ℤ))) : K[X] :=
  polynomialOfCoefficients (rows.map fun cs => (triangleAngularExactRow a cs).eval q)

theorem scale_degree {K : Type*} [Field K] (a q : K) (rows : List (List (List ℤ))) (n : ℕ)
    (hn : rows.length ≤ n+1) : (scalePolynomial a q rows).natDegree ≤ n :=
  natDegree_polynomialOfCoefficients_le _ n (by simpa using hn)

theorem atScale_value {K : Type*} [Field K] (a q : K) (h : ℤ) (rows : List (List (List ℤ))) :
    value a q (atScale h rows) = (scalePolynomial a q rows).eval (h : K) := by
  induction rows with
  | nil => simp [atScale, scalePolynomial, triangleAngularExactRow, polynomialOfCoefficients]
  | cons x xs ih =>
    simp only [atScale, value_add, value_mul, value_scalar, value_rows, ih, scalePolynomial,
      List.map_cons, polynomialOfCoefficients, eval_add, eval_mul, eval_C, eval_X]
    rw [← value_rows a q [[h]], value_scalar]

def subExpr (x y : BivariateIdentityExpr) := add x (mul (.rows [[-1]]) y)
def quadExpr (a b c d e f : BivariateIdentityExpr) :=
  subExpr (pow (subExpr (mul a f) (mul c d)) 2)
    (mul (subExpr (mul a e) (mul b d)) (subExpr (mul b f) (mul c e)))

def quadratic {R : Type*} [CommRing R] (a b c d e f : R) :=
  (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e)

theorem quadratic_degree {K : Type*} [Field K] {a b c d e f : K[X]}
    (ha : a.natDegree ≤ 3) (hb : b.natDegree ≤ 3) (hc : c.natDegree ≤ 3)
    (hd : d.natDegree ≤ 3) (he : e.natDegree ≤ 3) (hf : f.natDegree ≤ 3) :
    (quadratic a b c d e f).natDegree ≤ 12 := by
  have pair {x y u v : K[X]} (hx : x.natDegree ≤ 3) (hy : y.natDegree ≤ 3)
      (hu : u.natDegree ≤ 3) (hv : v.natDegree ≤ 3) : (x*y-u*v).natDegree ≤ 6 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hx hy))
      (natDegree_mul_le.trans (Nat.add_le_add hu hv)))
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le_of_le 2 (pair ha hf hc hd))
    (natDegree_mul_le.trans (Nat.add_le_add (pair ha he hb hd) (pair hb hf hc he))))

theorem quadratic_zero {K : Type*} [Field K] (a b c d e f ℓ : K)
    (h₁ : a*ℓ^2+b*ℓ+c=0) (h₂ : d*ℓ^2+e*ℓ+f=0) : quadratic a b c d e f = 0 := by
  have hV : a*f-c*d = -ℓ*(a*e-b*d) := by linear_combination a*h₂-d*h₁
  have hW : b*f-c*e = ℓ^2*(a*e-b*d) := by linear_combination b*h₂-e*h₁
  rw [quadratic, hV, hW]
  ring

theorem value_quad {K : Type*} [Field K] (a q : K) (x y z u v w : BivariateIdentityExpr) :
    value a q (quadExpr x y z u v w) = quadratic (value a q x) (value a q y) (value a q z)
      (value a q u) (value a q v) (value a q w) := by
  simp only [quadExpr, subExpr, value_mul, value_add, value_pow, value_scalar, Int.cast_neg, Int.cast_one, quadratic]
  ring

theorem packed_value_eq {K : Type*} [Field K] (a q : K) (profile : List ℤ)
    (ha : (polynomialOfCoefficients profile).eval₂ (Int.castRingHom K) a = 0)
    (x y carry : BivariateIdentityExpr) (step : ℕ) (base : ℤ) (hn : base ≠ 0)
    (hx : x.degreeBound < step) (hy : y.degreeBound < step) (hc : carry.degreeBound < step)
    (hb : x.coefficientBound + (y.coefficientBound + (profile.map Int.natAbs).sum * carry.coefficientBound) < base.natAbs)
    (hv : x.packedValue step base = y.packedValue step base + hornerCoefficients (base^step) profile * carry.packedValue step base) :
    value a q x = value a q y := by
  have he := map_eq_of_profile_packed profile x y carry step base hn hx hy hc hb hv
  let f := AdjoinRoot.lift (Int.castRingHom K) a ha
  have hl : f.comp (AdjoinRoot.mk (polynomialOfCoefficients profile)) = eval₂RingHom (Int.castRingHom K) a :=
    RingHom.ext fun p => AdjoinRoot.lift_mk ha p
  have h := congrArg (Polynomial.map f) he
  simp only [Polynomial.map_map, hl] at h
  simpa only [eval_map, value] using congrArg (Polynomial.eval q) h

theorem interpolate {K : Type*} [Field K] [CharZero K] (p q : K[X]) (d : ℕ)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (he : ∀ i : Fin (d+1), p.eval (i.val : K) = q.eval (i.val : K)) : p=q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p-q) (f := fun i : Fin (d+1) => (i.val : K))
  · intro i j h
    exact Fin.ext (Nat.cast_injective h)
  · intro i
    rw [eval_sub, he i, sub_self]
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le ((natDegree_sub_le p q).trans (max_le hp hq))

theorem assemble22 {K : Type*} [Field K] [CharZero K] (a q : K)
    (x y z u v w G : List (List (List ℤ))) (B : List (List ℤ)) (L R : ℤ)
    (hx : x.length ≤ 4) (hy : y.length ≤ 4) (hz : z.length ≤ 4) (hu : u.length ≤ 4)
    (hv : v.length ≤ 4) (hw : w.length ≤ 4) (hG : G.length ≤ 9)
    (H : ∀ i : Fin 13, let h : ℤ := i.val
      value a q (.mul (.rows [[L]]) (quadExpr (atScale h x) (atScale h y) (atScale h z)
        (atScale h u) (atScale h v) (atScale h w))) =
      value a q (.mul (.rows [[R]]) (.mul (.rows B) (atScale h G)))) :
    C (L : K) * quadratic (scalePolynomial a q x) (scalePolynomial a q y) (scalePolynomial a q z)
        (scalePolynomial a q u) (scalePolynomial a q v) (scalePolynomial a q w) =
      C ((R : K) * (triangleAngularExactRow a B).eval q) * scalePolynomial a q G := by
  apply interpolate _ _ 12
  · apply (natDegree_C_mul_le _ _).trans
    exact quadratic_degree (scale_degree _ _ _ 3 hx) (scale_degree _ _ _ 3 hy) (scale_degree _ _ _ 3 hz)
      (scale_degree _ _ _ 3 hu) (scale_degree _ _ _ 3 hv) (scale_degree _ _ _ 3 hw)
  · exact (natDegree_C_mul_le _ _).trans ((scale_degree _ _ _ 8 hG).trans (by decide))
  · intro i
    have hh := H i
    dsimp only at hh
    simp only [value_mul, value_quad, atScale_value, value_scalar, Int.cast_natCast] at hh
    rw [value_rows] at hh
    simpa only [quadratic, eval_mul, eval_add, eval_sub, eval_pow, eval_C, mul_assoc] using hh

end SaariVerification.QuadraticJetReplay
