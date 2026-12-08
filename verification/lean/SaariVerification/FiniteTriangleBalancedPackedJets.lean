import SaariVerification.FiniteTriangleQuadraticJetReplay

namespace SaariVerification.QuadraticJetReplay

open BivariateIdentityExpr

/-- Add two shape coefficient vectors, shifting the second in the slope. -/
private def addShift (k : ℤ) : List ℤ → List ℤ → List ℤ
  | [], ys => ys.map (k * ·)
  | x::xs, [] => x::xs
  | x::xs, y::ys => (x+k*y)::addShift k xs ys

private theorem eval_scaled (t k : ℤ) (xs : List ℤ) :
    hornerCoefficients t (xs.map (k * ·)) = k * hornerCoefficients t xs := by
  induction xs with
  | nil => simp [hornerCoefficients]
  | cons x xs ih => simp only [List.map_cons, hornerCoefficients, ih]; ring

private theorem eval_addShift (t k : ℤ) (xs ys : List ℤ) :
    hornerCoefficients t (addShift k xs ys) =
      hornerCoefficients t xs + k * hornerCoefficients t ys := by
  induction xs generalizing ys with
  | nil => simp [addShift, hornerCoefficients, eval_scaled]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addShift, hornerCoefficients]
    | cons y ys =>
      simp only [addShift, hornerCoefficients, ih]
      ring

private def blockValue (s t : ℤ) : List (List ℤ × ℕ) → ℤ
  | [] => 0
  | (xs,n)::zs => hornerCoefficients t xs + s^n * blockValue s t zs

private def merge (s : ℤ) : List (List ℤ × ℕ) → List (List ℤ × ℕ)
  | (xs,n)::(ys,m)::zs => (addShift (s^n) xs ys,n+m)::merge s zs
  | zs => zs

private theorem eval_merge (s t : ℤ) : ∀ bs, blockValue s t (merge s bs) = blockValue s t bs
  | [] => rfl
  | [a] => rfl
  | (x,n)::(y,m)::bs => by
    simp only [merge, blockValue, eval_addShift, eval_merge s t bs, pow_add]
    ring

private def reduceBlocks (s t : ℤ) : ℕ → List (List ℤ × ℕ) → ℤ
  | 0, bs => blockValue s t bs
  | _+1, [] => 0
  | _+1, [(xs,_)] => hornerCoefficients t xs
  | n+1, b::c::bs => reduceBlocks s t n (merge s (b::c::bs))

private theorem eval_reduceBlocks (s t : ℤ) (n : ℕ) (bs : List (List ℤ × ℕ)) :
    reduceBlocks s t n bs = blockValue s t bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      cases b with | mk b d =>
        cases bs with
        | nil => simp [reduceBlocks,blockValue]
        | cons c bs => rw [reduceBlocks, ih, eval_merge]

def balancedRows (s t : ℤ) (xs : List (List ℤ)) : ℤ :=
  reduceBlocks s t 12 (xs.map (fun c => (c,1)))

theorem balancedRows_eq (s t : ℤ) (xs : List (List ℤ)) :
    balancedRows s t xs = hornerCoefficients s (xs.map (hornerCoefficients t)) := by
  rw [balancedRows, eval_reduceBlocks]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, blockValue, pow_one, hornerCoefficients, ih]

def balancedValue (step : ℕ) (b : ℤ) : BivariateIdentityExpr → ℤ
  | .rows xs => balancedRows b (b^step) xs
  | .blocks xs => balancedRows b (b^step) (xs.map List.flatten)
  | .add x y => balancedValue step b x + balancedValue step b y
  | .mul x y => balancedValue step b x * balancedValue step b y
  | .pow x n => balancedValue step b x ^ n

theorem balancedValue_eq (step : ℕ) (b : ℤ) (e : BivariateIdentityExpr) :
    balancedValue step b e = e.packedValue step b := by
  induction e with
  | rows xs => exact balancedRows_eq _ _ _
  | blocks xs =>
    simp only [balancedValue, balancedRows_eq, List.map_map, packedValue]
    congr 1
    apply List.map_congr_left
    intro x _
    exact (hornerCoefficientBlocks_eq _ x).symm
  | add x y hx hy => simp only [balancedValue, packedValue, hx, hy]
  | mul x y hx hy => simp only [balancedValue, packedValue, hx, hy]
  | pow x n hx => simp only [balancedValue, packedValue, hx]

theorem packed_value_eq_balanced {K : Type*} [Field K] (a q : K) (profile : List ℤ)
    (ha : (polynomialOfCoefficients profile).eval₂ (Int.castRingHom K) a = 0)
    (x y carry : BivariateIdentityExpr) (step : ℕ) (base : ℤ) (hn : base ≠ 0)
    (hx : x.degreeBound < step) (hy : y.degreeBound < step) (hc : carry.degreeBound < step)
    (hb : x.coefficientBound + (y.coefficientBound + (profile.map Int.natAbs).sum * carry.coefficientBound) < base.natAbs)
    (hv : balancedValue step base x = balancedValue step base y +
      hornerCoefficients (base^step) profile * balancedValue step base carry) :
    value a q x = value a q y := by
  apply packed_value_eq a q profile ha x y carry step base hn hx hy hc hb
  simpa only [balancedValue_eq] using hv

end SaariVerification.QuadraticJetReplay
