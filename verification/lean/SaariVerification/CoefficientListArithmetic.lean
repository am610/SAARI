import SaariVerification.CoefficientListReplay

namespace SaariVerification

namespace CoefficientList

variable {A : Type*}

def add (addCoeff : A → A → A) : List A → List A → List A
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addCoeff x y :: add addCoeff xs ys

def mul (addCoeff mulCoeff : A → A → A) (zeroCoeff : A) : List A → List A → List A
  | [], _ => []
  | x :: xs, ys => add addCoeff (ys.map (mulCoeff x)) (zeroCoeff :: mul addCoeff mulCoeff zeroCoeff xs ys)

def trim [DecidableEq A] (zeroCoeff : A) : List A → List A
  | [] => []
  | x :: xs =>
    match trim zeroCoeff xs with
    | [] => if x = zeroCoeff then [] else [x]
    | y :: ys => x :: y :: ys

section Evaluation

variable {R : Type*} [CommSemiring R]

theorem horner_map_add (addCoeff : A → A → A) (f : A → R)
    (hf : ∀ x y, f (addCoeff x y) = f x + f y) (n : R) (xs ys : List A) :
    hornerCoefficients n ((add addCoeff xs ys).map f) =
      hornerCoefficients n (xs.map f) + hornerCoefficients n (ys.map f) := by
  induction xs generalizing ys with
  | nil => simp [add, hornerCoefficients]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add, hornerCoefficients]
    | cons y ys =>
      simp only [add, List.map_cons, hornerCoefficients, hf, ih]
      ring

theorem horner_map_mul (addCoeff mulCoeff : A → A → A) (zeroCoeff : A) (f : A → R)
    (hAdd : ∀ x y, f (addCoeff x y) = f x + f y) (hMul : ∀ x y, f (mulCoeff x y) = f x * f y)
    (hZero : f zeroCoeff = 0) (n : R) (xs ys : List A) :
    hornerCoefficients n ((mul addCoeff mulCoeff zeroCoeff xs ys).map f) =
      hornerCoefficients n (xs.map f) * hornerCoefficients n (ys.map f) := by
  have hScale (x : A) : ∀ ys : List A, hornerCoefficients n ((ys.map (mulCoeff x)).map f) =
      f x * hornerCoefficients n (ys.map f) := by
    intro ys
    induction ys with
    | nil => simp [hornerCoefficients]
    | cons y ys ih =>
      simp only [List.map_cons, hornerCoefficients, hMul, ih]
      ring
  induction xs with
  | nil => simp [mul, hornerCoefficients]
  | cons x xs ih =>
    simp only [mul, horner_map_add _ _ hAdd, hScale, List.map_cons, hornerCoefficients, hZero, ih]
    ring

theorem horner_map_trim [DecidableEq A] (zeroCoeff : A) (f : A → R) (hZero : f zeroCoeff = 0)
    (n : R) (xs : List A) :
    hornerCoefficients n ((trim zeroCoeff xs).map f) = hornerCoefficients n (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases ht : trim zeroCoeff xs with
    | nil =>
      have hz : hornerCoefficients n (xs.map f) = 0 := by simpa [ht, hornerCoefficients] using ih.symm
      by_cases hx : x = zeroCoeff <;>
        simp [trim, ht, hx, hZero, hornerCoefficients, hz]
    | cons y ys =>
      simpa only [trim, ht, List.map_cons, hornerCoefficients] using
        congrArg (fun v => f x + n * v) ih

end Evaluation

def intAdd : List ℤ → List ℤ → List ℤ := add (· + ·)

def intMul : List ℤ → List ℤ → List ℤ := mul (· + ·) (· * ·) 0

def intEval (x : ℝ) (cs : List ℤ) : ℝ := hornerCoefficients x (cs.map Int.cast)

theorem intEval_add (x : ℝ) (cs ds : List ℤ) :
    intEval x (intAdd cs ds) = intEval x cs + intEval x ds :=
  horner_map_add (· + ·) Int.cast (fun i j => Int.cast_add i j) x cs ds

theorem intEval_mul (x : ℝ) (cs ds : List ℤ) :
    intEval x (intMul cs ds) = intEval x cs * intEval x ds :=
  horner_map_mul (· + ·) (· * ·) 0 Int.cast (fun i j => Int.cast_add i j)
    (fun i j => Int.cast_mul i j) Int.cast_zero x cs ds

def rowsAdd : List (List ℤ) → List (List ℤ) → List (List ℤ) := add intAdd

def rowsMul : List (List ℤ) → List (List ℤ) → List (List ℤ) := mul intAdd intMul []

def rowsEval (z u : ℝ) (rows : List (List ℤ)) : ℝ := hornerCoefficients u (rows.map (intEval z))

theorem rowsEval_add (z u : ℝ) (as bs : List (List ℤ)) :
    rowsEval z u (rowsAdd as bs) = rowsEval z u as + rowsEval z u bs :=
  horner_map_add intAdd (intEval z) (intEval_add z) u as bs

theorem rowsEval_mul (z u : ℝ) (as bs : List (List ℤ)) :
    rowsEval z u (rowsMul as bs) = rowsEval z u as * rowsEval z u bs :=
  horner_map_mul intAdd intMul [] (intEval z) (intEval_add z) (intEval_mul z) rfl u as bs

def normalizeRows (rows : List (List ℤ)) : List (List ℤ) := trim [] (rows.map (trim 0))

theorem intEval_trim (z : ℝ) (cs : List ℤ) : intEval z (trim 0 cs) = intEval z cs :=
  horner_map_trim 0 Int.cast Int.cast_zero z cs

theorem rowsEval_normalize (z u : ℝ) (rows : List (List ℤ)) :
    rowsEval z u (normalizeRows rows) = rowsEval z u rows := by
  simp only [normalizeRows, rowsEval, horner_map_trim [] (intEval z) rfl, List.map_map,
    Function.comp_def, intEval_trim]

end CoefficientList

end SaariVerification
