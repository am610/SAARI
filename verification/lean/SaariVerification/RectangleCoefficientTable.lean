import SaariVerification.RectangleCoefficientRecurrence

namespace SaariVerification.RectangleCoefficientState

private abbrev PositionRow (R : Type*) := Vector (Vector R 4) 2
private abbrev InverseCubeRow (R : Type*) := Vector (Vector R 4) 4

/-- Stored scalar coefficients let every new degree reuse the preceding rows. -/
structure Table (R : Type*) where
  positions : Array (PositionRow R)
  inverseCubes : Array (InverseCubeRow R)

variable {R : Type*}

private def positionRow (v : RectanglePositionLayer R) : PositionRow R :=
  Vector.ofFn fun a => Vector.ofFn (v a)

private def inverseCubeRow (w : RectanglePairLayer R) : InverseCubeRow R :=
  Vector.ofFn fun i => Vector.ofFn (w i)

private theorem get_ofFn {m : ℕ} (f : Fin m → R) (i : Fin m) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  rw [Vector.getElem_ofFn]

variable [CommRing R]

/-- Read a materialized coefficient table as coefficient functions.
Degrees outside the table have value zero. -/
def Table.toState (T : Table R) : RectangleCoefficientState R :=
  { position := fun k a i =>
      match T.positions[k]? with
      | some row => (row.get a).get i
      | none => 0
    inverseCube := fun k i j =>
      match T.inverseCubes[k]? with
      | some row => (row.get i).get j
      | none => 0 }

/-- Store one new position row and one new reciprocal row. -/
def Table.pushCoefficients (T : Table R) (x : RectanglePositionLayer R) (w : RectanglePairLayer R) : Table R :=
  ⟨T.positions.push (positionRow x), T.inverseCubes.push (inverseCubeRow w)⟩

omit [CommRing R] in
theorem Table.pushCoefficients_size (T : Table R) (x : RectanglePositionLayer R) (w : RectanglePairLayer R) :
    (T.pushCoefficients x w).positions.size = T.positions.size + 1 ∧
      (T.pushCoefficients x w).inverseCubes.size = T.inverseCubes.size + 1 := by
  simp only [pushCoefficients, Array.size_push, and_self]

theorem Table.pushCoefficients_toState (T : Table R) (x : RectanglePositionLayer R) (w : RectanglePairLayer R) :
    (T.pushCoefficients x w).toState =
      { position := fun k => if k = T.positions.size then x else T.toState.position k
        inverseCube := fun k => if k = T.inverseCubes.size then w else T.toState.inverseCube k } := by
  ext k a i
  · by_cases hk : k = T.positions.size
    · subst k
      simp only [pushCoefficients, toState, Array.getElem?_push_size, ite_true, positionRow]
      rw [get_ofFn, get_ofFn]
    · simp only [pushCoefficients, toState, Array.getElem?_push, if_neg hk]
  · by_cases hk : k = T.inverseCubes.size
    · subst k
      simp only [pushCoefficients, toState, Array.getElem?_push_size, ite_true, inverseCubeRow]
      rw [get_ofFn, get_ofFn]
    · simp only [pushCoefficients, toState, Array.getElem?_push, if_neg hk]

/-- Compute and store each row once rather than re-evaluating it on
every later access. -/
def computeTable (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) :
    ℕ → Table R
  | 0 => ⟨#[positionRow x, positionRow v], #[inverseCubeRow c.initialInverseCube]⟩
  | n + 1 =>
    let T := computeTable x v c n
    let J := T.toState
    T.pushCoefficients (J.nextPosition c n) (J.nextInverseCube c n)

theorem computeTable_size (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) (n : ℕ) :
    (computeTable x v c n).positions.size = n + 2 ∧
      (computeTable x v c n).inverseCubes.size = n + 1 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨hp, hw⟩
    constructor <;> simp only [computeTable, Table.pushCoefficients_size, hp, hw]

/-- The materialized calculation agrees with the coefficient
recurrence at every stage. -/
theorem computeTable_toState (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R)
    (n : ℕ) : (computeTable x v c n).toState = compute x v c n := by
  induction n with
  | zero =>
    ext k a i
    · rw [compute_zero_position]
      by_cases h₀ : k = 0
      · subst k
        simp [computeTable, Table.toState, positionRow]
        rw [get_ofFn, get_ofFn]
      · by_cases h₁ : k = 1
        · subst k
          simp [computeTable, Table.toState, positionRow]
          rw [get_ofFn, get_ofFn]
        · have h : (#[positionRow x, positionRow v]).size ≤ k := by
            change 2 ≤ k
            omega
          change (match (#[positionRow x, positionRow v])[k]? with
            | some row => (row.get a).get i
            | none => 0) = _
          rw [Array.getElem?_eq_none h, if_neg h₀, if_neg h₁]
    · rw [compute_zero_inverseCube]
      by_cases h₀ : k = 0
      · subst k
        simp [computeTable, Table.toState, inverseCubeRow]
        rw [get_ofFn, get_ofFn]
      · have h : (#[inverseCubeRow c.initialInverseCube]).size ≤ k := by
          change 1 ≤ k
          omega
        change (match (#[inverseCubeRow c.initialInverseCube])[k]? with
          | some row => (row.get a).get i
          | none => 0) = _
        rw [Array.getElem?_eq_none h, if_neg h₀]
  | succ n ih =>
    have hSize := computeTable_size x v c n
    rw [computeTable, Table.pushCoefficients_toState, hSize.1, hSize.2, ih]
    ext k a i
    · by_cases hk : k = n + 2 <;> simp [compute_succ_position, hk]
    · by_cases hk : k = n + 1 <;> simp [compute_succ_inverseCube, hk]

end SaariVerification.RectangleCoefficientState
