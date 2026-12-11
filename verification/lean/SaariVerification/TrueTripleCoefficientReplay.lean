import SaariVerification.TrueTripleCoefficientStep

namespace SaariVerification.TrueTripleCoefficientTable

open scoped BigOperators

/-- A concrete row keeps previously evaluated coefficients available by array lookup. -/
structure Row (R : Type*) where
  x : R × R × R
  y : R × R × R
  p : R
  q : R
  innerCube : R × R × R
  outerCube : R × R × R
  deriving DecidableEq

private def rowZero (R : Type*) [Zero R] : Row R :=
  ⟨(0, 0, 0), (0, 0, 0), 0, 0, (0, 0, 0), (0, 0, 0)⟩

def tupleColumn {R : Type*} (t : R × R × R) : Fin 3 → R := ![t.1, t.2.1, t.2.2]

def rowAt {R : Type*} (T : TrueTripleCoefficientTable R) (j : ℕ) : Row R :=
  ⟨(T.x 0 j, T.x 1 j, T.x 2 j), (T.y 0 j, T.y 1 j, T.y 2 j), T.p j, T.q j,
    (T.innerCube 0 j, T.innerCube 1 j, T.innerCube 2 j), (T.outerCube 0 j, T.outerCube 1 j, T.outerCube 2 j)⟩

def lookupRow {R : Type*} [Zero R] (r : Array (Row R)) (j : ℕ) : Row R := r[j]?.getD (rowZero R)

def ofRows {R : Type*} [Zero R] (r : Array (Row R)) : TrueTripleCoefficientTable R where
  x i j := tupleColumn (lookupRow r j).x i
  y i j := tupleColumn (lookupRow r j).y i
  p j := (lookupRow r j).p
  q j := (lookupRow r j).q
  innerCube i j := tupleColumn (lookupRow r j).innerCube i
  outerCube i j := tupleColumn (lookupRow r j).outerCube i

theorem rowAt_ofRows {R : Type*} [Zero R] (r : Array (Row R)) (j : ℕ) : (ofRows r).rowAt j = lookupRow r j := by
  dsimp only [rowAt, ofRows]
  generalize lookupRow r j = row
  cases row
  rfl

def Row.positions {R : Type*} (r : Row R) : (R × R × R) × (R × R × R) × R × R :=
  (r.x, r.y, r.p, r.q)

theorem Row.eq_of_positions_and_cubes {R : Type*} (r s : Row R) (hp : r.positions = s.positions)
    (hi : r.innerCube = s.innerCube) (he : r.outerCube = s.outerCube) : r = s := by
  cases r
  cases s
  obtain ⟨hx, hrest⟩ := Prod.mk.inj hp
  obtain ⟨hy, hrest⟩ := Prod.mk.inj hrest
  obtain ⟨hp, hq⟩ := Prod.mk.inj hrest
  subst_vars
  rfl

set_option maxHeartbeats 10000000 in
/-- Supply the independently checked position row before computing its
inverse cubes. This lets the finite replay reuse the position arithmetic. -/
theorem rowAt_stepWith_of_positions {R : Type*} [CommRing R] (C : Scalars R) (S : Resonance R)
    (rows : Array (Row R)) (r : Row R) (n : ℕ) (hSize : rows.size = n + 1)
    (hPos : ((stepPositionsWith C S (ofRows rows) n).rowAt (n + 1)).positions = r.positions) :
    (stepWith C S (ofRows rows) n).rowAt (n + 1) =
      (stepCubesWith C (ofRows rows) (ofRows (rows.push r)) n).rowAt (n + 1) := by
  let V := stepPositionsWith C S (ofRows rows) n
  let W := ofRows (rows.push r)
  have hx₀ (i : Fin 3) : V.x i (n + 1) = tupleColumn r.x i := by
    have h := congrArg (fun v => tupleColumn v.1 i) hPos
    fin_cases i <;> exact h
  have hy₀ (i : Fin 3) : V.y i (n + 1) = tupleColumn r.y i := by
    have h := congrArg (fun v => tupleColumn v.2.1 i) hPos
    fin_cases i <;> exact h
  have hp₀ : V.p (n + 1) = r.p := congrArg (fun v => v.2.2.1) hPos
  have hq₀ : V.q (n + 1) = r.q := congrArg (fun v => v.2.2.2) hPos
  have hRead (F : Row R → R) (a : R) (ha : a = F r) :
      replaceAt (fun j => F (lookupRow rows j)) (n + 1) a = fun j => F (lookupRow (rows.push r) j) := by
    funext j
    by_cases hj : j = n + 1
    · subst j
      rw [← hSize, replaceAt, if_pos rfl, lookupRow, Array.getElem?_push_size, Option.getD_some, ha]
    · have h' : j ≠ rows.size := hSize.symm ▸ hj
      simp only [replaceAt, if_neg hj, lookupRow, Array.getElem?_push, if_neg h']
  have hx : V.x = W.x := by
    funext i
    have hv : V.x i = replaceAt ((ofRows rows).x i) (n + 1) (V.x i (n + 1)) := by
      simp only [V, stepPositionsWith, replaceAt, if_pos rfl, if_true]
    rw [hv]
    exact hRead (fun r => tupleColumn r.x i) _ (hx₀ i)
  have hy : V.y = W.y := by
    funext i
    have hv : V.y i = replaceAt ((ofRows rows).y i) (n + 1) (V.y i (n + 1)) := by
      simp only [V, stepPositionsWith, replaceAt, if_pos rfl, if_true]
    rw [hv]
    exact hRead (fun r => tupleColumn r.y i) _ (hy₀ i)
  have hp : V.p = W.p := by
    have hv : V.p = replaceAt (ofRows rows).p (n + 1) (V.p (n + 1)) := by
      simp only [V, stepPositionsWith, replaceAt, if_pos rfl, if_true]
    rw [hv]
    exact hRead Row.p _ hp₀
  have hq : V.q = W.q := by
    have hv : V.q = replaceAt (ofRows rows).q (n + 1) (V.q (n + 1)) := by
      simp only [V, stepPositionsWith, replaceAt, if_pos rfl, if_true]
    rw [hv]
    exact hRead Row.q _ hq₀
  change (stepCubesWith C (ofRows rows) V n).rowAt (n + 1) = (stepCubesWith C (ofRows rows) W n).rowAt (n + 1)
  simp only [stepCubesWith, rowAt, hx, hy, hp, hq]

/-- The finite arithmetic replay starts from a supplied leading row and
advances with the scalar fractions fixed by that row. -/
def replay {R : Type*} [CommRing R] (C : Scalars R) (S : Resonance R) (r₀ : Row R) : ℕ → Array (Row R)
  | 0 => #[r₀]
  | n + 1 =>
      let rows := replay C S r₀ n
      rows.push ((stepWith C S (ofRows rows) n).rowAt (n + 1))

theorem replay_size {R : Type*} [CommRing R] (C : Scalars R) (S : Resonance R) (r₀ : Row R) (n : ℕ) :
    (replay C S r₀ n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n h => simp only [replay, Array.size_push, h]

private theorem agreeThrough_iff_row {K : Type*} (T U : TrueTripleCoefficientTable K) (n : ℕ) :
    AgreeThrough T U n ↔ ∀ j ≤ n, T.rowAt j = U.rowAt j := by
  constructor
  · intro h j hj
    simp only [rowAt, h.x _ _ hj, h.y _ _ hj, h.p _ hj, h.q _ hj, h.innerCube _ _ hj, h.outerCube _ _ hj]
  · intro h
    have project (f : Row K → K × K × K) (j : ℕ) (hj : j ≤ n) (i : Fin 3) :
        tupleColumn (f (T.rowAt j)) i = tupleColumn (f (U.rowAt j)) i := congrArg (fun a => tupleColumn (f a) i) (h j hj)
    refine ⟨fun i j hj => ?_, fun i j hj => ?_, fun j hj => congrArg Row.p (h j hj),
      fun j hj => congrArg Row.q (h j hj), fun i j hj => ?_, fun i j hj => ?_⟩
    · fin_cases i <;> first | exact project Row.x j hj 0 | exact project Row.x j hj 1 | exact project Row.x j hj 2
    · fin_cases i <;> first | exact project Row.y j hj 0 | exact project Row.y j hj 1 | exact project Row.y j hj 2
    · fin_cases i <;> first | exact project Row.innerCube j hj 0 | exact project Row.innerCube j hj 1 | exact project Row.innerCube j hj 2
    · fin_cases i <;> first | exact project Row.outerCube j hj 0 | exact project Row.outerCube j hj 1 | exact project Row.outerCube j hj 2

set_option maxHeartbeats 14500000 in
/-- The materialized replay recovers all the genuine jet rows through the
chosen truncation order. -/
theorem replay_agrees {K : Type*} [Field K] [CharZero K] (T : TrueTripleCoefficientTable K)
    (hT : T.SatisfiesRecurrence) (S : Resonance K) (h₂ : ∀ i, S.x₂ i = T.x i 2 ∧ S.y₂ i = T.y i 2)
    (h₃ : S.p₃ = T.p 3 ∧ S.q₃ = T.q 3) (n : ℕ) :
    AgreeThrough T (ofRows (replay (Scalars.ofField T) S (T.rowAt 0) n)) n := by
  let C := Scalars.ofField T
  induction n with
  | zero =>
    apply (agreeThrough_iff_row _ _ _).mpr
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj, rowAt_ofRows]
    rfl
  | succ n h =>
    let rows := replay C S (T.rowAt 0) n
    let updated := stepWith C S (ofRows rows) n
    have hSize : rows.size = n + 1 := replay_size C S (T.rowAt 0) n
    have hStep := stepWith_congr h S
    rw [stepWith_recurrence T hT S h₂ h₃] at hStep
    apply (agreeThrough_iff_row _ _ _).mpr
    intro j hj
    rw [replay, rowAt_ofRows]
    change T.rowAt j = lookupRow (rows.push (updated.rowAt (n + 1))) j
    obtain hl | he := Nat.lt_or_eq_of_le hj
    · rw [show lookupRow (rows.push (updated.rowAt (n + 1))) j = lookupRow rows j by
        have hh : j ≠ rows.size := by omega
        simp only [lookupRow, Array.getElem?_push, if_neg hh]]
      rw [← rowAt_ofRows]
      exact (agreeThrough_iff_row _ _ _).mp h j (by omega)
    · subst j
      rw [← hSize, lookupRow, Array.getElem?_push_size, Option.getD_some, hSize]
      exact (agreeThrough_iff_row _ _ _).mp hStep (n + 1) le_rfl

theorem inertiaCoeff_agree {K : Type*} [Field K] {T U : TrueTripleCoefficientTable K}
    {j : ℕ} (h : AgreeThrough T U j) : T.inertiaCoeff j = U.inertiaCoeff j := by
  unfold inertiaCoeff
  rw [convolution_congr h.p h.q]
  congr 1
  split_ifs <;> try rfl
  apply Finset.sum_congr rfl
  intro i _
  exact convolution_congr (fun l hl => h.x i l (hl.trans (Nat.sub_le _ _)))
    (fun l hl => h.y i l (hl.trans (Nat.sub_le _ _)))

def mapTuple {R S : Type*} (f : R → S) (t : R × R × R) : S × S × S :=
  (f t.1, f t.2.1, f t.2.2)

def Row.map {R S : Type*} (f : R → S) (r : Row R) : Row S :=
  ⟨mapTuple f r.x, mapTuple f r.y, f r.p, f r.q, mapTuple f r.innerCube, mapTuple f r.outerCube⟩

section Map

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

private theorem rowAt_map (T : TrueTripleCoefficientTable R) (j : ℕ) :
    (T.rowAt j).map f = (T.map f).rowAt j := rfl

private theorem lookupRow_map (rows : Array (Row R)) (j : ℕ) :
    (lookupRow rows j).map f = lookupRow (rows.map (Row.map f)) j := by
  unfold lookupRow
  rw [Array.getElem?_map]
  cases rows[j]? with
  | none => simp only [Option.map_none, Option.getD_none, rowZero, Row.map, mapTuple, map_zero]; rfl
  | some r => rfl

theorem ofRows_map (rows : Array (Row R)) :
    (ofRows rows).map f = ofRows (rows.map (Row.map f)) := by
  have hm (t : R × R × R) (i : Fin 3) : f (tupleColumn t i) = tupleColumn (mapTuple f t) i := by
    fin_cases i <;> rfl
  simp only [ofRows, map, ← lookupRow_map f, Row.map, hm]

/-- A ring evaluation can be performed after the replay, row by row. -/
theorem replay_map (C : Scalars R) (S₀ : Resonance R) (r₀ : Row R) (n : ℕ) :
    (replay C S₀ r₀ n).map (Row.map f) = replay (C.map f) (S₀.map f) (r₀.map f) n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [replay, Array.map_push, rowAt_map, map_stepWith, ofRows_map, h, replay]

/-- Evaluate one inertia coefficient in the same arithmetic ring as the table. -/
def inertiaWith (T : TrueTripleCoefficientTable R) (j : ℕ) : R :=
  12 * powerSeriesConvolutionCoeff T.p T.q j +
    if 4 ≤ j then ∑ i, powerSeriesConvolutionCoeff (T.x i) (T.y i) (j - 4) else 0

theorem inertiaWith_map (T : TrueTripleCoefficientTable R) (j : ℕ) :
    f (inertiaWith T j) = inertiaWith (T.map f) j := by
  have hc (p q : ℕ → R) (d : ℕ) : f (powerSeriesConvolutionCoeff p q d) =
      powerSeriesConvolutionCoeff (f ∘ p) (f ∘ q) d := by
    simp only [powerSeriesConvolutionCoeff, map_mul, map_sum, Function.comp_apply]
  simp only [inertiaWith, map_add, map_mul, map_ofNat, map, hc]
  split_ifs
  · simp only [map_sum, hc]; rfl
  · rw [map_zero]; rfl

end Map

end SaariVerification.TrueTripleCoefficientTable
