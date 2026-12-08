import SaariVerification.FiniteTriangleJetCalculator

namespace SaariVerification.TriangleJetCoefficients

/- The tuple stores actual scalars so later degrees reuse the evaluated entries. -/
structure Row (K : Type*) where
  x : K × K × K
  y : K × K × K
  wPlus : K
  wMinus : K
  r : K × K × K
  e : K × K × K
  deriving DecidableEq

private def zeroRow (K : Type*) [Zero K] : Row K :=
  ⟨(0, 0, 0), (0, 0, 0), 0, 0, (0, 0, 0), (0, 0, 0)⟩

private def tripleToFin {K : Type*} (p : K × K × K) : Fin 3 → K := ![p.1, p.2.1, p.2.2]

def rowAt {K : Type*} (P : TriangleJetCoefficients K) (j : ℕ) : Row K :=
  ⟨(P.x 0 j, P.x 1 j, P.x 2 j), (P.y 0 j, P.y 1 j, P.y 2 j),
    P.wPlus j, P.wMinus j, (P.r 0 j, P.r 1 j, P.r 2 j), (P.e 0 j, P.e 1 j, P.e 2 j)⟩

private def lookupRow {K : Type*} [Zero K] (T : Array (Row K)) (j : ℕ) : Row K :=
  T[j]?.getD (zeroRow K)

def ofReplayTable {K : Type*} [Zero K] (T : Array (Row K)) : TriangleJetCoefficients K where
  x i j := tripleToFin (lookupRow T j).x i
  y i j := tripleToFin (lookupRow T j).y i
  wPlus j := (lookupRow T j).wPlus
  wMinus j := (lookupRow T j).wMinus
  r i j := tripleToFin (lookupRow T j).r i
  e i j := tripleToFin (lookupRow T j).e i

theorem rowAt_ofReplayTable {K : Type*} [Zero K] (T : Array (Row K)) (j : ℕ) :
    (ofReplayTable T).rowAt j = lookupRow T j := by
  dsimp only [rowAt, ofReplayTable]
  generalize lookupRow T j = row
  cases row
  rfl

private theorem agreeThrough_iff_rowAt {K : Type*} (m : ℕ) (P Q : TriangleJetCoefficients K) :
    AgreeThrough m P Q ↔ ∀ j ≤ m, P.rowAt j = Q.rowAt j := by
  constructor
  · intro h j hj
    simp only [rowAt, h.x _ _ hj, h.y _ _ hj, h.wPlus _ hj, h.wMinus _ hj, h.r _ _ hj, h.e _ _ hj]
  · intro h
    have hX (i : Fin 3) (j : ℕ) (hj : j ≤ m) : P.x i j = Q.x i j := by
      have he := congrArg Row.x (h j hj)
      fin_cases i
      · exact congrArg Prod.fst he
      · exact congrArg (fun v => v.2.1) he
      · exact congrArg (fun v => v.2.2) he
    have hY (i : Fin 3) (j : ℕ) (hj : j ≤ m) : P.y i j = Q.y i j := by
      have he := congrArg Row.y (h j hj)
      fin_cases i
      · exact congrArg Prod.fst he
      · exact congrArg (fun v => v.2.1) he
      · exact congrArg (fun v => v.2.2) he
    have hR (i : Fin 3) (j : ℕ) (hj : j ≤ m) : P.r i j = Q.r i j := by
      have he := congrArg Row.r (h j hj)
      fin_cases i
      · exact congrArg Prod.fst he
      · exact congrArg (fun v => v.2.1) he
      · exact congrArg (fun v => v.2.2) he
    have hE (i : Fin 3) (j : ℕ) (hj : j ≤ m) : P.e i j = Q.e i j := by
      have he := congrArg Row.e (h j hj)
      fin_cases i
      · exact congrArg Prod.fst he
      · exact congrArg (fun v => v.2.1) he
      · exact congrArg (fun v => v.2.2) he
    exact ⟨hX, hY, fun j hj => congrArg Row.wPlus (h j hj), fun j hj => congrArg Row.wMinus (h j hj), hR, hE⟩

/-- Materialize a jet row before advancing to the next order. -/
def calculateReplayTable {K : Type*} [Field K] (S : TriangleJetSeed K) : ℕ → Array (Row K)
  | 0 => #[(ofSeed S).rowAt 0]
  | m + 1 =>
      let previous := calculateReplayTable S m
      previous.push ((step S (ofReplayTable previous) m).rowAt (m + 1))

/-- Materialize the recurrence with supplied scalar fractions and no division
in the coefficient ring. -/
def calculateWithReplayTable {R : Type*} [CommRing R] (C : TriangleJetScalars R) (S : TriangleJetSeed R) :
    ℕ → Array (Row R)
  | 0 => #[(ofSeed S).rowAt 0]
  | m + 1 =>
      let previous := calculateWithReplayTable C S m
      previous.push ((stepWith C S (ofReplayTable previous) m).rowAt (m + 1))

theorem calculateWithReplayTable_eq_ofField {K : Type*} [Field K]
    (C : TriangleJetScalars K) (hC : C = TriangleJetScalars.ofField K) (S : TriangleJetSeed K) (m : ℕ) :
    calculateWithReplayTable C S m = calculateReplayTable S m := by
  subst C
  induction m with
  | zero => rfl
  | succ m hm => rw [calculateWithReplayTable, hm, stepWith_ofField, calculateReplayTable]

theorem calculateWithReplayTable_size {K : Type*} [CommRing K] (C : TriangleJetScalars K) (S : TriangleJetSeed K) (m : ℕ) :
    (calculateWithReplayTable C S m).size = m + 1 := by
  induction m with
  | zero => rfl
  | succ m hm => simp only [calculateWithReplayTable, Array.size_push, hm]

theorem calculateWithReplayTable_agrees {K : Type*} [CommRing K] (C : TriangleJetScalars K) (S : TriangleJetSeed K) (m : ℕ) :
    AgreeThrough m (ofReplayTable (calculateWithReplayTable C S m)) (calculateWith C S m) := by
  induction m with
  | zero =>
    apply (agreeThrough_iff_rowAt _ _ _).mpr
    intro j hj
    have h : j = 0 := by omega
    subst j
    rw [rowAt_ofReplayTable]
    rfl
  | succ m hm =>
    let P := calculateWithReplayTable C S m
    let r := (stepWith C S (ofReplayTable P) m).rowAt (m + 1)
    have hsize : P.size = m + 1 := calculateWithReplayTable_size C S m
    apply (agreeThrough_iff_rowAt _ _ _).mpr
    intro j hj
    have hNew := (agreeThrough_iff_rowAt _ _ _).mp (stepWith_congr C S hm)
    by_cases he : j = m + 1
    · subst j
      rw [calculateWithReplayTable, rowAt_ofReplayTable]
      change lookupRow (P.push r) (m + 1) = _
      rw [← hsize, lookupRow, Array.getElem?_push_size, Option.getD_some, hsize, calculateWith]
      exact hNew _ le_rfl
    · have hOld : j ≤ m := by omega
      have hl : j < P.size := by omega
      rw [calculateWithReplayTable, rowAt_ofReplayTable]
      change lookupRow (P.push r) j = _
      have he : lookupRow (P.push r) j = lookupRow P j := by
        simp only [lookupRow, Array.getElem?_push, if_neg hl.ne]
      rw [he, ← rowAt_ofReplayTable]
      exact ((agreeThrough_iff_rowAt _ _ _).mp hm j hOld).trans
        (((agreeThrough_iff_rowAt _ _ _).mp (calculateWith_agrees_earlier C S (Nat.le_succ m))) j hOld).symm

theorem calculateReplayTable_size {K : Type*} [Field K] (S : TriangleJetSeed K) (m : ℕ) :
    (calculateReplayTable S m).size = m + 1 := by
  simpa only [calculateWithReplayTable_eq_ofField _ rfl] using
    calculateWithReplayTable_size (TriangleJetScalars.ofField K) S m

theorem calculateReplayTable_agrees {K : Type*} [Field K] (S : TriangleJetSeed K) (m : ℕ) :
    AgreeThrough m (ofReplayTable (calculateReplayTable S m)) (calculate S m) := by
  simpa only [calculateWithReplayTable_eq_ofField _ rfl, calculateWith_ofField] using
    calculateWithReplayTable_agrees (TriangleJetScalars.ofField K) S m

/-- Equality of a jet prefix can be checked one stored row at a time. -/
theorem agrees_iff_checked_rows {K : Type*} (n : ℕ) (P Q : TriangleJetCoefficients K) :
    AgreeThrough n P Q ↔ ∀ j ≤ n, P.rowAt j = Q.rowAt j := agreeThrough_iff_rowAt n P Q

/-- A table can extend an already certified prefix by one Newtonian row. -/
theorem extend_verified_row {R : Type*} [CommRing R] (C : TriangleJetScalars R) (S : TriangleJetSeed R)
    (P : TriangleJetCoefficients R) (m : ℕ) (h : AgreeThrough m P (calculateWith C S m))
    (hr : P.rowAt (m+1) = (stepWith C S P m).rowAt (m+1)) :
    AgreeThrough (m+1) P (calculateWith C S (m+1)) := by
  have hNew := (agreeThrough_iff_rowAt _ _ _).mp (stepWith_congr C S h) (m+1) le_rfl
  apply (agreeThrough_iff_rowAt _ _ _).mpr
  intro j hj
  by_cases he : j = m+1
  · subst j
    exact hr.trans hNew
  · have hOld : j ≤ m := by omega
    exact ((agreeThrough_iff_rowAt _ _ _).mp h j hOld).trans
      (((agreeThrough_iff_rowAt _ _ _).mp (calculateWith_agrees_earlier C S (Nat.le_succ m))) j hOld).symm

/-- Appending higher rows preserves a previously checked Newtonian prefix. -/
theorem append_verified_prefix {R : Type*} [CommRing R] (C : TriangleJetScalars R) (S : TriangleJetSeed R)
    (T U : Array (Row R)) (m : ℕ) (hlen : m < T.size)
    (h : AgreeThrough m (ofReplayTable T) (calculateWith C S m)) :
    AgreeThrough m (ofReplayTable (T ++ U)) (calculateWith C S m) := by
  apply (agreeThrough_iff_rowAt _ _ _).mpr
  intro j hj
  apply Eq.trans _ ((agreeThrough_iff_rowAt _ _ _).mp h j hj)
  rw [rowAt_ofReplayTable,rowAt_ofReplayTable]
  unfold lookupRow
  have hj' : j < T.size := lt_of_le_of_lt hj hlen
  simp [Array.getElem?_append,hj']

/-- A supplied table is certified by its initial row and one local
equation per subsequent row, with the recurrence scalars supplied in the ring. -/
theorem replayWithTable_agrees_of_rows {K : Type*} [CommRing K] (C : TriangleJetScalars K)
    (S : TriangleJetSeed K) (T : Array (Row K))
    (n : ℕ) (h₀ : (ofReplayTable T).rowAt 0 = (ofSeed S).rowAt 0)
    (hRows : ∀ m < n,
      (ofReplayTable T).rowAt (m + 1) = (stepWith C S (ofReplayTable T) m).rowAt (m + 1)) :
    AgreeThrough n (ofReplayTable T) (calculateWith C S n) := by
  induction n with
  | zero =>
    apply (agreeThrough_iff_rowAt _ _ _).mpr
    intro j hj
    have h : j = 0 := by omega
    subst j
    exact h₀
  | succ m ih =>
    have hm := ih (fun l hl => hRows l (by omega))
    exact extend_verified_row C S (ofReplayTable T) m hm (hRows m (Nat.lt_succ_self _))

/-- A supplied field table is certified by its initial row and local steps. -/
theorem replayTable_agrees_of_rows {K : Type*} [Field K] (S : TriangleJetSeed K) (T : Array (Row K))
    (n : ℕ) (h₀ : (ofReplayTable T).rowAt 0 = (ofSeed S).rowAt 0)
    (hRows : ∀ m < n,
      (ofReplayTable T).rowAt (m + 1) = (step S (ofReplayTable T) m).rowAt (m + 1)) :
    AgreeThrough n (ofReplayTable T) (calculate S n) := by
  simpa only [calculateWith_ofField] using
    replayWithTable_agrees_of_rows (TriangleJetScalars.ofField K) S T n h₀
      (fun m hm => by simpa only [stepWith_ofField] using hRows m hm)

/-- The potential at order `j` needs the certified prefix through `j`
and the inner reciprocal terms of the next step. -/
theorem potentialCoeff_stepWith_eq_of_prefix {R : Type*} [CommRing R]
    (C : TriangleJetScalars R) (S : TriangleJetSeed R) (T : TriangleJetCoefficients R) (j : ℕ)
    (h : AgreeThrough j T (calculateWith C S j)) :
    (stepWith C S T j).potentialCoeff j = (calculateWith C S (j + 1)).potentialCoeff j := by
  have he := stepWith_congr C S h
  change (stepWith C S T j).potentialCoeff j = (stepWith C S (calculateWith C S j) j).potentialCoeff j
  simp only [potentialCoeff, he.r _ _ le_rfl, he.e _ _ (Nat.le_succ j)]

/-- Materialized replay computes the same potential jet. -/
theorem potentialCoeff_replay_eq {K : Type*} [Field K] (S : TriangleJetSeed K) (j : ℕ) :
    (ofReplayTable (calculateReplayTable S (j + 1))).potentialCoeff j =
      (calculate S (j + 1)).potentialCoeff j := by
  have h := calculateReplayTable_agrees S (j + 1)
  simp only [potentialCoeff, h.r _ _ le_rfl, h.e _ _ (Nat.le_succ j)]

/-- The materialized ring replay agrees with the direct polynomial
calculation at every potential order. -/
theorem potentialCoeff_replayWith_ring_eq {R : Type*} [CommRing R]
    (C : TriangleJetScalars R) (S : TriangleJetSeed R) (j : ℕ) :
    (ofReplayTable (calculateWithReplayTable C S (j + 1))).potentialCoeff j =
      (calculateWith C S (j + 1)).potentialCoeff j := by
  have h := calculateWithReplayTable_agrees C S (j + 1)
  simp only [potentialCoeff, h.r _ _ le_rfl, h.e _ _ (Nat.le_succ j)]

theorem potentialCoeff_replayWith_eq {K : Type*} [Field K]
    (C : TriangleJetScalars K) (hC : C = TriangleJetScalars.ofField K) (S : TriangleJetSeed K) (j : ℕ) :
    (ofReplayTable (calculateWithReplayTable C S (j + 1))).potentialCoeff j =
      (calculate S (j + 1)).potentialCoeff j := by
  rw [calculateWithReplayTable_eq_ofField C hC]
  exact potentialCoeff_replay_eq S j

end SaariVerification.TriangleJetCoefficients
