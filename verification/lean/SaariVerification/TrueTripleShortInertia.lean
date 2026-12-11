import SaariVerification.TrueTripleReplaySeed

namespace SaariVerification.TrueTripleCoefficientTable

open scoped BigOperators

variable {R : Type*} [CommRing R]

theorem lookupRow_push (rows : Array (Row R)) (r : Row R) (j : ℕ) :
    lookupRow (rows.push r) j = if j = rows.size then r else lookupRow rows j := by
  unfold lookupRow
  rw [Array.getElem?_push]
  split_ifs
  · rfl
  · rfl

theorem replay_lookup_prefix (C : Scalars R) (S : Resonance R) (r : Row R) {m n j : ℕ}
    (hm : m ≤ n) (hj : j ≤ m) : lookupRow (replay C S r n) j = lookupRow (replay C S r m) j := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hm]
  | succ n ih =>
    by_cases he : m = n + 1
    · rw [he]
    have hl : m ≤ n := by omega
    rw [replay, lookupRow_push, replay_size, if_neg (by omega : j ≠ n + 1), ih hl]

theorem replay_next_positions_of_rows (C : Scalars R) (S : Resonance R) (r₀ : Row R) (m : ℕ)
    (rows : Array (Row R)) (r : Row R) (hPrefix : replay C S r₀ m = rows)
    (hNext : replay C S r₀ (m + 1) = rows.push r) :
    ((stepPositionsWith C S (ofRows (replay C S r₀ m)) m).rowAt (m + 1)).positions = r.positions := by
  have hSize : rows.size = m + 1 := by rw [← hPrefix, replay_size]
  have h := congrArg (fun r => lookupRow r (m + 1)) hNext
  simp only [replay, hPrefix, lookupRow_push, hSize, if_true] at h
  rw [hPrefix]
  have hp := congrArg (fun r : Row R => r.positions) h
  exact hp

/-- The inertia coefficient at degree `m+5` uses inner positions
through `m+1`. Every later exterior position uses only the rows through
`m`, because its force is delayed by six degrees. -/
def shortInertia (C : Scalars R) (S : Resonance R) (rows : Array (Row R)) (r : Row R) (m : ℕ) : R :=
  let T := ofRows rows
  let V := ofRows (rows.push r)
  let p (j : ℕ) := if j ≤ m + 1 then V.p j else outsidePositionWith C T T.p T.x S.p₃ (j - 1)
  let q (j : ℕ) := if j ≤ m + 1 then V.q j else outsidePositionWith C T T.q T.y S.q₃ (j - 1)
  inertiaWith { V with p := p, q := q } (m + 5)

private theorem shortInertia_positions (C : Scalars R) (S : Resonance R) (rows : Array (Row R))
    (r s : Row R) (m : ℕ) (h : r.positions = s.positions) : shortInertia C S rows r m = shortInertia C S rows s m := by
  have h' (F : Row R → R) (he : F r = F s) (j : ℕ) :
      F (lookupRow (rows.push r) j) = F (lookupRow (rows.push s) j) := by
    simp only [lookupRow_push]
    split_ifs
    · exact he
    · rfl
  have hx (i : Fin 3) (j : ℕ) : (ofRows (rows.push r)).x i j = (ofRows (rows.push s)).x i j :=
    h' (fun r => tupleColumn (r.positions.1) i) (congrArg (fun z => tupleColumn z.1 i) h) j
  have hy (i : Fin 3) (j : ℕ) : (ofRows (rows.push r)).y i j = (ofRows (rows.push s)).y i j :=
    h' (fun r => tupleColumn (r.positions.2.1) i) (congrArg (fun z => tupleColumn z.2.1 i) h) j
  have hp (j : ℕ) : (ofRows (rows.push r)).p j = (ofRows (rows.push s)).p j :=
    h' (fun r => r.positions.2.2.1) (congrArg (·.2.2.1) h) j
  have hq (j : ℕ) : (ofRows (rows.push r)).q j = (ofRows (rows.push s)).q j :=
    h' (fun r => r.positions.2.2.2) (congrArg (·.2.2.2) h) j
  simp only [shortInertia, inertiaWith, powerSeriesConvolutionCoeff, hx, hy, hp, hq]

private theorem replay_outer_position (C : Scalars R) (S : Resonance R) (r : Row R)
    {j m N : ℕ} (hm : m + 1 < j) (hj : j ≤ N) (hSmall : j - 6 ≤ m) :
    let U := ofRows (replay C S r N)
    let V := ofRows (replay C S r m)
    U.p j = outsidePositionWith C V V.p V.x S.p₃ (j - 1) ∧
    U.q j = outsidePositionWith C V V.q V.y S.q₃ (j - 1) := by
  intro U V
  have hj₁ : (j - 1) + 1 = j := by omega
  let T := ofRows (replay C S r (j - 1))
  have hpref (l : ℕ) (hl : l ≤ j - 6) : lookupRow (replay C S r (j - 1)) l = lookupRow (replay C S r m) l :=
    replay_lookup_prefix C S r (by omega) (hl.trans hSmall)
  have he : lookupRow (replay C S r N) j = (stepWith C S T (j - 1)).rowAt j := by
    rw [replay_lookup_prefix C S r hj le_rfl]
    conv_lhs => rw [← hj₁, replay, lookupRow_push, replay_size, if_pos rfl]
    rw [hj₁]
  have hp : U.p j = outsidePositionWith C T T.p T.x S.p₃ (j - 1) := by
    change (lookupRow (replay C S r N) j).p = _
    rw [he]
    simp only [rowAt, stepWith, stepCubesWith, stepPositionsWith, replaceAt, hj₁, if_pos rfl, if_true]
  have hq : U.q j = outsidePositionWith C T T.q T.y S.q₃ (j - 1) := by
    change (lookupRow (replay C S r N) j).q = _
    rw [he]
    simp only [rowAt, stepWith, stepCubesWith, stepPositionsWith, replaceAt, hj₁, if_pos rfl, if_true]
  refine ⟨hp.trans ?_, hq.trans ?_⟩
  · apply outsidePositionWith_prefix
    · intro l hl
      exact congrArg Row.p (hpref l (by simpa only [hj₁] using hl))
    · intro i l hl
      exact congrArg (fun r => tupleColumn r.x i) (hpref l (by simpa only [hj₁] using hl))
    · intro i l hl
      exact congrArg (fun r => tupleColumn r.outerCube i) (hpref l (by simpa only [hj₁] using hl))
  · apply outsidePositionWith_prefix
    · intro l hl
      exact congrArg Row.q (hpref l (by simpa only [hj₁] using hl))
    · intro i l hl
      exact congrArg (fun r => tupleColumn r.y i) (hpref l (by simpa only [hj₁] using hl))
    · intro i l hl
      exact congrArg (fun r => tupleColumn r.outerCube i) (hpref l (by simpa only [hj₁] using hl))

set_option maxHeartbeats 16000000 in
/-- The shortened replay evaluates the same inertia as the full replay. -/
theorem replayInertia_eq_short (A : CartesianSeed R) (ϕ : ℚ →+* R) (m : ℕ) (r : Row R)
    (hPos : ((stepPositionsWith (A.scalars ϕ) (A.resonance ϕ)
      (ofRows (replay (A.scalars ϕ) (A.resonance ϕ) (A.row ϕ) m)) m).rowAt (m + 1)).positions = r.positions) :
    A.replayInertia ϕ (m + 5) = shortInertia (A.scalars ϕ) (A.resonance ϕ)
      (replay (A.scalars ϕ) (A.resonance ϕ) (A.row ϕ) m) r m := by
  let C := A.scalars ϕ
  let S := A.resonance ϕ
  let rows := replay C S (A.row ϕ) m
  let full := ofRows (replay C S (A.row ϕ) (m + 5))
  let next := (stepWith C S (ofRows rows) m).rowAt (m + 1)
  have hNext : next.positions = r.positions := hPos
  rw [← shortInertia_positions _ _ _ _ _ _ hNext]
  have hRead (l : ℕ) (hl : l ≤ m + 1) : lookupRow (replay C S (A.row ϕ) (m + 5)) l = lookupRow (rows.push next) l := by
    rw [replay_lookup_prefix C S (A.row ϕ) (show m + 1 ≤ m + 5 by omega) hl]
    rfl
  have hX (i : Fin 3) (l : ℕ) (hl : l ≤ m + 1) : full.x i l = (ofRows (rows.push next)).x i l :=
    congrArg (fun r : Row R => tupleColumn r.x i) (hRead l hl)
  have hY (i : Fin 3) (l : ℕ) (hl : l ≤ m + 1) : full.y i l = (ofRows (rows.push next)).y i l :=
    congrArg (fun r : Row R => tupleColumn r.y i) (hRead l hl)
  have hp (j : ℕ) (hj : j ≤ m + 5) : full.p j =
      (if j ≤ m + 1 then (ofRows (rows.push next)).p j else
        outsidePositionWith C (ofRows rows) (ofRows rows).p (ofRows rows).x S.p₃ (j - 1)) := by
    split_ifs with he
    · exact congrArg Row.p (hRead j he)
    · exact (replay_outer_position C S (A.row ϕ) (by omega) hj (by omega)).1
  have hq (j : ℕ) (hj : j ≤ m + 5) : full.q j =
      (if j ≤ m + 1 then (ofRows (rows.push next)).q j else
        outsidePositionWith C (ofRows rows) (ofRows rows).q (ofRows rows).y S.q₃ (j - 1)) := by
    split_ifs with he
    · exact congrArg Row.q (hRead j he)
    · exact (replay_outer_position C S (A.row ϕ) (by omega) hj (by omega)).2
  change inertiaWith full (m + 5) = shortInertia C S rows next m
  unfold shortInertia
  simp only [inertiaWith]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have he := Finset.mem_range.mp hl
    change full.p l * full.q (m + 5 - l) = _
    rw [hp l (by omega), hq _ (Nat.sub_le _ _)]
  · split_ifs <;> try rfl
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l hl
    have he := Finset.mem_range.mp hl
    change full.x i l * full.y i (m + 5 - 4 - l) = _
    rw [hX i l (by omega), hY i _ (by omega)]

end SaariVerification.TrueTripleCoefficientTable
