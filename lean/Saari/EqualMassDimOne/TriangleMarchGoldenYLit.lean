import Saari.EqualMassDimOne.TriangleMarchGoldenYFast
import Saari.EqualMassDimOne.TriangleMarchCompile

/-!
# Equal-Mass: [degree-2, scale-1 copy for the golden profile; produced mechanically, checked by the kernel] verified strict handler for packed literals in a node run (`0 sorry`)

A packed literal `pl` (`RP.PLit`: offset-binary rows, the encoding of `RP.unpackLit`) is evaluated
at a node `(h0, w0)` WITHOUT unpacking it to lists: every row is turned into its Kronecker value
by a strict loop on natural numbers (`rowU`, `offU`), the rows are combined by Horner in `h0`,
`w0` and `2^L` (`litPV`).  The bound of the value comes from a node-independent kernel check
`plitOK pl dh Bm` (`|1^i d_i| ≤ Bm` for every coefficient, row lengths `≤ dh`) and the counting
function `compB`.  `litPV_sound`: the value is `GC.Iv` for the list specialisation of
`scaleQ 1 (unpackLit pl)`; `checkG_sound_F`: soundness of `GC.checkG` with the handler `litFh`.
-/

open scoped Polynomial

namespace Saari.EqualMass
namespace GC
open RP

/-! ## Horner over `ℤ` -/

def hz (h : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + h * hz h cs

lemma evL1_int (q : ℤ) : ∀ l : List ℤ, evL1 q l = hz q l
  | [] => rfl
  | c :: cs => by simp [evL1, hz, evL1_int q cs]

lemma evL2_int (q h : ℤ) : ∀ r : List (List ℤ), evL2 q h r = hz h (r.map (hz q))
  | [] => rfl
  | c :: cs => by simp [evL2, hz, evL2_int q h cs, evL1_int]

lemma evL3_int (q h w : ℤ) :
    ∀ r : List (List (List ℤ)), evL3 q h w r = hz w (r.map fun s => hz h (s.map (hz q)))
  | [] => rfl
  | c :: cs => by simp [evL3, hz, evL3_int q h w cs, evL2_int]

lemma lev_int (x : ℤ) : ∀ l : List ℤ, lev x l = hz x l
  | [] => rfl
  | c :: cs => by simp [lev, hz, lev_int x cs]

lemma evalListInt_hz (B : ℤ) : ∀ l : List ℤ, evalListInt B l = hz B l
  | [] => rfl
  | c :: cs => by simp [evalListInt, hz, evalListInt_hz B cs]

lemma hz_nonneg {a : ℤ} (ha : 0 ≤ a) : ∀ l : List ℤ, (∀ c ∈ l, 0 ≤ c) → 0 ≤ hz a l
  | [], _ => le_rfl
  | c :: cs, h => by
    have := hz_nonneg ha cs fun x hx => h x (by simp [hx])
    have hc := h c (by simp)
    simp only [hz]
    positivity

/-- The Kronecker value of a specialised literal is the value of the literal over `ℤ`. -/
lemma evalList3_spec (B Bh Bw h0 w0 : ℤ) (a : Lit) :
    evalList3 B Bh Bw (specRows h0 w0 a) = litVal B Bh h0 w0 a := by
  have h := specRows_val B Bh h0 w0 a
  rw [eval3_listToPoly3] at h
  simp only [specRows, evL3, mul_zero, add_zero, Int.cast_id] at h
  rw [← h]
  simp only [specRows, evalList3, evalListInt2, List.map_cons, List.map_nil, evalListInt,
    mul_zero, add_zero]
  rw [evalListInt_hz, evL2_int]
  congr 1
  exact List.map_congr_left fun r _ => evalListInt_hz B r

/-! ## `scaleQ` over a commutative ring -/

section ScaleC
variable {K : Type*} [CommRing K]

lemma evL1_sclC (c : ℤ) (q : K) : ∀ (as : List ℤ) (p : ℤ),
    evL1 q (scl1 c p as) = p * evL1 (c * q) as
  | [], p => by simp [scl1, evL1]
  | a :: as, p => by
    simp only [scl1, evL1, evL1_sclC c q as (p * c)]
    push_cast
    ring

lemma evL2_scaleC (c : ℤ) (q h : K) : ∀ r : List (List ℤ),
    evL2 q h (r.map (scl1 c 1)) = evL2 (c * q) h r
  | [] => by simp [evL2]
  | s :: r => by
    simp only [List.map_cons, evL2, evL2_scaleC c q h r, evL1_sclC]
    push_cast
    ring

lemma evL3_scaleC (c : ℤ) (q h w : K) : ∀ r : List (List (List ℤ)),
    evL3 q h w (r.map fun s => s.map (scl1 c 1)) = evL3 (c * q) h w r
  | [] => by simp [evL3]
  | s :: r => by simp only [List.map_cons, evL3, evL3_scaleC c q h w r, evL2_scaleC]

theorem litVal_scaleQC (c : ℤ) (x q h w : K) (a : Lit) :
    litVal x q h w (scaleQ c a) = litVal x (c * q) h w a := by
  unfold litVal scaleQ
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun r _ => evL3_scaleC c q h w r

end ScaleC

/-! ## Packed rows -/

lemma unpackRow_succ (wd n X : ℕ) : unpackRow wd (n + 1, X) =
    (Int.ofNat (X % 2 ^ wd) - Int.ofNat (2 ^ (wd - 1))) :: unpackRow wd (n, X >>> wd) := by
  simp only [unpackRow, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
    Nat.shiftRight_zero]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp, Nat.mul_succ]
  rw [Nat.add_comm, Nat.shiftRight_add]

lemma length_unpackRow (wd : ℕ) (p : ℕ × ℕ) : (unpackRow wd p).length = p.1 := by
  simp [unpackRow]

lemma length_scl1 (c : ℤ) : ∀ (l : List ℤ) (p : ℤ), (scl1 c p l).length = l.length
  | [], _ => rfl
  | a :: as, p => by simp [scl1, length_scl1 c as]

/-- `Σ_i 1^i e_i 2^(s i)` of the raw digits `e_i` of a packed row (strict). -/
def rowU (wd s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, X => X % 2 ^ wd + (1 * forceN (X >>> wd) fun X' => rowU wd s n X') <<< s

/-- `Σ_{i<n} 1^i 2^(s i)`. -/
def offU (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + (1 * offU s n) <<< s

lemma rowU_spec (wd s : ℕ) : ∀ (n X : ℕ),
    hz (1 * 2 ^ s) (unpackRow wd (n, X)) =
      Int.ofNat (rowU wd s n X) - Int.ofNat (2 ^ (wd - 1)) * Int.ofNat (offU s n)
  | 0, X => by simp [unpackRow, hz, rowU, offU]
  | n + 1, X => by
    rw [unpackRow_succ, hz, rowU_spec wd s n (X >>> wd)]
    simp only [rowU, offU, forceN_eq, Nat.shiftLeft_eq, Int.ofNat_eq_natCast]
    push_cast
    ring

/-- Every coefficient `1^i d_i` of a packed row is bounded by `Bm` (strict; `p` is the running
power of `1`). -/
def rowB (wd : ℕ) (half Bm : ℤ) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | n + 1, X, p => absLe (p * (Int.ofNat (X % 2 ^ wd) - half)) Bm &&
      forceN (X >>> wd) fun X' => forceZ (p * 1) fun p' => rowB wd half Bm n X' p'

def AllLe (M : ℤ) (l : List ℤ) : Prop := ∀ x ∈ l, |x| ≤ M

lemma rowB_spec (wd : ℕ) (Bm : ℤ) : ∀ (n X : ℕ) (p : ℤ),
    rowB wd (Int.ofNat (2 ^ (wd - 1))) Bm n X p = true →
      AllLe Bm (scl1 1 p (unpackRow wd (n, X)))
  | 0, X, p, _ => by simp [unpackRow, scl1, AllLe]
  | n + 1, X, p, h => by
    rw [unpackRow_succ, scl1]
    simp only [rowB, forceN_eq, forceZ_eq, Bool.and_eq_true, absLe_eq, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact rowB_spec wd Bm n _ _ h.2 x hx

/-! ## Bounds of the specialisation -/

/-- `1 + a + … + a^(n-1)`. -/
def cnt (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => 1 + a * cnt a n

lemma cnt_nonneg {a : ℤ} (ha : 0 ≤ a) : ∀ n, 0 ≤ cnt a n
  | 0 => le_rfl
  | n + 1 => by
    have := cnt_nonneg ha n
    simp only [cnt]
    positivity

lemma allLe_ladd {A B : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∀ a b : List ℤ, AllLe A a → AllLe B b → AllLe (A + B) (ladd a b)
  | [], b, _, hb => fun x hx => by
    simp only [ladd] at hx
    linarith [hb x hx]
  | x :: xs, [], ha, _ => fun y hy => by
    simp only [ladd] at hy
    linarith [ha y hy]
  | x :: xs, y :: ys, ha, hb => by
    intro z hz
    simp only [ladd, List.mem_cons] at hz
    rcases hz with rfl | hz
    · have h1 := ha x (by simp)
      have h2 := hb y (by simp)
      have h3 := abs_add_le x y
      linarith
    · exact allLe_ladd hA hB xs ys (fun w hw => ha w (by simp [hw]))
        (fun w hw => hb w (by simp [hw])) z hz

lemma allLe_lsmul {A : ℤ} (c : ℤ) (a : List ℤ) (ha : AllLe A a) :
    AllLe (|c| * A) (lsmul c a) := by
  intro x hx
  simp only [lsmul, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ha y hy) (abs_nonneg c)

lemma allLe_sp2 {Bm : ℤ} (hB : 0 ≤ Bm) (h0 : ℤ) : ∀ rs : List (List ℤ),
    (∀ r ∈ rs, AllLe Bm r) → AllLe (Bm * cnt |h0| rs.length) (sp2 h0 rs)
  | [], _ => by simp [sp2, AllLe]
  | r :: rs, h => by
    have ih := allLe_sp2 hB h0 rs fun r' hr' => h r' (by simp [hr'])
    have hc := cnt_nonneg (abs_nonneg h0) rs.length
    have := allLe_ladd hB (mul_nonneg (abs_nonneg h0) (mul_nonneg hB hc)) r _ (h r (by simp))
      (allLe_lsmul h0 _ ih)
    rw [sp2, List.length_cons, cnt]
    have e : Bm * (1 + |h0| * cnt |h0| rs.length) = Bm + |h0| * (Bm * cnt |h0| rs.length) := by
      ring
    rw [e]
    exact this

lemma allLe_sp1 {Bm : ℤ} (hB : 0 ≤ Bm) (h0 w0 : ℤ) : ∀ rows : List (List (List ℤ)),
    (∀ rs ∈ rows, ∀ r ∈ rs, AllLe Bm r) →
      AllLe (hz |w0| (rows.map fun rs => Bm * cnt |h0| rs.length)) (sp1 h0 w0 rows)
  | [], _ => by simp [sp1, AllLe]
  | rs :: rows, h => by
    have ih := allLe_sp1 hB h0 w0 rows fun r' hr' => h r' (by simp [hr'])
    have hn : 0 ≤ hz |w0| (rows.map fun rs => Bm * cnt |h0| rs.length) :=
      hz_nonneg (abs_nonneg w0) _ fun c hc => by
        obtain ⟨rs', _, rfl⟩ := List.mem_map.mp hc
        exact mul_nonneg hB (cnt_nonneg (abs_nonneg h0) _)
    have := allLe_ladd (mul_nonneg hB (cnt_nonneg (abs_nonneg h0) rs.length))
      (mul_nonneg (abs_nonneg w0) hn) _ _ (allLe_sp2 hB h0 rs (h rs (by simp)))
      (allLe_lsmul w0 _ ih)
    rw [sp1, List.map_cons, hz]
    exact this

lemma length_lsmul (c : ℤ) (l : List ℤ) : (lsmul c l).length = l.length := by simp [lsmul]

lemma length_sp2_le (h0 : ℤ) (n : ℕ) : ∀ rs : List (List ℤ),
    (∀ r ∈ rs, r.length ≤ n) → (sp2 h0 rs).length ≤ n
  | [], _ => by simp [sp2]
  | r :: rs, h => by
    rw [sp2]
    exact length_ladd_le _ _ n (h r (by simp))
      (by rw [length_lsmul]; exact length_sp2_le h0 n rs fun r' hr' => h r' (by simp [hr']))

lemma length_sp1_le (h0 w0 : ℤ) (n : ℕ) : ∀ rows : List (List (List ℤ)),
    (∀ rs ∈ rows, ∀ r ∈ rs, r.length ≤ n) → (sp1 h0 w0 rows).length ≤ n
  | [], _ => by simp [sp1]
  | rs :: rows, h => by
    rw [sp1]
    exact length_ladd_le _ _ n (length_sp2_le h0 n rs (h rs (by simp)))
      (by rw [length_lsmul]; exact length_sp1_le h0 w0 n rows fun r' hr' => h r' (by simp [hr']))

lemma length_cons0_le (n : ℕ) : ∀ (rows : List (List ℤ)) (c : List ℤ),
    c.length ≤ n → rows.length ≤ n → (cons0 c rows).length ≤ n
  | [], c, hc, _ => by simpa [cons0] using hc
  | r :: rs, [], _, hr => by
    cases n with
    | zero => simp at hr
    | succ n =>
      simp only [cons0, List.length_cons, Nat.add_le_add_iff_right] at hr ⊢
      exact length_cons0_le n rs [] (by simp) hr
  | r :: rs, v :: vs, hc, hr => by
    cases n with
    | zero => simp at hr
    | succ n =>
      simp only [cons0, List.length_cons, Nat.add_le_add_iff_right] at hc hr ⊢
      exact length_cons0_le n rs vs hc hr

lemma length_tr_le (n : ℕ) : ∀ cs : List (List ℤ), (∀ c ∈ cs, c.length ≤ n) → (tr cs).length ≤ n
  | [], _ => by simp [tr]
  | c :: cs, h => by
    rw [tr]
    exact length_cons0_le n _ c (h c (by simp))
      (length_tr_le n cs fun c' hc' => h c' (by simp [hc']))

lemma cons0_rows {M : ℤ} (hM : 0 ≤ M) {m : ℕ} : ∀ (rows : List (List ℤ)) (c : List ℤ),
    AllLe M c → (∀ row ∈ rows, row.length ≤ m ∧ AllLe M row) →
      ∀ row ∈ cons0 c rows, row.length ≤ m + 1 ∧ AllLe M row
  | [], c, hc, _ => by
    intro row hrow
    simp only [cons0, List.mem_map] at hrow
    obtain ⟨v, hv, rfl⟩ := hrow
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx
    subst hx
    exact hc x hv
  | r :: rs, [], hc, hr => by
    intro row hrow
    simp only [cons0, List.mem_cons] at hrow
    rcases hrow with rfl | hrow
    · obtain ⟨h1, h2⟩ := hr r (by simp)
      refine ⟨by simpa using h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using hM
      · exact h2 x hx
    · exact cons0_rows hM rs [] hc (fun row' h' => hr row' (by simp [h'])) row hrow
  | r :: rs, v :: vs, hc, hr => by
    intro row hrow
    simp only [cons0, List.mem_cons] at hrow
    rcases hrow with rfl | hrow
    · obtain ⟨h1, h2⟩ := hr r (by simp)
      refine ⟨by simpa using h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc x (by simp)
      · exact h2 x hx
    · exact cons0_rows hM rs vs (fun x hx => hc x (by simp [hx]))
        (fun row' h' => hr row' (by simp [h'])) row hrow

lemma tr_rows {M : ℤ} (hM : 0 ≤ M) : ∀ cs : List (List ℤ), (∀ c ∈ cs, AllLe M c) →
    ∀ row ∈ tr cs, row.length ≤ cs.length ∧ AllLe M row
  | [], _ => by simp [tr]
  | c :: cs, h => by
    rw [tr, List.length_cons]
    exact cons0_rows hM _ c (h c (by simp)) (tr_rows hM cs fun c' hc' => h c' (by simp [hc']))

/-! ## The handler -/

/-- A packed literal with its supplied bounds (`q`-length, `|1^i d_i| ≤ Bm`). -/
structure FL where
  pl : PLit
  dh : ℕ
  Bm : ℤ

def rowOK (wd dh : ℕ) (half Bm : ℤ) (p : ℕ × ℕ) : Bool :=
  Nat.ble p.1 dh && rowB wd half Bm p.1 p.2 1

/-- The node-independent check of a packed literal. -/
def plitOK (f : FL) : Bool :=
  decide (0 ≤ f.Bm) && Nat.ble f.pl.2.length 2 &&
    f.pl.2.all fun rows => rows.all fun hs =>
      hs.all (rowOK f.pl.1 f.dh (Int.ofNat (2 ^ (f.pl.1 - 1))) f.Bm)

/-- Bound of one `α`-component at the node. -/
def compB (a0 b0 Bm : ℤ) (rows : List (List (ℕ × ℕ))) : ℤ :=
  hz b0 (rows.map fun hs => Bm * cnt a0 hs.length)

/-- Value and bound of `scaleQ 1 (unpackLit f.pl)` at the node of `cx`. -/
def litPV (cx : Cx) (f : FL) : V :=
  forceN (cx.L * cx.D) fun s => forceZ (Int.ofNat (2 ^ (f.pl.1 - 1))) fun half =>
    (hz (Bq cx.L) (f.pl.2.map fun rows => hz cx.w0 (rows.map fun hs => hz cx.h0 (hs.map fun p =>
        Int.ofNat (rowU f.pl.1 s p.1 p.2) - half * Int.ofNat (offU s p.1)))),
      ⟨2, cx.D * f.dh, 1, zmaxF (f.pl.2.map (compB (iabs cx.h0) (iabs cx.w0) f.Bm))⟩)

lemma scaleQ_unpack (wd : ℕ) (comps : List (List (List (ℕ × ℕ)))) :
    scaleQ 1 (unpackLit (wd, comps)) =
      comps.map fun rows => rows.map fun hs => hs.map fun p => scl1 1 1 (unpackRow wd p) := by
  simp only [scaleQ, unpackLit, List.map_map, Function.comp_def]

theorem litPV_sound {cx : Cx} (hD : 2 ≤ cx.D) {f : FL} (hok : plitOK f = true) :
    Iv cx (litPV cx f) (listToPoly3 (specRows cx.h0 cx.w0 (scaleQ 1 (unpackLit f.pl)))) := by
  obtain ⟨pl, dh, Bm⟩ := f
  obtain ⟨wd, comps⟩ := pl
  simp only [plitOK, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, List.all_eq_true,
    rowOK] at hok
  obtain ⟨⟨hB, hlen⟩, hall⟩ := hok
  have hD0 : 0 < cx.D := by omega
  simp only [litPV, forceN_eq, forceZ_eq]
  refine ⟨?_, ?_, ?_⟩
  · -- the value
    rw [evB_list, evalList3_spec]
    dsimp only
    rw [litVal_scaleQC, litVal, lev_int]
    congr 1
    simp only [unpackLit, List.map_map]
    refine List.map_congr_left fun rows _ => ?_
    simp only [Function.comp, evL3_int, List.map_map]
    congr 1
    refine List.map_congr_left fun hs _ => ?_
    simp only [Function.comp]
    congr 1
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp]
    have e := rowU_spec wd (cx.L * cx.D) p.1 p.2
    simp only [Int.cast_id, Nat.cast_pow, Nat.cast_ofNat]
    exact e
  · -- the bound
    set M := zmaxF (comps.map (compB (iabs cx.h0) (iabs cx.w0) Bm)) with hMdef
    have hM0 : 0 ≤ M := by rw [hMdef, zmaxF_eq]; exact zmax_nonneg _
    set cs := (scaleQ 1 (unpackLit (wd, comps))).map (sp1 cx.h0 cx.w0) with hcs
    have hcsM : ∀ c ∈ cs, AllLe M c ∧ c.length ≤ dh := by
      intro c hc
      rw [hcs, scaleQ_unpack, List.map_map] at hc
      obtain ⟨rows, hrows, rfl⟩ := List.mem_map.mp hc
      have hr := hall rows hrows
      constructor
      · have h1 := allLe_sp1 hB cx.h0 cx.w0
          (rows.map fun hs => hs.map fun p => scl1 1 1 (unpackRow wd p)) (by
            intro rs hrs r hr'
            obtain ⟨hs, hhs, rfl⟩ := List.mem_map.mp hrs
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr'
            exact rowB_spec wd Bm p.1 p.2 1 (hr hs hhs p hp).2)
        have e2 : ((rows.map fun hs => hs.map fun p => scl1 1 1 (unpackRow wd p)).map
            fun rs => Bm * cnt |cx.h0| rs.length) =
              rows.map fun hs => Bm * cnt |cx.h0| hs.length := by
          rw [List.map_map]
          exact List.map_congr_left fun hs _ => by simp
        rw [e2] at h1
        have hle : compB (iabs cx.h0) (iabs cx.w0) Bm rows ≤ M := by
          rw [hMdef, zmaxF_eq]
          exact le_zmax _ _ (List.mem_map.mpr ⟨rows, hrows, rfl⟩)
        rw [compB, iabs_eq, iabs_eq] at hle
        exact fun x hx => le_trans (h1 x hx) hle
      · refine length_sp1_le cx.h0 cx.w0 dh _ ?_
        intro rs hrs r hr'
        obtain ⟨hs, hhs, rfl⟩ := List.mem_map.mp hrs
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr'
        rw [length_scl1, length_unpackRow]
        exact (hr hs hhs p hp).1
    have hlen2 : cs.length ≤ 2 := by simpa [hcs, scaleQ_unpack] using hlen
    have htr := tr_rows hM0 cs fun c hc => (hcsM c hc).1
    have hall2 : ([tr cs] : List (List (List ℤ))).all (fun r => decide (r.length ≤ dh) &&
        r.all (fun row => decide (row.length ≤ 2) && row.all (fun c => decide (|c| ≤ M)))) =
          true := by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true]
      exact ⟨length_tr_le dh cs fun c hc => (hcsM c hc).2,
        fun row hrow => ⟨le_trans (htr row hrow).1 hlen2, (htr row hrow).2⟩⟩
    obtain ⟨h1, h2, h3⟩ := listToPoly3_bounds (D := 2) (Dh := dh) hM0 [tr cs] hall2
    exact ⟨h1, fun j hj => coeff_listToPoly3_eq_zero_of_ge [tr cs] (by simpa using hj),
      poly2CoeffBound_kron3Pack hD0 (qDegLt3_of_le h1 hD) h2 h3⟩
  · show 0 ≤ zmaxF _
    rw [zmaxF_eq]; exact zmax_nonneg _

/-- Literal handler: registers listed in `fl` hold packed literals, the others are list based. -/
def litFh (fl : ℕ → Option FL) (cx : Cx) (r : ℕ) (a : Lit) : Option V :=
  match fl r with
  | some f => some (litPV cx f)
  | none => litL cx r a

/-- **Soundness of a node run** with packed literals. -/
theorem checkG_sound_F {L D H J tq : ℕ} {Pl S : List ℤ} {h0 w0 : ℤ} {fl : ℕ → Option FL}
    {prog : List Ins} {hs : List ℕ}
    (hfl : ∀ r f, fl r = some f →
      plitOK f = true ∧ prog[r]? = some (.lit (scaleQ 1 (unpackLit f.pl))))
    (h : checkG L D H J tq Pl S h0 w0 (litFh fl) prog hs = true)
    {K : Type*} [CommRing K] (x q : K) (hx : evL1 x Pl = 0) :
    ∃ kv : ℕ → K, Trace x q (h0 : K) (w0 : K) prog kv := by
  have h' := h
  simp only [checkG, Bool.and_eq_true, decide_eq_true_eq] at h'
  have hD : 2 ≤ D := h'.1.1.1.1.2
  refine checkG_sound h x q hx fun r a v hr hv => ?_
  unfold litFh at hv
  cases hf : fl r with
  | none =>
    rw [hf] at hv
    exact ⟨_, litV_sound (show 0 < D by omega) hv, specRows_val x q h0 w0 a⟩
  | some f =>
    rw [hf] at hv
    obtain ⟨hok, hp⟩ := hfl r f hf
    rw [hp] at hr
    cases hr
    cases hv
    exact ⟨_, litPV_sound (cx := mkCx L D H J tq Pl S h0 w0) hD hok, specRows_val x q h0 w0 _⟩

end GC
end Saari.EqualMass
