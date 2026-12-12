import Saari.EqualMassDimOne.TriangleMarchIndepStore
import Saari.EqualMassDimOne.TriangleMarchGoldenYSplit

/-!
# Equal-Mass: [degree-2, scale-1 copy for the golden profile; produced mechanically, checked by the kernel] the value walk of a node run, written for the kernel (`0 sorry`)

`GC.walkZ` (module `…MarchIndepSplit`) costs the kernel about `100 s` per node, of which `35 s`
are bookkeeping (register lookups through `List.getD`, decoding through matchers, instances) and
most of the rest is the allocation of big intermediate numbers (every kernel operation on a big
literal allocates its result and keeps it).  `walkY` computes the same registers

* with the four-level store of `…MarchIndepStore`,
* straight from the packed codes (products, sums and differences; the other instructions fall
  back to `GC.stepZ`),
* with a hinted reduction `redY` using fifteen big natural-number operations: the bias, the two
  masked shifts, the two small products and the two digit tests are done on natural numbers and
  the constants of a hint `(dh, t)` are closed terms shared by the kernel.

`okZ_of_okY : okY … = true → GC.okZ … = true`, so that `GC.trace_of_splitG` applies unchanged.
-/

namespace Saari.EqualMass
namespace GY
open RP GC NY

lemma nland (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma nshr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma nshl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
lemma npow (a b : ℕ) : Nat.pow a b = a ^ b := rfl
lemma isub (a b : ℤ) : Int.sub a b = a - b := rfl
lemma iadd (a b : ℤ) : Int.add a b = a + b := rfl
lemma imul (a b : ℤ) : Int.mul a b = a * b := rfl
lemma iofNat (a : ℕ) : Int.ofNat a = (a : ℤ) := rfl

lemma cond_elim {b x : Bool} (h : cond b x false = true) : b = true ∧ x = true := by
  cases b
  · exact absurd h (by simp)
  · exact ⟨rfl, h⟩

noncomputable section

/-! ## Signed pieces on natural numbers -/

/-- Continue with `(z + c).toNat` if `0 ≤ z + c`. -/
def zAddN (z : ℤ) (c : ℕ) (k : ℕ → Bool) : Bool :=
  Int.rec (fun a => k (Nat.add a c))
    (fun a => cond (Nat.ble (Nat.succ a) c) (k (Nat.sub (Nat.pred c) a)) false) z

lemma zAddN_elim {z : ℤ} {c : ℕ} {k : ℕ → Bool} (h : zAddN z c k = true) :
    ∃ y : ℕ, (y : ℤ) = z + c ∧ k y = true := by
  cases z with
  | ofNat a =>
    refine ⟨a + c, ?_, h⟩
    push_cast
    rfl
  | negSucc a =>
    obtain ⟨h1, h2⟩ := cond_elim (show cond (Nat.ble (Nat.succ a) c)
      (k (Nat.sub (Nat.pred c) a)) false = true from h)
    have h1' : a + 1 ≤ c := Nat.ble_eq.mp h1
    refine ⟨c - 1 - a, ?_, h2⟩
    have := Int.negSucc_eq a
    omega

/-- Continue with `(a + c).toNat` if `0 ≤ a + c`. -/
def natAddZ (a : ℕ) (c : ℤ) (k : ℕ → Bool) : Bool :=
  Int.rec (fun cp => k (Nat.add a cp))
    (fun cn => cond (Nat.ble (Nat.succ cn) a) (k (Nat.sub a (Nat.succ cn))) false) c

lemma natAddZ_elim {a : ℕ} {c : ℤ} {k : ℕ → Bool} (h : natAddZ a c k = true) :
    ∃ y : ℕ, (y : ℤ) = a + c ∧ k y = true := by
  cases c with
  | ofNat cp =>
    refine ⟨a + cp, ?_, h⟩
    push_cast
    rfl
  | negSucc cn =>
    obtain ⟨h1, h2⟩ := cond_elim (show cond (Nat.ble (Nat.succ cn) a)
      (k (Nat.sub a (Nat.succ cn))) false = true from h)
    have h1' : cn + 1 ≤ a := Nat.ble_eq.mp h1
    refine ⟨a - (cn + 1), ?_, h2⟩
    have := Int.negSucc_eq cn
    omega

/-- `y - r` as an integer. -/
def zOfSub (y r : ℕ) : ℤ :=
  cond (Nat.ble r y) (Int.ofNat (Nat.sub y r)) (Int.negSucc (Nat.sub (Nat.pred r) y))

lemma zOfSub_eq (y r : ℕ) : zOfSub y r = (y : ℤ) - r := by
  unfold zOfSub
  by_cases h : r ≤ y
  · rw [ble_true h, Bool.cond_true]
    show ((y - r : ℕ) : ℤ) = _
    omega
  · rw [ble_false h, Bool.cond_false]
    have := Int.negSucc_eq (Nat.sub (Nat.pred r) y)
    simp only [nsub, npred] at this ⊢
    omega

/-- Force a small natural number into the form `0` or `Nat.succ (literal)`, so that the closed
terms built from it are shared between the steps. -/
def litN {β : Type} (n : ℕ) (k : ℕ → β) : β := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

lemma litN_eq {β : Type} (n : ℕ) (k : ℕ → β) : litN n k = k n := by
  cases n <;> rfl

/-! ## The hinted reduction -/

/-- The reduction of a product `z` modulo `P`: the value part of `GC.redV`, on natural numbers.
`LD = L * D`, `La = d * L`, `Lb = (d - 1) * L`; `PzN`, `SzN` are `Pz`, `Sz` (nonnegative). -/
def redY (LD La Lb tq PzN SzN OFF Md Od Rd : ℕ) (dh t : ℕ) (z : ℤ) (k : ℤ → Bool) : Bool :=
  (fun m =>
    (fun off msk o12 R =>
      zAddN z off fun A =>
        natAddZ (Nat.mul (Nat.land (Nat.shiftRight A La) msk) SzN)
          (Int.sub (Int.ofNat off) (Int.mul (Int.ofNat o12) (Int.ofNat SzN))) fun s =>
          (fun m2 Rt =>
            zAddN z (Nat.add (Nat.mul PzN o12) Rt) fun T =>
              cond (Nat.ble (Nat.mul PzN m2) T)
                ((fun y =>
                  cond (Nat.beq (Nat.land y (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ t)) 1) R)) y)
                    (natAddZ m2 (Int.sub (Int.ofNat (Nat.shiftLeft R tq)) (Int.ofNat o12))
                      fun y2 =>
                        cond (Nat.beq (Nat.land y2
                            (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ tq)) 1) R)) y2)
                          (k (zOfSub y Rt)) false)
                    false) (Nat.sub T (Nat.mul PzN m2)))
                false)
            (Nat.land (Nat.shiftRight s Lb) msk) (Nat.shiftLeft R t))
      (Nat.land OFF m) (Nat.land Md m) (Nat.land Od m) (Nat.land Rd m))
    (Nat.sub (Nat.pow 2 (Nat.mul LD dh)) 1)

theorem redY_sound {cx : Cx} {PzN SzN : ℕ} (hPz : cx.Pz = (PzN : ℤ)) (hSz : cx.Sz = (SzN : ℤ))
    {dh t : ℕ} {z : ℤ} {k : ℤ → Bool}
    (h : redY (cx.L * cx.D) (2 * cx.L) (1 * cx.L) cx.tq PzN SzN cx.OFF cx.M12 cx.O12 cx.R12
      dh t z k = true) :
    ∃ z', redZ cx dh ((2 ^ t : ℕ) : ℤ) z = some z' ∧ k z' = true := by
  simp only [redY, nmul, nsub, npow, nland, nshr, nshl, nsucc, nadd, isub, imul, iofNat] at h
  unfold redZ quoHint qh2 qh3 chkR chkR2
  rw [Nat_log2_tq]
  generalize 2 ^ (cx.L * cx.D * dh) - 1 = m at h ⊢
  generalize cx.OFF &&& m = off at h ⊢
  generalize cx.M12 &&& m = msk at h ⊢
  generalize cx.O12 &&& m = o12 at h ⊢
  generalize cx.R12 &&& m = R at h ⊢
  obtain ⟨A, hA, h⟩ := zAddN_elim h
  obtain ⟨s, hs, h⟩ := natAddZ_elim h
  obtain ⟨T, hT, h⟩ := zAddN_elim h
  obtain ⟨hW, h⟩ := cond_elim h
  obtain ⟨c1, h⟩ := cond_elim h
  obtain ⟨y2, hy2, h⟩ := natAddZ_elim h
  obtain ⟨c2, hk⟩ := cond_elim h
  have hW' : PzN * (s >>> (1 * cx.L) &&& msk) ≤ T := Nat.ble_eq.mp hW
  have e1 : (z + (off : ℤ)).toNat = A := by rw [← hA]; exact Int.toNat_natCast A
  have e2 : (((A >>> (2 * cx.L) &&& msk : ℕ) : ℤ) - (o12 : ℤ)) * cx.Sz + (off : ℤ) = (s : ℤ) := by
    rw [hs, hSz]; push_cast; ring
  rw [e1, e2, Int.toNat_natCast]
  generalize s >>> (1 * cx.L) &&& msk = m2 at *
  have hy : z - cx.Pz * ((m2 : ℤ) - (o12 : ℤ)) + ((R <<< t : ℕ) : ℤ) =
      ((T - PzN * m2 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hW', hT, hPz]; push_cast; ring
  have hq : (m2 : ℤ) - (o12 : ℤ) + ((R <<< cx.tq : ℕ) : ℤ) = (y2 : ℤ) := by
    rw [hy2]; ring
  rw [hy, hq]
  simp only [Int.toNat_natCast, Int.natCast_nonneg, decide_true, Bool.true_and]
  rw [c1, c2]
  refine ⟨_, rfl, ?_⟩
  have e3 : zOfSub (T - PzN * m2) (R <<< t) = z - cx.Pz * ((m2 : ℤ) - (o12 : ℤ)) := by
    rw [zOfSub_eq, ← hy]; ring
  rw [← e3]
  exact hk

/-! ## The walk -/

/-- The continuation of a step: hints, register count, store. -/
abbrev K (β : Type) := List ℕ → ℕ → List ℤ → List (List ℤ) → List (List (List ℤ)) →
  List (List (List (List ℤ))) → β

/-- A step through `GC.stepZ` (literals, quotients, zero tests). -/
def fallY (cx : Cx) (litZ : ℕ → Lit → Option ℤ) (ins : Ins) (hs : List ℕ) (n : ℕ) (l0 : List ℤ)
    (l1 : List (List ℤ)) (l2 : List (List (List ℤ))) (l3 : List (List (List (List ℤ))))
    (k : K Bool) : Bool :=
  Option.rec (motive := fun _ => Bool) false (fun p => push p.1 n l0 l1 l2 l3 (k p.2))
    (stepZ cx (litZ n) (get 0 n l0 l1 l2 l3) hs ins)

/-- A step on a packed code. -/
def stepY (cx : Cx) (PzN SzN : ℕ) (litZ : ℕ → Lit → Option ℤ) (x : ℕ) (hs : List ℕ) (n : ℕ)
    (l0 : List ℤ) (l1 : List (List ℤ)) (l2 : List (List (List ℤ)))
    (l3 : List (List (List (List ℤ)))) (k : K Bool) : Bool :=
  (fun t gi gj =>
    cond (Nat.beq t 3)
      (List.rec (motive := fun _ => Bool) false (fun h hs' _ =>
        cond (Nat.beq h 0) (push (Int.mul gi gj) n l0 l1 l2 l3 (k hs'))
          (litN (Nat.shiftRight h 16) fun dh => litN (Nat.pred (Nat.mod h 65536)) fun t =>
            redY (cx.L * cx.D) (2 * cx.L) (1 * cx.L) cx.tq PzN SzN cx.OFF cx.M12 cx.O12 cx.R12
              dh t (Int.mul gi gj) fun z' => push z' n l0 l1 l2 l3 (k hs'))) hs)
      (cond (Nat.beq t 1) (push (Int.add gi gj) n l0 l1 l2 l3 (k hs))
        (cond (Nat.beq t 2) (push (Int.sub gi gj) n l0 l1 l2 l3 (k hs))
          (fallY cx litZ (unpackIns x) hs n l0 l1 l2 l3 k))))
    (Nat.mod x 8) (get 0 n l0 l1 l2 l3 (Nat.mod (Nat.shiftRight x 3) 65536))
    (get 0 n l0 l1 l2 l3 (Nat.mod (Nat.shiftRight x 19) 65536))

/-- The walk over the packed codes. -/
def walkY (cx : Cx) (PzN SzN : ℕ) (litZ : ℕ → Lit → Option ℤ) (codes : List ℕ) : K Bool :=
  List.rec (motive := fun _ => K Bool) (fun _ _ _ _ _ _ => true)
    (fun x _ ih hs n l0 l1 l2 l3 => stepY cx PzN SzN litZ x hs n l0 l1 l2 l3 ih) codes

/-- The walk over the literal prefix, continued by `k`. -/
def walkL (cx : Cx) (litZ : ℕ → Lit → Option ℤ) (ls : List Lit) (k : K Bool) : K Bool :=
  List.rec (motive := fun _ => K Bool) k
    (fun a _ ih hs n l0 l1 l2 l3 => fallY cx litZ (Ins.lit a) hs n l0 l1 l2 l3 ih) ls

/-- The fast value walk of the program `ls.map Ins.lit ++ codes.map unpackIns`. -/
def okY (cx : Cx) (litZ : ℕ → Lit → Option ℤ) (ls : List Lit) (codes hs : List ℕ) : Bool :=
  decide (0 ≤ cx.Pz) && decide (0 ≤ cx.Sz) &&
    walkL cx litZ ls (walkY cx cx.Pz.toNat cx.Sz.toNat litZ codes) hs 0 [] [] [] []

end

/-! ## Simulation of `GC.walkZ` -/

/-- A step of the fast walk reproduces `GC.stepZ` and continues. -/
def Sim (cx : Cx) (litZ : ℕ → Lit → Option ℤ) (acc : List ℤ) (n : ℕ) (hs : List ℕ) (ins : Ins)
    (k : K Bool) : Prop :=
  ∃ z hs' l0' l1' l2' l3', stepZ cx (litZ n) (fun i => acc.getD i 0) hs ins = some (z, hs') ∧
    TInv (acc ++ [z]) (n + 1) l0' l1' l2' l3' ∧ k hs' (n + 1) l0' l1' l2' l3' = true

section Sound
variable {cx : Cx} {litZ : ℕ → Lit → Option ℤ} {acc : List ℤ} {n : ℕ} {l0 : List ℤ}
  {l1 : List (List ℤ)} {l2 : List (List (List ℤ))} {l3 : List (List (List (List ℤ)))}

lemma get_fun (hT : TInv acc n l0 l1 l2 l3) :
    get (0 : ℤ) n l0 l1 l2 l3 = fun i => acc.getD i 0 := funext (get_eq hT 0)

lemma sim_push (hT : TInv acc n l0 l1 l2 l3) {hs hs' : List ℕ} {ins : Ins} {z : ℤ} {k : K Bool}
    (hst : stepZ cx (litZ n) (fun i => acc.getD i 0) hs ins = some (z, hs'))
    (h : push z n l0 l1 l2 l3 (k hs') = true) : Sim cx litZ acc n hs ins k := by
  obtain ⟨l0', l1', l2', l3', hT', e⟩ := push_spec hT z (k hs')
  exact ⟨z, hs', l0', l1', l2', l3', hst, hT', by rw [← e]; exact h⟩

lemma fallY_sound (hT : TInv acc n l0 l1 l2 l3) {hs : List ℕ} {ins : Ins} {k : K Bool}
    (h : fallY cx litZ ins hs n l0 l1 l2 l3 k = true) : Sim cx litZ acc n hs ins k := by
  unfold fallY at h
  rw [get_fun hT] at h
  cases hst : stepZ cx (litZ n) (fun i => acc.getD i 0) hs ins with
  | none => rw [hst] at h; exact absurd h (by simp)
  | some p =>
    rw [hst] at h
    exact sim_push hT (z := p.1) (hs' := p.2) hst h

lemma unpackIns_add {x : ℕ} (h : x % 8 = 1) :
    unpackIns x = .add ((x >>> 3) % 2 ^ 16) ((x >>> 19) % 2 ^ 16) := by
  unfold unpackIns; rw [h]; rfl

lemma unpackIns_sub {x : ℕ} (h : x % 8 = 2) :
    unpackIns x = .sub ((x >>> 3) % 2 ^ 16) ((x >>> 19) % 2 ^ 16) := by
  unfold unpackIns; rw [h]; rfl

lemma unpackIns_mul {x : ℕ} (h : x % 8 = 3) :
    unpackIns x = .mul ((x >>> 3) % 2 ^ 16) ((x >>> 19) % 2 ^ 16) := by
  unfold unpackIns; rw [h]; rfl

theorem stepY_sound {PzN SzN : ℕ} (hPz : cx.Pz = (PzN : ℤ)) (hSz : cx.Sz = (SzN : ℤ))
    (hT : TInv acc n l0 l1 l2 l3) {x : ℕ} {hs : List ℕ} {k : K Bool}
    (h : stepY cx PzN SzN litZ x hs n l0 l1 l2 l3 k = true) :
    Sim cx litZ acc n hs (unpackIns x) k := by
  have e16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
  simp only [stepY, nmod, nshr, get_fun hT, imul, iadd, isub, e16] at h
  by_cases h3 : x % 8 = 3
  · rw [beq_true h3, Bool.cond_true] at h
    rw [unpackIns_mul h3]
    cases hs with
    | nil => exact absurd h (by simp)
    | cons h0 hs' =>
      change cond (Nat.beq h0 0) _ _ = true at h
      by_cases hz : h0 = 0
      · rw [beq_true hz, Bool.cond_true] at h
        exact sim_push hT (by simp [stepZ, hz]) h
      · rw [beq_false hz, Bool.cond_false, litN_eq, litN_eq] at h
        obtain ⟨z', hr, hp⟩ := redY_sound hPz hSz h
        refine sim_push hT ?_ hp
        simp only [stepZ, ite_eq_right hz, npred] at hr ⊢
        rw [hr]
        rfl
  · rw [beq_false h3, Bool.cond_false] at h
    by_cases h1 : x % 8 = 1
    · rw [beq_true h1, Bool.cond_true] at h
      rw [unpackIns_add h1]
      exact sim_push hT (by simp [stepZ]) h
    · rw [beq_false h1, Bool.cond_false] at h
      by_cases h2 : x % 8 = 2
      · rw [beq_true h2, Bool.cond_true] at h
        rw [unpackIns_sub h2]
        exact sim_push hT (by simp [stepZ]) h
      · rw [beq_false h2, Bool.cond_false] at h
        exact fallY_sound hT h

end Sound

/-- One simulated step of `GC.walkZ`. -/
lemma walkZ_step {cx : Cx} {litZ : ℕ → Lit → Option ℤ} {acc : List ℤ} {n c : ℕ} {cur : List ℤ}
    {blks : List (List ℤ)} (hS : SInv acc n c cur blks) {hs hs' : List ℕ} {ins : Ins} {z : ℤ}
    (hst : stepZ cx (litZ n) (fun i => acc.getD i 0) hs ins = some (z, hs')) (rest : List Ins)
    (hrest : ∀ c' cur' blks', SInv (acc ++ [z]) (n + 1) c' cur' blks' →
      walkZ cx litZ rest (some (hs', n + 1, c', cur', blks')) = true) :
    walkZ cx litZ (ins :: rest) (some (hs, n, c, cur, blks)) = true := by
  have gz : getF 0 n c cur blks = fun i => acc.getD i 0 := funext fun i => getF_eq hS _ i
  show walkZ cx litZ rest (stepZW cx litZ (some (hs, n, c, cur, blks)) ins) = true
  simp only [stepZW, forceZ_eq, forceN_eq, gz, hst]
  by_cases hc : c + 1 = 128
  · rw [ite_eq_left hc]
    exact hrest _ _ _ (SInv_roll hS z hc)
  · rw [ite_eq_right hc]
    exact hrest _ _ _ (SInv_push hS z)

theorem walkY_sound {cx : Cx} {litZ : ℕ → Lit → Option ℤ} {PzN SzN : ℕ}
    (hPz : cx.Pz = (PzN : ℤ)) (hSz : cx.Sz = (SzN : ℤ)) :
    ∀ (codes : List ℕ) (hs : List ℕ) (acc : List ℤ) (n c : ℕ) (cur : List ℤ)
      (blks : List (List ℤ)) (l0 : List ℤ) (l1 : List (List ℤ)) (l2 : List (List (List ℤ)))
      (l3 : List (List (List (List ℤ)))), SInv acc n c cur blks → TInv acc n l0 l1 l2 l3 →
      walkY cx PzN SzN litZ codes hs n l0 l1 l2 l3 = true →
      walkZ cx litZ (codes.map unpackIns) (some (hs, n, c, cur, blks)) = true
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | x :: xs, hs, acc, n, c, cur, blks, l0, l1, l2, l3, hS, hT, h => by
    have h' : stepY cx PzN SzN litZ x hs n l0 l1 l2 l3 (walkY cx PzN SzN litZ xs) = true := h
    obtain ⟨z, hs', l0', l1', l2', l3', hst, hT', hk⟩ := stepY_sound hPz hSz hT h'
    rw [List.map_cons]
    exact walkZ_step hS hst _ fun c' cur' blks' hS' =>
      walkY_sound hPz hSz xs hs' _ _ c' cur' blks' l0' l1' l2' l3' hS' hT' hk

theorem walkL_sound {cx : Cx} {litZ : ℕ → Lit → Option ℤ} (rest : List Ins) (k : K Bool) :
    ∀ (ls : List Lit) (hs : List ℕ) (acc : List ℤ) (n c : ℕ) (cur : List ℤ)
      (blks : List (List ℤ)) (l0 : List ℤ) (l1 : List (List ℤ)) (l2 : List (List (List ℤ)))
      (l3 : List (List (List (List ℤ)))), SInv acc n c cur blks → TInv acc n l0 l1 l2 l3 →
      walkL cx litZ ls k hs n l0 l1 l2 l3 = true →
      (∀ (hs' : List ℕ) (acc' : List ℤ) (n' c' : ℕ) (cur' : List ℤ) (blks' : List (List ℤ))
        (l0' : List ℤ) (l1' : List (List ℤ)) (l2' : List (List (List ℤ)))
        (l3' : List (List (List (List ℤ)))), SInv acc' n' c' cur' blks' →
        TInv acc' n' l0' l1' l2' l3' → k hs' n' l0' l1' l2' l3' = true →
        walkZ cx litZ rest (some (hs', n', c', cur', blks')) = true) →
      walkZ cx litZ (ls.map Ins.lit ++ rest) (some (hs, n, c, cur, blks)) = true
  | [], hs, acc, n, c, cur, blks, l0, l1, l2, l3, hS, hT, h, hk => hk hs acc n c cur blks l0 l1 l2 l3 hS hT h
  | a :: as, hs, acc, n, c, cur, blks, l0, l1, l2, l3, hS, hT, h, hk => by
    have h' : fallY cx litZ (Ins.lit a) hs n l0 l1 l2 l3 (walkL cx litZ as k) = true := h
    obtain ⟨z, hs', l0', l1', l2', l3', hst, hT', hk'⟩ := fallY_sound hT h'
    rw [List.map_cons, List.cons_append]
    exact walkZ_step hS hst _ fun c' cur' blks' hS' =>
      walkL_sound rest k as hs' _ _ c' cur' blks' l0' l1' l2' l3' hS' hT' hk' hk

/-- **The fast value walk implies the value walk.** -/
theorem walkZ_of_okY {cx : Cx} {litZ : ℕ → Lit → Option ℤ} {ls : List Lit} {codes hs : List ℕ}
    (h : okY cx litZ ls codes hs = true) :
    walkZ cx litZ (ls.map Ins.lit ++ codes.map unpackIns) (some (hs, 0, 0, [], [])) = true := by
  simp only [okY, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hP, hS⟩, hw⟩ := h
  have hPz : cx.Pz = ((cx.Pz.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hP).symm
  have hSz : cx.Sz = ((cx.Sz.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hS).symm
  exact walkL_sound _ _ ls hs [] 0 0 [] [] [] [] [] [] SInv_nil TInv_nil hw
    fun hs' acc' n' c' cur' blks' l0' l1' l2' l3' hS' hT' hk =>
      walkY_sound hPz hSz codes hs' acc' n' c' cur' blks' l0' l1' l2' l3' hS' hT' hk

/-- The fast value run at a node (the header of `GC.okZ` and the fast walk). -/
noncomputable def okYn (L D H J tq : ℕ) (Pl S : List ℤ) (h0 w0 : ℤ) (B : ℕ → Lit → Bnd)
    (litF : Cx → ℕ → Lit → Option V) (ls : List Lit) (codes hs : List ℕ) : Bool :=
  decide (1 ≤ L) && decide (2 ≤ D) && decide (0 < H) && Nat.ble (H * D) (2 ^ J) &&
    litOKF D [[[Pl]]] &&
    okY (mkCx L D H J tq Pl S h0 w0) (litZc B (litF (mkCx L D H J tq Pl S h0 w0))) ls codes hs

/-- **The fast value run implies `GC.okZ`.** -/
theorem okZ_of_okYn {L D H J tq : ℕ} {Pl S : List ℤ} {h0 w0 : ℤ} {B : ℕ → Lit → Bnd}
    {litF : Cx → ℕ → Lit → Option V} {ls : List Lit} {codes hs : List ℕ}
    (h : okYn L D H J tq Pl S h0 w0 B litF ls codes hs = true) :
    okZ L D H J tq Pl S h0 w0 B litF (ls.map Ins.lit ++ codes.map unpackIns) hs = true := by
  unfold okYn at h
  unfold okZ
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, walkZ_of_okY h.2⟩

end GY
end Saari.EqualMass
