import Saari.EqualMassDimOne.TriangleMarchGoldenYCheck

/-!
# Equal-Mass: [degree-2, scale-1 copy for the golden profile; produced mechanically, checked by the kernel] strict version of the node checker (`0 sorry`)

The kernel evaluates lazily: a register stored as an unevaluated sum, or a counter stored as
`((0 + 1) + 1) + …`, is re-derived at every use.  `walkW` is `GC.walkV` as a fold whose state is
forced to literals after every instruction (`forceN`, `forceZ`, `forceB`: pattern matching forces
the kernel to evaluate, and the state is rebuilt from the matched literals).
`checkW_checkG : checkW … = true → checkG … = true`.
-/

namespace Saari.EqualMass
namespace GC

open RP

def forceN {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def forceZ {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | Int.ofNat n => forceN n fun n => k (Int.ofNat n)
  | Int.negSucc n => forceN n fun n => k (Int.negSucc n)

def forceB {α : Type} (b : Bnd) (k : Bnd → α) : α :=
  forceN b.dq fun a => forceN b.dv fun c => forceN b.dt fun e => forceZ b.M fun m => k ⟨a, c, e, m⟩

@[simp] lemma forceN_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceN n k = k n := by
  cases n <;> rfl

@[simp] lemma forceZ_eq {α : Type} (z : ℤ) (k : ℤ → α) : forceZ z k = k z := by
  cases z <;> simp [forceZ]

@[simp] lemma forceB_eq {α : Type} (b : Bnd) (k : Bnd → α) : forceB b k = k b := by
  cases b; simp [forceB]

/-- State of the walk: hints, register count, block fill, current block, full blocks. -/
abbrev WSt := List ℕ × ℕ × ℕ × List V × List (List V)

def stepW (cx : Cx) (litF : ℕ → Lit → Option V) : Option WSt → Ins → Option WSt
  | none, _ => none
  | some (hs, n, c, cur, blks), ins =>
    match stepV cx (litF n) (getF (0, B0) n c cur blks) hs ins with
    | none => none
    | some (v, hs') =>
      forceZ v.1 fun z => forceB v.2 fun b => forceN (n + 1) fun n1 =>
        if c + 1 = 128 then some (hs', n1, 0, [], ((z, b) :: cur) :: blks)
        else forceN (c + 1) fun c1 => some (hs', n1, c1, (z, b) :: cur, blks)

def walkW (cx : Cx) (litF : ℕ → Lit → Option V) (prog : List Ins) (st : Option WSt) : Bool :=
  (prog.foldl (stepW cx litF) st).isSome

lemma walkW_none (cx : Cx) (litF : ℕ → Lit → Option V) :
    ∀ prog : List Ins, walkW cx litF prog none = false
  | [] => rfl
  | _ :: rest => walkW_none cx litF rest

lemma walkW_walkV (cx : Cx) (litF : ℕ → Lit → Option V) :
    ∀ (rest : List Ins) (hs : List ℕ) (n c : ℕ) (cur : List V) (blks : List (List V)),
      walkW cx litF rest (some (hs, n, c, cur, blks)) = true →
      walkV cx litF rest hs n c cur blks = true
  | [], _, _, _, _, _, _ => rfl
  | ins :: rest, hs, n, c, cur, blks, h => by
    rw [walkV]
    have h' : walkW cx litF rest (stepW cx litF (some (hs, n, c, cur, blks)) ins) = true := h
    simp only [stepW, forceZ_eq, forceB_eq, forceN_eq] at h'
    cases hst : stepV cx (litF n) (getF (0, B0) n c cur blks) hs ins with
    | none => rw [hst] at h'; rw [walkW_none] at h'; exact absurd h' (by simp)
    | some vh =>
      obtain ⟨v, hs'⟩ := vh
      rw [hst] at h'
      show (if c + 1 = 128 then _ else _) = true
      by_cases hc : c + 1 = 128
      · rw [ite_eq_left hc]
        simp only [ite_eq_left hc] at h'
        exact walkW_walkV cx litF rest hs' (n + 1) 0 [] _ h'
      · rw [ite_eq_right hc]
        simp only [ite_eq_right hc] at h'
        exact walkW_walkV cx litF rest hs' (n + 1) (c + 1) _ blks h'

/-- The strict certificate of a node run. -/
def checkW (L D H J tq : ℕ) (Pl S : List ℤ) (h0 w0 : ℤ) (litF : Cx → ℕ → Lit → Option V)
    (prog : List Ins) (hs : List ℕ) : Bool :=
  decide (1 ≤ L) && decide (2 ≤ D) && decide (0 < H) && Nat.ble (H * D) (2 ^ J) &&
    litOKF D [[[Pl]]] &&
    walkW (mkCx L D H J tq Pl S h0 w0) (litF (mkCx L D H J tq Pl S h0 w0)) prog
      (some (hs, 0, 0, [], []))

theorem checkW_checkG {L D H J tq : ℕ} {Pl S : List ℤ} {h0 w0 : ℤ}
    {litF : Cx → ℕ → Lit → Option V} {prog : List Ins} {hs : List ℕ}
    (h : checkW L D H J tq Pl S h0 w0 litF prog hs = true) :
    checkG L D H J tq Pl S h0 w0 litF prog hs = true := by
  simp only [checkW, Bool.and_eq_true] at h
  simp only [checkG, Bool.and_eq_true]
  exact ⟨h.1, walkW_walkV _ _ _ _ _ _ _ _ h.2⟩

end GC
end Saari.EqualMass
