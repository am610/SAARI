import Saari.EqualMassDimOne.TriangleMarchGoldenYLit

/-!
# Equal-Mass: [degree-2, scale-1 copy for the golden profile; produced mechanically, checked by the kernel] node runs split into a value walk and a bound walk (`0 sorry`)

`GC.walkV` carries a pair (Kronecker value, bound) per register and tests the Kronecker size
conditions at every reduction.  The bounds do not depend on the node once the literals are given
node-independent bounds `B r a` (the handler `litC` checks at the node that the actual bound of a
literal is below `B r a`).  Hence the run splits into

* `walkZ`: values only (products, hinted reductions, the mask tests), one run per node;
* `walkB`: bounds only (all `kronOK` conditions and the conditions on the hinted boxes), ONE run.

`checkG_of_split : okZ … = true → okB … = true → checkG … (litC B litF) … = true`, so that the
soundness theorem `GC.checkG_sound` applies unchanged (`trace_of_split`).
-/

namespace Saari.EqualMass
namespace GC
open RP

/-! ## Capped literal bounds -/

def bndLe (a b : Bnd) : Bool :=
  Nat.ble a.dq b.dq && Nat.ble a.dv b.dv && Nat.ble a.dt b.dt && decide (a.M ≤ b.M)

lemma Iv_cap {cx : Cx} {v : V} {p : Poly3Z} {b : Bnd} (h : Iv cx v p) (hle : bndLe v.2 b = true) :
    Iv cx (v.1, b) p := by
  simp only [bndLe, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hle
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hle
  exact ⟨h.1, PB_mono h.2.1 h1 h2 h3 h4, le_trans h.2.2 h4⟩

/-- Value of a literal, provided its bound at the node is below the supplied bound. -/
def litZc (B : ℕ → Lit → Bnd) (f : ℕ → Lit → Option V) (r : ℕ) (a : Lit) : Option ℤ :=
  match f r a with
  | some v => if bndLe v.2 (B r a) then some v.1 else none
  | none => none

/-- The handler with supplied bounds. -/
def litC (B : ℕ → Lit → Bnd) (litF : Cx → ℕ → Lit → Option V) (cx : Cx) (r : ℕ) (a : Lit) :
    Option V :=
  (litZc B (litF cx) r a).map fun z => (z, B r a)

lemma litC_sound {B : ℕ → Lit → Bnd} {litF : Cx → ℕ → Lit → Option V} {cx : Cx} {r : ℕ} {a : Lit}
    {v : V} {Q : Poly3Z → Prop}
    (h0 : ∀ v0, litF cx r a = some v0 → ∃ p, Iv cx v0 p ∧ Q p)
    (h : litC B litF cx r a = some v) : ∃ p, Iv cx v p ∧ Q p := by
  unfold litC litZc at h
  cases hf : litF cx r a with
  | none => rw [hf] at h; simp at h
  | some v0 =>
    rw [hf] at h
    by_cases hb : bndLe v0.2 (B r a) = true
    · simp only [hb, ite_true, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨p, hp, hq⟩ := h0 v0 hf
      exact ⟨p, Iv_cap hp hb, hq⟩
    · simp [hb] at h

/-! ## The two step functions -/

/-- The conditions of `chkBox` which do not involve the value. -/
def boxOK (L H dh : ℕ) (M : ℤ) : Bool :=
  decide (1 ≤ M) && decide (2 * M < ((2 ^ L : ℕ) : ℤ)) && decide (dh ≤ H)

lemma chkBox_split (cx : Cx) (dh : ℕ) (M x : ℤ) :
    chkBox cx dh M x = (boxOK cx.L cx.H dh M &&
      chkR (Nat.log2 M.toNat) (cx.R12 &&& (2 ^ (cx.L * cx.D * dh) - 1)) x) := rfl

/-- Reduction of a product: the value part of `redV`.  (No forcing here: the kernel shares the
masks of equal `dh` between the steps only if the terms are left as they are.) -/
def redZ (cx : Cx) (dh : ℕ) (M : ℤ) (z : ℤ) : Option ℤ :=
  if chkR (Nat.log2 M.toNat) (cx.R12 &&& (2 ^ (cx.L * cx.D * dh) - 1))
        (z - cx.Pz * quoHint cx dh z) &&
      chkR cx.tq (cx.R12 &&& (2 ^ (cx.L * cx.D * dh) - 1)) (quoHint cx dh z)
  then some (z - cx.Pz * quoHint cx dh z) else none

def divZc (cx : Cx) (dh : ℕ) (M : ℤ) (zi zj N : ℤ) : Option ℤ :=
  if decide (zj * N = zi) &&
      chkR (Nat.log2 M.toNat) (cx.R12 &&& (2 ^ (cx.L * cx.D * dh) - 1)) N
  then some N else none

def stepZ (cx : Cx) (litZ : Lit → Option ℤ) (g : ℕ → ℤ) (hs : List ℕ) :
    Ins → Option (ℤ × List ℕ)
  | .lit a => (litZ a).map fun z => (z, hs)
  | .atom _ => none
  | .add i j => some (g i + g j, hs)
  | .sub i j => some (g i - g j, hs)
  | .mul i j =>
    match hs with
    | [] => none
    | h :: hs' =>
      if h = 0 then some (g i * g j, hs')
      else (redZ cx (h >>> 16) ((2 ^ (h % 2 ^ 16 - 1) : ℕ) : ℤ) (g i * g j)).map fun z => (z, hs')
  | .div i j _ dh _ M => (divZc cx dh M (g i) (g j) (g i / g j)).map fun z => (z, hs)
  | .zero i => if decide (g i = 0) then some (0, hs) else none

def bRb (D dh : ℕ) (M : ℤ) : Bnd := ⟨2, D * dh, 1, M⟩

def stepBd (L D H tq : ℕ) (bP : Bnd) (litB : Lit → Bnd) (g : ℕ → Bnd) (hs : List ℕ) :
    Ins → Option (Bnd × List ℕ)
  | .lit a => some (litB a, hs)
  | .atom _ => none
  | .add i j => some ((g i).join (g j), hs)
  | .sub i j => some ((g i).join (g j), hs)
  | .mul i j =>
    match hs with
    | [] => none
    | h :: hs' =>
      if h = 0 then some ((g i).prod (g j), hs')
      else
        if boxOK L H (h >>> 16) ((2 ^ (h % 2 ^ 16 - 1) : ℕ) : ℤ) &&
            boxOK L H (h >>> 16) ((2 ^ tq : ℕ) : ℤ) &&
            kronOK L D H ((((g i).prod (g j)).join
              (bRb D (h >>> 16) ((2 ^ (h % 2 ^ 16 - 1) : ℕ) : ℤ))).join
              (bP.prod (bRb D (h >>> 16) ((2 ^ tq : ℕ) : ℤ))))
        then some (bRb D (h >>> 16) ((2 ^ (h % 2 ^ 16 - 1) : ℕ) : ℤ), hs') else none
  | .div i j _ dh _ M =>
    if boxOK L H dh M && kronOK L D H (((g j).prod (bRb D dh M)).join (g i))
    then some (bRb D dh M, hs) else none
  | .zero i => if kronOK L D H (g i) then some (B0, hs) else none

lemma Nat_log2_tq (tq : ℕ) : Nat.log2 (((2 ^ tq : ℕ) : ℤ)).toNat = tq := by
  rw [Int.toNat_natCast, Nat.log2_two_pow]

theorem stepV_of_split {cx : Cx} {litF : Lit → Option V} {litZ : Lit → Option ℤ}
    {litB : Lit → Bnd} (hl : ∀ a, litF a = (litZ a).map fun z => (z, litB a))
    {g : ℕ → V} {gz : ℕ → ℤ} {gb : ℕ → Bnd} (hg : ∀ i, g i = (gz i, gb i))
    {hs : List ℕ} {ins : Ins} {z : ℤ} {b : Bnd} {hs1 hs2 : List ℕ}
    (hZ : stepZ cx litZ gz hs ins = some (z, hs1))
    (hB : stepBd cx.L cx.D cx.H cx.tq cx.bP litB gb hs ins = some (b, hs2)) :
    stepV cx litF g hs ins = some ((z, b), hs1) ∧ hs2 = hs1 := by
  cases ins with
  | lit a =>
    simp only [stepZ, Option.map_eq_some_iff, Prod.mk.injEq] at hZ
    obtain ⟨z', hz', rfl, rfl⟩ := hZ
    simp only [stepBd, Option.some.injEq, Prod.mk.injEq] at hB
    obtain ⟨rfl, rfl⟩ := hB
    simp [stepV, hl, hz']
  | atom k => simp [stepZ] at hZ
  | add i j =>
    simp only [stepZ, Option.some.injEq, Prod.mk.injEq] at hZ
    obtain ⟨rfl, rfl⟩ := hZ
    simp only [stepBd, Option.some.injEq, Prod.mk.injEq] at hB
    obtain ⟨rfl, rfl⟩ := hB
    simp [stepV, hg]
  | sub i j =>
    simp only [stepZ, Option.some.injEq, Prod.mk.injEq] at hZ
    obtain ⟨rfl, rfl⟩ := hZ
    simp only [stepBd, Option.some.injEq, Prod.mk.injEq] at hB
    obtain ⟨rfl, rfl⟩ := hB
    simp [stepV, hg]
  | mul i j =>
    cases hs with
    | nil => simp [stepZ] at hZ
    | cons h hs' =>
      simp only [stepZ] at hZ
      simp only [stepBd] at hB
      simp only [stepV]
      by_cases h0 : h = 0
      · rw [ite_eq_left h0] at hZ hB ⊢
        simp only [Option.some.injEq, Prod.mk.injEq] at hZ hB
        obtain ⟨rfl, rfl⟩ := hZ
        obtain ⟨rfl, rfl⟩ := hB
        simp [hg]
      · rw [ite_eq_right h0] at hZ hB ⊢
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hZ
        obtain ⟨z', hz', rfl, rfl⟩ := hZ
        split_ifs at hB with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hB
        obtain ⟨rfl, rfl⟩ := hB
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨c1, c2⟩, c3⟩ := hc
        simp only [redZ] at hz'
        split_ifs at hz' with hd
        simp only [Option.some.injEq] at hz'
        simp only [Bool.and_eq_true] at hd
        obtain ⟨d1, d2⟩ := hd
        have e1 : chkBox cx (h >>> 16) ((2 ^ (h % 2 ^ 16 - 1) : ℕ) : ℤ) z' = true := by
          rw [chkBox_split, c1, Bool.true_and, ← hz']; exact d1
        have e2 : chkBox cx (h >>> 16) ((2 ^ cx.tq : ℕ) : ℤ)
            (quoHint cx (h >>> 16) ((g i).1 * (g j).1)) = true := by
          rw [chkBox_split, c2, Bool.true_and, Nat_log2_tq]
          simpa [hg] using d2
        have e3 : redV cx (h >>> 16) ((2 ^ (h % 2 ^ 16 - 1) : ℕ) : ℤ) ((g i).1 * (g j).1)
            ((g i).2.prod (g j).2) =
              some (z', bRb cx.D (h >>> 16) ((2 ^ (h % 2 ^ 16 - 1) : ℕ) : ℤ)) := by
          have hz'' : (g i).1 * (g j).1 - cx.Pz * quoHint cx (h >>> 16) ((g i).1 * (g j).1) =
              z' := by
            rw [← hz']; simp [hg]
          unfold redV redW redX
          rw [hz'', e1, e2]
          have e4 : kronOK cx.L cx.D cx.H ((((g i).2.prod (g j).2).join
              (bR cx (h >>> 16) ((2 ^ (h % 2 ^ 16 - 1) : ℕ) : ℤ))).join
              (cx.bP.prod (bR cx (h >>> 16) ((2 ^ cx.tq : ℕ) : ℤ)))) = true := by
            simpa [hg, bR, bRb] using c3
          rw [e4]
          rfl
        rw [e3]
        simp
  | div i j a dh c M =>
    simp only [stepZ, Option.map_eq_some_iff, Prod.mk.injEq] at hZ
    obtain ⟨z', hz', rfl, rfl⟩ := hZ
    simp only [stepBd] at hB
    split_ifs at hB with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hB
    obtain ⟨rfl, rfl⟩ := hB
    simp only [Bool.and_eq_true] at hc
    obtain ⟨c1, c3⟩ := hc
    simp only [divZc] at hz'
    split_ifs at hz' with hd
    simp only [Option.some.injEq] at hz'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨d1, d2⟩ := hd
    have e3 : divX cx dh M (g i) (g j) ((g i).1 / (g j).1) = some (z', bRb cx.D dh M) := by
      unfold divX
      have e0 : (g i).1 / (g j).1 = z' := by rw [← hz']; simp [hg]
      rw [e0]
      have e1 : chkBox cx dh M z' = true := by
        rw [chkBox_split, c1, Bool.true_and, ← hz']; exact d2
      have e2 : decide ((g j).1 * z' = (g i).1) = true := by
        rw [decide_eq_true_eq, ← hz']; simpa [hg] using d1
      have e4 : kronOK cx.L cx.D cx.H (((g j).2.prod (bR cx dh M)).join (g i).2) = true := by
        simpa [hg, bR, bRb] using c3
      rw [e1, e2, e4]
      rfl
    simp only [stepV, e3]
    simp
  | zero i =>
    simp only [stepZ] at hZ
    split_ifs at hZ with hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hZ
    obtain ⟨rfl, rfl⟩ := hZ
    simp only [stepBd] at hB
    split_ifs at hB with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hB
    obtain ⟨rfl, rfl⟩ := hB
    simp only [decide_eq_true_eq] at hd
    simp [stepV, hg, hd, hc]

/-! ## The two walks -/

abbrev ZSt := List ℕ × ℕ × ℕ × List ℤ × List (List ℤ)
abbrev BSt := List ℕ × ℕ × ℕ × List Bnd × List (List Bnd)

def stepZW (cx : Cx) (litZ : ℕ → Lit → Option ℤ) : Option ZSt → Ins → Option ZSt
  | none, _ => none
  | some (hs, n, c, cur, blks), ins =>
    match stepZ cx (litZ n) (getF 0 n c cur blks) hs ins with
    | none => none
    | some (z0, hs') =>
      forceZ z0 fun z => forceN (n + 1) fun n1 =>
        if c + 1 = 128 then some (hs', n1, 0, [], (z :: cur) :: blks)
        else forceN (c + 1) fun c1 => some (hs', n1, c1, z :: cur, blks)

def walkZ (cx : Cx) (litZ : ℕ → Lit → Option ℤ) (prog : List Ins) (st : Option ZSt) : Bool :=
  (prog.foldl (stepZW cx litZ) st).isSome

def stepBW (L D H tq : ℕ) (bP : Bnd) (B : ℕ → Lit → Bnd) : Option BSt → Ins → Option BSt
  | none, _ => none
  | some (hs, n, c, cur, blks), ins =>
    match stepBd L D H tq bP (B n) (getF B0 n c cur blks) hs ins with
    | none => none
    | some (b0, hs') =>
      forceB b0 fun b => forceN (n + 1) fun n1 =>
        if c + 1 = 128 then some (hs', n1, 0, [], (b :: cur) :: blks)
        else forceN (c + 1) fun c1 => some (hs', n1, c1, b :: cur, blks)

def walkB (L D H tq : ℕ) (bP : Bnd) (B : ℕ → Lit → Bnd) (prog : List Ins) (st : Option BSt) :
    Bool :=
  (prog.foldl (stepBW L D H tq bP B) st).isSome

lemma walkZ_none (cx : Cx) (litZ : ℕ → Lit → Option ℤ) :
    ∀ prog : List Ins, walkZ cx litZ prog none = false
  | [] => rfl
  | _ :: rest => walkZ_none cx litZ rest

lemma walkB_none (L D H tq : ℕ) (bP : Bnd) (B : ℕ → Lit → Bnd) :
    ∀ prog : List Ins, walkB L D H tq bP B prog none = false
  | [] => rfl
  | _ :: rest => walkB_none L D H tq bP B rest

lemma getD_zip : ∀ (az : List ℤ) (ab : List Bnd), az.length = ab.length → ∀ i : ℕ,
    (az.zip ab).getD i (0, B0) = (az.getD i 0, ab.getD i B0)
  | [], [], _, i => by simp
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, 0 => by simp
  | x :: xs, y :: ys, h, i + 1 => by
    have := getD_zip xs ys (by simpa using h) i
    simpa using this

theorem walkV_of_split {cx : Cx} {B : ℕ → Lit → Bnd} {litF : ℕ → Lit → Option V}
    {litZ : ℕ → Lit → Option ℤ} (hl : ∀ r a, litF r a = (litZ r a).map fun z => (z, B r a)) :
    ∀ (rest : List Ins) (hs : List ℕ) (accZ : List ℤ) (accB : List Bnd) (n c : ℕ)
      (curZ : List ℤ) (blksZ : List (List ℤ)) (curB : List Bnd) (blksB : List (List Bnd))
      (cur : List V) (blks : List (List V)),
      SInv accZ n c curZ blksZ → SInv accB n c curB blksB → SInv (accZ.zip accB) n c cur blks →
      walkZ cx litZ rest (some (hs, n, c, curZ, blksZ)) = true →
      walkB cx.L cx.D cx.H cx.tq cx.bP B rest (some (hs, n, c, curB, blksB)) = true →
      walkV cx litF rest hs n c cur blks = true
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | ins :: rest, hs, accZ, accB, n, c, curZ, blksZ, curB, blksB, cur, blks, hSZ, hSB, hSV,
      hZ, hB => by
    have hlen : accZ.length = accB.length := by rw [← hSZ.hn, ← hSB.hn]
    have gz : getF 0 n c curZ blksZ = fun i => accZ.getD i 0 := funext fun i => getF_eq hSZ _ i
    have gb : getF B0 n c curB blksB = fun i => accB.getD i B0 := funext fun i => getF_eq hSB _ i
    have gv : ∀ i, getF (0, B0) n c cur blks i = (accZ.getD i 0, accB.getD i B0) := fun i => by
      rw [getF_eq hSV, getD_zip accZ accB hlen]
    have hZ' : walkZ cx litZ rest (stepZW cx litZ (some (hs, n, c, curZ, blksZ)) ins) = true := hZ
    have hB' : walkB cx.L cx.D cx.H cx.tq cx.bP B rest
        (stepBW cx.L cx.D cx.H cx.tq cx.bP B (some (hs, n, c, curB, blksB)) ins) = true := hB
    simp only [stepZW, stepBW, forceZ_eq, forceB_eq, forceN_eq, gz, gb] at hZ' hB'
    cases hz : stepZ cx (litZ n) (fun i => accZ.getD i 0) hs ins with
    | none => rw [hz] at hZ'; rw [walkZ_none] at hZ'; exact absurd hZ' (by simp)
    | some zh =>
      obtain ⟨z, hs1⟩ := zh
      rw [hz] at hZ'
      cases hb : stepBd cx.L cx.D cx.H cx.tq cx.bP (B n) (fun i => accB.getD i B0) hs ins with
      | none => rw [hb] at hB'; rw [walkB_none] at hB'; exact absurd hB' (by simp)
      | some bh =>
        obtain ⟨b, hs2⟩ := bh
        rw [hb] at hB'
        obtain ⟨hV, rfl⟩ := stepV_of_split (litF := litF n) (hl n) gv hz hb
        have hzip : (accZ ++ [z]).zip (accB ++ [b]) = accZ.zip accB ++ [(z, b)] := by
          rw [List.zip_append hlen]; rfl
        rw [walkV, hV]
        show (if c + 1 = 128 then _ else _) = true
        by_cases hc : c + 1 = 128
        · rw [ite_eq_left hc]
          simp only [ite_eq_left hc] at hZ' hB'
          exact walkV_of_split hl rest hs2 (accZ ++ [z]) (accB ++ [b]) (n + 1) 0 [] _ [] _ [] _
            (SInv_roll hSZ z hc) (SInv_roll hSB b hc) (hzip ▸ SInv_roll hSV (z, b) hc) hZ' hB'
        · rw [ite_eq_right hc]
          simp only [ite_eq_right hc] at hZ' hB'
          exact walkV_of_split hl rest hs2 (accZ ++ [z]) (accB ++ [b]) (n + 1) (c + 1) _ _ _ _
            _ _ (SInv_push hSZ z) (SInv_push hSB b) (hzip ▸ SInv_push hSV (z, b)) hZ' hB'

/-! ## The split certificate -/

/-- The value run at a node. -/
def okZ (L D H J tq : ℕ) (Pl S : List ℤ) (h0 w0 : ℤ) (B : ℕ → Lit → Bnd)
    (litF : Cx → ℕ → Lit → Option V) (prog : List Ins) (hs : List ℕ) : Bool :=
  decide (1 ≤ L) && decide (2 ≤ D) && decide (0 < H) && Nat.ble (H * D) (2 ^ J) &&
    litOKF D [[[Pl]]] &&
    walkZ (mkCx L D H J tq Pl S h0 w0) (litZc B (litF (mkCx L D H J tq Pl S h0 w0))) prog
      (some (hs, 0, 0, [], []))

/-- The bound run (node independent). -/
def okB (L D H tq : ℕ) (Pl : List ℤ) (B : ℕ → Lit → Bnd) (prog : List Ins) (hs : List ℕ) : Bool :=
  walkB L D H tq (litBndF D [[[Pl]]]) B prog (some (hs, 0, 0, [], []))

theorem checkG_of_split {L D H J tq : ℕ} {Pl S : List ℤ} {h0 w0 : ℤ} {B : ℕ → Lit → Bnd}
    {litF : Cx → ℕ → Lit → Option V} {prog : List Ins} {hs : List ℕ}
    (hZ : okZ L D H J tq Pl S h0 w0 B litF prog hs = true) (hB : okB L D H tq Pl B prog hs = true) :
    checkG L D H J tq Pl S h0 w0 (litC B litF) prog hs = true := by
  simp only [okZ, Bool.and_eq_true] at hZ
  simp only [checkG, Bool.and_eq_true]
  refine ⟨hZ.1, ?_⟩
  exact walkV_of_split (cx := mkCx L D H J tq Pl S h0 w0) (fun r a => rfl) prog hs [] [] 0 0
    [] [] [] [] [] [] SInv_nil SInv_nil SInv_nil hZ.2 hB

lemma litFh_sound {L D H J tq : ℕ} {Pl S : List ℤ} {h0 w0 : ℤ} {fl : ℕ → Option FL}
    {prog : List Ins} (hD : 2 ≤ D)
    (hfl : ∀ r f, fl r = some f →
      plitOK f = true ∧ prog[r]? = some (.lit (scaleQ 1 (unpackLit f.pl))))
    {K : Type*} [CommRing K] (x q : K) (r : ℕ) (a : Lit) (v : V)
    (hr : prog[r]? = some (.lit a))
    (hv : litFh fl (mkCx L D H J tq Pl S h0 w0) r a = some v) :
    ∃ p, Iv (mkCx L D H J tq Pl S h0 w0) v p ∧
      eval3 x q 1 p = litVal x q (h0 : K) (w0 : K) a := by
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

/-- **Soundness of a split node run** for a sound literal handler. -/
theorem trace_of_splitG {L D H J tq : ℕ} {Pl S : List ℤ} {h0 w0 : ℤ} {B : ℕ → Lit → Bnd}
    {litF : Cx → ℕ → Lit → Option V} {prog : List Ins} {hs : List ℕ}
    (hZ : okZ L D H J tq Pl S h0 w0 B litF prog hs = true)
    (hB : okB L D H tq Pl B prog hs = true)
    {K : Type*} [CommRing K] (x q : K) (hx : evL1 x Pl = 0)
    (hlit : 2 ≤ D → ∀ r a v, prog[r]? = some (.lit a) →
      litF (mkCx L D H J tq Pl S h0 w0) r a = some v →
      ∃ p, Iv (mkCx L D H J tq Pl S h0 w0) v p ∧
        eval3 x q 1 p = litVal x q (h0 : K) (w0 : K) a) :
    ∃ kv : ℕ → K, Trace x q (h0 : K) (w0 : K) prog kv := by
  have h' := hZ
  simp only [okZ, Bool.and_eq_true, decide_eq_true_eq] at h'
  have hD : 2 ≤ D := h'.1.1.1.1.2
  exact checkG_sound (checkG_of_split hZ hB) x q hx fun r a v hr hv =>
    litC_sound (fun v0 hv0 => hlit hD r a v0 hr hv0) hv

/-- **Soundness of a split node run** with packed literals. -/
theorem trace_of_split {L D H J tq : ℕ} {Pl S : List ℤ} {h0 w0 : ℤ} {B : ℕ → Lit → Bnd}
    {fl : ℕ → Option FL} {prog : List Ins} {hs : List ℕ}
    (hfl : ∀ r f, fl r = some f →
      plitOK f = true ∧ prog[r]? = some (.lit (scaleQ 1 (unpackLit f.pl))))
    (hZ : okZ L D H J tq Pl S h0 w0 B (litFh fl) prog hs = true)
    (hB : okB L D H tq Pl B prog hs = true)
    {K : Type*} [CommRing K] (x q : K) (hx : evL1 x Pl = 0) :
    ∃ kv : ℕ → K, Trace x q (h0 : K) (w0 : K) prog kv :=
  trace_of_splitG hZ hB x q hx fun hD r a v hr hv => litFh_sound hD hfl x q r a v hr hv

end GC
end Saari.EqualMass
