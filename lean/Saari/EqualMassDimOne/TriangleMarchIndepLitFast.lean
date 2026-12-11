import Saari.EqualMassDimOne.TriangleMarchIndepSplit

/-!
# Equal-Mass: cheaper evaluation of packed literals at a node (`0 sorry`)

`litPV2` computes the same pair as `NC.litPV` with fewer and smaller kernel operations: the rows
are evaluated in chunks of eight digits (`rowF`, so that the large partial sums occur once per
chunk) and the offsets `offU s n` are read from one table (`offL`).  `litPV2_eq`: equality with
`litPV` for a literal passing `plitOK`; `litFh2_sound`: soundness of the handler `litFh2`.
-/

namespace Saari.EqualMass
namespace NC
open RP

lemma rowU_add (wd s : ℕ) : ∀ (a b X : ℕ), rowU wd s (a + b) X =
    rowU wd s a X + (9 ^ a * rowU wd s b (X >>> (a * wd))) <<< (a * s)
  | 0, b, X => by simp [rowU]
  | a + 1, b, X => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [rowU, forceN_eq]
    rw [rowU_add wd s a b (X >>> wd), ← Nat.shiftRight_add,
      show wd + a * wd = (a + 1) * wd by ring]
    simp only [Nat.shiftLeft_eq]
    ring

/-- Eight digits per step. -/
def rowC (wd s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | c + 1, X => rowU wd s 8 X + (43046721 * forceN (X >>> (8 * wd)) fun X' => rowC wd s c X') <<< (8 * s)

lemma rowC_eq (wd s : ℕ) : ∀ (c X : ℕ), rowC wd s c X = rowU wd s (8 * c) X
  | 0, X => by simp [rowC, rowU]
  | c + 1, X => by
    rw [show 8 * (c + 1) = 8 + 8 * c by ring, rowU_add, rowC, forceN_eq, rowC_eq wd s c]
    norm_num

/-- `rowU` in chunks. -/
def rowF (wd s n X : ℕ) : ℕ :=
  rowU wd s (n % 8) X +
    (9 ^ (n % 8) * forceN (X >>> (n % 8 * wd)) fun X' => rowC wd s (n / 8) X') <<< (n % 8 * s)

lemma rowF_eq (wd s n X : ℕ) : rowF wd s n X = rowU wd s n X := by
  conv_rhs => rw [← Nat.mod_add_div n 8]
  rw [rowU_add, rowF, forceN_eq, rowC_eq]

/-- The table `offU s j, offU s (j + 1), …` (`k` entries, `o = offU s j`). -/
def offL (s : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, o => o :: forceN (1 + (9 * o) <<< s) fun o' => offL s k o'

lemma offL_getD (s : ℕ) : ∀ (k j i : ℕ), i < k → (offL s k (offU s j)).getD i 0 = offU s (j + i)
  | 0, _, _, h => by omega
  | k + 1, j, 0, _ => by simp [offL]
  | k + 1, j, i + 1, h => by
    simp only [offL, forceN_eq, List.getD_cons_succ]
    have := offL_getD s k (j + 1) i (by omega)
    simp only [offU] at this
    rw [this]
    congr 1
    omega

/-- `litPV` with chunked rows and tabulated offsets. -/
def litPV2 (cx : Cx) (f : FL) : V :=
  forceN (cx.L * cx.D) fun s => forceZ (Int.ofNat (2 ^ (f.pl.1 - 1))) fun half =>
    (hz (Bq cx.L) (f.pl.2.map fun rows => hz cx.w0 (rows.map fun hs => hz cx.h0 (hs.map fun p =>
        Int.ofNat (rowF f.pl.1 s p.1 p.2) -
          half * Int.ofNat ((offL s (f.dh + 1) 0).getD p.1 0)))),
      ⟨12, cx.D * f.dh, 1, zmaxF (f.pl.2.map (compB (iabs cx.h0) (iabs cx.w0) f.Bm))⟩)

lemma litPV2_eq (cx : Cx) {f : FL} (hok : plitOK f = true) : litPV2 cx f = litPV cx f := by
  obtain ⟨pl, dh, Bm⟩ := f
  obtain ⟨wd, comps⟩ := pl
  simp only [plitOK, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, List.all_eq_true,
    rowOK] at hok
  obtain ⟨_, hall⟩ := hok
  simp only [litPV2, litPV, forceN_eq, forceZ_eq, Prod.mk.injEq, and_true]
  congr 1
  refine List.map_congr_left fun rows hrows => ?_
  congr 1
  refine List.map_congr_left fun hs hhs => ?_
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have h1 := (hall rows hrows hs hhs p hp).1
  have h2 := offL_getD (cx.L * cx.D) (dh + 1) 0 p.1 (by omega)
  simp only [offU, Nat.zero_add] at h2
  rw [rowF_eq, h2]

/-- Literal handler with the fast packed evaluation. -/
def litFh2 (fl : ℕ → Option FL) (cx : Cx) (r : ℕ) (a : Lit) : Option V :=
  match fl r with
  | some f => some (litPV2 cx f)
  | none => litL cx r a

lemma litFh2_sound {L D H J tq : ℕ} {Pl S : List ℤ} {h0 w0 : ℤ} {fl : ℕ → Option FL}
    {prog : List Ins} (hD : 12 ≤ D)
    (hfl : ∀ r f, fl r = some f →
      plitOK f = true ∧ prog[r]? = some (.lit (scaleQ 9 (unpackLit f.pl))))
    {K : Type*} [CommRing K] (x q : K) (r : ℕ) (a : Lit) (v : V)
    (hr : prog[r]? = some (.lit a))
    (hv : litFh2 fl (mkCx L D H J tq Pl S h0 w0) r a = some v) :
    ∃ p, Iv (mkCx L D H J tq Pl S h0 w0) v p ∧
      eval3 x q 1 p = litVal x q (h0 : K) (w0 : K) a := by
  refine litFh_sound hD hfl x q r a v hr ?_
  unfold litFh2 at hv
  unfold litFh
  cases hf : fl r with
  | none => rw [hf] at hv; exact hv
  | some f =>
    rw [hf] at hv
    show some (litPV (mkCx L D H J tq Pl S h0 w0) f) = some v
    rw [← litPV2_eq _ (hfl r f hf).1]
    exact hv

/-- **Soundness of a split node run** with the fast packed literals. -/
theorem trace_of_split2 {L D H J tq : ℕ} {Pl S : List ℤ} {h0 w0 : ℤ} {B : ℕ → Lit → Bnd}
    {fl : ℕ → Option FL} {prog : List Ins} {hs : List ℕ}
    (hfl : ∀ r f, fl r = some f →
      plitOK f = true ∧ prog[r]? = some (.lit (scaleQ 9 (unpackLit f.pl))))
    (hZ : okZ L D H J tq Pl S h0 w0 B (litFh2 fl) prog hs = true)
    (hB : okB L D H tq Pl B prog hs = true)
    {K : Type*} [CommRing K] (x q : K) (hx : evL1 x Pl = 0) :
    ∃ kv : ℕ → K, Trace x q (h0 : K) (w0 : K) prog kv :=
  trace_of_splitG hZ hB x q hx fun hD r a v hr hv => litFh2_sound hD hfl x q r a v hr hv

end NC
end Saari.EqualMass
