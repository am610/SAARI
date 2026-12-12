import Saari.EqualMassDimOne.TriangleMarchGoldenYWalkY
import Mathlib.Data.Nat.Digits.Defs

/-!
# Equal-Mass: [degree-2, scale-1 copy for the golden profile; produced mechanically, checked by the kernel] packed literals at a node with few big numbers (`0 sorry`)

`GC.litPV` spreads every packed row (`624` rows for `F_2, …, F_5`) to the Kronecker spacing
`2^(L D)` digit by digit: the partial sums are big and the kernel keeps all of them (`25 s` and
`5 GB` per node).  `litPV3` evaluates the rows at a small spacing `2^s'` (`s'` just above the
bound of the coefficients of the specialised literal), combines them by Horner in `h0`, `w0`
(numbers of a few kilobytes) and spreads only the twelve `α`-components to `2^(L D)`, by halving
(`sprC`).  `litPV3_eq : plitOK f = true → litPV3 cx f = (litPV cx f).1`; `litFh3` is the handler
and `trace_of_split3` the soundness of a split run using it.
-/

namespace Saari.EqualMass
namespace GY
open RP GC NY

/-! ## Respreading the digits of a natural number -/

/-- `1 + b + … + b^(n-1)`. -/
def gsum (b n : ℕ) : ℕ := Nat.rec 0 (fun _ ih => Nat.succ (Nat.mul b ih)) n

lemma gsum_succ (b n : ℕ) : gsum b (n + 1) = 1 + b * gsum b n := by
  show Nat.succ (Nat.mul b (gsum b n)) = _
  rw [nmul]; omega

/-- The low `2^J` digits of `Y` in base `2^s'`, read in base `c 2^s` (by halving: the kernel
allocates `O(n log n)` bytes instead of `O(n^2)`). -/
noncomputable def sprC (s' s c J Y : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun Y => Nat.mod Y (Nat.pow 2 s'))
    (fun j ih Y => litN Y fun Y => Nat.add (ih Y)
      (Nat.mul (Nat.pow c (Nat.pow 2 j))
        (Nat.shiftLeft (ih (Nat.shiftRight Y (Nat.mul s' (Nat.pow 2 j))))
          (Nat.mul s (Nat.pow 2 j)))))
    J Y

lemma sprC_zero (s' s c Y : ℕ) : sprC s' s c 0 Y = Y % 2 ^ s' := rfl

lemma sprC_succ (s' s c J Y : ℕ) : sprC s' s c (J + 1) Y =
    sprC s' s c J Y + c ^ 2 ^ J * (sprC s' s c J (Y >>> (s' * 2 ^ J)) <<< (s * 2 ^ J)) := by
  show litN Y (fun Y => sprC s' s c J Y +
    c ^ 2 ^ J * (sprC s' s c J (Y >>> (s' * 2 ^ J)) <<< (s * 2 ^ J))) = _
  rw [litN_eq]

lemma sprC_arg_zero (s' s c : ℕ) : ∀ J, sprC s' s c J 0 = 0
  | 0 => by simp [sprC_zero]
  | J + 1 => by simp [sprC_succ, sprC_arg_zero s' s c J]

lemma ofDigits_div_pow {W : ℕ} (hW : 1 < W) : ∀ (m : ℕ) (e : List ℕ), (∀ x ∈ e, x < W) →
    Nat.ofDigits W e / W ^ m = Nat.ofDigits W (e.drop m)
  | 0, e, _ => by simp
  | m + 1, [], _ => by simp
  | m + 1, x :: xs, h => by
    have hx : x < W := h x (by simp)
    have ih := ofDigits_div_pow hW m xs fun y hy => h y (by simp [hy])
    rw [Nat.ofDigits_cons, List.drop_succ_cons, ← ih, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by omega : 0 < W), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem sprC_spec {s' : ℕ} (hs : 0 < s') (s c : ℕ) : ∀ (J : ℕ) (e : List ℕ),
    (∀ x ∈ e, x < 2 ^ s') →
      sprC s' s c J (Nat.ofDigits (2 ^ s') e) = Nat.ofDigits (c * 2 ^ s) (e.take (2 ^ J))
  | 0, [], _ => by simp [sprC_zero]
  | 0, x :: xs, h => by
    have hx : x < 2 ^ s' := h x (by simp)
    rw [sprC_zero, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    show x = Nat.ofDigits (c * 2 ^ s) [x]
    rw [Nat.ofDigits_singleton]
  | J + 1, e, h => by
    have hW : 1 < 2 ^ s' := Nat.one_lt_two_pow (by omega)
    have e1 : Nat.ofDigits (2 ^ s') e >>> (s' * 2 ^ J) = Nat.ofDigits (2 ^ s') (e.drop (2 ^ J)) := by
      rw [Nat.shiftRight_eq_div_pow, pow_mul]
      exact ofDigits_div_pow hW _ e h
    rw [sprC_succ, e1, sprC_spec hs s c J e h,
      sprC_spec hs s c J (e.drop (2 ^ J)) fun x hx => h x (List.mem_of_mem_drop hx),
      Nat.shiftLeft_eq, pow_succ, show 2 ^ J * 2 = 2 ^ J + 2 ^ J by ring, List.take_add,
      Nat.ofDigits_append]
    by_cases hl : 2 ^ J ≤ e.length
    · rw [List.length_take, Nat.min_eq_left hl, mul_pow, ← pow_mul]
      ring
    · have : e.drop (2 ^ J) = [] := List.drop_eq_nil_of_le (by omega)
      rw [this]
      simp

/-! ## Signed digits -/

lemma ofDigits_bias (B : ℕ) (half : ℤ) : ∀ c : List ℤ, (∀ x ∈ c, 0 ≤ x + half) →
    ((Nat.ofDigits B (c.map fun x => (x + half).toNat) : ℕ) : ℤ) =
      hz (B : ℤ) c + half * (gsum B c.length : ℤ)
  | [], _ => by simp [hz, gsum]
  | x :: xs, h => by
    have ih := ofDigits_bias B half xs fun y hy => h y (by simp [hy])
    have hx := h x (by simp)
    rw [List.map_cons, Nat.ofDigits_cons, List.length_cons, gsum_succ, hz, Nat.cast_add,
      Nat.cast_mul, ih, Int.toNat_of_nonneg hx]
    push_cast
    ring

lemma hz_append_zeros (B : ℤ) (k : ℕ) : ∀ c : List ℤ, hz B (c ++ List.replicate k 0) = hz B c
  | [] => by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.nil_append] at ih ⊢
      show (0 : ℤ) + B * hz B (List.replicate k 0) = hz B []
      rw [ih]; simp [hz]
  | x :: xs => by rw [List.cons_append, hz, hz, hz_append_zeros B k xs]

/-- The integer `T = Σ c_i 2^(s' i)` (`|c_i|` small, at most `n ≤ 2^J` digits) respread to
`Σ c_i 2^(s i)`. -/
noncomputable def respread (s' s n J : ℕ) (T : ℤ) : ℤ :=
  litN (Int.toNat (Int.add T (Int.ofNat (Nat.mul (2 ^ (s' - 1)) (gsum (2 ^ s') n))))) fun Y =>
    litN (sprC s' s 1 J Y) fun A => litN (Nat.mul (2 ^ (s' - 1)) (gsum (2 ^ s) n)) fun B =>
      zOfSub A B

theorem respread_hz {s' s n J : ℕ} {M : ℤ} (hs : 0 < s') (hM0 : 0 ≤ M) (c : List ℤ)
    (hc : c.length ≤ n) (hM : AllLe M c) (h2 : 2 * M < 2 ^ s') (hJ : n ≤ 2 ^ J) :
    respread s' s n J (hz ((2 : ℤ) ^ s') c) = hz ((2 : ℤ) ^ s) c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = c.length + k := ⟨n - c.length, by omega⟩
  set c' := c ++ List.replicate k 0 with hc'
  have hlen : c'.length = c.length + k := by simp [hc']
  have e2 : (2 : ℤ) ^ s' = 2 * 2 ^ (s' - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hall : ∀ x ∈ c', |x| ≤ M := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hM x hx
    · rw [List.eq_of_mem_replicate hx]; simpa using hM0
  have hnn : ∀ x ∈ c', 0 ≤ x + ((2 ^ (s' - 1) : ℕ) : ℤ) := by
    intro x hx
    have := abs_le.mp (hall x hx)
    push_cast
    linarith
  have hlt : ∀ y ∈ c'.map (fun x => (x + ((2 ^ (s' - 1) : ℕ) : ℤ)).toNat), y < 2 ^ s' := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have := abs_le.mp (hall x hx)
    have h0 := hnn x hx
    have e := Int.toNat_of_nonneg h0
    have : ((x + ((2 ^ (s' - 1) : ℕ) : ℤ)).toNat : ℤ) < ((2 ^ s' : ℕ) : ℤ) := by
      rw [e]; push_cast; linarith
    exact_mod_cast this
  have b1 := ofDigits_bias (2 ^ s') ((2 ^ (s' - 1) : ℕ) : ℤ) c' hnn
  have b2 := ofDigits_bias (2 ^ s) ((2 ^ (s' - 1) : ℕ) : ℤ) c' hnn
  rw [hlen] at b1 b2
  have h1 : hz ((2 : ℤ) ^ s') c = hz (((2 ^ s' : ℕ) : ℤ)) c' := by
    rw [hc', hz_append_zeros]; push_cast; rfl
  have h3 : hz ((2 : ℤ) ^ s) c = hz (((2 ^ s : ℕ) : ℤ)) c' := by
    rw [hc', hz_append_zeros]; push_cast; rfl
  simp only [respread, litN_eq, zOfSub_eq, iofNat, iadd, nmul, Nat.cast_mul]
  rw [h1, ← b1, Int.toNat_natCast, sprC_spec hs s 1 J _ hlt, one_mul,
    List.take_of_length_le (by rw [List.length_map, hlen]; exact hJ), b2, h3]
  ring

/-! ## The literal -/

noncomputable section

/-- `GC.rowU` by raw recursors. -/
def rowR (wd s n X : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih X => litN X fun X => Nat.add (Nat.mod X (Nat.pow 2 wd))
      (Nat.shiftLeft (Nat.mul 1 (ih (Nat.shiftRight X wd))) s)) n X

lemma rowR_eq (wd s : ℕ) : ∀ n X, rowR wd s n X = rowU wd s n X
  | 0, _ => rfl
  | n + 1, X => by
    show litN X (fun X => X % 2 ^ wd + (1 * rowR wd s n (X >>> wd)) <<< s) = _
    rw [litN_eq, rowR_eq wd s n]
    simp only [rowU, forceN_eq]

/-- `GC.offU` in closed form: `(2^(s n) - 1) / (2^s - 1)` (`n` if `s = 0`). -/
def offR (s n : ℕ) : ℕ :=
  Nat.rec n (fun s' _ => Nat.div (Nat.sub (Nat.pow (Nat.pow 2 (Nat.succ s')) n) 1)
    (Nat.sub (Nat.pow 2 (Nat.succ s')) 1)) s

lemma offR_eq (s n : ℕ) : offR s n = offU s n := by
  cases s with
  | zero =>
    show n = offU 0 n
    induction n with
    | zero => rfl
    | succ n ih =>
      show n + 1 = 1 + (1 * offU 0 n) <<< 0
      rw [Nat.shiftLeft_zero, one_mul, ← ih, add_comm]
  | succ s' =>
    show (((2 ^ (s' + 1)) ^ n - 1) / (2 ^ (s' + 1) - 1) : ℕ) = _
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ (s' + 1) = c + 1 :=
      ⟨2 ^ (s' + 1) - 1, by have := Nat.two_pow_pos (s' + 1); omega⟩
    have hc0 : 0 < c := by
      have : 2 ≤ 2 ^ (s' + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (s' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have key : ∀ n, offU (s' + 1) n * c + 1 = (c + 1) ^ n := by
      intro n
      induction n with
      | zero => simp [offU]
      | succ n ih =>
        have e : offU (s' + 1) (n + 1) = 1 + offU (s' + 1) n * (c + 1) := by
          show 1 + (1 * offU (s' + 1) n) <<< (s' + 1) = _
          rw [Nat.shiftLeft_eq, ← hc]; ring
        rw [e, pow_succ, ← ih]; ring
    rw [hc, ← key n, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.mul_div_cancel _ hc0]

/-- Force an integer to a literal (the kernel does not share the evaluation of the lazy
integer operations: every intermediate value is forced exactly once). -/
def frc {β : Type} (z : ℤ) (k : ℤ → β) : β :=
  Int.rec (fun a => litN a fun a => k (Int.ofNat a)) (fun a => litN a fun a => k (Int.negSucc a)) z

lemma frc_eq {β : Type} (z : ℤ) (k : ℤ → β) : frc z k = k z := by
  cases z <;> simp only [frc, litN_eq]

/-- `GC.hz` with forced intermediate values. -/
def hzF (h : ℤ) (l : List ℤ) : ℤ :=
  List.rec 0 (fun c _ ih => frc ih fun r => frc c fun c => Int.add c (Int.mul h r)) l

lemma hzF_eq (h : ℤ) : ∀ l : List ℤ, hzF h l = hz h l
  | [] => rfl
  | c :: cs => by
    show frc (hzF h cs) (fun r => frc c fun c => Int.add c (Int.mul h r)) = _
    rw [frc_eq, frc_eq, hzF_eq h cs]
    rfl

/-- A packed row at the spacing `2^s` (`hf = 2^(wd-1)`). -/
def rowZ (wd hf s : ℕ) (p : ℕ × ℕ) : ℤ :=
  litN p.1 fun m => litN (rowR wd s m p.2) fun A => litN (Nat.mul hf (offR s m)) fun B =>
    zOfSub A B

lemma rowZ_eq (wd s : ℕ) (p : ℕ × ℕ) : rowZ wd (2 ^ (wd - 1)) s p =
    Int.ofNat (rowU wd s p.1 p.2) - Int.ofNat (2 ^ (wd - 1)) * Int.ofNat (offU s p.1) := by
  simp only [rowZ, litN_eq, zOfSub_eq, rowR_eq, offR_eq, nmul, iofNat, Nat.cast_mul]

/-- The value of `scaleQ 1 (unpackLit f.pl)` at the node of `cx` (the first component of
`GC.litPV`). -/
def litPV3 (cx : Cx) (f : FL) : ℤ :=
  litN (cx.L * cx.D) fun s =>
    litN (Nat.log2 (zmaxF (f.pl.2.map (compB (iabs cx.h0) (iabs cx.w0) f.Bm))).toNat + 2) fun s' =>
      litN (Nat.log2 f.dh + 1) fun J => litN f.pl.1 fun wd => litN (2 ^ (f.pl.1 - 1)) fun hf =>
        frc cx.h0 fun h0 => frc cx.w0 fun w0 =>
          hzF (Bq cx.L) (f.pl.2.map fun rows => respread s' s f.dh J
            (hzF w0 (rows.map fun hs => hzF h0 (hs.map (rowZ wd hf s')))))

end

/-- One `α`-component at the spacing `2^s`: Horner of the coefficient list. -/
lemma comp_hz (wd s : ℕ) (h0 w0 : ℤ) (rows : List (List (ℕ × ℕ))) :
    hz w0 (rows.map fun hs => hz h0 (hs.map fun p =>
      Int.ofNat (rowU wd s p.1 p.2) - Int.ofNat (2 ^ (wd - 1)) * Int.ofNat (offU s p.1))) =
    hz ((2 : ℤ) ^ s) (sp1 h0 w0 (rows.map fun hs => hs.map fun p => scl1 1 1 (unpackRow wd p))) := by
  have inner : ∀ p : ℕ × ℕ, hz ((2 : ℤ) ^ s) (scl1 1 1 (unpackRow wd p)) =
      Int.ofNat (rowU wd s p.1 p.2) - Int.ofNat (2 ^ (wd - 1)) * Int.ofNat (offU s p.1) := by
    intro p
    have e := evL1_sclC (K := ℤ) 1 ((2 : ℤ) ^ s) (unpackRow wd p) 1
    rw [evL1_int, evL1_int] at e
    rw [e, ← rowU_spec wd s p.1 p.2]
    simp
  have outer := evL1_sp1 (K := ℤ) ((2 : ℤ) ^ s) h0 w0
    (rows.map fun hs => hs.map fun p => scl1 1 1 (unpackRow wd p))
  rw [evL1_int, evL3_int] at outer
  rw [outer]
  simp only [List.map_map, Int.cast_id, Function.comp_def, inner]

theorem litPV3_eq (cx : Cx) {f : FL} (hok : plitOK f = true) : litPV3 cx f = (litPV cx f).1 := by
  obtain ⟨pl, dh, Bm⟩ := f
  obtain ⟨wd, comps⟩ := pl
  simp only [plitOK, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, List.all_eq_true,
    rowOK] at hok
  obtain ⟨⟨hB, _⟩, hall⟩ := hok
  have hrz : ∀ s, rowZ wd (2 ^ (wd - 1)) s = fun p =>
      Int.ofNat (rowU wd s p.1 p.2) - Int.ofNat (2 ^ (wd - 1)) * Int.ofNat (offU s p.1) :=
    fun s => funext (rowZ_eq wd s)
  simp only [litPV3, litPV, forceN_eq, forceZ_eq, litN_eq, hrz, frc_eq, hzF_eq]
  set M := zmaxF (comps.map (compB (iabs cx.h0) (iabs cx.w0) Bm)) with hMdef
  have hM0 : 0 ≤ M := by rw [hMdef, zmaxF_eq]; exact zmax_nonneg _
  have h2 : 2 * M < 2 ^ (Nat.log2 M.toNat + 2) := by
    have h1 : M.toNat < 2 ^ (Nat.log2 M.toNat + 1) := Nat.lt_log2_self
    have h3 : M = (M.toNat : ℤ) := (Int.toNat_of_nonneg hM0).symm
    have h4 : (M.toNat : ℤ) < 2 ^ (Nat.log2 M.toNat + 1) := by exact_mod_cast h1
    rw [pow_succ]
    linarith
  have hJ : dh ≤ 2 ^ (Nat.log2 dh + 1) := le_of_lt Nat.lt_log2_self
  congr 1
  refine List.map_congr_left fun rows hrows => ?_
  have hr := hall rows hrows
  rw [comp_hz, comp_hz]
  refine respread_hz (by omega) hM0 _ ?_ ?_ h2 hJ
  · refine length_sp1_le cx.h0 cx.w0 dh _ ?_
    intro rs hrs r hr'
    obtain ⟨hs, hhs, rfl⟩ := List.mem_map.mp hrs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr'
    rw [length_scl1, length_unpackRow]
    exact (hr hs hhs p hp).1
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

/-- Literal handler with `litPV3`. -/
noncomputable def litFh3 (fl : ℕ → Option FL) (cx : Cx) (r : ℕ) (a : Lit) : Option V :=
  match fl r with
  | some f => some (litPV3 cx f, (litPV cx f).2)
  | none => litL cx r a

lemma litFh3_eq {fl : ℕ → Option FL} (hfl : ∀ r f, fl r = some f → plitOK f = true) (cx : Cx)
    (r : ℕ) (a : Lit) : litFh3 fl cx r a = litFh fl cx r a := by
  unfold litFh3 litFh
  cases hf : fl r with
  | none => rfl
  | some f =>
    show some (litPV3 cx f, (litPV cx f).2) = some (litPV cx f)
    rw [litPV3_eq cx (hfl r f hf)]

/-- **Soundness of a split node run** with the handler `litFh3`. -/
theorem trace_of_split3 {L D H J tq : ℕ} {Pl S : List ℤ} {h0 w0 : ℤ} {B : ℕ → Lit → Bnd}
    {fl : ℕ → Option FL} {prog : List Ins} {hs : List ℕ}
    (hfl : ∀ r f, fl r = some f →
      plitOK f = true ∧ prog[r]? = some (.lit (scaleQ 1 (unpackLit f.pl))))
    (hZ : okZ L D H J tq Pl S h0 w0 B (litFh3 fl) prog hs = true)
    (hB : okB L D H tq Pl B prog hs = true)
    {K : Type*} [CommRing K] (x q : K) (hx : evL1 x Pl = 0) :
    ∃ kv : ℕ → K, Trace x q (h0 : K) (w0 : K) prog kv :=
  trace_of_splitG hZ hB x q hx fun hD r a v hr hv =>
    litFh_sound hD hfl x q r a v hr (by rw [← litFh3_eq (fun r f h => (hfl r f h).1)]; exact hv)

end GY
end Saari.EqualMass
