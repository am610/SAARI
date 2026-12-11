import Saari.EqualMassDimOne.TriangleMarchRel

/-!
# Equal-Mass: a nontrue-triangle jet satisfies the march items (`0 sorry`)

The environment `envT T` of a jet `T` on the march atoms satisfies every relation of
`marchItems` that does not mention the program-only atoms.  Together with the uniqueness of the
triangular system (`RP.agree_steps`) and the order-two block (`TriInit.col2_unique`) this
transports the potential rows of the jet to the checked program: `march_link`.
-/

open scoped BigOperators

namespace Saari.EqualMass
namespace RP

open FiniteInertialLaurentModel

variable {K : Type*} [Field K]

/-- Body or edge index. -/
def f3 (i : ℕ) : Fin 3 := if i = 0 then 0 else if i = 1 then 1 else 2

variable [CharZero K]

/-- The interior reciprocal jets of a jet. -/
noncomputable abbrev jrI (T : TriJet K) (e : Fin 3) : ℕ → K := rIntJet T.I T.X T.Y e

/-- The exterior reciprocal jets of a jet. -/
noncomputable abbrev jrE (T : TriJet K) (i : Fin 3) : ℕ → K :=
  rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm i

/-- The values of the march atoms on a jet (the program-only atoms are sent to zero). -/
noncomputable def envT (T : TriJet K) (a : MAtom) : K :=
  match a.tag with
  | 0 => T.q
  | 1 => T.h
  | 2 => T.w
  | 3 => T.X (f3 a.i) a.n
  | 4 => T.Y (f3 a.i) a.n
  | 5 => T.Wp a.n
  | 6 => T.Wm a.n
  | 7 => SInt T.X T.Y (f3 a.i) a.n
  | 8 => jrI T (f3 a.i) a.n
  | 9 => cauchySeq (jrI T (f3 a.i)) (jrI T (f3 a.i)) a.n
  | 10 => rCubed (jrI T (f3 a.i)) a.n
  | 11 => SExt T.X T.Y T.Wp T.Wm (f3 a.i) a.n
  | 12 => (SExt T.X T.Y T.Wp T.Wm (f3 a.i) 0)⁻¹
  | 13 => jrE T (f3 a.i) a.n
  | 14 => cauchySeq (jrE T (f3 a.i)) (jrE T (f3 a.i)) a.n
  | 15 => rCubed (jrE T (f3 a.i)) a.n
  | 16 => (∑ e, jrI T e (a.n + 1)) + ∑ i, jrE T i a.n
  | _ => 0

section EnvT
variable (T : TriJet K)

@[simp] lemma envT_aq : envT T aq = T.q := rfl
@[simp] lemma envT_ah : envT T ah = T.h := rfl
@[simp] lemma envT_aw : envT T aw = T.w := rfl
@[simp] lemma envT_aX (i n : ℕ) : envT T (aX i n) = T.X (f3 i) n := rfl
@[simp] lemma envT_aY (i n : ℕ) : envT T (aY i n) = T.Y (f3 i) n := rfl
@[simp] lemma envT_aWp (n : ℕ) : envT T (aWp n) = T.Wp n := rfl
@[simp] lemma envT_aWm (n : ℕ) : envT T (aWm n) = T.Wm n := rfl
@[simp] lemma envT_aSI (e n : ℕ) : envT T (aSI e n) = SInt T.X T.Y (f3 e) n := rfl
@[simp] lemma envT_aRI (e n : ℕ) : envT T (aRI e n) = jrI T (f3 e) n := rfl
@[simp] lemma envT_aR2I (e n : ℕ) :
    envT T (aR2I e n) = cauchySeq (jrI T (f3 e)) (jrI T (f3 e)) n := rfl
@[simp] lemma envT_aR3I (e n : ℕ) : envT T (aR3I e n) = rCubed (jrI T (f3 e)) n := rfl
@[simp] lemma envT_aSE (i n : ℕ) : envT T (aSE i n) = SExt T.X T.Y T.Wp T.Wm (f3 i) n := rfl
@[simp] lemma envT_aISE (i : ℕ) : envT T (aISE i) = (SExt T.X T.Y T.Wp T.Wm (f3 i) 0)⁻¹ := rfl
@[simp] lemma envT_aRE (i n : ℕ) : envT T (aRE i n) = jrE T (f3 i) n := rfl
@[simp] lemma envT_aR2E (i n : ℕ) :
    envT T (aR2E i n) = cauchySeq (jrE T (f3 i)) (jrE T (f3 i)) n := rfl
@[simp] lemma envT_aR3E (i n : ℕ) : envT T (aR3E i n) = rCubed (jrE T (f3 i)) n := rfl
@[simp] lemma envT_aU (m : ℕ) :
    envT T (aU m) = (∑ e, jrI T e (m + 1)) + ∑ i, jrE T i m := rfl

end EnvT

/-! ## Evaluation of the schemas in an arbitrary environment -/

section Generic
omit [CharZero K]
variable (e : MAtom → K)

lemma ev_simple (c0 : ℤ) (a : MAtom) (rest : MPE) :
    ev e ((c0, [a]) :: rest) = (c0 : K) * e a + ev e rest := by
  rw [ev_cons]; simp [tev]

lemma cauchySeq_range (a b : ℕ → K) (d : ℕ) :
    cauchySeq a b d = ∑ m ∈ Finset.range (d + 1), a m * b (d - m) := by
  simp only [cauchySeq, finSum_eq_sum_range]

lemma ev_cau (a b : ℕ → MPE) (d : ℕ) :
    ev e (cau a b d) = ∑ m ∈ Finset.range (d + 1), ev e (a m) * ev e (b (d - m)) := by
  rw [cau, ev_sum, List.map_map, ← sum_map_range]
  congr 1
  apply List.map_congr_left
  intro m _
  simp

lemma ev_cau_eq {a b : ℕ → MPE} {A B : ℕ → K} (ha : ∀ m, ev e (a m) = A m)
    (hb : ∀ m, ev e (b m) = B m) (d : ℕ) : ev e (cau a b d) = cauchySeq A B d := by
  rw [ev_cau, cauchySeq_range]
  exact Finset.sum_congr rfl fun m _ => by rw [ha, hb]

lemma ev_sum3 (f : ℕ → MPE) : ev e (sum3 f) = ev e (f 0) + (ev e (f 1) + ev e (f 2)) := by
  simp [sum3]

lemma ev_recSum (r S : ℕ → MPE) (n : ℕ) :
    ev e (recSum r S n) = ∑ j ∈ Finset.range (n + 1),
      ((n + 1 + j : ℕ) : K) * (ev e (r j) * ev e (S (n + 1 - j))) := by
  rw [recSum, ev_sum, List.map_map, ← sum_map_range]
  congr 1
  apply List.map_congr_left
  intro m _
  simp

end Generic

/-! ## Index bookkeeping -/

lemma f3_hiN : ∀ e, e < 3 → f3 (hiN e) = edgeHi (f3 e) := by
  intro e he
  interval_cases e <;> rfl

lemma edgeLo_eq (e : Fin 3) : edgeLo e = e := by
  fin_cases e <;> rfl

omit [CharZero K] in
lemma sum_f3 (g : Fin 3 → K) : ∑ i, g i = g (f3 0) + (g (f3 1) + g (f3 2)) := by
  rw [Fin.sum_univ_three]
  show g 0 + g 1 + g 2 = g 0 + (g 1 + g 2)
  ring

/-! ## The atoms of a jet -/

section Jet
variable (T : TriJet K)

lemma evT_pX (i n : ℕ) : ev (envT T) (pX i n) = T.X (f3 i) n := by simp [pX]
lemma evT_pY (i n : ℕ) : ev (envT T) (pY i n) = T.Y (f3 i) n := by simp [pY]

lemma evT_pWp (n : ℕ) : ev (envT T) (pWp n) = T.Wp n := by
  unfold pWp
  split_ifs with h
  · rcases h with rfl | rfl
    · simp [T.hWp1]
    · simp [T.Wp_three]
  · simp

lemma evT_pWm (n : ℕ) : ev (envT T) (pWm n) = T.Wm n := by
  unfold pWm
  split_ifs with h
  · rcases h with rfl | rfl
    · simp [T.hWm1]
    · simp [T.Wm_three]
  · simp

lemma evT_dXp {e : ℕ} (he : e < 3) (n : ℕ) :
    ev (envT T) (dXp e n) = T.X (edgeHi (f3 e)) n - T.X (edgeLo (f3 e)) n := by
  rw [dXp, ev_sub, evT_pX, evT_pX, f3_hiN e he, edgeLo_eq]

lemma evT_dYp {e : ℕ} (he : e < 3) (n : ℕ) :
    ev (envT T) (dYp e n) = T.Y (edgeHi (f3 e)) n - T.Y (edgeLo (f3 e)) n := by
  rw [dYp, ev_sub, evT_pY, evT_pY, f3_hiN e he, edgeLo_eq]

lemma evT_dWpP (i n : ℕ) : ev (envT T) (dWpP i n) = dWp T.X T.Wp (f3 i) n := by
  rw [dWpP, ev_sub, evT_pWp, evT_pX]; rfl

lemma evT_dWmP (i n : ℕ) : ev (envT T) (dWmP i n) = dWm T.Y T.Wm (f3 i) n := by
  rw [dWmP, ev_sub, evT_pWm, dWm]
  split_ifs
  · rw [evT_pY]
  · simp

/-! ### Squared distances, reciprocal powers -/

lemma relT_SI {e : ℕ} (he : e < 3) (n : ℕ) :
    ev (envT T) ((1, [aSI e n]) :: restSI e n) = 0 := by
  rw [ev_simple, restSI, ev_smul, ev_cau_eq (envT T) (evT_dXp T he) (evT_dYp T he), envT_aSI]
  simp [SInt]

lemma relT_SE (i n : ℕ) : ev (envT T) ((1, [aSE i n]) :: restSE i n) = 0 := by
  rw [ev_simple, restSE, ev_smul, ev_cau_eq (envT T) (evT_dWpP T i) (evT_dWmP T i), envT_aSE]
  simp [SExt]

lemma evT_pRI (e n : ℕ) : ev (envT T) (pRI e n) = jrI T (f3 e) n := by simp [pRI]
lemma evT_pRE (i n : ℕ) : ev (envT T) (pRE i n) = jrE T (f3 i) n := by simp [pRE]
lemma evT_pSI (e n : ℕ) : ev (envT T) (pSI e n) = SInt T.X T.Y (f3 e) n := by simp [pSI]
lemma evT_pSE (i n : ℕ) : ev (envT T) (pSE i n) = SExt T.X T.Y T.Wp T.Wm (f3 i) n := by
  simp [pSE]
lemma evT_pR2I (e n : ℕ) :
    ev (envT T) (pR2I e n) = cauchySeq (jrI T (f3 e)) (jrI T (f3 e)) n := by simp [pR2I]
lemma evT_pR2E (i n : ℕ) :
    ev (envT T) (pR2E i n) = cauchySeq (jrE T (f3 i)) (jrE T (f3 i)) n := by simp [pR2E]
lemma evT_pR3I (e n : ℕ) : ev (envT T) (pR3I e n) = rCubed (jrI T (f3 e)) n := by simp [pR3I]
lemma evT_pR3E (i n : ℕ) : ev (envT T) (pR3E i n) = rCubed (jrE T (f3 i)) n := by simp [pR3E]

lemma relT_R2I (e n : ℕ) : ev (envT T) ((1, [aR2I e n]) :: restR2I e n) = 0 := by
  rw [ev_simple, restR2I, ev_smul, ev_cau_eq (envT T) (evT_pRI T e) (evT_pRI T e), envT_aR2I]
  simp

lemma relT_R2E (i n : ℕ) : ev (envT T) ((1, [aR2E i n]) :: restR2E i n) = 0 := by
  rw [ev_simple, restR2E, ev_smul, ev_cau_eq (envT T) (evT_pRE T i) (evT_pRE T i), envT_aR2E]
  simp

lemma relT_R3I (e n : ℕ) : ev (envT T) ((1, [aR3I e n]) :: restR3I e n) = 0 := by
  rw [ev_simple, restR3I, ev_smul, ev_cau_eq (envT T) (evT_pR2I T e) (evT_pRI T e), envT_aR3I]
  simp [rCubed]

lemma relT_R3E (i n : ℕ) : ev (envT T) ((1, [aR3E i n]) :: restR3E i n) = 0 := by
  rw [ev_simple, restR3E, ev_smul, ev_cau_eq (envT T) (evT_pR2E T i) (evT_pRE T i), envT_aR3E]
  simp [rCubed]

/-! ### Reciprocal recurrences -/

lemma recJet_rel (z : K) (S : ℕ → K) (hS : S 0 ≠ 0) (n : ℕ) :
    2 * ((n : K) + 1) * triangleReciprocalJet z S (n + 1) +
      (S 0)⁻¹ * ∑ j ∈ Finset.range (n + 1),
        ((n : K) + 1 + (j : K)) * (triangleReciprocalJet z S j * S (n + 1 - j)) = 0 := by
  rw [triangleReciprocalJet.eq_2]
  have hsum : (∑ j : Fin (n + 1), (((n + 1 : ℕ) : K) + (j.val : K)) *
      triangleReciprocalJet z S j.val * S (n + 1 - j.val)) =
      ∑ j ∈ Finset.range (n + 1),
        ((n : K) + 1 + (j : K)) * (triangleReciprocalJet z S j * S (n + 1 - j)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (((n + 1 : ℕ) : K) + (j : K)) *
      triangleReciprocalJet z S j * S (n + 1 - j)) (n + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hsum]
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  push_cast at hn ⊢
  field_simp
  ring

lemma SInt_zero (e : Fin 3) : SInt T.X T.Y e 0 = T.I.S0 e := by
  show (T.X (edgeHi e) 0 - T.X (edgeLo e) 0) * (T.Y (edgeHi e) (0 - 0) - T.Y (edgeLo e) (0 - 0)) = _
  simp only [T.hX0f, T.hY0f, TriInit.S0, TriInit.dX, TriInit.dY, Nat.sub_self]
  fin_cases e <;> rfl

lemma jrI_zero (e : Fin 3) : jrI T e 0 = T.I.zOf e := by
  show triangleReciprocalJet _ _ 0 = _
  rw [triangleReciprocalJet.eq_1]

lemma relT_RI (e : ℕ) {n : ℕ} (hn : 1 ≤ n) (c : ℤ) (hc : (c : K) = 2 * (n : K)) :
    ev (envT T) ((c, [aRI e n]) :: restRI e (n - 1)) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [ev_simple, hc, restRI, ev_mul, ev_mul, ev_recSum, envT_aRI]
  simp only [evT_pRI, evT_pSI, Nat.add_sub_cancel, jrI_zero]
  have hS : SInt T.X T.Y (f3 e) 0 ≠ 0 := by rw [SInt_zero]; exact T.hS0 _
  have hz : T.I.zOf (f3 e) * T.I.zOf (f3 e) = (SInt T.X T.Y (f3 e) 0)⁻¹ := by
    rw [SInt_zero]
    exact eq_inv_of_mul_eq_one_left (by linear_combination T.hzS0 (f3 e))
  rw [hz]
  have hj : jrI T (f3 e) = triangleReciprocalJet (T.I.zOf (f3 e)) (SInt T.X T.Y (f3 e)) := rfl
  rw [hj]
  have := recJet_rel (T.I.zOf (f3 e)) (SInt T.X T.Y (f3 e)) hS k
  push_cast
  exact this

lemma relT_RE (i : ℕ) {n : ℕ} (hn : 1 ≤ n) (c : ℤ) (hc : (c : K) = 2 * (n : K)) :
    ev (envT T) ((c, [aRE i n]) :: restRE i (n - 1)) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [ev_simple, hc, restRE, ev_mul, ev_recSum, envT_aRE]
  simp only [evT_pRE, evT_pSE, Nat.add_sub_cancel, pISE, ev_atom, envT_aISE]
  have := recJet_rel (extLead T.I.X0 T.q T.h (f3 i)) (SExt T.X T.Y T.Wp T.Wm (f3 i))
    (T.hSext0 _) k
  have hj : jrE T (f3 i) =
      triangleReciprocalJet (extLead T.I.X0 T.q T.h (f3 i)) (SExt T.X T.Y T.Wp T.Wm (f3 i)) := rfl
  rw [hj]
  push_cast
  exact this

lemma relT_ISE (i : ℕ) : ev (envT T) (relISE i) = 0 := by
  rw [relISE, ev_sub, ev_mul, evT_pSE]
  simp [pISE, T.hSext0]

lemma relT_U (m : ℕ) : ev (envT T) ((1, [aU m]) :: restU m) = 0 := by
  rw [ev_simple, restU, ev_smul, ev_append, ev_sum3, ev_sum3]
  simp only [evT_pRI, evT_pRE, envT_aU, sum_f3]
  push_cast
  ring

/-! ### Order one -/

@[simp] lemma f3_zero : f3 0 = 0 := rfl
@[simp] lemma f3_one : f3 1 = 1 := rfl
@[simp] lemma f3_two : f3 2 = 2 := rfl

lemma evT_z3 (e : ℕ) : ev (envT T) (z3 e) = T.I.zOf (f3 e) ^ 3 := by
  simp only [z3, ev_mul, evT_pRI, jrI_zero]
  ring

lemma zOf_0 : T.I.zOf 0 = T.I.z1 := rfl
lemma zOf_1 : T.I.zOf 1 = T.I.z2 := rfl
lemma zOf_2 : T.I.zOf 2 = T.I.z3 := rfl

lemma kForce_0 (V : Fin 3 → K) :
    T.I.kForce V 0 = T.I.z1 ^ 3 * (V 1 - V 0) + T.I.z3 ^ 3 * (V 2 - V 0) := rfl
lemma kForce_1 (V : Fin 3 → K) :
    T.I.kForce V 1 = T.I.z1 ^ 3 * (V 0 - V 1) + T.I.z2 ^ 3 * (V 2 - V 1) := rfl
lemma kForce_2 (V : Fin 3 → K) :
    T.I.kForce V 2 = T.I.z3 ^ 3 * (V 0 - V 2) + T.I.z2 ^ 3 * (V 1 - V 2) := rfl

lemma relT_X1 {i : ℕ} (hi : i < 3) : ev (envT T) ((1, [aX i 1]) :: restX1 i) = 0 := by
  rw [ev_simple, restX1, ev_smul]
  interval_cases i <;>
    simp only [kF, ev_append, ev_mul, ev_sub, evT_z3, evT_pX, envT_aX, f3_zero, f3_one, f3_two,
      T.hX1, T.hX0f, kForce_0, kForce_1, kForce_2, zOf_0, zOf_1, zOf_2] <;>
    push_cast <;> ring

lemma relT_Y1 {i : ℕ} (hi : i < 3) : ev (envT T) ((3, [aY i 1]) :: restY1 i) = 0 := by
  rw [ev_simple, restY1, ev_smul]
  interval_cases i <;>
    simp only [kF, ev_append, ev_mul, ev_sub, evT_z3, evT_pY, envT_aY, f3_zero, f3_one, f3_two,
      T.hY1, T.hY0f, kForce_0, kForce_1, kForce_2, zOf_0, zOf_1, zOf_2] <;>
    push_cast <;> ring

/-! ### Newton relations -/

omit [CharZero K] in
lemma FpInt_0 (r : Fin 3 → ℕ → K) (X : Fin 3 → ℕ → K) (d : ℕ) :
    FpInt r X 0 d = cauchySeq (rCubed (r 0)) (fun n => X 1 n - X 0 n) d +
      cauchySeq (rCubed (r 2)) (fun n => X 2 n - X 0 n) d := by
  unfold FpInt
  rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} from by decide, Finset.sum_pair (by decide)]
  rfl

omit [CharZero K] in
lemma FpInt_1 (r : Fin 3 → ℕ → K) (X : Fin 3 → ℕ → K) (d : ℕ) :
    FpInt r X 1 d = cauchySeq (rCubed (r 0)) (fun n => X 0 n - X 1 n) d +
      cauchySeq (rCubed (r 1)) (fun n => X 2 n - X 1 n) d := by
  unfold FpInt
  rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} from by decide, Finset.sum_pair (by decide)]
  rfl

omit [CharZero K] in
lemma FpInt_2 (r : Fin 3 → ℕ → K) (X : Fin 3 → ℕ → K) (d : ℕ) :
    FpInt r X 2 d = cauchySeq (rCubed (r 2)) (fun n => X 0 n - X 2 n) d +
      cauchySeq (rCubed (r 1)) (fun n => X 1 n - X 2 n) d := by
  unfold FpInt
  rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} from by decide, Finset.sum_pair (by decide)]
  rfl

omit [CharZero K] in
lemma FmInt_eq (r : Fin 3 → ℕ → K) (Y : Fin 3 → ℕ → K) (i : Fin 3) (d : ℕ) :
    FmInt r Y i d = FpInt r Y i d := rfl

lemma evT_FpI {i : ℕ} (hi : i < 3) (d : ℕ) :
    ev (envT T) (FpI i d) = FpInt (jrI T) T.X (f3 i) d := by
  have hc : ∀ (e j i : ℕ), ev (envT T) (cau (pR3I e) (fun r => PE.sub (pX j r) (pX i r)) d) =
      cauchySeq (rCubed (jrI T (f3 e))) (fun n => T.X (f3 j) n - T.X (f3 i) n) d := fun e j i =>
    ev_cau_eq (envT T) (evT_pR3I T e) (fun m => by rw [ev_sub, evT_pX, evT_pX]) d
  interval_cases i <;>
    simp only [FpI, oth, List.map_cons, List.map_nil, ev_sum, List.sum_cons, List.sum_nil, hc,
      add_zero, f3_zero, f3_one, f3_two, FpInt_0, FpInt_1, FpInt_2] <;> rfl

lemma evT_FmI {i : ℕ} (hi : i < 3) (d : ℕ) :
    ev (envT T) (FmI i d) = FmInt (jrI T) T.Y (f3 i) d := by
  have hc : ∀ (e j i : ℕ), ev (envT T) (cau (pR3I e) (fun r => PE.sub (pY j r) (pY i r)) d) =
      cauchySeq (rCubed (jrI T (f3 e))) (fun n => T.Y (f3 j) n - T.Y (f3 i) n) d := fun e j i =>
    ev_cau_eq (envT T) (evT_pR3I T e) (fun m => by rw [ev_sub, evT_pY, evT_pY]) d
  rw [FmInt_eq]
  interval_cases i <;>
    simp only [FmI, oth, List.map_cons, List.map_nil, ev_sum, List.sum_cons, List.sum_nil, hc,
      add_zero, f3_zero, f3_one, f3_two, FpInt_0, FpInt_1, FpInt_2] <;> rfl

/-- The exterior plus edge force of the march. -/
noncomputable abbrev eP (i : Fin 3) (d : ℕ) : K :=
  cauchySeq (rCubed (jrE T i)) (dWp T.X T.Wp i) d

/-- The exterior minus edge force of the march. -/
noncomputable abbrev eM (i : Fin 3) (d : ℕ) : K :=
  cauchySeq (rCubed (jrE T i)) (dWm T.Y T.Wm i) d

lemma evT_EpP (i d : ℕ) : ev (envT T) (EpP i d) = eP T (f3 i) d :=
  ev_cau_eq (envT T) (evT_pR3E T i) (evT_dWpP T i) d

lemma evT_EmP (i d : ℕ) : ev (envT T) (EmP i d) = eM T (f3 i) d :=
  ev_cau_eq (envT T) (evT_pR3E T i) (evT_dWmP T i) d

lemma WpForce_three (d : ℕ) :
    WpForce (jrE T) T.X T.Wp (d + 3) = eP T 0 d + (eP T 1 d + eP T 2 d) := by
  unfold WpForce
  rw [sum_f3]
  simp only [cauchySeq_rCubed_comExt]
  rfl

lemma WmForce_three (d : ℕ) :
    WmForce (jrE T) T.Y T.Wm (d + 3) = eM T 0 d + (eM T 1 d + eM T 2 d) := by
  unfold WmForce
  rw [sum_f3]
  simp only [cauchySeq_rCubed_comExt]
  rfl

lemma FpExt_three (i : Fin 3) (d : ℕ) :
    FpExt (jrE T) T.X T.Wp i (d + 3) = eP T i d - (1 / 3) * (eP T 0 d + (eP T 1 d + eP T 2 d)) := by
  unfold FpExt
  rw [WpForce_three, cauchySeq_rCubed_comExt]
  rfl

lemma FmExt_three (i : Fin 3) (d : ℕ) :
    FmExt (jrE T) T.Y T.Wm i (d + 3) = eM T i d - (1 / 3) * (eM T 0 d + (eM T 1 d + eM T 2 d)) := by
  unfold FmExt
  rw [WmForce_three, cauchySeq_rCubed_comExt]

lemma relT_X {i : ℕ} (hi : i < 3) {k : ℕ} (hk : 3 ≤ k) (c : ℤ)
    (hc : (c : K) = 3 * (k : K) * ((k : K) - 2)) :
    ev (envT T) ((c, [aX i k]) :: restX i k) = 0 := by
  have h := T.hXk (f3 i) k hk
  rw [ev_simple, hc, restX, ev_append, ev_smul, evT_FpI T hi, envT_aX]
  by_cases h4 : 4 ≤ k
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 4 := ⟨k - 4, by omega⟩
    rw [show d + 4 - 1 = d + 3 from rfl, FpExt_three] at h
    simp only [h4, ↓reduceIte]
    rw [ev_append, ev_smul, ev_smul, ev_sum3, Nat.add_sub_cancel]
    simp only [evT_EpP, f3_zero, f3_one, f3_two]
    push_cast at h ⊢
    linear_combination 12 * h
  · obtain rfl : k = 3 := by omega
    rw [show (3 : ℕ) - 1 = 2 from rfl, FpExt_eq_zero_of_le_two _ _ _ _ 2 le_rfl] at h
    simp only [h4, ↓reduceIte]
    push_cast at h ⊢
    simp only [ev_nil]
    linear_combination 12 * h

lemma relT_Y {i : ℕ} (hi : i < 3) {k : ℕ} (hk : 2 ≤ k) (c : ℤ)
    (hc : (c : K) = 3 * ((k : K) + 2) * (k : K)) :
    ev (envT T) ((c, [aY i k]) :: restY i k) = 0 := by
  have h := T.hYk (f3 i) k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  rw [show d + 2 + 1 = d + 3 from rfl, FmExt_three] at h
  rw [ev_simple, hc, restY, ev_append, ev_smul, evT_FmI T hi, envT_aY, ev_append, ev_smul,
    ev_smul, ev_sum3, Nat.add_sub_cancel]
  simp only [evT_EmP, f3_zero, f3_one, f3_two]
  push_cast at h ⊢
  linear_combination 12 * h

lemma relT_Wp {k : ℕ} (hk : 4 ≤ k) (c : ℤ) (hc : (c : K) = 3 * (k : K) * ((k : K) - 2)) :
    ev (envT T) ((c, [aWp k]) :: restWp k) = 0 := by
  have h := T.hWpk k (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 4 := ⟨k - 4, by omega⟩
  rw [show d + 4 - 1 = d + 3 from rfl, WpForce_three] at h
  rw [ev_simple, hc, restWp, ev_smul, ev_sum3, envT_aWp, Nat.add_sub_cancel]
  simp only [evT_EpP, f3_zero, f3_one, f3_two]
  push_cast at h ⊢
  linear_combination 12 * h

lemma relT_Wm {k : ℕ} (hk : 4 ≤ k) (c : ℤ) (hc : (c : K) = 3 * (k : K) * ((k : K) - 2)) :
    ev (envT T) ((c, [aWm k]) :: restWm k) = 0 := by
  have h := T.hWmk k (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 4 := ⟨k - 4, by omega⟩
  rw [show d + 4 - 1 = d + 3 from rfl, WmForce_three] at h
  rw [ev_simple, hc, restWm, ev_smul, ev_sum3, envT_aWm, Nat.add_sub_cancel]
  simp only [evT_EmP, f3_zero, f3_one, f3_two]
  push_cast at h ⊢
  linear_combination 12 * h

/-! ### The chart -/

lemma evT_pq : ev (envT T) pq = T.q := by simp [pq]
lemma evT_ph : ev (envT T) ph = T.h := by simp [ph]
lemma evT_pw : ev (envT T) pw = T.w := by simp [pw]

lemma evT_d30 : ev (envT T) d30 = T.I.X0 2 - T.I.X0 0 := by
  simp only [d30, ev_sub, evT_pX, f3_two, f3_zero, T.hX0f]

lemma evT_d21 : ev (envT T) d21 = T.I.X0 2 - T.I.X0 1 := by
  simp only [d21, ev_sub, evT_pX, f3_two, f3_one, T.hX0f]

/-- The cleared chart denominator. -/
noncomputable abbrev cDn : K := (T.I.X0 2 - T.I.X0 1) - (T.I.X0 2 - T.I.X0 0) * (T.q * T.q)
/-- The cleared numerator of the first exterior ratio. -/
noncomputable abbrev cUn : K :=
  2 * ((T.I.X0 2 - T.I.X0 0) * T.q) - (T.I.X0 2 - T.I.X0 0) * (T.q * T.q) - (T.I.X0 2 - T.I.X0 1)
/-- The cleared numerator of the second exterior ratio. -/
noncomputable abbrev cVn : K :=
  (T.I.X0 2 - T.I.X0 1) + (T.I.X0 2 - T.I.X0 0) * (T.q * T.q) - 2 * ((T.I.X0 2 - T.I.X0 1) * T.q)

lemma evT_Dn : ev (envT T) Dn = cDn T := by
  simp only [Dn, qq, ev_sub, ev_mul, evT_d30, evT_d21, evT_pq]

lemma evT_Un : ev (envT T) Un = cUn T := by
  simp only [Un, qq, ev_sub, ev_mul, ev_smul, evT_d30, evT_d21, evT_pq]
  push_cast
  ring

lemma evT_Vn : ev (envT T) Vn = cVn T := by
  simp only [Vn, qq, ev_sub, ev_mul, ev_smul, ev_append, evT_d30, evT_d21, evT_pq]
  push_cast
  ring

lemma cRatio_mul : cRatio T.I.X0 * (T.I.X0 2 - T.I.X0 1) = T.I.X0 2 - T.I.X0 0 := by
  unfold cRatio
  exact div_mul_cancel₀ _ T.hd31

lemma uPar_mul : uPar (cRatio T.I.X0) T.q * (1 - cRatio T.I.X0 * T.q ^ 2) =
    2 * cRatio T.I.X0 * T.q - cRatio T.I.X0 * T.q ^ 2 - 1 := by
  unfold uPar
  exact div_mul_cancel₀ _ T.hdChart

lemma vPar_mul : vPar (cRatio T.I.X0) T.q * (1 - cRatio T.I.X0 * T.q ^ 2) =
    1 + cRatio T.I.X0 * T.q ^ 2 - 2 * T.q := by
  unfold vPar
  exact div_mul_cancel₀ _ T.hdChart

lemma cDn_eq : cDn T = (T.I.X0 2 - T.I.X0 1) * (1 - cRatio T.I.X0 * T.q ^ 2) := by
  linear_combination T.q ^ 2 * cRatio_mul T

lemma cDn_ne : cDn T ≠ 0 := by
  rw [cDn_eq]
  exact mul_ne_zero T.hd31 T.hdChart

lemma uPar_cDn : uPar (cRatio T.I.X0) T.q * cDn T = cUn T := by
  rw [cDn_eq]
  linear_combination (T.I.X0 2 - T.I.X0 1) * uPar_mul T + (2 * T.q - T.q ^ 2) * cRatio_mul T

lemma vPar_cDn : vPar (cRatio T.I.X0) T.q * cDn T = cVn T := by
  rw [cDn_eq]
  linear_combination (T.I.X0 2 - T.I.X0 1) * vPar_mul T + T.q ^ 2 * cRatio_mul T

lemma bChart_d30 : (T.I.X0 2 - T.I.X0 0) * T.Wm 0 =
    T.h ^ 2 * (uPar (cRatio T.I.X0) T.q ^ 2 - 1) := by
  rw [T.hWm0]
  exact bChart_eq _ _ _ T.hd30

lemma Wm0_ne : T.Wm 0 ≠ 0 := by rw [T.hWm0]; exact T.hb
lemma Wp0_ne : T.Wp 0 ≠ 0 := by rw [T.hWp0]; exact T.ha

lemma aChart_mul : T.Wp 0 * T.Wm 0 = T.I.X0 2 * T.Wm 0 + T.h ^ 2 := by
  rw [T.hWp0, T.hWm0, aChart, add_mul, div_mul_cancel₀ _ T.hb]

lemma SExt_zero (i : Fin 3) :
    SExt T.X T.Y T.Wp T.Wm i 0 = (T.Wp 0 - T.I.X0 i) * T.Wm 0 := by
  show (T.Wp 0 - T.X i 0) * (T.Wm (0 - 0) - (if 2 ≤ 0 - 0 then T.Y i (0 - 0 - 2) else 0)) = _
  simp [T.hX0f]

lemma uPar_ne : uPar (cRatio T.I.X0) T.q ≠ 0 := by
  intro hu
  have h0 := T.hSext0 0
  rw [SExt_zero] at h0
  apply h0
  have h1 := bChart_d30 T
  rw [hu] at h1
  linear_combination aChart_mul T + h1

lemma vPar_ne : vPar (cRatio T.I.X0) T.q ≠ 0 := by
  intro hv
  have h0 := T.hSext0 1
  rw [SExt_zero] at h0
  apply h0
  have h1 := bChart_d30 T
  have hu := uPar_mul T
  have hv0 := vPar_mul T
  have hc := cRatio_mul T
  rw [hv] at hv0
  have key : (1 - cRatio T.I.X0 * T.q ^ 2) ^ 2 *
      (uPar (cRatio T.I.X0) T.q ^ 2 - 1 + cRatio T.I.X0) = 0 := by
    linear_combination (uPar (cRatio T.I.X0) T.q * (1 - cRatio T.I.X0 * T.q ^ 2) +
      (2 * cRatio T.I.X0 * T.q - cRatio T.I.X0 * T.q ^ 2 - 1)) * hu -
      cRatio T.I.X0 * (1 + cRatio T.I.X0 * T.q ^ 2 - 2 * T.q) * hv0
  have key2 : uPar (cRatio T.I.X0) T.q ^ 2 - 1 + cRatio T.I.X0 = 0 :=
    (mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 T.hdChart)
  have h3 : (T.I.X0 2 - T.I.X0 0) * ((T.Wp 0 - T.I.X0 1) * T.Wm 0) = 0 := by
    linear_combination (T.I.X0 2 - T.I.X0 0) * aChart_mul T + (T.I.X0 2 - T.I.X0 1) * h1 +
      T.h ^ 2 * (T.I.X0 2 - T.I.X0 1) * key2 - T.h ^ 2 * hc
  exact (mul_eq_zero.mp h3).resolve_left T.hd30

lemma cUn_ne : cUn T ≠ 0 := by
  rw [← uPar_cDn]; exact mul_ne_zero (uPar_ne T) (cDn_ne T)

lemma cVn_ne : cVn T ≠ 0 := by
  rw [← vPar_cDn]; exact mul_ne_zero (vPar_ne T) (cDn_ne T)

lemma relT_Wm0 : ev (envT T) relWm0 = 0 := by
  simp only [relWm0, ev_sub, ev_mul, evT_d30, evT_Dn, evT_Un, evT_pWm, evT_ph]
  linear_combination cDn T ^ 2 * bChart_d30 T +
    T.h ^ 2 * (uPar (cRatio T.I.X0) T.q * cDn T + cUn T) * uPar_cDn T

lemma relT_Wp0 : ev (envT T) relWp0 = 0 := by
  simp only [relWp0, ev_sub, ev_mul, evT_pWp, evT_pWm, evT_pX, evT_ph, f3_two, T.hX0f]
  linear_combination aChart_mul T

lemma jrE_zero (i : Fin 3) : jrE T i 0 = extLead T.I.X0 T.q T.h i := by
  show triangleReciprocalJet _ _ 0 = _
  rw [triangleReciprocalJet.eq_1]

lemma relT_RE0 {i : ℕ} (hi : i < 3) : ev (envT T) (relRE0 i) = 0 := by
  interval_cases i
  · simp only [relRE0, ev_sub, ev_mul, evT_ph, evT_Un, evT_Dn, evT_pRE, f3_zero, jrE_zero]
    have hr : T.h * uPar (cRatio T.I.X0) T.q * extLead T.I.X0 T.q T.h 0 = 1 :=
      mul_inv_cancel₀ (mul_ne_zero T.hh (uPar_ne T))
    linear_combination cDn T * hr - T.h * extLead T.I.X0 T.q T.h 0 * uPar_cDn T
  · simp only [relRE0, ev_sub, ev_mul, evT_ph, evT_Vn, evT_Dn, evT_pRE, f3_one, jrE_zero]
    have hr : T.h * vPar (cRatio T.I.X0) T.q * extLead T.I.X0 T.q T.h 1 = 1 :=
      mul_inv_cancel₀ (mul_ne_zero T.hh (vPar_ne T))
    linear_combination cDn T * hr - T.h * extLead T.I.X0 T.q T.h 1 * vPar_cDn T
  · simp only [relRE0, ev_sub, ev_mul, evT_ph, evT_pRE, f3_two, jrE_zero, ev_const]
    have hr : T.h * 1 * extLead T.I.X0 T.q T.h 2 = 1 :=
      mul_inv_cancel₀ (mul_ne_zero T.hh one_ne_zero)
    push_cast
    linear_combination hr

/-! ### Order two -/

lemma relT_Wp2 : ev (envT T) relWp2 = 0 := by
  simp only [relWp2, ev_sub, ev_mul, ev_smul, evT_pWp, evT_pWm, evT_pw]
  push_cast
  linear_combination 4 * T.hWp2

lemma relT_Wm2 : ev (envT T) relWm2 = 0 := by
  have h := T.hWm2
  rw [sum_f3] at h
  simp only [relWm2, ev_append, ev_mul, ev_smul, ev_sum3, evT_pWp, evT_pWm, evT_pw, evT_pX,
    evT_pY]
  push_cast
  linear_combination 4 * h

end Jet

/-! ### The order-two block in an arbitrary environment -/

section X2
omit [CharZero K]
variable (e : MAtom → K)

lemma ev_relX2c : ev e relX2c = e (aX 0 2) + (e (aX 1 2) + e (aX 2 2)) := by
  simp [relX2c, sum3, pX]

lemma ev_relInA : ev e relInA =
    4 * (e (aX 0 2) * e (aY 0 0) + (e (aX 1 2) * e (aY 1 0) + e (aX 2 2) * e (aY 2 0))) := by
  simp [relInA, sum3, pX, pY]

lemma ev_relPotA : ev e relPotA =
    4 * (e (aRI 0 0) ^ 3 * (e (aY 1 0) - e (aY 0 0)) * (e (aX 1 2) - e (aX 0 2)) +
      (e (aRI 1 0) ^ 3 * (e (aY 2 0) - e (aY 1 0)) * (e (aX 2 2) - e (aX 1 2)) +
       e (aRI 2 0) ^ 3 * (e (aY 0 0) - e (aY 2 0)) * (e (aX 0 2) - e (aX 2 2)))) := by
  simp only [relPotA, ev_smul, ev_sum3, ev_mul, z3, dYp, dXp, hiN, ev_sub, pX, pY, pRI, ev_atom]
  push_cast
  ring

end X2

section Jet2
variable (T : TriJet K)

lemma relT_X2c : ev (envT T) relX2c = 0 := by
  have h := T.hX2c
  rw [sum_f3] at h
  rw [ev_relX2c]
  exact h

lemma relT_In : ev (envT T) relIn = 0 := by
  have h := T.hinertia
  rw [sum_f3, sum_f3] at h
  rw [relIn, ev_append, ev_relInA, relInR, ev_append, ev_smul, ev_smul, ev_sum3,
    ev_cau_eq (envT T) (evT_pWp T) (evT_pWm T)]
  simp only [ev_append, ev_mul, evT_pX, evT_pY, envT_aX, envT_aY]
  push_cast
  linear_combination 4 * h

lemma dY_0 : T.I.dY 0 = T.I.Y0 1 - T.I.Y0 0 := rfl
lemma dY_1 : T.I.dY 1 = T.I.Y0 2 - T.I.Y0 1 := rfl
lemma dY_2 : T.I.dY 2 = T.I.Y0 0 - T.I.Y0 2 := rfl

lemma evT_mOff8 {e : ℕ} (he : e < 3) :
    ev (envT T) (mOff8 e) = 8 * mOffset T.I T.X T.Y (f3 e) := by
  simp only [mOff8, mOffA, mOffB, ev_append, ev_smul, ev_mul, evT_z3, evT_dXp T he, evT_dYp T he,
    evT_pRI, jrI_zero, mOffset]
  push_cast
  ring

lemma relT_Pot : ev (envT T) relPot = 0 := by
  have h := T.hpotential1
  rw [sum_f3, sum_f3] at h
  rw [relPot, ev_append, ev_relPotA, relPotR, ev_append, ev_smul, ev_smul, ev_sum3, ev_sum3,
    evT_mOff8 T (by norm_num), evT_mOff8 T (by norm_num), evT_mOff8 T (by norm_num)]
  simp only [evT_pRE, envT_aRI, envT_aX, envT_aY, jrI_zero, f3_zero, f3_one, f3_two, T.hY0f,
    zOf_0, zOf_1, zOf_2]
  rw [dY_0, dY_1, dY_2] at h
  simp only [f3_zero, f3_one, f3_two] at h
  push_cast
  linear_combination 8 * h

end Jet2

/-! ## Pivot coefficients -/

section Piv
variable {A : Type} [DecidableEq A] {F : Type*} [Field F] (e : A → F)

/-- The atom does not occur. -/
def freeOf (a : A) (p : PE A) : Bool := p.all fun t => !t.2.contains a

lemma pivCoef_append (p q : PE A) (a : A) :
    pivCoef e (p ++ q) a = pivCoef e p a + pivCoef e q a := by
  simp [pivCoef]

lemma pivCoef_smul (c : ℤ) (p : PE A) (a : A) :
    pivCoef e (PE.smul c p) a = (c : F) * pivCoef e p a := by
  induction p with
  | nil => simp [pivCoef, PE.smul]
  | cons t ts ih =>
    simp only [pivCoef, PE.smul, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> push_cast <;> ring

lemma pivCoef_sub (p q : PE A) (a : A) :
    pivCoef e (PE.sub p q) a = pivCoef e p a - pivCoef e q a := by
  rw [PE.sub, pivCoef_append, pivCoef_smul]
  push_cast
  ring

lemma pivCoef_free {p : PE A} {a : A} (h : freeOf a p = true) : pivCoef e p a = 0 := by
  unfold pivCoef
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  have hn : a ∉ t.2 := by simpa using List.all_eq_true.mp h t ht
  simp only [hn, ↓reduceIte]

lemma pivCoef_mul_left (q : PE A) (a : A) : pivCoef e (PE.mul (PE.atom a) q) a = ev e q := by
  induction q with
  | nil => simp [pivCoef, PE.mul, PE.atom]
  | cons t ts ih =>
    simp only [pivCoef, PE.mul, PE.atom, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ev_cons]
    simp [tev]

lemma pivCoef_mul_right {p : PE A} {a : A} (h : freeOf a p = true) :
    pivCoef e (PE.mul p (PE.atom a)) a = ev e p := by
  induction p with
  | nil => simp [pivCoef, PE.mul]
  | cons t ts ih =>
    have h' : freeOf a ts = true := by
      simp only [freeOf, List.all_cons, Bool.and_eq_true] at h
      exact h.2
    have hn : a ∉ t.2 := by
      simp only [freeOf, List.all_cons, Bool.and_eq_true] at h
      simpa using h.1
    have ih' := ih h'
    simp only [pivCoef, PE.mul, PE.atom, List.flatMap_cons, List.map_cons, List.map_nil,
      List.map_append, List.sum_append, List.sum_cons, List.sum_nil] at ih' ⊢
    rw [ih', ev_cons]
    simp [tev, List.erase_append_right _ hn]

lemma ev_congr_on (e' : A → F) (known : List A) (hk : ∀ b ∈ known, e b = e' b) (p : PE A)
    (hp : (p.all fun t => t.2.all fun b => known.contains b) = true) : ev e p = ev e' p := by
  unfold ev
  congr 1
  apply List.map_congr_left
  intro t ht
  have h1 := List.all_eq_true.mp hp t ht
  unfold tev
  congr 2
  apply List.map_congr_left
  intro b hb
  exact hk b (by simpa using List.all_eq_true.mp h1 b hb)

end Piv

/-! ## The items on a jet -/

section Items
variable (T : TriJet K)

/-- The jet satisfies the relation of an item. -/
abbrev TOK (p : PItem) : Prop := ev (envT T) p.1.rel = 0

lemma e3_lt {i : ℕ} (h : i ∈ e3) : i < 3 := by
  simp only [e3, List.mem_cons, List.mem_nil_iff, or_false] at h
  omega

lemma tok_map {f : ℕ → PItem} (h : ∀ i, i < 3 → TOK T (f i)) : ∀ p ∈ e3.map f, TOK T p := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  exact h i (e3_lt hi)

lemma tok_ite {c : Prop} [Decidable c] {l : List PItem} (h : c → ∀ p ∈ l, TOK T p) :
    ∀ p ∈ (if c then l else []), TOK T p := by
  split_ifs with hc
  · exact h hc
  · simp

lemma pitemsA_T : ∀ p ∈ pitemsA, TOK T p := by
  unfold pitemsA
  simp only [List.forall_mem_append]
  and_intros
  · exact tok_map T fun i hi => relT_X1 T hi
  · exact tok_map T fun i hi => relT_Y1 T hi
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact relT_Wm0 T
    · exact relT_Wp0 T
  · exact tok_map T fun i hi => relT_RE0 T hi
  · exact tok_map T fun i hi => relT_SI T hi 0
  · exact tok_map T fun i hi => relT_SI T hi 1
  · exact tok_map T fun i _ => relT_SE T i 0
  · exact tok_map T fun i _ => relT_ISE T i
  · exact tok_map T fun i _ => relT_SE T i 1
  · exact tok_map T fun i _ => relT_RI T i (n := 1) le_rfl 2 (by norm_num)
  · exact tok_map T fun i _ => relT_RE T i (n := 1) le_rfl 2 (by norm_num)
  · exact tok_map T fun i _ => relT_R2I T i 0
  · exact tok_map T fun i _ => relT_R2I T i 1
  · exact tok_map T fun i _ => relT_R3I T i 0
  · exact tok_map T fun i _ => relT_R3I T i 1
  · exact tok_map T fun i _ => relT_R2E T i 0
  · exact tok_map T fun i _ => relT_R2E T i 1
  · exact tok_map T fun i _ => relT_R3E T i 0
  · exact tok_map T fun i _ => relT_R3E T i 1
  · exact tok_map T fun i hi => relT_Y T hi (k := 2) le_rfl 24 (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact relT_Wp2 T
    · exact relT_Wm2 T
    · exact relT_Wp T (k := 4) le_rfl 24 (by norm_num)
    · exact relT_Wm T (k := 4) le_rfl 24 (by norm_num)

lemma pitemsLevel_T {n : ℕ} (hn : 2 ≤ n) : ∀ p ∈ pitemsLevel n, TOK T p := by
  unfold pitemsLevel
  simp only [List.forall_mem_append]
  and_intros
  · exact tok_map T fun i hi => relT_SI T hi n
  · exact tok_map T fun i _ => relT_SE T i n
  · exact tok_map T fun i _ => relT_RI T i (by omega) _ (by push_cast; ring)
  · exact tok_map T fun i _ => relT_RE T i (by omega) _ (by push_cast; ring)
  · exact tok_map T fun i _ => relT_R2I T i n
  · exact tok_map T fun i _ => relT_R3I T i n
  · refine tok_ite T fun _ => ?_
    simp only [List.forall_mem_append]
    exact ⟨tok_map T fun i _ => relT_R2E T i n, tok_map T fun i _ => relT_R3E T i n⟩
  · exact tok_map T fun i hi => relT_X T hi (k := n + 1) (by omega) _ (by push_cast; ring)
  · exact tok_map T fun i hi => relT_Y T hi (k := n + 1) (by omega) _ (by push_cast; ring)
  · refine tok_ite T fun h4 => ?_
    subst h4
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact relT_Wp T (k := 5) (by norm_num) 45 (by norm_num)
    · exact relT_Wm T (k := 5) (by norm_num) 45 (by norm_num)
  · refine tok_ite T fun _ => ?_
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp
    exact relT_U T (n - 1)

lemma pitemsB_T : ∀ p ∈ pitemsB, TOK T p := by
  unfold pitemsB
  simp only [List.forall_mem_append]
  and_intros
  · exact pitemsLevel_T T le_rfl
  · exact pitemsLevel_T T (by norm_num)
  · exact pitemsLevel_T T (by norm_num)
  · exact pitemsLevel_T T (by norm_num)
  · exact tok_map T fun i hi => relT_SI T hi 6
  · exact tok_map T fun i _ => relT_RI T i (n := 6) (by norm_num) 12 (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp
    exact relT_U T 5

/-! ### Pivots of the chart steps -/

def usA : List (UStep MAtom) := pitemsA.filterMap toU
def usB : List (UStep MAtom) := pitemsB.filterMap toU
def known1 : List MAtom := usA.map UStep.piv ++ baseAtoms
def known2 : List MAtom := [aX 0 2, aX 1 2, aX 2 2] ++ known1

def gensA : List (MPE × MAtom) :=
  [(relWm0, aWm 0), (relWp0, aWp 0), (relRE0 0, aRE 0 0), (relRE0 1, aRE 1 0),
   (relRE0 2, aRE 2 0), (relISE 0, aISE 0), (relISE 1, aISE 1), (relISE 2, aISE 2),
   (relWp2, aWp 2), (relWm2, aWm 2)]

def isGenIn (l : List (MPE × MAtom)) : UStep MAtom → Bool
  | .gen rel piv => l.contains (rel, piv)
  | _ => true

lemma gensA_ok : usA.all (isGenIn gensA) = true := by decide +kernel
lemma gensB_ok : usB.all (isGenIn []) = true := by decide +kernel
lemma scopeA_ok : scopeOK baseAtoms usA = true := by decide +kernel
lemma scopeB_ok : scopeOK known2 usB = true := by decide +kernel
lemma relInR_ok : (relInR.all fun t => t.2.all fun b => known1.contains b) = true := by
  decide +kernel
lemma relPotR_ok : (relPotR.all fun t => t.2.all fun b => known1.contains b) = true := by
  decide +kernel
lemma aU_ok : ([2, 3, 4, 5].all fun m => (usB.map UStep.piv).contains (aU m)) = true := by
  decide +kernel

lemma pWm_zero : pWm 0 = PE.atom (aWm 0) := by simp [pWm]
lemma pWp_zero : pWp 0 = PE.atom (aWp 0) := by simp [pWp]
lemma pWm_two : pWm 2 = PE.atom (aWm 2) := by simp [pWm]
lemma pWp_two : pWp 2 = PE.atom (aWp 2) := by simp [pWp]

lemma pivA : ∀ rel piv, UStep.gen rel piv ∈ usA → pivCoef (envT T) rel piv ≠ 0 := by
  intro rel piv h
  have h1 := List.all_eq_true.mp gensA_ok _ h
  have h2 : (rel, piv) ∈ gensA := by simpa [isGenIn] using h1
  simp only [gensA, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h2
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [relWm0, pWm_zero, pivCoef_sub, pivCoef_mul_right _ (by decide +kernel),
      pivCoef_free _ (by decide +kernel), sub_zero, ev_mul, ev_mul, evT_d30, evT_Dn]
    exact mul_ne_zero T.hd30 (mul_ne_zero (cDn_ne T) (cDn_ne T))
  · rw [relWp0, pWp_zero, pivCoef_sub, pivCoef_sub, pivCoef_mul_left,
      pivCoef_free _ (by decide +kernel), pivCoef_free _ (by decide +kernel), sub_zero, sub_zero,
      evT_pWm]
    exact Wm0_ne T
  · rw [show relRE0 0 = PE.sub (PE.mul (PE.mul ph Un) (PE.atom (aRE 0 0))) Dn from rfl,
      pivCoef_sub, pivCoef_mul_right _ (by decide +kernel), pivCoef_free _ (by decide +kernel),
      sub_zero, ev_mul, evT_ph, evT_Un]
    exact mul_ne_zero T.hh (cUn_ne T)
  · rw [show relRE0 1 = PE.sub (PE.mul (PE.mul ph Vn) (PE.atom (aRE 1 0))) Dn from rfl,
      pivCoef_sub, pivCoef_mul_right _ (by decide +kernel), pivCoef_free _ (by decide +kernel),
      sub_zero, ev_mul, evT_ph, evT_Vn]
    exact mul_ne_zero T.hh (cVn_ne T)
  · rw [show relRE0 2 = PE.sub (PE.mul ph (PE.atom (aRE 2 0))) (PE.const 1) from rfl,
      pivCoef_sub, pivCoef_mul_right _ (by decide +kernel), pivCoef_free _ (by decide +kernel),
      sub_zero, evT_ph]
    exact T.hh
  · rw [relISE, pISE, pivCoef_sub, pivCoef_mul_right _ (by decide +kernel),
      pivCoef_free _ (by decide +kernel), sub_zero, evT_pSE]
    exact T.hSext0 _
  · rw [relISE, pISE, pivCoef_sub, pivCoef_mul_right _ (by decide +kernel),
      pivCoef_free _ (by decide +kernel), sub_zero, evT_pSE]
    exact T.hSext0 _
  · rw [relISE, pISE, pivCoef_sub, pivCoef_mul_right _ (by decide +kernel),
      pivCoef_free _ (by decide +kernel), sub_zero, evT_pSE]
    exact T.hSext0 _
  · rw [relWp2, pWp_two, pivCoef_sub, pivCoef_smul, pivCoef_mul_right _ (by decide +kernel),
      pivCoef_free _ (by decide +kernel), sub_zero, evT_pWm]
    exact mul_ne_zero (by norm_num) (Wm0_ne T)
  · rw [relWm2, pWm_two, pivCoef_append, pivCoef_smul, pivCoef_mul_right _ (by decide +kernel),
      pivCoef_free _ (by decide +kernel), add_zero, evT_pWp]
    exact mul_ne_zero (by norm_num) (Wp0_ne T)

lemma toU_rel {p : PItem} {u : UStep MAtom} (h : toU p = some u) : u.rel = p.1.rel := by
  rcases p with ⟨it, o⟩
  cases it with
  | simple c0 a rest =>
    simp only [toU, Option.some.injEq] at h
    subst h
    rfl
  | test rel =>
    cases o with
    | none => simp [toU] at h
    | some x =>
      simp only [toU, Option.some.injEq] at h
      subst h
      rfl

/-- **The link.** An environment satisfying every march item and agreeing with the jet on the
base atoms kills the four `F` atoms. -/
theorem march_link (e' : MAtom → K) (hit : ∀ it ∈ marchItems, ev e' it.rel = 0)
    (hbase : ∀ b ∈ baseAtoms, envT T b = e' b) : ∀ m ∈ [2, 3, 4, 5], e' (aF m) = 0 := by
  have mem : ∀ p ∈ pitemsA ++ pitemsX2 ++ pitemsB ++ pitemsF, ev e' p.1.rel = 0 :=
    fun p hp => hit _ (List.mem_map_of_mem hp)
  -- the chart and the first orders
  have hA := agree_steps (envT T) e' usA baseAtoms hbase scopeA_ok
    (fun u hu => by
      obtain ⟨p, hp, hpu⟩ := List.mem_filterMap.mp hu
      rw [toU_rel hpu]
      exact ⟨pitemsA_T T p hp, mem p (by simp [hp])⟩)
    (pivA T)
  have hk1 : ∀ b ∈ known1, envT T b = e' b := by
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact hA b h
    · exact hbase b h
  -- the order-two plus column
  have hY : ∀ i, i < 3 → e' (aY i 0) = T.I.Y0 (f3 i) := fun i hi => by
    rw [← hbase _ (by interval_cases i <;> decide), envT_aY, T.hY0f]
  have hZ : ∀ i, i < 3 → e' (aRI i 0) = T.I.zOf (f3 i) := fun i hi => by
    rw [← hbase _ (by interval_cases i <;> decide), envT_aRI, jrI_zero]
  have c1 := relT_X2c T
  have c1' := mem (tN relX2c) (by simp [pitemsX2])
  have c2 := relT_In T
  have c2' := mem (tN relIn) (by simp [pitemsX2])
  have c3 := relT_Pot T
  have c3' := mem (tN relPot) (by simp [pitemsX2])
  have r2 := ev_congr_on (envT T) e' known1 hk1 relInR relInR_ok
  have r3 := ev_congr_on (envT T) e' known1 hk1 relPotR relPotR_ok
  change ev e' relX2c = 0 at c1'
  change ev e' relIn = 0 at c2'
  change ev e' relPot = 0 at c3'
  rw [ev_relX2c] at c1 c1'
  rw [relIn, ev_append, ev_relInA] at c2 c2'
  rw [relPot, ev_append, ev_relPotA] at c3 c3'
  rw [hY 0 (by norm_num), hY 1 (by norm_num), hY 2 (by norm_num)] at c2' c3'
  rw [hZ 0 (by norm_num), hZ 1 (by norm_num), hZ 2 (by norm_num)] at c3'
  simp only [envT_aX, envT_aY, envT_aRI, jrI_zero, T.hY0f, f3_zero, f3_one, f3_two, zOf_0, zOf_1,
    zOf_2] at c1 c2 c3 c2' c3'
  have key := TriInit.col2_unique T.I T.hdet
    (d0 := T.X 0 2 - e' (aX 0 2)) (d1 := T.X 1 2 - e' (aX 1 2)) (d2 := T.X 2 2 - e' (aX 2 2))
    (by linear_combination c1 - c1')
    (by linear_combination (c2 - c2' - r2) / 4)
    (by rw [dY_0, dY_1, dY_2]; linear_combination (c3 - c3' - r3) / 4)
  have hk2 : ∀ b ∈ known2, envT T b = e' b := by
    intro b hb
    simp only [known2, List.cons_append, List.nil_append, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | hb
    · rw [envT_aX, f3_zero]; exact sub_eq_zero.mp key.1
    · rw [envT_aX, f3_one]; exact sub_eq_zero.mp key.2.1
    · rw [envT_aX, f3_two]; exact sub_eq_zero.mp key.2.2
    · exact hk1 b hb
  -- the march
  have hB := agree_steps (envT T) e' usB known2 hk2 scopeB_ok
    (fun u hu => by
      obtain ⟨p, hp, hpu⟩ := List.mem_filterMap.mp hu
      rw [toU_rel hpu]
      exact ⟨pitemsB_T T p hp, mem p (by simp [hp])⟩)
    (fun rel piv h => by
      have h1 := List.all_eq_true.mp gensB_ok _ h
      simp [isGenIn] at h1)
  intro m hm
  have hU : envT T (aU m) = e' (aU m) :=
    hB _ (by simpa using List.all_eq_true.mp aU_ok m hm)
  have h0 : envT T (aU m) = 0 := by
    rw [envT_aU]
    refine T.hpot m ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    omega
  have hF := mem (tN (relF m)) (by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [pitemsF])
  change ev e' (relF m) = 0 at hF
  rw [relF, ev_sub, ev_mul, ev_atom, ev_atom, ev_atom, ← hU, h0, mul_zero, zero_sub,
    neg_eq_zero] at hF
  exact hF

end Items

end RP
end Saari.EqualMass
