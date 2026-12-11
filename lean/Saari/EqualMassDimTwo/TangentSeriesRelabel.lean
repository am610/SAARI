import Saari.EqualMassDimTwo.TangentSeriesModel

/-!
# Equal-Mass (`no_dim_two`, D2.6): relabelling the bodies of an inertial tangential model (`0 sorry`)

The series-level local exclusions fix a labelling of the four bodies (e.g. binaries `{0,1}`, `{2,3}`).
`TangentInertialModel.relabel σ` transports a model along a permutation `σ` of the bodies, with the
induced action `edgeMap σ` on the six edges, so that the fixed-labelling results apply to every
instance of a collision pattern.

* `edgeMap`, `edgeMap_edgeOfPair`, `edgeMap_injective`;
* `TangentInertialModel.relabel`, `relabel_Pc`, `relabel_Mc`, `relabel_rr`, `eqMask_relabel_Pc/Mc`;
* `exists_perm_of_ne`: a permutation with prescribed values;
* `exists_adjacent_labels`, `exists_triangle_labels`: bodies realising two adjacent edges / a
  transitive three-edge mask.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

/-- Action of a permutation of the bodies on the edges. -/
def edgeMap (σ : Equiv.Perm (Fin 4)) (e : Fin 6) : Fin 6 :=
  edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2)

lemma edgeOfPair_comm : ∀ i j : Fin 4, edgeOfPair i j = edgeOfPair j i := by decide

lemma sqDistPair_edgeOfPair : ∀ i j : Fin 4, i ≠ j →
    sqDistPair (edgeOfPair i j) = (i, j) ∨ sqDistPair (edgeOfPair i j) = (j, i) := by decide

lemma sqDistPair_fst_ne_snd : ∀ e : Fin 6, (sqDistPair e).1 ≠ (sqDistPair e).2 := by decide

lemma edgeOfPair_sqDistPair : ∀ e : Fin 6, edgeOfPair (sqDistPair e).1 (sqDistPair e).2 = e := by
  decide

lemma edgeOfPair_inj : ∀ i j k l : Fin 4, i ≠ j → k ≠ l → edgeOfPair i j = edgeOfPair k l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by decide

lemma edgeMap_edgeOfPair (σ : Equiv.Perm (Fin 4)) {i j : Fin 4} (hij : i ≠ j) :
    edgeMap σ (edgeOfPair i j) = edgeOfPair (σ i) (σ j) := by
  unfold edgeMap
  rcases sqDistPair_edgeOfPair i j hij with h | h <;> rw [h]
  exact edgeOfPair_comm _ _

lemma edgeMap_injective (σ : Equiv.Perm (Fin 4)) : Function.Injective (edgeMap σ) := by
  intro e f h
  unfold edgeMap at h
  rcases edgeOfPair_inj _ _ _ _ (σ.injective.ne (sqDistPair_fst_ne_snd e))
    (σ.injective.ne (sqDistPair_fst_ne_snd f)) h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← edgeOfPair_sqDistPair e, ← edgeOfPair_sqDistPair f, σ.injective h1, σ.injective h2]
  · rw [← edgeOfPair_sqDistPair e, ← edgeOfPair_sqDistPair f, σ.injective h1, σ.injective h2,
      edgeOfPair_comm]

lemma edgeMap_bijective (σ : Equiv.Perm (Fin 4)) : Function.Bijective (edgeMap σ) :=
  Finite.injective_iff_bijective.mp (edgeMap_injective σ)

lemma eqMask_comp {α : Type*} [DecidableEq α] (f : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    eqMask (fun i => f (σ i)) e = eqMask f (edgeMap σ e) := by
  unfold edgeMap
  rw [eqMask_edgeOfPair f (σ.injective.ne (sqDistPair_fst_ne_snd e))]
  rfl

/-- A permutation of the bodies with prescribed values. -/
lemma exists_perm_of_ne (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = l := by
  have hinj : Function.Injective ![i, j, k, l] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; simp [*, Ne.symm]) 
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

/-- Two adjacent edges are `{i,j}`, `{i,k}` for a labelling `i, j, k, l` of the bodies. -/
lemma exists_adjacent_labels : ∀ e f : Fin 6, f ≠ e → f ≠ compEdge e →
    ∃ i j k l : Fin 4, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) ∧
      edgeOfPair i j = e ∧ edgeOfPair i k = f := by
  decide

/-- The three edges of a transitive three-edge mask form a triangle `{i,j,k}`. -/
lemma exists_triangle_labels : ∀ c : Fin 64, maskCount (maskOfCode c) = 3 →
    IsTransMask (maskOfCode c) →
    ∃ i j k l : Fin 4, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) ∧
      maskOfCode c (edgeOfPair i j) = true ∧ maskOfCode c (edgeOfPair i k) = true ∧
      maskOfCode c (edgeOfPair j k) = true := by
  decide +kernel

lemma three_le_maskCount {m : Fin 6 → Bool} {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : m a = true) (hb : m b = true) (hc : m c = true) : 3 ≤ maskCount m := by
  unfold maskCount
  have hsub : ({a, b, c} : Finset (Fin 6)) ⊆ univ.filter fun e => m e = true := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_filter]
    rcases hx with rfl | rfl | rfl
    · exact ⟨mem_univ _, ha⟩
    · exact ⟨mem_univ _, hb⟩
    · exact ⟨mem_univ _, hc⟩
  have h3 : ({a, b, c} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [← h3]
  exact card_le_card hsub

lemma eqMask_or_iff {α : Type*} [DecidableEq α] (f g : Fin 4 → α) (e : Fin 6) :
    (eqMask f e || eqMask g e) = true ↔
      f (sqDistPair e).1 = f (sqDistPair e).2 ∨ g (sqDistPair e).1 = g (sqDistPair e).2 := by
  unfold eqMask
  rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]

/-- The force sum on body `σ i`, reindexed by `σ`. -/
lemma relabel_force {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 4)) (rr : Fin 6 → R)
    (f : Fin 4 → R) (i : Fin 4) :
    ∑ j ∈ univ.erase i, (fun e => rr (edgeMap σ e)) (edgeOfPair i j) ^ 3 *
        ((fun i => f (σ i)) j - (fun i => f (σ i)) i) =
      ∑ j ∈ univ.erase (σ i), rr (edgeOfPair (σ i) j) ^ 3 * (f j - f (σ i)) := by
  refine Finset.sum_equiv σ (fun j => ?_) fun j hj => ?_
  · simp only [mem_erase, mem_univ, and_true, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  · simp only []
    rw [edgeMap_edgeOfPair σ (ne_of_mem_erase hj).symm]

lemma relabel_sq {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 4)) (rr : Fin 6 → R)
    (f g : Fin 4 → R)
    (h : ∀ e : Fin 6, rr e ^ 2 * ((f (sqDistPair e).2 - f (sqDistPair e).1) *
      (g (sqDistPair e).2 - g (sqDistPair e).1)) = 1) (e : Fin 6) :
    (fun e => rr (edgeMap σ e)) e ^ 2 *
      (((fun i => f (σ i)) (sqDistPair e).2 - (fun i => f (σ i)) (sqDistPair e).1) *
        ((fun i => g (σ i)) (sqDistPair e).2 - (fun i => g (σ i)) (sqDistPair e).1)) = 1 := by
  have h' := h (edgeMap σ e)
  simp only []
  generalize hE : edgeMap σ e = E at h' ⊢
  unfold edgeMap at hE
  rcases sqDistPair_edgeOfPair _ _ (σ.injective.ne (sqDistPair_fst_ne_snd e)) with h1 | h1
  · rw [hE] at h1; rw [h1] at h'; exact h'
  · rw [hE] at h1; rw [h1] at h'; linear_combination h'

lemma relabel_sum {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 4)) (rr : Fin 6 → R) :
    ∑ e, (fun e => rr (edgeMap σ e)) e = ∑ e, rr e :=
  (Equiv.ofBijective _ (edgeMap_bijective σ)).sum_comp rr

section Model

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

omit [CharZero C] in
/-- **Relabelling of the bodies** by a permutation `σ`: body `i` of the new model is body `σ i`
of the old one, edge `e` of the new model is edge `edgeMap σ e` of the old one. -/
noncomputable def relabel (σ : Equiv.Perm (Fin 4)) : TangentInertialModel P m where
  p := fun i => T.p (σ i)
  q := fun i => T.q (σ i)
  rr := fun e => T.rr (edgeMap σ e)
  U := T.U
  hp_reg := fun i => T.hp_reg _
  hq_reg := fun i => T.hq_reg _
  hp_sum := by rw [← T.hp_sum]; exact Equiv.sum_comp σ T.p
  hq_sum := by rw [← T.hq_sum]; exact Equiv.sum_comp σ T.q
  hinertia := by rw [← T.hinertia]; exact Equiv.sum_comp σ fun i => T.p i * T.q i
  hZr := fun e => relabel_sq σ T.rr T.p T.q T.hZr e
  hU := (relabel_sum σ T.rr).trans T.hU
  hNp := fun i => (T.hNp (σ i)).trans
    (congrArg (HahnSeries.single (2 * m) (1 : F) * ·) (relabel_force σ T.rr T.p i).symm)
  hNq := fun i => (T.hNq (σ i)).trans
    (congrArg (HahnSeries.single (2 * m) (1 : F) * ·) (relabel_force σ T.rr T.q i).symm)

omit [CharZero C] in
@[simp] theorem relabel_p (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : (T.relabel σ).p i = T.p (σ i) := rfl
omit [CharZero C] in
@[simp] theorem relabel_q (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : (T.relabel σ).q i = T.q (σ i) := rfl
omit [CharZero C] in
@[simp] theorem relabel_rr (σ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    (T.relabel σ).rr e = T.rr (edgeMap σ e) := rfl
omit [CharZero C] in
@[simp] theorem relabel_U (σ : Equiv.Perm (Fin 4)) : (T.relabel σ).U = T.U := rfl
omit [CharZero C] in
@[simp] theorem relabel_Pc (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (T.relabel σ).Pc i = T.Pc (σ i) := rfl
omit [CharZero C] in
@[simp] theorem relabel_Mc (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (T.relabel σ).Mc i = T.Mc (σ i) := rfl

omit [CharZero C] in
theorem eqMask_relabel_Pc [DecidableEq F] (σ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    eqMask (T.relabel σ).Pc e = eqMask T.Pc (edgeMap σ e) := eqMask_comp T.Pc σ e

omit [CharZero C] in
theorem eqMask_relabel_Mc [DecidableEq F] (σ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    eqMask (T.relabel σ).Mc e = eqMask T.Mc (edgeMap σ e) := eqMask_comp T.Mc σ e

omit [CharZero C] in
@[simp] theorem swap_Pc (i : Fin 4) : T.swap.Pc i = T.Mc i := rfl
omit [CharZero C] in
@[simp] theorem swap_Mc (i : Fin 4) : T.swap.Mc i = T.Pc i := rfl
omit [CharZero C] in
@[simp] theorem swap_rr (e : Fin 6) : T.swap.rr e = T.rr e := rfl

omit [CharZero C] in
/-- A reciprocal distance with a pole has a negative integer order. -/
theorem exists_pole_order {e : Fin 6} (h : (T.rr e).orderTop < 0) :
    ∃ n : ℕ, 0 < n ∧ (T.rr e).orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ) := by
  have hne : T.rr e ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at h; exact absurd h (by simp)
  have ho := HahnSeries.order_eq_orderTop_of_ne_zero hne
  rw [← ho] at h
  have hneg : (T.rr e).order < 0 := by exact_mod_cast h
  obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hneg.le
  refine ⟨n, by omega, ?_⟩
  rw [← ho, hn]

end TangentInertialModel

end Model

end DimTwoTangent
end Saari.EqualMass
