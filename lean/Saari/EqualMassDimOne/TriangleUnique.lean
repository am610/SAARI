import Saari.EqualMassDimOne.TriangleMarch

/-!
# Equal-Mass: uniqueness of the nontrue-triangle jet (`0 sorry`)

A `TriJet` is determined by its data `(I, q, h, w)`: two jets with the same
data have the same four columns.  The frame lemmas show that every reciprocal
jet and interior force at index `d` reads the columns only up to `d`, and the
exterior forces at index `d+3` read them only up to `d`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Saari.EqualMass
namespace FiniteInertialLaurentModel

variable {κ : Type*} [Field κ] [CharZero κ]

/-! ## Frame lemmas -/

lemma cauchySeq_congr_le {a a' b b' : ℕ → κ} {d : ℕ}
    (ha : ∀ r ≤ d, a r = a' r) (hb : ∀ r ≤ d, b r = b' r) :
    cauchySeq a b d = cauchySeq a' b' d := by
  simp only [cauchySeq, finSum_eq_sum_range]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [ha m hm', hb (d-m) (Nat.sub_le d m)]

lemma cauchySeq_agree {a a' b b' : ℕ → κ} {d : ℕ}
    (ha : ∀ r ≤ d, a r = a' r) (hb : ∀ r ≤ d, b r = b' r) :
    ∀ r ≤ d, cauchySeq a b r = cauchySeq a' b' r := fun _r hr =>
  cauchySeq_congr_le (fun s hs => ha s (hs.trans hr)) (fun s hs => hb s (hs.trans hr))

lemma rCubed_agree {a a' : ℕ → κ} {d : ℕ} (ha : ∀ r ≤ d, a r = a' r) :
    ∀ r ≤ d, rCubed a r = rCubed a' r :=
  cauchySeq_agree (cauchySeq_agree ha ha) ha

lemma triangleReciprocalJet_agree (z : κ) {S S' : ℕ → κ} {d : ℕ}
    (hS : ∀ r ≤ d, S r = S' r) :
    ∀ r ≤ d, triangleReciprocalJet z S r = triangleReciprocalJet z S' r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => rw [triangleReciprocalJet.eq_1, triangleReciprocalJet.eq_1]
    | succ n =>
      rw [triangleReciprocalJet.eq_2, triangleReciprocalJet.eq_2, hS 0 (Nat.zero_le _)]
      have hsum : (∑ j : Fin (n+1), (((n+1:ℕ):κ)+(j.val:κ)) *
          triangleReciprocalJet z S j.val * S (n+1-j.val)) =
          ∑ j : Fin (n+1), (((n+1:ℕ):κ)+(j.val:κ)) *
          triangleReciprocalJet z S' j.val * S' (n+1-j.val) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ih j.val j.isLt (by omega), hS (n+1-j.val) (by omega)]
      rw [hsum]

lemma SInt_agree {X Y X' Y' : Fin 3 → ℕ → κ} {d : ℕ}
    (hX : ∀ i, ∀ r ≤ d, X i r = X' i r) (hY : ∀ i, ∀ r ≤ d, Y i r = Y' i r) (e : Fin 3) :
    ∀ r ≤ d, SInt X Y e r = SInt X' Y' e r :=
  cauchySeq_agree
    (fun r hr => by rw [hX (edgeHi e) r hr, hX (edgeLo e) r hr])
    (fun r hr => by rw [hY (edgeHi e) r hr, hY (edgeLo e) r hr])

lemma rIntJet_agree (I : TriInit κ) {X Y X' Y' : Fin 3 → ℕ → κ} {d : ℕ}
    (hX : ∀ i, ∀ r ≤ d, X i r = X' i r) (hY : ∀ i, ∀ r ≤ d, Y i r = Y' i r) (e : Fin 3) :
    ∀ r ≤ d, rIntJet I X Y e r = rIntJet I X' Y' e r :=
  triangleReciprocalJet_agree (I.zOf e) (SInt_agree hX hY e)

lemma FpInt_congr (I : TriInit κ) {X Y X' Y' : Fin 3 → ℕ → κ} {d : ℕ}
    (hX : ∀ i, ∀ r ≤ d, X i r = X' i r) (hY : ∀ i, ∀ r ≤ d, Y i r = Y' i r) (i : Fin 3) :
    FpInt (rIntJet I X Y) X i d = FpInt (rIntJet I X' Y') X' i d := by
  unfold FpInt
  refine Finset.sum_congr rfl fun j _ => ?_
  exact cauchySeq_congr_le (rCubed_agree (rIntJet_agree I hX hY _) )
    (fun r hr => by rw [hX j r hr, hX i r hr])

lemma FmInt_congr (I : TriInit κ) {X Y X' Y' : Fin 3 → ℕ → κ} {d : ℕ}
    (hX : ∀ i, ∀ r ≤ d, X i r = X' i r) (hY : ∀ i, ∀ r ≤ d, Y i r = Y' i r) (i : Fin 3) :
    FmInt (rIntJet I X Y) Y i d = FmInt (rIntJet I X' Y') Y' i d := by
  unfold FmInt
  refine Finset.sum_congr rfl fun j _ => ?_
  exact cauchySeq_congr_le (rCubed_agree (rIntJet_agree I hX hY _))
    (fun r hr => by rw [hY j r hr, hY i r hr])

lemma dWp_agree {X X' : Fin 3 → ℕ → κ} {Wp Wp' : ℕ → κ} {d : ℕ}
    (hX : ∀ i, ∀ r ≤ d, X i r = X' i r) (hW : ∀ r ≤ d, Wp r = Wp' r) (i : Fin 3) :
    ∀ r ≤ d, dWp X Wp i r = dWp X' Wp' i r := fun r hr => by
  unfold dWp
  rw [hX i r hr, hW r hr]

lemma dWm_agree {Y Y' : Fin 3 → ℕ → κ} {Wm Wm' : ℕ → κ} {d : ℕ}
    (hY : ∀ i, ∀ r ≤ d, Y i r = Y' i r) (hW : ∀ r ≤ d, Wm r = Wm' r) (i : Fin 3) :
    ∀ r ≤ d, dWm Y Wm i r = dWm Y' Wm' i r := fun r hr => by
  unfold dWm
  rw [hW r hr]
  split_ifs with h2
  · rw [hY i (r-2) (by omega)]
  · rfl

lemma SExt_agree {X Y X' Y' : Fin 3 → ℕ → κ} {Wp Wm Wp' Wm' : ℕ → κ} {d : ℕ}
    (hX : ∀ i, ∀ r ≤ d, X i r = X' i r) (hY : ∀ i, ∀ r ≤ d, Y i r = Y' i r)
    (hWp : ∀ r ≤ d, Wp r = Wp' r) (hWm : ∀ r ≤ d, Wm r = Wm' r) (i : Fin 3) :
    ∀ r ≤ d, SExt X Y Wp Wm i r = SExt X' Y' Wp' Wm' i r :=
  cauchySeq_agree (dWp_agree hX hWp i) (dWm_agree hY hWm i)

lemma rExtJet_agree (I : TriInit κ) (q h : κ) {X Y X' Y' : Fin 3 → ℕ → κ}
    {Wp Wm Wp' Wm' : ℕ → κ} {d : ℕ}
    (hX : ∀ i, ∀ r ≤ d, X i r = X' i r) (hY : ∀ i, ∀ r ≤ d, Y i r = Y' i r)
    (hWp : ∀ r ≤ d, Wp r = Wp' r) (hWm : ∀ r ≤ d, Wm r = Wm' r) (i : Fin 3) :
    ∀ r ≤ d, rExtJet I q h X Y Wp Wm i r = rExtJet I q h X' Y' Wp' Wm' i r :=
  triangleReciprocalJet_agree _ (SExt_agree hX hY hWp hWm i)

/-- The cube of the common exterior reciprocal is the triple shift of the cube
of the natural one. -/
lemma rCubed_comExt_eq (rExt : Fin 3 → ℕ → κ) (i : Fin 3) :
    rCubed (comExt rExt i) = shiftSeq (shiftSeq (shiftSeq (rCubed (rExt i)))) := by
  funext j
  match j with
  | 0 => exact rCubed_comExt_of_le_two rExt i 0 (by norm_num)
  | 1 => exact rCubed_comExt_of_le_two rExt i 1 (by norm_num)
  | 2 => exact rCubed_comExt_of_le_two rExt i 2 (by norm_num)
  | j+3 => exact rCubed_comExt_succ rExt i j

lemma cauchySeq_rCubed_comExt (rExt : Fin 3 → ℕ → κ) (i : Fin 3) (b : ℕ → κ) (d : ℕ) :
    cauchySeq (rCubed (comExt rExt i)) b (d+3) = cauchySeq (rCubed (rExt i)) b d := by
  rw [rCubed_comExt_eq]
  show cauchySeq (shiftSeq (shiftSeq (shiftSeq (rCubed (rExt i))))) b (((d+1)+1)+1) = _
  rw [cauchySeq_shift_left, cauchySeq_shift_left, cauchySeq_shift_left]

lemma WpForce_congr {rE rE' X X' : Fin 3 → ℕ → κ} {Wp Wp' : ℕ → κ} {d : ℕ}
    (hr : ∀ i, ∀ r ≤ d, rE i r = rE' i r) (hX : ∀ i, ∀ r ≤ d, X i r = X' i r)
    (hW : ∀ r ≤ d, Wp r = Wp' r) :
    WpForce rE X Wp (d+3) = WpForce rE' X' Wp' (d+3) := by
  unfold WpForce
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cauchySeq_rCubed_comExt, cauchySeq_rCubed_comExt]
  exact cauchySeq_congr_le (rCubed_agree (hr i))
    (fun r hr' => by rw [hX i r hr', hW r hr'])

lemma WmForce_congr {rE rE' Y Y' : Fin 3 → ℕ → κ} {Wm Wm' : ℕ → κ} {d : ℕ}
    (hr : ∀ i, ∀ r ≤ d, rE i r = rE' i r) (hY : ∀ i, ∀ r ≤ d, Y i r = Y' i r)
    (hW : ∀ r ≤ d, Wm r = Wm' r) :
    WmForce rE Y Wm (d+3) = WmForce rE' Y' Wm' (d+3) := by
  unfold WmForce
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cauchySeq_rCubed_comExt, cauchySeq_rCubed_comExt]
  exact cauchySeq_congr_le (rCubed_agree (hr i)) (dWm_agree hY hW i)

lemma FpExt_congr {rE rE' X X' : Fin 3 → ℕ → κ} {Wp Wp' : ℕ → κ} {d : ℕ}
    (hr : ∀ i, ∀ r ≤ d, rE i r = rE' i r) (hX : ∀ i, ∀ r ≤ d, X i r = X' i r)
    (hW : ∀ r ≤ d, Wp r = Wp' r) (i : Fin 3) :
    FpExt rE X Wp i (d+3) = FpExt rE' X' Wp' i (d+3) := by
  unfold FpExt
  rw [WpForce_congr hr hX hW, cauchySeq_rCubed_comExt, cauchySeq_rCubed_comExt]
  congr 1
  exact cauchySeq_congr_le (rCubed_agree (hr i))
    (fun r hr' => by rw [hX i r hr', hW r hr'])

lemma FmExt_congr {rE rE' Y Y' : Fin 3 → ℕ → κ} {Wm Wm' : ℕ → κ} {d : ℕ}
    (hr : ∀ i, ∀ r ≤ d, rE i r = rE' i r) (hY : ∀ i, ∀ r ≤ d, Y i r = Y' i r)
    (hW : ∀ r ≤ d, Wm r = Wm' r) (i : Fin 3) :
    FmExt rE Y Wm i (d+3) = FmExt rE' Y' Wm' i (d+3) := by
  unfold FmExt
  rw [WmForce_congr hr hY hW, cauchySeq_rCubed_comExt, cauchySeq_rCubed_comExt]
  congr 1
  exact cauchySeq_congr_le (rCubed_agree (hr i)) (dWm_agree hY hW i)

/-! ## The order-two plus column is unique -/

lemma col2_unique_aux {k1 k2 k3 y0 y1 y2 d0 d1 d2 : κ}
    (hdet : triangleInitialDet k1 k2 k3 (y1 - y0) (y2 - y1) ≠ 0)
    (hs : d0 + d1 + d2 = 0) (hi : d0 * y0 + d1 * y1 + d2 * y2 = 0)
    (hp : k1 * (y1 - y0) * (d1 - d0) + k2 * (y2 - y1) * (d2 - d1)
      + k3 * (y0 - y2) * (d0 - d2) = 0) :
    d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
  unfold triangleInitialDet at hdet
  have h0 : d0 * ((k1-k3)*(y1-y0)^2 + 2*(k1-k2)*(y1-y0)*(y2-y1) + (k3-k2)*(y2-y1)^2) = 0 := by
    linear_combination ((k1*(y1-y0) - 2*k2*(y2-y1) + k3*(y0-y2))*y2
        + (y2-y1)*(k2*(y2-y1) - k3*(y0-y2))) * hs
      - (k1*(y1-y0) - 2*k2*(y2-y1) + k3*(y0-y2)) * hi - (y2-y1) * hp
  have h1 : d1 * ((k1-k3)*(y1-y0)^2 + 2*(k1-k2)*(y1-y0)*(y2-y1) + (k3-k2)*(y2-y1)^2) = 0 := by
    linear_combination (-((y1-y0)+(y2-y1))*(k2*(y2-y1) - k3*(y0-y2))
        - (-k1*(y1-y0) - k2*(y2-y1) + 2*k3*(y0-y2))*y2) * hs
      + (-k1*(y1-y0) - k2*(y2-y1) + 2*k3*(y0-y2)) * hi + ((y1-y0)+(y2-y1)) * hp
  have hd0 := (mul_eq_zero.mp h0).resolve_right hdet
  have hd1 := (mul_eq_zero.mp h1).resolve_right hdet
  exact ⟨hd0, hd1, by linear_combination hs - hd0 - hd1⟩

lemma TriInit.col2_unique (I : TriInit κ)
    (hdet : triangleInitialDet (I.z1^3) (I.z2^3) (I.z3^3) (I.dY 0) (I.dY 1) ≠ 0)
    {d0 d1 d2 : κ} (hs : d0 + d1 + d2 = 0)
    (hi : d0 * I.Y0 0 + d1 * I.Y0 1 + d2 * I.Y0 2 = 0)
    (hp : I.z1^3 * I.dY 0 * (d1 - d0) + I.z2^3 * I.dY 1 * (d2 - d1)
      + I.z3^3 * I.dY 2 * (d0 - d2) = 0) :
    d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
  have e0 : I.dY 0 = I.Y0 1 - I.Y0 0 := rfl
  have e1 : I.dY 1 = I.Y0 2 - I.Y0 1 := rfl
  have e2 : I.dY 2 = I.Y0 0 - I.Y0 2 := rfl
  rw [e0, e1] at hdet
  rw [e0, e1, e2] at hp
  exact col2_unique_aux hdet hs hi hp

/-! ## Uniqueness of the jet -/

/-- Agreement of the four columns of two jets at one index. -/
abbrev ColsAgreeAt (T T' : TriJet κ) (n : ℕ) : Prop :=
  (∀ i, T.X i n = T'.X i n) ∧ (∀ i, T.Y i n = T'.Y i n) ∧ T.Wp n = T'.Wp n ∧ T.Wm n = T'.Wm n

/-- **Uniqueness.** A nontrue-triangle jet is determined by its data
`(I, q, h, w)`. -/
theorem TriJet.cols_eq_of_data (T T' : TriJet κ) (hI : T.I = T'.I) (hq : T.q = T'.q)
    (hh : T.h = T'.h) (hw : T.w = T'.w) :
    T.X = T'.X ∧ T.Y = T'.Y ∧ T.Wp = T'.Wp ∧ T.Wm = T'.Wm := by
  have hXk' := T'.hXk
  have hYk' := T'.hYk
  have hWpk' := T'.hWpk
  have hWmk' := T'.hWmk
  rw [← hI, ← hq, ← hh] at hXk' hYk' hWpk' hWmk'
  -- orders zero and one
  have hX0 : ∀ i, T.X i 0 = T'.X i 0 := fun i => by rw [T.hX0f, T'.hX0f, hI]
  have hX1 : ∀ i, T.X i 1 = T'.X i 1 := fun i => by rw [T.hX1, T'.hX1, hI]
  have hY0 : ∀ i, T.Y i 0 = T'.Y i 0 := fun i => by rw [T.hY0f, T'.hY0f, hI]
  have hY1 : ∀ i, T.Y i 1 = T'.Y i 1 := fun i => by rw [T.hY1, T'.hY1, hI]
  have hWp0 : T.Wp 0 = T'.Wp 0 := by rw [T.hWp0, T'.hWp0, hI, hq, hh]
  have hWm0 : T.Wm 0 = T'.Wm 0 := by rw [T.hWm0, T'.hWm0, hI, hq, hh]
  have hWp1 : T.Wp 1 = T'.Wp 1 := by rw [T.hWp1, T'.hWp1]
  have hWm1 : T.Wm 1 = T'.Wm 1 := by rw [T.hWm1, T'.hWm1]
  have hWp2 : T.Wp 2 = T'.Wp 2 := by rw [T.Wp_two, T'.Wp_two, hw, hWm0]
  have hWm2 : T.Wm 2 = T'.Wm 2 := by
    rw [T.Wm_two, T'.Wm_two, hw, hWp0]
    simp only [hX0, hY0]
  have hWp3 : T.Wp 3 = T'.Wp 3 := by rw [T.Wp_three, T'.Wp_three]
  have hWm3 : T.Wm 3 = T'.Wm 3 := by rw [T.Wm_three, T'.Wm_three]
  have hXa0 : ∀ i, ∀ r ≤ 0, T.X i r = T'.X i r := fun i r hr => by
    interval_cases r; exact hX0 i
  have hYa0 : ∀ i, ∀ r ≤ 0, T.Y i r = T'.Y i r := fun i r hr => by
    interval_cases r; exact hY0 i
  have hWpa0 : ∀ r ≤ 0, T.Wp r = T'.Wp r := fun r hr => by
    interval_cases r; exact hWp0
  have hWma0 : ∀ r ≤ 0, T.Wm r = T'.Wm r := fun r hr => by
    interval_cases r; exact hWm0
  have hXa1 : ∀ i, ∀ r ≤ 1, T.X i r = T'.X i r := fun i r hr => by
    interval_cases r
    · exact hX0 i
    · exact hX1 i
  have hYa1 : ∀ i, ∀ r ≤ 1, T.Y i r = T'.Y i r := fun i r hr => by
    interval_cases r
    · exact hY0 i
    · exact hY1 i
  have hWpa1 : ∀ r ≤ 1, T.Wp r = T'.Wp r := fun r hr => by
    interval_cases r
    · exact hWp0
    · exact hWp1
  have hWma1 : ∀ r ≤ 1, T.Wm r = T'.Wm r := fun r hr => by
    interval_cases r
    · exact hWm0
    · exact hWm1
  have hrE0 : ∀ i, ∀ r ≤ 0, rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm i r =
      rExtJet T.I T.q T.h T'.X T'.Y T'.Wp T'.Wm i r :=
    rExtJet_agree T.I T.q T.h hXa0 hYa0 hWpa0 hWma0
  -- order four of the exterior columns
  have hWp4 : T.Wp 4 = T'.Wp 4 := by
    have h1 := T.hWpk 4 (by norm_num)
    have h2 := hWpk' 4 (by norm_num)
    rw [show (4:ℕ) - 1 = 0 + 3 from rfl, WpForce_congr hrE0 hXa0 hWpa0] at h1
    rw [show (4:ℕ) - 1 = 0 + 3 from rfl] at h2
    exact mul_left_cancel₀ (factorWp_ne_zero 4 (by norm_num)) (h1.trans h2.symm)
  have hWm4 : T.Wm 4 = T'.Wm 4 := by
    have h1 := T.hWmk 4 (by norm_num)
    have h2 := hWmk' 4 (by norm_num)
    rw [show (4:ℕ) - 1 = 0 + 3 from rfl, WmForce_congr hrE0 hYa0 hWma0] at h1
    rw [show (4:ℕ) - 1 = 0 + 3 from rfl] at h2
    exact mul_left_cancel₀ (factorWp_ne_zero 4 (by norm_num)) (h1.trans h2.symm)
  have hWpa4 : ∀ r ≤ 4, T.Wp r = T'.Wp r := fun r hr => by
    interval_cases r
    · exact hWp0
    · exact hWp1
    · exact hWp2
    · exact hWp3
    · exact hWp4
  have hWma4 : ∀ r ≤ 4, T.Wm r = T'.Wm r := fun r hr => by
    interval_cases r
    · exact hWm0
    · exact hWm1
    · exact hWm2
    · exact hWm3
    · exact hWm4
  -- order two of the minus column
  have hY2 : ∀ i, T.Y i 2 = T'.Y i 2 := fun i => by
    have h1 := T.hYk i 2 (le_refl _)
    have h2 := hYk' i 2 (le_refl _)
    rw [show (2:ℕ) - 1 = 1 from rfl, show (2:ℕ) + 1 = 0 + 3 from rfl,
      FmInt_congr T.I hXa1 hYa1 i, FmExt_congr hrE0 hYa0 hWma0 i] at h1
    rw [show (2:ℕ) - 1 = 1 from rfl, show (2:ℕ) + 1 = 0 + 3 from rfl] at h2
    exact mul_left_cancel₀ (factorYm_ne_zero 2 (le_refl _)) (h1.trans h2.symm)
  -- order two of the plus column (Cramer system)
  have hX2 : ∀ i, T.X i 2 = T'.X i 2 := by
    have hs := T.hX2c
    have hs' := T'.hX2c
    have hin := T.hinertia
    have hin' := T'.hinertia
    have hpo := T.hpotential1
    have hpo' := T'.hpotential1
    rw [← hI, ← hq, ← hh] at hpo'
    have eR1 : (-(∑ i, (T.X i 0 * T.Y i 2 + T.X i 1 * T.Y i 1)) - (3/4) * cauchySeq T.Wp T.Wm 4) =
        (-(∑ i, (T'.X i 0 * T'.Y i 2 + T'.X i 1 * T'.Y i 1))
          - (3/4) * cauchySeq T'.Wp T'.Wm 4) := by
      simp only [hX0, hX1, hY1, hY2]
      rw [cauchySeq_congr_le hWpa4 hWma4]
    have eR2 : (∑ e, mOffset T.I T.X T.Y e) + (∑ i, rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm i 1) =
        (∑ e, mOffset T.I T'.X T'.Y e) + (∑ i, rExtJet T.I T.q T.h T'.X T'.Y T'.Wp T'.Wm i 1) := by
      congr 1
      · simp only [mOffset, hX0, hX1, hY0, hY1, hY2]
      · exact Finset.sum_congr rfl fun i _ =>
          rExtJet_agree T.I T.q T.h hXa1 hYa1 hWpa1 hWma1 i 1 le_rfl
    rw [eR1] at hin
    rw [eR2] at hpo
    simp only [T.hY0f] at hin
    simp only [T'.hY0f, ← hI] at hin'
    rw [Fin.sum_univ_three] at hs hs' hin hin'
    have key := TriInit.col2_unique T.I T.hdet
      (d0 := T.X 0 2 - T'.X 0 2) (d1 := T.X 1 2 - T'.X 1 2) (d2 := T.X 2 2 - T'.X 2 2)
      (by linear_combination hs - hs') (by linear_combination hin - hin')
      (by linear_combination 2 * hpo - 2 * hpo')
    intro i
    fin_cases i
    · exact sub_eq_zero.mp key.1
    · exact sub_eq_zero.mp key.2.1
    · exact sub_eq_zero.mp key.2.2
  -- induction on the order
  have base : ∀ m ≤ 2, ColsAgreeAt T T' m := by
    intro m hm
    interval_cases m
    · exact ⟨hX0, hY0, hWp0, hWm0⟩
    · exact ⟨hX1, hY1, hWp1, hWm1⟩
    · exact ⟨hX2, hY2, hWp2, hWm2⟩
  have step : ∀ n, 2 ≤ n → (∀ m ≤ n, ColsAgreeAt T T' m) → ColsAgreeAt T T' (n+1) := by
    intro n hn ih
    have hXa' : ∀ d ≤ n, ∀ i, ∀ r ≤ d, T.X i r = T'.X i r :=
      fun d hd i r hr => (ih r (hr.trans hd)).1 i
    have hYa' : ∀ d ≤ n, ∀ i, ∀ r ≤ d, T.Y i r = T'.Y i r :=
      fun d hd i r hr => (ih r (hr.trans hd)).2.1 i
    have hWpa' : ∀ d ≤ n, ∀ r ≤ d, T.Wp r = T'.Wp r :=
      fun d hd r hr => (ih r (hr.trans hd)).2.2.1
    have hWma' : ∀ d ≤ n, ∀ r ≤ d, T.Wm r = T'.Wm r :=
      fun d hd r hr => (ih r (hr.trans hd)).2.2.2
    have hrE : ∀ d ≤ n, ∀ i, ∀ r ≤ d, rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm i r =
        rExtJet T.I T.q T.h T'.X T'.Y T'.Wp T'.Wm i r := fun d hd =>
      rExtJet_agree T.I T.q T.h (hXa' d hd) (hYa' d hd) (hWpa' d hd) (hWma' d hd)
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have h1 := T.hXk i (n+1) (by omega)
      have h2 := hXk' i (n+1) (by omega)
      rw [Nat.add_sub_cancel, FpInt_congr T.I (hXa' n le_rfl) (hYa' n le_rfl) i] at h1
      rw [Nat.add_sub_cancel] at h2
      have hE : FpExt (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.X T.Wp i n =
          FpExt (rExtJet T.I T.q T.h T'.X T'.Y T'.Wp T'.Wm) T'.X T'.Wp i n := by
        rcases Nat.lt_or_ge n 3 with hlt | hge
        · rw [FpExt_eq_zero_of_le_two _ _ _ i n (by omega),
            FpExt_eq_zero_of_le_two _ _ _ i n (by omega)]
        · obtain ⟨d, rfl⟩ : ∃ d, n = d + 3 := ⟨n - 3, by omega⟩
          exact FpExt_congr (hrE d (by omega)) (hXa' d (by omega)) (hWpa' d (by omega)) i
      rw [hE] at h1
      exact mul_left_cancel₀ (factorWp_ne_zero (n+1) (by omega)) (h1.trans h2.symm)
    · have h1 := T.hYk i (n+1) (by omega)
      have h2 := hYk' i (n+1) (by omega)
      rw [Nat.add_sub_cancel, FmInt_congr T.I (hXa' n le_rfl) (hYa' n le_rfl) i] at h1
      rw [Nat.add_sub_cancel] at h2
      obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
      have hE : FmExt (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.Y T.Wm i (d+1+1+1) =
          FmExt (rExtJet T.I T.q T.h T'.X T'.Y T'.Wp T'.Wm) T'.Y T'.Wm i (d+1+1+1) :=
        FmExt_congr (hrE d (by omega)) (hYa' d (by omega)) (hWma' d (by omega)) i
      rw [hE] at h1
      exact mul_left_cancel₀ (factorYm_ne_zero (d+1+1) (by omega)) (h1.trans h2.symm)
    · have h1 := T.hWpk (n+1) (by omega)
      have h2 := hWpk' (n+1) (by omega)
      rw [Nat.add_sub_cancel] at h1 h2
      have hE : WpForce (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.X T.Wp n =
          WpForce (rExtJet T.I T.q T.h T'.X T'.Y T'.Wp T'.Wm) T'.X T'.Wp n := by
        rcases Nat.lt_or_ge n 3 with hlt | hge
        · rw [WpForce_eq_zero_of_le_two _ _ _ n (by omega),
            WpForce_eq_zero_of_le_two _ _ _ n (by omega)]
        · obtain ⟨d, rfl⟩ : ∃ d, n = d + 3 := ⟨n - 3, by omega⟩
          exact WpForce_congr (hrE d (by omega)) (hXa' d (by omega)) (hWpa' d (by omega))
      rw [hE] at h1
      exact mul_left_cancel₀ (factorWp_ne_zero (n+1) (by omega)) (h1.trans h2.symm)
    · have h1 := T.hWmk (n+1) (by omega)
      have h2 := hWmk' (n+1) (by omega)
      rw [Nat.add_sub_cancel] at h1 h2
      have hE : WmForce (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.Y T.Wm n =
          WmForce (rExtJet T.I T.q T.h T'.X T'.Y T'.Wp T'.Wm) T'.Y T'.Wm n := by
        rcases Nat.lt_or_ge n 3 with hlt | hge
        · rw [WmForce_eq_zero_of_le_two _ _ _ n (by omega),
            WmForce_eq_zero_of_le_two _ _ _ n (by omega)]
        · obtain ⟨d, rfl⟩ : ∃ d, n = d + 3 := ⟨n - 3, by omega⟩
          exact WmForce_congr (hrE d (by omega)) (hYa' d (by omega)) (hWma' d (by omega))
      rw [hE] at h1
      exact mul_left_cancel₀ (factorWp_ne_zero (n+1) (by omega)) (h1.trans h2.symm)
  have all : ∀ n, ∀ m ≤ n, ColsAgreeAt T T' m := by
    intro n
    induction n with
    | zero => intro m hm; exact base m (by omega)
    | succ n ih =>
      intro m hm
      rcases Nat.lt_or_ge n 2 with hlt | hge
      · exact base m (by omega)
      · rcases Nat.lt_or_ge m (n+1) with hlt' | hge'
        · exact ih m (by omega)
        · obtain rfl : m = n+1 := by omega
          exact step n hge ih
  exact ⟨funext fun i => funext fun n => (all n n le_rfl).1 i,
    funext fun i => funext fun n => (all n n le_rfl).2.1 i,
    funext fun n => (all n n le_rfl).2.2.1,
    funext fun n => (all n n le_rfl).2.2.2⟩

end FiniteInertialLaurentModel
end Saari.EqualMass
