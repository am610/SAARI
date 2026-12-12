import Saari.EqualMassDimOne.TriangleMarchCore

/-!
# Equal-Mass, dimension one: expression trees over `R_P[q,h,w]` with a Kronecker zero test

A tree `E` (`lit`, `add`, `sub`, `mul`) is evaluated by the kernel on Kronecker-packed integers
(`evZ`, one integer per `α`-component, products reduced modulo `P` by `RP.rmul`).  If the packed
value vanishes and the tracked bounds leave room in the base, the value of the tree vanishes in
every commutative ring at every point `(x, q, h, w)` with `P(x) = 0` (`chk_sound`).  Literals may be
arbitrary (kernel-computed) terms, so hidden quotients are simply literals.
-/

open scoped Polynomial

namespace Saari.EqualMass
namespace Elim
open RP

/-- Expression trees. -/
inductive E where
  | lit (a : Lit)
  | ql (comps : List (List ℤ))
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)

instance : Add E := ⟨E.add⟩
instance : Sub E := ⟨E.sub⟩
instance : Mul E := ⟨E.mul⟩

/-- Packed value (kernel). -/
def evZ (P : List ℤ) (L D H : ℕ) : E → List ℤ
  | .lit a => litZ L D H a
  | .ql comps => comps.map (evalListInt (Bq L))
  | .add a b => ladd (evZ P L D H a) (evZ P L D H b)
  | .sub a b => lsub (evZ P L D H a) (evZ P L D H b)
  | .mul a b => rmul P (evZ P L D H a) (evZ P L D H b)

/-- Semantic value: `α`-components in `ℤ[q][h][w]`. -/
noncomputable def evP (P : List ℤ) : E → List Poly3Z
  | .lit a => litP a
  | .ql comps => comps.map fun l => Polynomial.C (Polynomial.C (listToPolyInt l))
  | .add a b => ladd (evP P a) (evP P b)
  | .sub a b => lsub (evP P a) (evP P b)
  | .mul a b => rmul (P.map C3) (evP P a) (evP P b)

/-- Bound of a `q`-only literal: number of coefficients and largest absolute value. -/
def qlBnd (comps : List (List ℤ)) : Bnd :=
  ⟨fmax (comps.map List.length), fmax (comps.map List.length), 1,
    zmax (comps.map fun l => zmax (l.map fun c => |c|))⟩

/-- Tracked bound. -/
def bnd (P : List ℤ) (D : ℕ) : E → Bnd
  | .lit a => litBnd D a
  | .ql comps => qlBnd comps
  | .add a b => (bnd P D a).join (bnd P D b)
  | .sub a b => (bnd P D a).join (bnd P D b)
  | .mul a b => mulB (1 + pmax P) P.length ((bnd P D a).prod (bnd P D b))

/-- Literal well-formedness. -/
def ok (P : List ℤ) (D : ℕ) : E → Bool
  | .lit a => decide (a.length ≤ P.length) && litOK D a
  | .ql comps => decide (comps.length ≤ P.length)
  | .add a b => ok P D a && ok P D b
  | .sub a b => ok P D a && ok P D b
  | .mul a b => ok P D a && ok P D b

/-- Value of a `q`-only literal (components → ascending `q`-coefficients). -/
def qval {K : Type*} [CommRing K] (x q : K) (comps : List (List ℤ)) : K :=
  lev x (comps.map (evL1 q))

/-- Value in a commutative ring at `α = x` and the point `(q, h, w)`. -/
def evK {K : Type*} [CommRing K] (x q h w : K) : E → K
  | .lit a => litVal x q h w a
  | .ql comps => qval x q comps
  | .add a b => evK x q h w a + evK x q h w b
  | .sub a b => evK x q h w a - evK x q h w b
  | .mul a b => evK x q h w a * evK x q h w b

section Sound
variable {P : List ℤ} {D : ℕ}

lemma litP_map_evB (L H : ℕ) (a : Lit) : (litP a).map (evB L D H) = litZ L D H a := by
  simp only [litP, litZ, List.map_map, Bh_eq]
  refine List.map_congr_left fun rows _ => ?_
  simp only [Function.comp_apply, evB, Bq]
  exact eval_listToPoly3 _ _ _ rows

lemma C3_map_evB (L H : ℕ) : (P.map C3).map (evB L D H) = P := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id P]
  exact List.map_congr_left fun p _ => evB_C3 L D H p

lemma le_fmax : ∀ (l : List ℕ), ∀ c ∈ l, c ≤ fmax l
  | [], c, h => by simp at h
  | a :: as, c, h => by
    simp only [fmax, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (le_fmax as c h').trans (le_max_right _ _)

lemma PB_ql (comps : List (List ℤ)) :
    ∀ F ∈ comps.map (fun l => Polynomial.C (Polynomial.C (listToPolyInt l)) : List ℤ → Poly3Z),
      PB D (qlBnd comps) F := by
  intro F hF
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hF
  have hlen : l.length ≤ fmax (comps.map List.length) :=
    le_fmax _ _ (List.mem_map_of_mem hl)
  have hM0 : (0 : ℤ) ≤ zmax (comps.map fun l => zmax (l.map fun c => |c|)) := zmax_nonneg _
  have hdeg : PolyDegLt (fmax (comps.map List.length)) (listToPolyInt l) :=
    polyDegLt_listToPolyInt l hlen
  have hcb : PolyCoeffBound (zmax (comps.map fun l => zmax (l.map fun c => |c|)))
      (listToPolyInt l) := by
    refine polyCoeffBound_listToPolyInt hM0 l (List.all_eq_true.mpr fun c hc => ?_)
    rw [decide_eq_true_eq]
    exact (le_zmax _ _ (List.mem_map_of_mem hc)).trans
      (le_zmax _ _ (List.mem_map_of_mem (f := fun l => zmax (l.map fun c => |c|)) hl))
  refine ⟨fun j i => ?_, fun j hj => ?_, fun j => ?_⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_C]
      split_ifs
      · exact hdeg
      · exact polyDegLt_zero _
    · rw [Polynomial.coeff_zero]; exact polyDegLt_zero _
  · rw [Polynomial.coeff_C, ite_eq_right (by have : 1 ≤ j := hj; omega : ¬ j = 0)]
  · rw [kron3Pack_coeff, Polynomial.coeff_C]
    split_ifs
    · have : kroneckerPack D (Polynomial.C (listToPolyInt l)) = listToPolyInt l := by
        simp [kroneckerPack]
      rw [this]
      exact ⟨hdeg, hcb⟩
    · rw [map_zero]
      exact ⟨polyDegLt_zero _, fun i => by
        rw [Polynomial.coeff_zero, abs_zero]; exact hM0⟩

theorem struct_sound (L H : ℕ) (hd1 : 1 ≤ P.length) (hD : 0 < D) :
    ∀ e : E, ok P D e = true →
      (evP P e).map (evB L D H) = evZ P L D H e ∧ (∀ F ∈ evP P e, PB D (bnd P D e) F) ∧
      0 ≤ (bnd P D e).M ∧ (evP P e).length ≤ P.length
  | .lit a, hc => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨litP_map_evB L H a, PB_lit hD hc.2, zmax_nonneg _, ?_⟩
    simpa [evP, litP] using hc.1
  | .ql comps, hc => by
    simp only [ok, decide_eq_true_eq] at hc
    refine ⟨?_, PB_ql comps, zmax_nonneg _, by simpa [evP] using hc⟩
    simp only [evP, evZ, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    simp [evB, Bq, eval_listToPolyInt]
  | .add a b, hc => by
    simp only [ok, Bool.and_eq_true] at hc
    obtain ⟨ha1, ha2, ha3, ha4⟩ := struct_sound L H hd1 hD a hc.1
    obtain ⟨hb1, hb2, hb3, hb4⟩ := struct_sound L H hd1 hD b hc.2
    refine ⟨?_, PB_ladd ha3 hb3 _ _ ha2 hb2, add_nonneg ha3 hb3, length_ladd_le _ _ _ ha4 hb4⟩
    simp only [evP, evZ]
    rw [map_ladd (R := Poly3Z) (S := ℤ) (evB L D H), ha1, hb1]
  | .sub a b, hc => by
    simp only [ok, Bool.and_eq_true] at hc
    obtain ⟨ha1, ha2, ha3, ha4⟩ := struct_sound L H hd1 hD a hc.1
    obtain ⟨hb1, hb2, hb3, hb4⟩ := struct_sound L H hd1 hD b hc.2
    refine ⟨?_, PB_lsub ha3 hb3 _ _ ha2 hb2, add_nonneg ha3 hb3, length_lsub_le _ _ _ ha4 hb4⟩
    simp only [evP, evZ]
    rw [map_lsub (R := Poly3Z) (S := ℤ) (evB L D H), ha1, hb1]
  | .mul a b, hc => by
    simp only [ok, Bool.and_eq_true] at hc
    obtain ⟨ha1, ha2, ha3, ha4⟩ := struct_sound L H hd1 hD a hc.1
    obtain ⟨hb1, hb2, hb3, hb4⟩ := struct_sound L H hd1 hD b hc.2
    have hp := prod_M_nonneg ha3 hb3
    have hc1 : 1 ≤ 1 + pmax P := by have := pmax_nonneg P; linarith
    refine ⟨?_, ?_, hornM_nonneg (by linarith) hp _, ?_⟩
    · simp only [evP, evZ]
      rw [map_rmul (R := Poly3Z) (S := ℤ) (evB L D H), ha1, hb1, C3_map_evB]
    · intro F hF
      have := PB_rmul P ha3 hb3 _ hb2 _ ha2 F hF
      exact PB_mono this le_rfl le_rfl le_rfl (hornM_mono hc1 hp ha4)
    · have hlen := length_rmul_le (P.map C3) (by simpa using hd1) (evP P a) (evP P b)
        (by simpa using hb4)
      simpa [evP] using hlen

theorem evK_sound (hd1 : 1 ≤ P.length) (hD : 0 < D) {K : Type*} [CommRing K] (x q h w : K)
    (hx : x ^ P.length + lev x (P.map (Int.cast : ℤ → K)) = 0) :
    ∀ e : E, ok P D e = true → lev x ((evP P e).map (eval3 q h w)) = evK x q h w e
  | .lit a, _ => by
    simp only [evP, evK, litP, litVal, List.map_map]
    congr 1
    exact List.map_congr_left fun rows _ => eval3_listToPoly3 q h w rows
  | .ql comps, _ => by
    simp only [evP, evK, qval, List.map_map]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    simp [eval3, eval₂_listToPolyInt_evL1]
  | .add a b, hc => by
    simp only [ok, Bool.and_eq_true] at hc
    simp only [evP, evK]
    rw [map_ladd (R := Poly3Z) (S := K) (eval3 q h w), lev_ladd,
      evK_sound hd1 hD x q h w hx a hc.1, evK_sound hd1 hD x q h w hx b hc.2]
  | .sub a b, hc => by
    simp only [ok, Bool.and_eq_true] at hc
    simp only [evP, evK]
    rw [map_lsub (R := Poly3Z) (S := K) (eval3 q h w), lev_lsub,
      evK_sound hd1 hD x q h w hx a hc.1, evK_sound hd1 hD x q h w hx b hc.2]
  | .mul a b, hc => by
    simp only [ok, Bool.and_eq_true] at hc
    have hPK : (P.map C3).map (eval3 q h w) = P.map (Int.cast : ℤ → K) := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      show eval3 q h w (C3 p) = (Int.cast : ℤ → K) p
      simp [C3, eval3]
    have hd1' : 1 ≤ (P.map (Int.cast : ℤ → K)).length := by simpa using hd1
    have hx' : x ^ (P.map (Int.cast : ℤ → K)).length + lev x (P.map (Int.cast : ℤ → K)) = 0 := by
      simpa using hx
    have hb4 := (struct_sound 0 0 hd1 hD b hc.2).2.2.2
    simp only [evP, evK, map_rmul (eval3 q h w) (P.map C3), hPK]
    rw [lev_rmul x _ hd1' hx' _ _ (by simpa using hb4), evK_sound hd1 hD x q h w hx a hc.1,
      evK_sound hd1 hD x q h w hx b hc.2]

/-- The kernel check: the tree evaluates to zero. -/
def chk (P : List ℤ) (L D H : ℕ) (e : E) : Bool :=
  decide (1 ≤ P.length) && decide (0 < D) && decide (0 < H) && ok P D e &&
    kronOK L D H (bnd P D e) && (evZ P L D H e).all (fun z => decide (z = 0))

/-- **Soundness of the zero test.** -/
theorem chk_sound {L H : ℕ} {e : E} (hc : chk P L D H e = true) {K : Type*} [CommRing K]
    (x q h w : K) (hx : x ^ P.length + lev x (P.map (Int.cast : ℤ → K)) = 0) :
    evK x q h w e = 0 := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hd1, hD⟩, hH⟩, hok⟩, hk⟩, hall⟩ := hc
  obtain ⟨h1, h2, h3, -⟩ := struct_sound L H hd1 hD e hok
  rw [← evK_sound hd1 hD x q h w hx e hok]
  refine lev_eq_zero x _ fun y hy => ?_
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hy
  have hz : evB L D H U ∈ evZ P L D H e := by
    rw [← h1]; exact List.mem_map_of_mem hU
  rw [kron_zero L D H (h2 U hU) h3 hk hD hH (hall _ hz), map_zero]

end Sound

/-! ## Derived expressions -/

section Derived
variable {K : Type*} [CommRing K] (x q h w : K)

@[simp] lemma evK_add (a b : E) : evK x q h w (a + b) = evK x q h w a + evK x q h w b := rfl
@[simp] lemma evK_sub (a b : E) : evK x q h w (a - b) = evK x q h w a - evK x q h w b := rfl
@[simp] lemma evK_mul (a b : E) : evK x q h w (a * b) = evK x q h w a * evK x q h w b := rfl
@[simp] lemma evK_lit (a : Lit) : evK x q h w (E.lit a) = litVal x q h w a := rfl
@[simp] lemma evK_ql (c : List (List ℤ)) : evK x q h w (E.ql c) = qval x q c := rfl

/-- The zero expression. -/
def E.zero : E := .lit []
/-- Integer constants. -/
def E.int (c : ℤ) : E := .lit [[[[c]]]]

@[simp] lemma evK_zero : evK x q h w E.zero = 0 := by simp [E.zero, litVal, lev]
@[simp] lemma evK_int (c : ℤ) : evK x q h w (E.int c) = (c : K) := by
  simp [E.int, litVal_int]

/-- Sum of a list of expressions. -/
def E.sum : List E → E
  | [] => E.zero
  | [a] => a
  | a :: b :: l => a + E.sum (b :: l)

lemma evK_sum : ∀ l : List E, evK x q h w (E.sum l) = (l.map (evK x q h w)).sum
  | [] => by simp [E.sum]
  | [a] => by simp [E.sum]
  | a :: b :: l => by
    have ih := evK_sum (b :: l)
    simp only [E.sum, evK_add, ih, List.map_cons, List.sum_cons]

/-- Product of a list of expressions. -/
def E.prod : List E → E
  | [] => E.int 1
  | [a] => a
  | a :: b :: l => a * E.prod (b :: l)

lemma evK_prod : ∀ l : List E, evK x q h w (E.prod l) = (l.map (evK x q h w)).prod
  | [] => by simp [E.prod]
  | [a] => by simp [E.prod]
  | a :: b :: l => by
    have ih := evK_prod (b :: l)
    simp only [E.prod, evK_mul, ih, List.map_cons, List.prod_cons]

/-- The literal `h^k`. -/
def hPow (k : ℕ) : Lit := [[List.replicate k [] ++ [[1]]]]
/-- The literal `w^k`. -/
def wPow (k : ℕ) : Lit := [List.replicate k [] ++ [[[1]]]]

lemma evL2_replicate (k : ℕ) (rs : List (List ℤ)) :
    evL2 q h (List.replicate k [] ++ rs) = h ^ k * evL2 q h rs := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, evL2, ih]
    simp [evL1, pow_succ, mul_assoc, mul_comm]

lemma evL3_replicate (k : ℕ) (rs : List (List (List ℤ))) :
    evL3 q h w (List.replicate k [] ++ rs) = w ^ k * evL3 q h w rs := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, evL3, ih]
    simp [evL2, pow_succ, mul_assoc, mul_comm]

@[simp] lemma litVal_hPow (k : ℕ) : litVal x q h w (hPow k) = h ^ k := by
  simp [hPow, litVal, lev, evL3, evL2_replicate, evL2, evL1]

@[simp] lemma litVal_wPow (k : ℕ) : litVal x q h w (wPow k) = w ^ k := by
  simp [wPow, litVal, lev, evL3_replicate, evL3, evL2, evL1]

/-- The `w^i`-coefficient of a literal, as a literal in `(q, h)`. -/
def wSlice (i : ℕ) (a : Lit) : Lit := a.map fun rows => [rows.getD i []]

end Derived

end Elim
end Saari.EqualMass
