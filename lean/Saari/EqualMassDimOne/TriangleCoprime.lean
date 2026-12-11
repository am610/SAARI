import Saari.EqualMassDimOne.TriangleBezout
import Saari.EqualMassDimOne.TriangleSplit
import Saari.EqualMassDimOne.TrianglePrimes

/-!
# Equal-Mass: split-prime coprimality from list data (`0 sorry`)

Generic glue between the integer-list encoding `listToPolyInt2 rows` of a
polynomial in `ℤ[α][u]` (outer list = ascending `u`-powers, inner lists =
ascending `α`-powers) and the checked split-prime theorem
`triangle_no_common_root_of_split_prime`. The modular hypotheses at every root
of the profile polynomial are supplied by the Bool checker `checkModPBezout`.
-/

open Polynomial
open scoped Polynomial

namespace Saari.EqualMass

/-- Horner evaluation of an ascending integer list in a ring. -/
def evalListR {R : Type*} [CommRing R] (x : R) : List ℤ → R
  | [] => 0
  | c :: cs => (c : R) + x * evalListR x cs

/-- Evaluation of `rows` (outer `u`, inner `α`) at `(α, u) = (a, u)`. -/
def evalRowsR {R : Type*} [CommRing R] (a u : R) : List (List ℤ) → R
  | [] => 0
  | row :: rows => evalListR a row + u * evalRowsR a u rows

lemma eval₂_listToPolyInt {R : Type*} [CommRing R] (a : R) (as : List ℤ) :
    (listToPolyInt as).eval₂ (Int.castRingHom R) a = evalListR a as := by
  induction as with
  | nil => simp [listToPolyInt, evalListR]
  | cons c cs ih =>
    rw [listToPolyInt, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, ih, evalListR, eq_intCast]

lemma eval₂_listToPolyInt2 {R : Type*} [CommRing R] (a u : R) (rows : List (List ℤ)) :
    (listToPolyInt2 rows).eval₂ (eval₂RingHom (Int.castRingHom R) a) u = evalRowsR a u rows := by
  induction rows with
  | nil => simp [listToPolyInt2, evalRowsR]
  | cons r rs ih =>
    simp only [listToPolyInt2, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, ih, evalRowsR,
      coe_eval₂RingHom, eval₂_listToPolyInt]

/-- Specializing `α ↦ r` modulo `p` commutes with the list encoding. -/
lemma map_listToPolyInt2_eval (p : ℕ) (rz : ℤ) (rows : List (List ℤ)) :
    (listToPolyInt2 rows).map (eval₂RingHom (Int.castRingHom (ZMod p)) (rz : ZMod p)) =
      (listToPolyInt (rows.map (evalListInt rz))).map (Int.castRingHom (ZMod p)) := by
  induction rows with
  | nil => simp [listToPolyInt2, listToPolyInt]
  | cons r rs ih =>
    simp only [listToPolyInt2, List.map_cons, listToPolyInt, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, ih, coe_eval₂RingHom]
    congr 2
    have h := Polynomial.eval₂_hom (Int.castRingHom (ZMod p)) (p := listToPolyInt r) rz
    simp only [eq_intCast] at h
    rw [h, eval_listToPolyInt]
    rfl

lemma natDegree_listToPolyInt2_le (rows : List (List ℤ)) {m : ℕ}
    (h : rows.length ≤ m + 1) : (listToPolyInt2 rows).natDegree ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_listToPolyInt2_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

/-- **Split-prime coprimality from list data.** If the profile polynomial `P`
splits modulo `p` with integer root lifts `rz i`, and at each root the reduced
first polynomial keeps its degree and the Bézout checker succeeds, then the two
list-encoded polynomials have no common root `(a, u)` with `P(a) = 0` in any
field of characteristic zero. -/
theorem no_common_root_of_list_check {p : ℕ} [Fact p.Prime] {n : ℕ}
    (r : Fin n → ZMod p) (rz : Fin n → ℤ) (hr : ∀ i, ((rz i : ℤ) : ZMod p) = r i)
    (P : ℤ[X]) (hp : P.Monic) (hdeg : P.natDegree ≠ 0)
    (hsplit : P.map (Int.castRingHom (ZMod p)) = ∏ i, (X - C (r i)))
    (rowsF rowsG : List (List ℤ)) (S T : Fin n → List ℤ) {m k : ℕ}
    (hlenF : rowsF.length = m + 1) (hlenG : rowsG.length ≤ k + 1) (hm : m ≠ 0)
    (hchk : ∀ i, checkModPBezout p (rowsF.map (evalListInt (rz i)))
      (rowsG.map (evalListInt (rz i))) (S i) (T i) = true)
    {K : Type*} [Field K] [CharZero K] (a u : K)
    (ha : P.eval₂ (Int.castRingHom K) a = 0)
    (hFu : evalRowsR a u rowsF = 0) (hGu : evalRowsR a u rowsG = 0) : False := by
  refine triangle_no_common_root_of_split_prime Finset.univ r P
    (listToPolyInt2 rowsF) (listToPolyInt2 rowsG) (m := m) (n := k) hp hdeg hsplit
    (natDegree_listToPolyInt2_le rowsF hlenF.le) (natDegree_listToPolyInt2_le rowsG hlenG)
    (Or.inl hm) ?_ a u ha (by rw [eval₂_listToPolyInt2]; exact hFu)
    (by rw [eval₂_listToPolyInt2]; exact hGu)
  intro i _
  have hlen : (rowsF.map (evalListInt (rz i))).length = m + 1 := by
    rw [List.length_map, hlenF]
  obtain ⟨h1, h2, h3⟩ := triangle_modular_bezout_of_check hlen (hchk i)
  simp only [← hr i, map_listToPolyInt2_eval]
  exact ⟨h1, h2, h3⟩

/-- Little-endian unpacking of `L` digits in base `2^w` from one natural number
(compact hex encoding of modular certificate lists). -/
def unpackBase (w : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | L + 1, n => ((n % 2 ^ w : ℕ) : ℤ) :: unpackBase w L (n / 2 ^ w)

lemma length_unpackBase (w : ℕ) : ∀ (L n : ℕ), (unpackBase w L n).length = L
  | 0, _ => rfl
  | L + 1, n => by simp [unpackBase, length_unpackBase w L]

/-- **Split-prime coprimality from reductions.** `F, G ∈ ℤ[α][u]` are arbitrary;
only their reductions at the roots `r i` of `P` modulo `p` enter, through the
lists `Fl i`, `Gl i` and the Bézout checker. -/
theorem no_common_root_of_reduced_check {p : ℕ} [Fact p.Prime] {n : ℕ}
    (r : Fin n → ZMod p) (P : ℤ[X]) (hp : P.Monic) (hdeg : P.natDegree ≠ 0)
    (hsplit : P.map (Int.castRingHom (ZMod p)) = ∏ i, (X - C (r i)))
    (F G : ℤ[X][X]) {m k : ℕ} (hf : F.natDegree ≤ m) (hg : G.natDegree ≤ k) (hm : m ≠ 0)
    (Fl Gl S T : Fin n → List ℤ) (hlen : ∀ i, (Fl i).length = m + 1)
    (hF : ∀ i, F.map (eval₂RingHom (Int.castRingHom (ZMod p)) (r i)) =
      (listToPolyInt (Fl i)).map (Int.castRingHom (ZMod p)))
    (hG : ∀ i, G.map (eval₂RingHom (Int.castRingHom (ZMod p)) (r i)) =
      (listToPolyInt (Gl i)).map (Int.castRingHom (ZMod p)))
    (hchk : ∀ i, checkModPBezout p (Fl i) (Gl i) (S i) (T i) = true)
    {K : Type*} [Field K] [CharZero K] (a u : K)
    (ha : P.eval₂ (Int.castRingHom K) a = 0)
    (hFu : F.eval₂ (eval₂RingHom (Int.castRingHom K) a) u = 0)
    (hGu : G.eval₂ (eval₂RingHom (Int.castRingHom K) a) u = 0) : False := by
  refine triangle_no_common_root_of_split_prime Finset.univ r P F G (m := m) (n := k)
    hp hdeg hsplit hf hg (Or.inl hm) ?_ a u ha hFu hGu
  intro i _
  obtain ⟨h1, h2, h3⟩ := triangle_modular_bezout_of_check (hlen i) (hchk i)
  simp only [hF i, hG i]
  exact ⟨h1, h2, h3⟩

/-- The reduction hypothesis of `no_common_root_of_reduced_check` for a
list-encoded `F = listToPolyInt2 rows`, from one Bool-checkable list equality. -/
lemma map_listToPolyInt2_eq_of_modP (p : ℕ) (rz : ℤ) (rows : List (List ℤ)) (Fl : List ℤ)
    (h : modPList (p : ℤ) (rows.map (evalListInt rz)) = modPList (p : ℤ) Fl) :
    (listToPolyInt2 rows).map (eval₂RingHom (Int.castRingHom (ZMod p)) (rz : ZMod p)) =
      (listToPolyInt Fl).map (Int.castRingHom (ZMod p)) := by
  rw [map_listToPolyInt2_eval, ← map_listToPolyInt_modPList, h, map_listToPolyInt_modPList]

end Saari.EqualMass
