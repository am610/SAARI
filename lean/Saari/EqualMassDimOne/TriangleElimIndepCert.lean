import Saari.EqualMassDimOne.TriangleElimProf

/-!
# Equal-Mass, dimension one: certificates on packed integers without list passes

Kernel list passes cost about `10⁻⁴` s per element whatever the element is, whereas arithmetic on
huge packed integers is essentially free.  This module provides the tools that let the heavy
checks of the independent profile work on packed integers only:

* `dg`, `mk`, `dg_spec`: the canonical digit list of a packed integer (never evaluated by the
  kernel) and a one-operation mask test certifying that it re-evaluates to the integer, with a
  bound on the digits;
* `zero_of_PB`, `mul_cert`: the Kronecker zero test with supplied bounds, and the resulting
  certified product of two digit lists modulo the minimal polynomial;
* `red_cert`: the reduction of a component list at a root modulo `p`, certified by a witness.
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
namespace Cert
open RP ElimDet

/-! ## Masked digits -/

/-- `∑_{i<n} 2^(L i)`. -/
def gs (L n : ℕ) : ℕ := (2 ^ (L * n) - 1) / (2 ^ L - 1)

lemma gs_zero (L : ℕ) : gs L 0 = 0 := by simp [gs]

lemma gs_succ {L : ℕ} (hL : 0 < L) (n : ℕ) : gs L (n + 1) = 1 + 2 ^ L * gs L n := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ L = m + 2 :=
    ⟨2 ^ L - 2, by have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hL); omega⟩
  obtain ⟨k, hk⟩ : 2 ^ L - 1 ∣ 2 ^ (L * n) - 1 := by
    simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (2 ^ L) 1 n
  have e : 2 ^ L - 1 = m + 1 := by omega
  rw [e] at hk
  have h1 : 2 ^ (L * n) = (m + 1) * k + 1 :=
    (Nat.sub_eq_iff_eq_add (Nat.one_le_two_pow)).mp hk
  have h2 : 2 ^ (L * (n + 1)) - 1 = (m + 1) * (1 + 2 ^ L * k) := by
    have : 2 ^ (L * (n + 1)) = (m + 1) * (1 + 2 ^ L * k) + 1 := by
      rw [Nat.mul_succ, pow_add, h1, hm]; ring
    rw [this, Nat.add_sub_cancel]
  rw [gs, gs, e, h2, hk, Nat.mul_div_cancel_left _ (Nat.succ_pos m),
    Nat.mul_div_cancel_left _ (Nat.succ_pos m)]

/-- Base-`2^L` digits of a natural number, each shifted by `-o`. -/
def ud (L : ℕ) (o : ℤ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, M => (((M % 2 ^ L : ℕ) : ℤ) - o) :: ud L o n (M / 2 ^ L)

lemma length_ud (L : ℕ) (o : ℤ) : ∀ n M, (ud L o n M).length = n
  | 0, _ => rfl
  | n + 1, M => by simp [ud, length_ud L o n]

/-- If `M` has only bits of the mask `(2^t - 1) · ∑_{i<n} 2^(L i)`, its `n` digits are below `2^t`
and reproduce `M`. -/
theorem ud_spec {L t : ℕ} (hL : 0 < L) (htL : t ≤ L) (o : ℤ) : ∀ (n M : ℕ),
    M &&& ((2 ^ t - 1) * gs L n) = M →
    (∀ c ∈ ud L o n M, -o ≤ c ∧ c ≤ ((2 ^ t - 1 : ℕ) : ℤ) - o) ∧
      evalListInt (Bq L) (ud L o n M) = (M : ℤ) - o * ((gs L n : ℕ) : ℤ)
  | 0, M, h => by
    rw [gs_zero, Nat.mul_zero, Nat.and_zero] at h
    subst h
    simp [ud, evalListInt, gs_zero]
  | n + 1, M, h => by
    have ht : 2 ^ t - 1 < 2 ^ L := by
      have h1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) htL
      have h2 := Nat.one_le_two_pow (n := t)
      omega
    have hmask : (2 ^ t - 1) * gs L (n + 1) = (2 ^ t - 1) + 2 ^ L * ((2 ^ t - 1) * gs L n) := by
      rw [gs_succ hL]; ring
    rw [hmask] at h
    have hmod : M % 2 ^ L ≤ 2 ^ t - 1 := by
      have h1 := congrArg (· % 2 ^ L) h
      simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht] at h1
      rw [← h1]
      exact Nat.and_le_right
    have hdiv : (M / 2 ^ L) &&& ((2 ^ t - 1) * gs L n) = M / 2 ^ L := by
      have h1 := congrArg (· >>> L) h
      simp only [Nat.shiftRight_and_distrib] at h1
      simp only [Nat.shiftRight_eq_div_pow] at h1
      rwa [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ht, Nat.zero_add] at h1
    obtain ⟨ih1, ih2⟩ := ud_spec hL htL o n (M / 2 ^ L) hdiv
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [ud, List.mem_cons] at hc
      rcases hc with rfl | hc
      · have : ((M % 2 ^ L : ℕ) : ℤ) ≤ ((2 ^ t - 1 : ℕ) : ℤ) := by exact_mod_cast hmod
        have h0 : (0 : ℤ) ≤ ((M % 2 ^ L : ℕ) : ℤ) := Int.natCast_nonneg _
        constructor <;> linarith
      · exact ih1 c hc
    · show (((M % 2 ^ L : ℕ) : ℤ) - o) + Bq L * evalListInt (Bq L) (ud L o n (M / 2 ^ L)) = _
      rw [ih2, gs_succ hL]
      have hc : (M : ℤ) = ((M % 2 ^ L : ℕ) : ℤ) + ((2 ^ L : ℕ) : ℤ) * ((M / 2 ^ L : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mod_add_div M (2 ^ L)).symm
      simp only [Bq, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      linear_combination -hc

/-- The canonical signed digit list of a packed integer (`n` digits of at most `t` bits). -/
def dg (L t n : ℕ) (N : ℤ) : List ℤ :=
  ud L ((2 ^ (t - 1) : ℕ) : ℤ) n (N + ((2 ^ (t - 1) * gs L n : ℕ) : ℤ)).toNat

/-- The mask test. -/
def mk (L t n : ℕ) (N : ℤ) : Bool :=
  decide (0 ≤ N + ((2 ^ (t - 1) * gs L n : ℕ) : ℤ)) &&
    decide ((N + ((2 ^ (t - 1) * gs L n : ℕ) : ℤ)).toNat &&& ((2 ^ t - 1) * gs L n) =
      (N + ((2 ^ (t - 1) * gs L n : ℕ) : ℤ)).toNat)

lemma length_dg (L t n : ℕ) (N : ℤ) : (dg L t n N).length = n := length_ud _ _ _ _

theorem dg_spec {L t n : ℕ} {N : ℤ} (hL : 0 < L) (ht : 0 < t) (htL : t ≤ L)
    (h : mk L t n N = true) :
    (∀ c ∈ dg L t n N, |c| ≤ ((2 ^ (t - 1) : ℕ) : ℤ)) ∧ evalListInt (Bq L) (dg L t n N) = N := by
  simp only [mk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  obtain ⟨hb, he⟩ := ud_spec hL htL ((2 ^ (t - 1) : ℕ) : ℤ) n _ h1
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨h2, h3⟩ := hb c hc
    have h4 : (2 : ℕ) ^ t = 2 * 2 ^ (t - 1) := by
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      simp [pow_succ, mul_comm]
    have h5 : ((2 ^ t - 1 : ℕ) : ℤ) = 2 * ((2 ^ (t - 1) : ℕ) : ℤ) - 1 := by
      have := Nat.one_le_two_pow (n := t)
      rw [Nat.cast_sub this, h4]; push_cast; ring
    rw [h5] at h3
    rw [abs_le]
    constructor <;> linarith
  · rw [dg, he, Int.toNat_of_nonneg h0]
    push_cast
    ring

/-- Component lists. -/
def dgs (L t n : ℕ) (z : List ℤ) : List (List ℤ) := z.map (dg L t n)

def mks (L t n : ℕ) (z : List ℤ) : Bool := z.all (mk L t n)

/-- Shape of a component list: lengths and coefficient sizes. -/
def QB (n : ℕ) (M : ℤ) (a : List (List ℤ)) : Prop := ∀ l ∈ a, l.length ≤ n ∧ ∀ c ∈ l, |c| ≤ M

lemma length_dgs (L t n : ℕ) (z : List ℤ) : (dgs L t n z).length = z.length := by simp [dgs]

lemma dgs_len (L t n : ℕ) (z : List ℤ) : ∀ l ∈ dgs L t n z, l.length ≤ n := by
  intro l hl
  obtain ⟨N, -, rfl⟩ := List.mem_map.mp hl
  exact (length_dg L t n N).le

theorem dgs_spec {L t n : ℕ} {z : List ℤ} (hL : 0 < L) (ht : 0 < t) (htL : t ≤ L)
    (h : mks L t n z = true) :
    QB n ((2 ^ (t - 1) : ℕ) : ℤ) (dgs L t n z) ∧ (dgs L t n z).map (evalListInt (Bq L)) = z := by
  rw [mks, List.all_eq_true] at h
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hl
    exact ⟨(length_dg L t n N).le, (dg_spec hL ht htL (h N hN)).1⟩
  · rw [dgs, List.map_map]
    conv_rhs => rw [← List.map_id z]
    exact List.map_congr_left fun N hN => (dg_spec hL ht htL (h N hN)).2

lemma QB_mono {n n' : ℕ} {M M' : ℤ} {a : List (List ℤ)} (h : QB n M a) (hn : n ≤ n')
    (hM : M ≤ M') : QB n' M' a :=
  fun l hl => ⟨(h l hl).1.trans hn, fun c hc => ((h l hl).2 c hc).trans hM⟩

lemma QB_qlBnd (a : List (List ℤ)) : QB (qlBnd a).dq (qlBnd a).M a := by
  intro l hl
  refine ⟨le_fmax _ _ (List.mem_map_of_mem hl), fun c hc => ?_⟩
  exact (le_zmax _ _ (List.mem_map_of_mem hc)).trans
    (le_zmax _ _ (List.mem_map_of_mem (f := fun l => zmax (l.map fun c => |c|)) hl))

/-! ## Zero test with supplied bounds -/

lemma fmax_le {n : ℕ} : ∀ (l : List ℕ), (∀ c ∈ l, c ≤ n) → fmax l ≤ n
  | [], _ => Nat.zero_le _
  | a :: as, h => by
    simp only [fmax, List.foldr_cons]
    exact max_le (h a (by simp)) (fmax_le as fun c hc => h c (by simp [hc]))

lemma zmax_le {M : ℤ} (hM : 0 ≤ M) : ∀ (l : List ℤ), (∀ c ∈ l, c ≤ M) → zmax l ≤ M
  | [], _ => hM
  | a :: as, h => by
    show max a (zmax as) ≤ M
    exact max_le (h a (by simp)) (zmax_le hM as fun c hc => h c (by simp [hc]))

lemma PB_ql' {D n : ℕ} {M : ℤ} {a : List (List ℤ)} (h : QB n M a) (hM : 0 ≤ M) (P : List ℤ) :
    ∀ F ∈ evP P (E.ql a), PB D ⟨n, n, 1, M⟩ F := by
  intro F hF
  have hn : fmax (a.map List.length) ≤ n := fmax_le _ fun c hc => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    exact (h l hl).1
  refine PB_mono (PB_ql a F hF) hn hn le_rfl (zmax_le hM _ fun c hc => ?_)
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
  refine zmax_le hM _ fun c hc => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  exact (h l hl).2 x hx

theorem zero_of_PB {P : List ℤ} {D L H : ℕ} (hd1 : 1 ≤ P.length) (hD : 0 < D) (hH : 0 < H)
    {e : E} (hok : ok P D e = true) (b : Bnd) (hPB : ∀ F ∈ evP P e, PB D b F) (hM : 0 ≤ b.M)
    (hk : kronOK L D H b = true) (hall : ∀ z ∈ evZ P L D H e, z = 0)
    {K : Type*} [CommRing K] (x q h w : K)
    (hx : x ^ P.length + lev x (P.map (Int.cast : ℤ → K)) = 0) : evK x q h w e = 0 := by
  obtain ⟨h1, -, -, -⟩ := struct_sound L H hd1 hD e hok
  rw [← evK_sound hd1 hD x q h w hx e hok]
  refine lev_eq_zero x _ fun y hy => ?_
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hy
  have hz : evB L D H U ∈ evZ P L D H e := by
    rw [← h1]; exact List.mem_map_of_mem hU
  rw [kron_zero L D H (hPB U hU) hM hk hD hH (hall _ hz), map_zero]

lemma lsub_self : ∀ (l : List ℤ), ∀ z ∈ lsub l l, z = 0
  | [], z, h => by simp [lsub] at h
  | a :: as, z, h => by
    simp only [lsub, List.mem_cons] at h
    rcases h with rfl | h
    · exact sub_self a
    · exact lsub_self as z h

/-- Bound of `a · b - c` for component lists of the given shapes. -/
def mbnd (P : List ℤ) (na : ℕ) (Ma : ℤ) (nb : ℕ) (Mb : ℤ) (nc : ℕ) (Mc : ℤ) : Bnd :=
  (mulB (1 + pmax P) P.length ((⟨na, na, 1, Ma⟩ : Bnd).prod ⟨nb, nb, 1, Mb⟩)).join ⟨nc, nc, 1, Mc⟩

/-- **Certified product**: if the packed product of `a` and `b` modulo `P` is the packed `c` and the
base leaves room, then `a · b = c` at every root of `P`. -/
theorem mul_cert {P : List ℤ} {L D : ℕ} (hd1 : 1 ≤ P.length) (hD : 0 < D)
    {a b c : List (List ℤ)} (hla : a.length ≤ P.length) (hlb : b.length ≤ P.length)
    (hlc : c.length ≤ P.length) {na nb nc : ℕ} {Ma Mb Mc : ℤ} (hA : QB na Ma a) (hB : QB nb Mb b)
    (hC : QB nc Mc c) (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    (hk : kronOK L D 1 (mbnd P na Ma nb Mb nc Mc) = true)
    (hz : rmul P (a.map (evalListInt (Bq L))) (b.map (evalListInt (Bq L))) =
      c.map (evalListInt (Bq L)))
    {K : Type*} [CommRing K] (x q : K)
    (hx : x ^ P.length + lev x (P.map (Int.cast : ℤ → K)) = 0) :
    qval x q a * qval x q b = qval x q c := by
  have hc1 : 1 ≤ 1 + pmax P := by have := pmax_nonneg P; linarith
  have hp : 0 ≤ ((⟨na, na, 1, Ma⟩ : Bnd).prod ⟨nb, nb, 1, Mb⟩).M :=
    prod_M_nonneg (a := ⟨na, na, 1, Ma⟩) (b := ⟨nb, nb, 1, Mb⟩) hMa hMb
  have hn : 0 ≤ (mulB (1 + pmax P) P.length ((⟨na, na, 1, Ma⟩ : Bnd).prod ⟨nb, nb, 1, Mb⟩)).M :=
    hornM_nonneg (by linarith) hp _
  have h3 : ∀ F ∈ rmul (P.map C3) (evP P (E.ql a)) (evP P (E.ql b)),
      PB D (mulB (1 + pmax P) P.length ((⟨na, na, 1, Ma⟩ : Bnd).prod ⟨nb, nb, 1, Mb⟩)) F :=
    fun F hF => PB_mono (PB_rmul P (ba := ⟨na, na, 1, Ma⟩) (bb := ⟨nb, nb, 1, Mb⟩) hMa hMb _
      (PB_ql' hB hMb P) _ (PB_ql' hA hMa P) F hF) le_rfl le_rfl le_rfl
      (hornM_mono hc1 hp (by simpa [evP] using hla))
  have h := zero_of_PB (L := L) (H := 1) hd1 hD one_pos
    (e := E.sub (E.mul (E.ql a) (E.ql b)) (E.ql c))
    (by simp [ok, hla, hlb, hlc]) (mbnd P na Ma nb Mb nc Mc)
    (PB_lsub hn hMc _ _ h3 (PB_ql' hC hMc P)) (add_nonneg hn hMc) hk
    (by
      show ∀ z ∈ lsub (rmul P (a.map (evalListInt (Bq L))) (b.map (evalListInt (Bq L))))
        (c.map (evalListInt (Bq L))), z = 0
      rw [hz]
      exact lsub_self _) x q 0 0 hx
  have h' : qval x q a * qval x q b - qval x q c = 0 := h
  exact sub_eq_zero.mp h'

/-! ## Reduction at a root, certified by a witness -/

lemma polyCoeffBound_redAt (r : ℤ) {n : ℕ} {M : ℤ} (hM : 0 ≤ M) :
    ∀ (a : List (List ℤ)), QB n M a →
      PolyCoeffBound (hornM |r| M a.length) (listToPolyInt (redAt r a))
  | [], _ => by simpa [redAt, listToPolyInt, hornM] using polyCoeffBound_zero le_rfl
  | l :: ls, h => by
    have ih := polyCoeffBound_redAt r hM ls fun l' hl' => h l' (by simp [hl'])
    have hl : PolyCoeffBound M (listToPolyInt l) :=
      polyCoeffBound_listToPolyInt hM l (List.all_eq_true.mpr fun c hc => by
        rw [decide_eq_true_eq]; exact (h l (by simp)).2 c hc)
    intro i
    rw [redAt, listToPolyInt_ladd, listToPolyInt_lsmul, coeff_add, coeff_C_mul]
    show _ ≤ M + |r| * hornM |r| M ls.length
    calc |(listToPolyInt l).coeff i + r * (listToPolyInt (redAt r ls)).coeff i|
        ≤ |(listToPolyInt l).coeff i| + |r * (listToPolyInt (redAt r ls)).coeff i| := abs_add_le _ _
      _ ≤ M + |r| * hornM |r| M ls.length := by
          rw [abs_mul]
          exact add_le_add (hl i) (mul_le_mul_of_nonneg_left (ih i) (abs_nonneg r))

lemma eval_redAt (B r : ℤ) : ∀ (a : List (List ℤ)),
    (listToPolyInt (redAt r a)).eval B = lev r (a.map (evalListInt B))
  | [] => by simp [redAt, listToPolyInt, lev]
  | l :: ls => by
    rw [redAt, listToPolyInt_ladd, listToPolyInt_lsmul, eval_add, eval_mul, eval_C,
      eval_redAt B r ls, eval_listToPolyInt]
    rfl

/-- **Certified reduction**: `∑_c r^c a_c = ā + p · w` on packed integers, with room. -/
theorem red_cert (p : ℕ) (r B : ℤ) {a : List (List ℤ)} {n : ℕ} {M Mb Mw : ℤ} (hA : QB n M a)
    (hM : 0 ≤ M) (abar w : List ℤ) (hMb : 0 ≤ Mb) (hMw : 0 ≤ Mw)
    (hab : (abar.all fun c => decide (|c| ≤ Mb)) = true) (hw : ∀ c ∈ w, |c| ≤ Mw)
    (hz : lev r (a.map (evalListInt B)) = evalListInt B abar + (p : ℤ) * evalListInt B w)
    (hB : 2 * (hornM |r| M a.length + (Mb + (p : ℤ) * Mw)) < B) :
    (biP a).map (eval₂RingHom (Int.castRingHom (ZMod p)) (r : ZMod p)) =
      (listToPolyInt abar).map (Int.castRingHom (ZMod p)) := by
  have h1 := polyCoeffBound_redAt r hM a hA
  have hwb : PolyCoeffBound Mw (listToPolyInt w) :=
    polyCoeffBound_listToPolyInt hMw w (List.all_eq_true.mpr fun c hc => by
      rw [decide_eq_true_eq]; exact hw c hc)
  have h2 : PolyCoeffBound (Mb + (p : ℤ) * Mw) (listToPolyInt abar + C (p : ℤ) * listToPolyInt w) := by
    intro i
    rw [coeff_add, coeff_C_mul]
    calc |(listToPolyInt abar).coeff i + (p : ℤ) * (listToPolyInt w).coeff i|
        ≤ |(listToPolyInt abar).coeff i| + |(p : ℤ) * (listToPolyInt w).coeff i| := abs_add_le _ _
      _ ≤ Mb + (p : ℤ) * Mw := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]
          exact add_le_add (polyCoeffBound_listToPolyInt hMb abar hab i)
            (mul_le_mul_of_nonneg_left (hwb i) (Int.natCast_nonneg p))
  have hM1 : 0 ≤ hornM |r| M a.length := hornM_nonneg (abs_nonneg r) hM _
  have key : listToPolyInt (redAt r a) = listToPolyInt abar + C (p : ℤ) * listToPolyInt w := by
    refine polyInt_eq_of_kronecker hM1 (add_nonneg hMb (mul_nonneg (Int.natCast_nonneg p) hMw))
      hB h1 h2 ?_
    rw [eval_redAt, hz, eval_add, eval_mul, eval_C, eval_listToPolyInt, eval_listToPolyInt]
  rw [map_biP, key, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  simp

end Cert
end Elim
end Saari.EqualMass
