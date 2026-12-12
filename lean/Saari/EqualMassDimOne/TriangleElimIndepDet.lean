import Saari.EqualMassDimOne.TriangleElimIndepCert

/-!
# Equal-Mass, dimension one: the reduced weighted Sylvester determinant on packed integers

`detI_sound`: the reduction of the weighted Sylvester determinant at a root modulo `p`, from one
kernel check `dchk` that works on packed integers only.  The entries `ā_k · ∏ s̄_i ^ e_i` are
products of packed integers (power tables `pw`), reduced modulo `p` slotwise by an unverified
folding (`fold`) that is certified by a witness and two mask tests (`rchk`); the determinant of the
packed matrix is computed by the verified Bareiss engine and read back through the canonical
digits.
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
namespace DetI
open RP ElimDet Cert

/-! ## Unsigned canonical digits -/

section Dig
variable (L n : ℕ)

/-- Unsigned digit list of a packed nonnegative integer. -/
def uz (z : ℤ) : List ℤ := ud L 0 n z.toNat

/-- Mask test: `z ≥ 0` with `n` digits below `2^t`. -/
def umz (t : ℕ) (z : ℤ) : Bool :=
  decide (0 ≤ z) && decide (z.toNat &&& ((2 ^ t - 1) * gs L n) = z.toNat)

variable {L n}

lemma uz_spec {t : ℕ} {z : ℤ} (hL : 0 < L) (htL : t ≤ L) (h : umz L n t z = true) :
    (uz L n z).length = n ∧ (∀ c ∈ uz L n z, |c| ≤ ((2 ^ t : ℕ) : ℤ)) ∧
      evalListInt (Bq L) (uz L n z) = z := by
  simp only [umz, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hb, he⟩ := ud_spec hL htL 0 n _ h.2
  refine ⟨length_ud _ _ _ _, fun c hc => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hb c hc
    have h3 : ((2 ^ t - 1 : ℕ) : ℤ) ≤ ((2 ^ t : ℕ) : ℤ) := by
      exact_mod_cast Nat.sub_le _ _
    rw [abs_le]
    constructor <;> linarith [Int.natCast_nonneg (2 ^ t)]
  · rw [uz, he, Int.toNat_of_nonneg h.1]
    ring

end Dig

/-- Slotwise folding `lo + (2^k mod p) · hi` (plain computation). -/
def fold1 (p L n k V : ℕ) : ℕ :=
  (V &&& ((2 ^ k - 1) * gs L n)) + (2 ^ k % p) * ((V - (V &&& ((2 ^ k - 1) * gs L n))) >>> k)

/-- Slotwise reduction modulo `p` along a folding schedule (plain computation). -/
def red (p L n : ℕ) (ks : List ℕ) (V : ℤ) : ℤ := ((ks.foldl (fun v k => fold1 p L n k v) V.toNat : ℕ) : ℤ)

/-- Witness check: `V = E + p · W` with slots of `E` below `2^tE` and of `W` below `2^tw`. -/
def rchk (p L n tE tw : ℕ) (V E : ℤ) : Bool :=
  decide ((V - E) % (p : ℤ) = 0) && umz L n tE E && umz L n tw ((V - E) / (p : ℤ))

theorem rcert {p L n tE tw : ℕ} {V E : ℤ} (hL : 0 < L) (hE : tE ≤ L) (hw : tw ≤ L)
    (h : rchk p L n tE tw V E = true) (Pv : ℤ[X]) {M : ℤ} (hev : Pv.eval (Bq L) = V)
    (hb : PolyCoeffBound M Pv) (hM : 0 ≤ M)
    (hnum : 2 * (M + (((2 ^ tE : ℕ) : ℤ) + (p : ℤ) * ((2 ^ tw : ℕ) : ℤ))) < Bq L) :
    Pv.map (Int.castRingHom (ZMod p)) = (listToPolyInt (uz L n E)).map (Int.castRingHom (ZMod p)) := by
  simp only [rchk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨-, e2, e3⟩ := uz_spec hL hE h2
  obtain ⟨-, w2, w3⟩ := uz_spec hL hw h3
  have hEb : PolyCoeffBound ((2 ^ tE : ℕ) : ℤ) (listToPolyInt (uz L n E)) :=
    polyCoeffBound_listToPolyInt (Int.natCast_nonneg _) _ (List.all_eq_true.mpr fun c hc => by
      rw [decide_eq_true_eq]; exact e2 c hc)
  have hWb : PolyCoeffBound ((2 ^ tw : ℕ) : ℤ) (listToPolyInt (uz L n ((V - E) / (p : ℤ)))) :=
    polyCoeffBound_listToPolyInt (Int.natCast_nonneg _) _ (List.all_eq_true.mpr fun c hc => by
      rw [decide_eq_true_eq]; exact w2 c hc)
  have h2b : PolyCoeffBound (((2 ^ tE : ℕ) : ℤ) + (p : ℤ) * ((2 ^ tw : ℕ) : ℤ))
      (listToPolyInt (uz L n E) + C (p : ℤ) * listToPolyInt (uz L n ((V - E) / (p : ℤ)))) := by
    intro i
    rw [coeff_add, coeff_C_mul]
    calc _ ≤ |(listToPolyInt (uz L n E)).coeff i| +
          |(p : ℤ) * (listToPolyInt (uz L n ((V - E) / (p : ℤ)))).coeff i| := abs_add_le _ _
      _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]
          exact add_le_add (hEb i) (mul_le_mul_of_nonneg_left (hWb i) (Int.natCast_nonneg p))
  have key : Pv = listToPolyInt (uz L n E) + C (p : ℤ) * listToPolyInt (uz L n ((V - E) / (p : ℤ))) := by
    refine polyInt_eq_of_kronecker hM (add_nonneg (Int.natCast_nonneg _)
      (mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg _))) hnum hb h2b ?_
    rw [hev, eval_add, eval_mul, eval_C, eval_listToPolyInt, eval_listToPolyInt, e3, w3,
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1)]
    ring
  rw [key, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  simp

/-! ## Domination by a uniform polynomial -/

lemma repl_coeff_nonneg {M : ℤ} (hM : 0 ≤ M) : ∀ (n i : ℕ),
    0 ≤ (listToPolyInt (List.replicate n M)).coeff i
  | 0, i => by simp [listToPolyInt]
  | n + 1, i => by
    simp only [List.replicate_succ, listToPolyInt]
    cases i with
    | zero => simpa using hM
    | succ i =>
      rw [coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
      exact repl_coeff_nonneg hM n i

lemma dom_uni {M : ℤ} (hM : 0 ≤ M) : ∀ (n : ℕ) (l : List ℤ), l.length ≤ n → (∀ c ∈ l, |c| ≤ M) →
    Dom (listToPolyInt l) (listToPolyInt (List.replicate n M))
  | n, [], _, _ => by
    intro i
    simp only [listToPolyInt, coeff_zero, abs_zero]
    exact repl_coeff_nonneg hM n i
  | 0, c :: cs, h, _ => by simp at h
  | n + 1, c :: cs, h, hb => by
    have ih := dom_uni hM n cs (by simpa using h) (fun x hx => hb x (by simp [hx]))
    intro i
    simp only [List.replicate_succ, listToPolyInt]
    cases i with
    | zero => simpa using hb c (by simp)
    | succ i =>
      rw [coeff_add, coeff_C_succ, coeff_X_mul, zero_add, coeff_add, coeff_C_succ, coeff_X_mul,
        zero_add]
      exact ih i

lemma eval_one_replicate (M : ℤ) : ∀ n : ℕ,
    (listToPolyInt (List.replicate n M)).eval 1 = (n : ℤ) * M
  | 0 => by simp [listToPolyInt]
  | n + 1 => by
    simp only [List.replicate_succ, listToPolyInt, eval_add, eval_mul, eval_C, eval_X,
      eval_one_replicate M n]
    push_cast; ring

/-! ## The check -/

/-- Parameters of the determinant check. -/
structure DP where
  p : ℕ
  L : ℕ
  n : ℕ
  tE : ℕ
  tw : ℕ
  tD : ℕ
  Ld : ℕ
  ks : List ℕ
  eM : ℕ → ℕ

section Chk
variable (W : WT) (Q : DP) (af ag sb : ℕ → List ℤ)

/-- Packed reduced boundary factor. -/
def sv (i : ℕ) : ℤ := evalListInt (Bq Q.L) (sb i)

/-- Packed reduced powers of the boundary factors. -/
def pw (i : ℕ) : ℕ → ℤ
  | 0 => 1
  | e + 1 => red Q.p Q.L Q.n Q.ks (pw i e * sv Q sb i)

/-- The reduced power as a digit list. -/
def pl (i e : ℕ) : List ℤ := if e = 0 then [1] else uz Q.L Q.n (pw Q sb i e)

/-- Packed unreduced entry. -/
def entVz (isg : Bool) (k a b : ℕ) : ℤ :=
  evalListInt (Bq Q.L) (bif isg then ag k else af k) *
    monC (fun i => pw Q sb i (W.sl isg k a b i)) (fun _ => 1) W.N

/-- Packed reduced entry. -/
def entZ (a b : ℕ) : ℤ :=
  match sidx W.m W.n a b with
  | none => 0
  | some (isg, k) => red Q.p Q.L Q.n Q.ks (entVz W Q af ag sb isg k a b)

/-- Digit list of the reduced entry. -/
def entL (a b : ℕ) : List ℤ :=
  match sidx W.m W.n a b with
  | none => []
  | some _ => uz Q.L Q.n (entZ W Q af ag sb a b)

/-- The packed reduced matrix. -/
def matZ : List (List ℤ) :=
  (List.range (W.m + W.n)).map fun a => (List.range (W.m + W.n)).map fun b => entZ W Q af ag sb a b

/-- The Hadamard-type bound of the determinant coefficients. -/
def Mbd : ℤ := (((W.m + W.n : ℕ) : ℤ) * ((Q.n : ℤ) * ((2 ^ Q.tE : ℕ) : ℤ))) ^ (W.m + W.n)

def R0 : ℤ := ((2 ^ Q.tE : ℕ) : ℤ) + (Q.p : ℤ) * ((2 ^ Q.tw : ℕ) : ℤ)

/-- The determinant check at one root. -/
def dchk (cop : List ℤ) : Bool :=
  decide (0 < Q.L) && decide (Q.tE ≤ Q.L) && decide (Q.tw ≤ Q.L) && decide (0 < Q.tD) &&
  decide (Q.tD ≤ Q.L) && decide (0 < Q.n) && decide ((Q.p : ℤ) ≤ ((2 ^ Q.tE : ℕ) : ℤ)) &&
  decide (2 * ((Q.n : ℤ) * ((2 ^ Q.tE : ℕ) : ℤ) * ((2 ^ Q.tE : ℕ) : ℤ) + R0 Q) < Bq Q.L) &&
  decide (2 * ((Q.n : ℤ) * ((2 ^ Q.tE : ℕ) : ℤ) *
    ((Q.n : ℤ) * ((2 ^ Q.tE : ℕ) : ℤ)) ^ W.N + R0 Q) < Bq Q.L) &&
  allC (fun i => ((sb i).all fun c => decide (|c| ≤ ((2 ^ Q.tE : ℕ) : ℤ))) &&
    allC (fun e => rchk Q.p Q.L Q.n Q.tE Q.tw (pw Q sb i e * sv Q sb i) (pw Q sb i (e + 1)))
      (Q.eM i)) W.N &&
  allC (fun k => decide ((af k).length ≤ Q.n) &&
    (af k).all fun c => decide (|c| ≤ ((2 ^ Q.tE : ℕ) : ℤ))) (W.m + 1) &&
  allC (fun k => decide ((ag k).length ≤ Q.n) &&
    (ag k).all fun c => decide (|c| ≤ ((2 ^ Q.tE : ℕ) : ℤ))) (W.n + 1) &&
  allC (fun a => allC (fun b =>
    match sidx W.m W.n a b with
    | none => true
    | some (isg, k) => allC (fun i => decide (W.sl isg k a b i ≤ Q.eM i)) W.N &&
        rchk Q.p Q.L Q.n Q.tE Q.tw (entVz W Q af ag sb isg k a b) (entZ W Q af ag sb a b))
    (W.m + W.n)) (W.m + W.n) &&
  decide (((2 ^ (Q.tD - 1) : ℕ) : ℤ) ≤ Mbd W Q) && decide (2 * (Mbd W Q + Mbd W Q) < Bq Q.L) &&
  (match bareiss (W.m + W.n) 1 (matZ W Q af ag sb) with
   | none => false
   | some V => Cert.mk Q.L Q.tD Q.Ld V && digitsModEq Q.p (dg Q.L Q.tD Q.Ld V) cop)

end Chk

section Sound
variable {W : WT} {Q : DP} {af ag sb : ℕ → List ℤ}

lemma pl_spec (hL : 0 < Q.L) (hE : Q.tE ≤ Q.L) (_hw : Q.tw ≤ Q.L) (hn : 0 < Q.n) {i : ℕ}
    (hT : allC (fun e => rchk Q.p Q.L Q.n Q.tE Q.tw (pw Q sb i e * sv Q sb i) (pw Q sb i (e + 1)))
      (Q.eM i) = true) : ∀ e ≤ Q.eM i,
    (pl Q sb i e).length ≤ Q.n ∧ (∀ c ∈ pl Q sb i e, |c| ≤ ((2 ^ Q.tE : ℕ) : ℤ)) ∧
      (listToPolyInt (pl Q sb i e)).eval (Bq Q.L) = pw Q sb i e
  | 0, _ => by
    refine ⟨by simp only [pl, ite_true, List.length_singleton]; omega, fun c hc => ?_,
      by simp [pl, pw, listToPolyInt]⟩
    simp only [pl, ite_true, List.mem_singleton] at hc
    subst hc
    have : (1 : ℤ) ≤ ((2 ^ Q.tE : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    simpa using this
  | e + 1, he => by
    have h := allC_spec hT e he
    simp only [rchk, Bool.and_eq_true] at h
    obtain ⟨u1, u2, u3⟩ := uz_spec hL hE h.1.2
    have hne : e + 1 ≠ 0 := Nat.succ_ne_zero e
    refine ⟨by simpa [pl, hne] using u1.le, by simpa [pl, hne] using u2, ?_⟩
    simpa [pl, hne, eval_listToPolyInt] using u3

lemma pl_map (hL : 0 < Q.L) (hE : Q.tE ≤ Q.L) (hw : Q.tw ≤ Q.L) (hn : 0 < Q.n) {i : ℕ}
    (hsb : ((sb i).all fun c => decide (|c| ≤ ((2 ^ Q.tE : ℕ) : ℤ))) = true)
    (hnum : 2 * ((Q.n : ℤ) * ((2 ^ Q.tE : ℕ) : ℤ) * ((2 ^ Q.tE : ℕ) : ℤ) + R0 Q) < Bq Q.L)
    (hT : allC (fun e => rchk Q.p Q.L Q.n Q.tE Q.tw (pw Q sb i e * sv Q sb i) (pw Q sb i (e + 1)))
      (Q.eM i) = true) : ∀ e ≤ Q.eM i,
    (listToPolyInt (pl Q sb i e)).map (Int.castRingHom (ZMod Q.p)) =
      ((listToPolyInt (sb i)).map (Int.castRingHom (ZMod Q.p))) ^ e
  | 0, _ => by simp [pl, listToPolyInt]
  | e + 1, he => by
    have h := allC_spec hT e he
    obtain ⟨a1, a2, a3⟩ := pl_spec hL hE hw hn hT e (Nat.le_of_succ_le he)
    have h0 : (0 : ℤ) ≤ ((2 ^ Q.tE : ℕ) : ℤ) := Int.natCast_nonneg _
    have hb := polyCoeffBound_mul (polyDegLt_listToPolyInt _ a1)
      (polyCoeffBound_listToPolyInt h0 _ (List.all_eq_true.mpr fun c hc => by
        rw [decide_eq_true_eq]; exact a2 c hc))
      (polyCoeffBound_listToPolyInt h0 _ hsb) h0 h0
    have hr := rcert hL hE hw h (listToPolyInt (pl Q sb i e) * listToPolyInt (sb i))
      (by rw [eval_mul, a3, eval_listToPolyInt]; rfl) hb
      (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) h0) h0) hnum
    have hne : e + 1 ≠ 0 := Nat.succ_ne_zero e
    have e1 : pl Q sb i (e + 1) = uz Q.L Q.n (pw Q sb i (e + 1)) := by simp [pl]
    rw [e1, ← hr, Polynomial.map_mul, pl_map hL hE hw hn hsb hnum hT e (Nat.le_of_succ_le he),
      pow_succ]

lemma bound_mon (f : ℕ → ℤ[X]) {n : ℕ} {M : ℤ} (hM : 0 ≤ M) : ∀ N,
    (∀ i < N, PolyDegLt n (f i) ∧ PolyCoeffBound M (f i)) →
      PolyCoeffBound (((n : ℤ) * M) ^ N) (monC f (fun _ => 1) N)
  | 0, _ => by
    intro i
    simp only [monC, pow_zero, coeff_one]
    split_ifs <;> simp
  | N + 1, h => by
    have ih := bound_mon f hM N fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨h1, h2⟩ := h N (Nat.lt_succ_self N)
    have h3 := polyCoeffBound_mul h1 h2 ih hM (pow_nonneg (mul_nonneg (Int.natCast_nonneg n) hM) N)
    show PolyCoeffBound _ (monC f (fun _ => 1) N * f N ^ 1)
    rw [pow_one, mul_comm (monC f (fun _ => 1) N) (f N)]
    exact polyCoeffBound_of_le h3 (le_of_eq (by ring))

/-- **Reduction of the weighted Sylvester determinant** from the packed check. -/
theorem detI_sound {R : Type*} [CommRing R] (ψ : R →+* (ZMod Q.p)[X]) (Af Ag s : ℕ → R)
    (hAf : ∀ k ≤ W.m, ψ (Af k) = (listToPolyInt (af k)).map (Int.castRingHom (ZMod Q.p)))
    (hAg : ∀ k ≤ W.n, ψ (Ag k) = (listToPolyInt (ag k)).map (Int.castRingHom (ZMod Q.p)))
    (hS : ∀ i < W.N, ψ (s i) = (listToPolyInt (sb i)).map (Int.castRingHom (ZMod Q.p)))
    (cop : List ℤ) (hc : dchk W Q af ag sb cop = true) :
    ψ (wmat W Af Ag s).det = (listToPolyInt cop).map (Int.castRingHom (ZMod Q.p)) := by
  unfold dchk at hc
  cases hbz : bareiss (W.m + W.n) 1 (matZ W Q af ag sb) with
  | none => rw [hbz] at hc; simp at hc
  | some V =>
    rw [hbz] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hE⟩, hw⟩, hD0⟩, hDL⟩, hn⟩, hp⟩, hn1⟩, hn2⟩, hT⟩, haf⟩, hag⟩, hent⟩, hMb1⟩,
      hMb2⟩, hmk, hmod⟩ := hc
    have h0 : (0 : ℤ) ≤ ((2 ^ Q.tE : ℕ) : ℤ) := Int.natCast_nonneg _
    -- the polynomial matrix of digit lists
    let M : Matrix (Fin (W.m + W.n)) (Fin (W.m + W.n)) ℤ[X] :=
      Matrix.of fun a b => listToPolyInt (entL W Q af ag sb a.1 b.1)
    have hentry : ∀ a b : Fin (W.m + W.n),
        (entL W Q af ag sb a.1 b.1).length ≤ Q.n ∧
        (∀ c ∈ entL W Q af ag sb a.1 b.1, |c| ≤ ((2 ^ Q.tE : ℕ) : ℤ)) ∧
        evalListInt (Bq Q.L) (entL W Q af ag sb a.1 b.1) = entZ W Q af ag sb a.1 b.1 := by
      intro a b
      have hab := allC_spec (allC_spec hent a.1 a.2) b.1 b.2
      unfold entL entZ
      cases hsx : sidx W.m W.n a.1 b.1 with
      | none => simp [evalListInt]
      | some x =>
        obtain ⟨isg, k⟩ := x
        rw [hsx] at hab
        simp only [Bool.and_eq_true, rchk] at hab
        have hu := uz_spec hL hE hab.2.1.2
        have e : entZ W Q af ag sb a.1 b.1 =
            red Q.p Q.L Q.n Q.ks (entVz W Q af ag sb isg k a.1 b.1) := by
          simp [entZ, hsx]
        rw [e] at hu
        exact ⟨hu.1.le, hu.2.1, hu.2.2⟩
    have hdet : M.det = listToPolyInt (dg Q.L Q.tD Q.Ld V) := by
      obtain ⟨d1, d2⟩ := dg_spec hL hD0 hDL hmk
      refine det_eq_listToPolyInt_of_check M
        (fun _ _ => listToPolyInt (List.replicate Q.n ((2 ^ Q.tE : ℕ) : ℤ)))
        (matZ W Q af ag sb) (Bq Q.L) (Mbd W Q) V _ (by simp [matZ]) ?_ ?_ ?_ hbz d2 ?_ hMb2
      · intro i j
        simp only [M, Matrix.of_apply, eval_listToPolyInt, (hentry i j).2.2, matZ]
        rw [getD_map_range _ _ _ _ i.2, getD_map_range _ _ _ _ j.2]
      · intro a b
        exact dom_uni h0 _ _ (hentry a b).1 (hentry a b).2.1
      · simp only [eval_one_replicate, Finset.sum_const, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq rfl
      · exact List.all_eq_true.mpr fun c hc => by
          rw [decide_eq_true_eq]; exact (d1 c hc).trans hMb1
    rw [← map_listToPolyInt_of_digitsModEq Q.p _ _ hmod, ← hdet, map_det_wmat,
      ← coe_mapRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    refine Matrix.ext fun a b => ?_
    have hab := allC_spec (allC_spec hent a.1 a.2) b.1 b.2
    have hE' : wmat W (fun k => ψ (Af k)) (fun k => ψ (Ag k)) (fun i => ψ (s i)) a b =
        (match sidx W.m W.n a.1 b.1 with
        | none => 0
        | some (isg, k) => (bif isg then ψ (Ag k) else ψ (Af k)) *
            monC (fun i => ψ (s i)) (W.sl isg k a.1 b.1) W.N) := rfl
    have hD : M.map (mapRingHom (Int.castRingHom (ZMod Q.p))) a b =
        (listToPolyInt (entL W Q af ag sb a.1 b.1)).map (Int.castRingHom (ZMod Q.p)) := by
      simp [M, Matrix.map_apply, coe_mapRingHom]
    rw [hE', hD]
    cases hsx : sidx W.m W.n a.1 b.1 with
    | none => simp [entL, hsx, listToPolyInt]
    | some x =>
      obtain ⟨isg, k⟩ := x
      rw [hsx] at hab
      simp only [Bool.and_eq_true] at hab
      obtain ⟨hsl, hr⟩ := hab
      -- the coefficient
      have hk : (bif isg then ψ (Ag k) else ψ (Af k)) =
          (listToPolyInt (bif isg then ag k else af k)).map (Int.castRingHom (ZMod Q.p)) := by
        cases isg
        · exact hAf k (sidx_false hsx)
        · exact hAg k (sidx_true hsx)
      have hkb : (bif isg then ag k else af k).length ≤ Q.n ∧
          ((bif isg then ag k else af k).all fun c => decide (|c| ≤ ((2 ^ Q.tE : ℕ) : ℤ))) = true := by
        cases isg
        · have := allC_spec haf k (Nat.lt_succ_of_le (sidx_false hsx))
          simpa [Bool.and_eq_true] using this
        · have := allC_spec hag k (Nat.lt_succ_of_le (sidx_true hsx))
          simpa [Bool.and_eq_true] using this
      -- the monomial
      have hTi : ∀ i < W.N, _ := fun i hi => by
        have := allC_spec hT i hi
        rw [Bool.and_eq_true] at this
        exact this
      have hsli : ∀ i < W.N, W.sl isg k a.1 b.1 i ≤ Q.eM i := fun i hi => by
        simpa using allC_spec hsl i hi
      have hmon : ∀ N' ≤ W.N, monC (fun i => ψ (s i)) (W.sl isg k a.1 b.1) N' =
          (monC (fun i => listToPolyInt (pl Q sb i (W.sl isg k a.1 b.1 i))) (fun _ => 1) N').map
            (Int.castRingHom (ZMod Q.p)) := by
        intro N'
        induction N' with
        | zero => intro _; simp [monC]
        | succ N' ih =>
          intro hN'
          have hi : N' < W.N := hN'
          rw [monC, monC, ih (Nat.le_of_succ_le hN'), Polynomial.map_mul, pow_one,
            pl_map hL hE hw hn (hTi N' hi).1 hn1 (hTi N' hi).2 _ (hsli N' hi), hS N' hi]
      have hbm := bound_mon (fun i => listToPolyInt (pl Q sb i (W.sl isg k a.1 b.1 i)))
        (n := Q.n) h0 W.N fun i hi => by
          obtain ⟨p1, p2, -⟩ := pl_spec hL hE hw hn (hTi i hi).2 _ (hsli i hi)
          exact ⟨polyDegLt_listToPolyInt _ p1,
            polyCoeffBound_listToPolyInt h0 _ (List.all_eq_true.mpr fun c hc => by
              rw [decide_eq_true_eq]; exact p2 c hc)⟩
      have hpb := polyCoeffBound_mul (polyDegLt_listToPolyInt _ hkb.1)
        (polyCoeffBound_listToPolyInt h0 _ hkb.2) hbm h0
        (pow_nonneg (mul_nonneg (Int.natCast_nonneg _) h0) _)
      have hev : (listToPolyInt (bif isg then ag k else af k) *
          monC (fun i => listToPolyInt (pl Q sb i (W.sl isg k a.1 b.1 i))) (fun _ => 1) W.N).eval
            (Bq Q.L) = entVz W Q af ag sb isg k a.1 b.1 := by
        have h1 := map_monC (evalRingHom (Bq Q.L))
          (fun i => listToPolyInt (pl Q sb i (W.sl isg k a.1 b.1 i))) (fun _ => 1) W.N
        simp only [coe_evalRingHom] at h1
        rw [eval_mul, h1, eval_listToPolyInt, entVz]
        congr 1
        exact monC_congr_left _ _ fun i hi =>
          (pl_spec hL hE hw hn (hTi i hi).2 _ (hsli i hi)).2.2
      have hrr := rcert hL hE hw hr _ hev hpb
        (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) h0)
          (pow_nonneg (mul_nonneg (Int.natCast_nonneg _) h0) _)) hn2
      have e2 : entL W Q af ag sb a.1 b.1 = uz Q.L Q.n (entZ W Q af ag sb a.1 b.1) := by
        simp [entL, hsx]
      show (bif isg then ψ (Ag k) else ψ (Af k)) *
        monC (fun i => ψ (s i)) (W.sl isg k a.1 b.1) W.N = _
      rw [hk, hmon W.N le_rfl, ← Polynomial.map_mul, hrr, e2]

end Sound

end DetI
end Elim
end Saari.EqualMass
