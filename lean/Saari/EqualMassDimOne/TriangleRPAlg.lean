import Saari.EqualMassDimOne.TriangleKron3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass: `R_P = ℤ[α]/(P)` list layer, packed decoding, bounds (`0 sorry`)

An element of `R_P[q,h,w]` is a list of `α`-components (`α^0, α^1, …`) of length `≤ d`, where
`P = X^d + p_{d-1} X^{d-1} + … + p_0` is monic and given by `[p_0, …, p_{d-1}]`.
Everything is generic over a commutative ring `R`; the three instances are `Poly3Z` (semantics),
`ℤ` (Kronecker-packed values, computed by the kernel) and a field `κ` (the jet).

* `ladd`, `lsub`, `lsmul`, `shiftRed` (multiply by `α` and reduce), `rmul` (Horner product mod `P`),
  `lev x` (evaluation at `α = x`); naturality under ring homs and `lev_rmul`.
* `dec`: balanced Kronecker decoding of a packed integer (halving recursion), `chk` its kernel
  check; `PB` bounds (`QDegLt3`, `w`-degree, `Poly2CoeffBound` of `kron3Pack`).
-/

open scoped Polynomial

namespace Saari.EqualMass
namespace RP

section ListAlg
variable {R S : Type*} [CommRing R] [CommRing S]

def ladd : List R → List R → List R
  | [], b => b
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: ladd xs ys

def lsub : List R → List R → List R
  | [], b => b.map (fun y => -y)
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: lsub xs ys

def lsmul (c : R) (l : List R) : List R := l.map (fun y => c * y)

/-- Evaluation at `α = x` (Horner). -/
def lev (x : R) : List R → R
  | [] => 0
  | c :: cs => c + x * lev x cs

/-- Multiply by `α` and reduce modulo the monic `P`; `Pc = [p_0, …, p_{d-1}]` (images in `R`). -/
def shiftRed (Pc : List R) (v : List R) : List R :=
  ladd (0 :: v.take (Pc.length - 1)) (Pc.map (fun p => -p * v.getD (Pc.length - 1) 0))

/-- Product modulo `P` (Horner in the first factor). -/
def rmul (Pc : List R) : List R → List R → List R
  | [], _ => []
  | c :: cs, b => ladd (lsmul c b) (shiftRed Pc (rmul Pc cs b))

/-! ### Naturality -/

lemma map_ladd (φ : R →+* S) : ∀ a b : List R, (ladd a b).map φ = ladd (a.map φ) (b.map φ)
  | [], b => by simp [ladd]
  | x :: xs, [] => by simp [ladd]
  | x :: xs, y :: ys => by simp [ladd, map_ladd φ xs ys]

lemma map_lsub (φ : R →+* S) : ∀ a b : List R, (lsub a b).map φ = lsub (a.map φ) (b.map φ)
  | [], b => by simp [lsub, List.map_map, Function.comp_def]
  | x :: xs, [] => by simp [lsub]
  | x :: xs, y :: ys => by simp [lsub, map_lsub φ xs ys]

lemma map_lsmul (φ : R →+* S) (c : R) (l : List R) :
    (lsmul c l).map φ = lsmul (φ c) (l.map φ) := by
  simp [lsmul, List.map_map, Function.comp_def]

lemma map_getD (φ : R →+* S) (v : List R) (i : ℕ) : φ (v.getD i 0) = (v.map φ).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v[i]? <;> simp

lemma map_shiftRed (φ : R →+* S) (Pc : List R) (v : List R) :
    (shiftRed Pc v).map φ = shiftRed (Pc.map φ) (v.map φ) := by
  unfold shiftRed
  rw [map_ladd, List.length_map]
  congr 1
  · simp [List.map_take]
  · rw [List.map_map, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, map_mul, map_neg]
    rw [map_getD]

lemma map_rmul (φ : R →+* S) (Pc : List R) : ∀ a b : List R,
    (rmul Pc a b).map φ = rmul (Pc.map φ) (a.map φ) (b.map φ)
  | [], b => by simp [rmul]
  | c :: cs, b => by
    simp only [rmul, List.map_cons, map_ladd, map_lsmul, map_shiftRed, map_rmul φ Pc cs b]

/-! ### Evaluation at a root of `P` -/

lemma lev_ladd (x : R) : ∀ a b : List R, lev x (ladd a b) = lev x a + lev x b
  | [], b => by simp [ladd, lev]
  | y :: ys, [] => by simp [ladd, lev]
  | y :: ys, z :: zs => by simp only [ladd, lev, lev_ladd x ys zs]; ring

lemma lev_map_neg (x : R) : ∀ b : List R, lev x (b.map (fun y => -y)) = - lev x b
  | [] => by simp [lev]
  | c :: cs => by simp only [List.map_cons, lev, lev_map_neg x cs]; ring

lemma lev_lsub (x : R) : ∀ a b : List R, lev x (lsub a b) = lev x a - lev x b
  | [], b => by simp [lsub, lev, lev_map_neg]
  | y :: ys, [] => by simp [lsub, lev]
  | y :: ys, z :: zs => by simp only [lsub, lev, lev_lsub x ys zs]; ring

lemma lev_lsmul (x c : R) : ∀ l : List R, lev x (lsmul c l) = c * lev x l
  | [] => by simp [lsmul, lev]
  | y :: ys => by
    have ih := lev_lsmul x c ys
    simp only [lsmul, List.map_cons, lev] at ih ⊢
    rw [ih]; ring

lemma lev_negmul (x : R) : ∀ (Pc : List R) (t : R),
    lev x (Pc.map (fun p => -p * t)) = -t * lev x Pc
  | [], t => by simp [lev]
  | p :: ps, t => by
    simp only [List.map_cons, lev, lev_negmul x ps t]; ring

lemma lev_take_getD (x : R) : ∀ (v : List R) (n : ℕ), v.length ≤ n + 1 →
    lev x v = lev x (v.take n) + x ^ n * v.getD n 0
  | [], n, _ => by simp [lev]
  | c :: cs, 0, h => by
    cases cs with
    | nil => simp [lev]
    | cons d ds => simp at h
  | c :: cs, n + 1, h => by
    simp only [List.length_cons] at h
    rw [List.take_succ_cons, List.getD_cons_succ]
    simp only [lev]
    rw [lev_take_getD x cs n (by omega)]; ring

lemma lev_shiftRed (x : R) (Pc : List R) (hd : 1 ≤ Pc.length)
    (hx : x ^ Pc.length + lev x Pc = 0) (v : List R)
    (hv : v.length ≤ Pc.length) : lev x (shiftRed Pc v) = x * lev x v := by
  obtain ⟨n, hn⟩ : ∃ n, Pc.length = n + 1 := ⟨Pc.length - 1, by omega⟩
  unfold shiftRed
  rw [lev_ladd, lev_negmul]
  simp only [lev, zero_add]
  rw [hn, Nat.add_sub_cancel, lev_take_getD x v n (by omega)]
  have hx' : lev x Pc = -x ^ (n + 1) := by
    rw [hn] at hx; linear_combination hx
  rw [hx']; ring

lemma length_ladd_le : ∀ (a b : List R) (n : ℕ), a.length ≤ n → b.length ≤ n →
    (ladd a b).length ≤ n
  | [], b, _, _, hb => by simpa [ladd] using hb
  | x :: xs, [], _, ha, _ => by simpa [ladd] using ha
  | x :: xs, y :: ys, n, ha, hb => by
    cases n with
    | zero => simp at ha
    | succ n =>
      simp only [ladd, List.length_cons, Nat.add_le_add_iff_right] at ha hb ⊢
      exact length_ladd_le xs ys n ha hb

lemma length_lsub_le : ∀ (a b : List R) (n : ℕ), a.length ≤ n → b.length ≤ n →
    (lsub a b).length ≤ n
  | [], b, _, _, hb => by simpa [lsub] using hb
  | x :: xs, [], _, ha, _ => by simpa [lsub] using ha
  | x :: xs, y :: ys, n, ha, hb => by
    cases n with
    | zero => simp at ha
    | succ n =>
      simp only [lsub, List.length_cons, Nat.add_le_add_iff_right] at ha hb ⊢
      exact length_lsub_le xs ys n ha hb

lemma length_shiftRed_le (P : List R) (hd : 1 ≤ P.length) (v : List R) :
    (shiftRed P v).length ≤ P.length := by
  unfold shiftRed
  refine length_ladd_le _ _ _ ?_ (by simp)
  simp only [List.length_cons, List.length_take]
  omega

lemma length_rmul_le (P : List R) (hd : 1 ≤ P.length) : ∀ (a b : List R),
    b.length ≤ P.length → (rmul P a b).length ≤ P.length
  | [], b, _ => by simp [rmul]
  | c :: cs, b, hb =>
    length_ladd_le _ _ _ (by simpa [lsmul] using hb) (length_shiftRed_le P hd _)

lemma lev_rmul (x : R) (P : List R) (hd : 1 ≤ P.length)
    (hx : x ^ P.length + lev x P = 0) :
    ∀ (a b : List R), b.length ≤ P.length → lev x (rmul P a b) = lev x a * lev x b
  | [], b, _ => by simp [rmul, lev]
  | c :: cs, b, hb => by
    simp only [rmul, lev_ladd, lev_lsmul]
    rw [lev_shiftRed x P hd hx _ (length_rmul_le P hd cs b hb), lev_rmul x P hd hx cs b hb]
    simp only [lev]; ring

lemma lev_eq_zero (x : R) : ∀ l : List R, (∀ y ∈ l, y = 0) → lev x l = 0
  | [], _ => rfl
  | c :: cs, h => by
    simp only [lev, h c (by simp), lev_eq_zero x cs (fun y hy => h y (by simp [hy]))]; ring

end ListAlg

/-! ## Bounds on `Poly3Z` components -/

section Bounds

/-- Bound record: `q`-degree `< dq`, packed `v`-degree `< dv`, `w`-degree `< dt`, `|coeff| ≤ M`. -/
structure Bnd where
  dq : ℕ
  dv : ℕ
  dt : ℕ
  M : ℤ

/-- `F` satisfies `b` (packing `h ↦ q^D`). -/
def PB (D : ℕ) (b : Bnd) (F : Poly3Z) : Prop :=
  QDegLt3 b.dq F ∧ (∀ j, b.dt ≤ j → F.coeff j = 0) ∧ Poly2CoeffBound b.dv b.M (kron3Pack D F)

def Bnd.join (a b : Bnd) : Bnd := ⟨max a.dq b.dq, max a.dv b.dv, max a.dt b.dt, a.M + b.M⟩
def Bnd.prod (a b : Bnd) : Bnd :=
  ⟨a.dq + b.dq, a.dv + b.dv, a.dt + b.dt, (a.dt : ℤ) * (a.dv : ℤ) * a.M * b.M⟩
def Bnd.scale (c : ℤ) (a : Bnd) : Bnd := ⟨a.dq, a.dv, a.dt, c * a.M⟩

variable {D : ℕ}

lemma PB_zero {b : Bnd} (hM : 0 ≤ b.M) : PB D b 0 := by
  refine ⟨fun j i => ?_, fun j _ => by simp, fun j => ?_⟩
  · rw [Polynomial.coeff_zero, Polynomial.coeff_zero]; exact polyDegLt_zero _
  · rw [map_zero, Polynomial.coeff_zero]; exact ⟨polyDegLt_zero _, polyCoeffBound_zero hM⟩

lemma PB_mono {a b : Bnd} {F : Poly3Z} (h : PB D a F) (hq : a.dq ≤ b.dq) (hv : a.dv ≤ b.dv)
    (ht : a.dt ≤ b.dt) (hM : a.M ≤ b.M) : PB D b F :=
  ⟨qDegLt3_of_le h.1 hq, fun j hj => h.2.1 j (le_trans ht hj), poly2CoeffBound_of_le h.2.2 hv hM⟩

lemma PB_add {a b : Bnd} {F G : Poly3Z} (hF : PB D a F) (hG : PB D b G) :
    PB D (a.join b) (F + G) := by
  refine ⟨qDegLt3_add (qDegLt3_of_le hF.1 (le_max_left _ _))
    (qDegLt3_of_le hG.1 (le_max_right _ _)), fun j hj => ?_, ?_⟩
  · rw [Polynomial.coeff_add, hF.2.1 j (le_trans (le_max_left _ _) hj),
      hG.2.1 j (le_trans (le_max_right _ _) hj), add_zero]
  · rw [map_add]
    exact poly2CoeffBound_add (poly2CoeffBound_of_le hF.2.2 (le_max_left _ _) le_rfl)
      (poly2CoeffBound_of_le hG.2.2 (le_max_right _ _) le_rfl)

lemma PB_sub {a b : Bnd} {F G : Poly3Z} (hF : PB D a F) (hG : PB D b G) :
    PB D (a.join b) (F - G) := by
  refine ⟨qDegLt3_sub (qDegLt3_of_le hF.1 (le_max_left _ _))
    (qDegLt3_of_le hG.1 (le_max_right _ _)), fun j hj => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, hF.2.1 j (le_trans (le_max_left _ _) hj),
      hG.2.1 j (le_trans (le_max_right _ _) hj), sub_zero]
  · rw [map_sub (kron3Pack D) F G]
    exact poly2CoeffBound_sub (poly2CoeffBound_of_le hF.2.2 (le_max_left _ _) le_rfl)
      (poly2CoeffBound_of_le hG.2.2 (le_max_right _ _) le_rfl)

lemma PB_neg {a : Bnd} {F : Poly3Z} (hF : PB D a F) : PB D a (-F) := by
  refine ⟨qDegLt3_neg hF.1, fun j hj => by rw [Polynomial.coeff_neg, hF.2.1 j hj, neg_zero], ?_⟩
  rw [map_neg (kron3Pack D) F]
  intro j
  rw [Polynomial.coeff_neg]
  exact ⟨polyDegLt_neg (hF.2.2 j).1, polyCoeffBound_neg (hF.2.2 j).2⟩

lemma PB_join_left {a b : Bnd} {F : Poly3Z} (h : PB D a F) (hb : 0 ≤ b.M) :
    PB D (a.join b) F :=
  PB_mono h (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    (by show a.M ≤ a.M + b.M; linarith)

lemma PB_join_right {a b : Bnd} {F : Poly3Z} (h : PB D b F) (ha : 0 ≤ a.M) :
    PB D (a.join b) F :=
  PB_mono h (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    (by show b.M ≤ a.M + b.M; linarith)

lemma coeff_mul_eq_zero_of_ge {A : Type*} [CommRing A] {F G : A[X]} {m n : ℕ}
    (hF : ∀ j, m ≤ j → F.coeff j = 0) (hG : ∀ j, n ≤ j → G.coeff j = 0) :
    ∀ j, m + n ≤ j → (F * G).coeff j = 0 := by
  intro j hj
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : m ≤ x.1
  · rw [hF x.1 h1, zero_mul]
  · rw [hG x.2 (by omega), mul_zero]

lemma PB_mul {a b : Bnd} {F G : Poly3Z} (hF : PB D a F) (hG : PB D b G) (ha : 0 ≤ a.M)
    (hb : 0 ≤ b.M) : PB D (a.prod b) (F * G) := by
  refine ⟨qDegLt3_mul hF.1 hG.1, coeff_mul_eq_zero_of_ge hF.2.1 hG.2.1, ?_⟩
  rw [map_mul]
  exact poly2CoeffBound_mul (fun j hj => by rw [kron3Pack_coeff, hF.2.1 j hj, map_zero])
    hF.2.2 hG.2.2 ha hb

/-- Integer constant of `ℤ[q][h][w]`. -/
noncomputable def C3 (p : ℤ) : Poly3Z := Polynomial.C (Polynomial.C (Polynomial.C p))

lemma kron3Pack_C3 (p : ℤ) : kron3Pack D (C3 p) = Polynomial.C (Polynomial.C p) := by
  simp [C3, kron3Pack, kroneckerPack]

lemma PB_Cmul (p : ℤ) {a : Bnd} {F : Poly3Z} (hF : PB D a F) :
    PB D (a.scale |p|) (C3 p * F) := by
  refine ⟨fun j i k hk => ?_, fun j hj => ?_, fun j => ?_⟩
  · simp only [C3, Polynomial.coeff_C_mul]; rw [hF.1 j i k hk, mul_zero]
  · rw [C3, Polynomial.coeff_C_mul, hF.2.1 j hj, mul_zero]
  · rw [map_mul (kron3Pack D), kron3Pack_C3]
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · simp only [Polynomial.coeff_C_mul]; rw [(hF.2.2 j).1 i hi, mul_zero]
    · simp only [Polynomial.coeff_C_mul]; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hF.2.2 j).2 i) (abs_nonneg p)

lemma getD_mem_or {A : Type*} : ∀ (l : List A) (n : ℕ) (d : A), l.getD n d ∈ l ∨ l.getD n d = d
  | [], n, d => Or.inr (by simp)
  | c :: cs, 0, d => Or.inl (by simp)
  | c :: cs, n + 1, d => by
    rcases getD_mem_or cs n d with h | h
    · left; rw [List.getD_cons_succ]; exact List.mem_cons_of_mem _ h
    · right; rw [List.getD_cons_succ]; exact h

def zmax (l : List ℤ) : ℤ := l.foldr max 0

lemma zmax_nonneg : ∀ l : List ℤ, 0 ≤ zmax l
  | [] => le_rfl
  | c :: cs => by
    show 0 ≤ max c (zmax cs)
    exact le_max_of_le_right (zmax_nonneg cs)

lemma le_zmax : ∀ (l : List ℤ), ∀ c ∈ l, c ≤ zmax l
  | [], c, hc => by simp at hc
  | d :: ds, c, hc => by
    show c ≤ max d (zmax ds)
    rcases List.mem_cons.mp hc with rfl | hc
    · exact le_max_left _ _
    · exact le_trans (le_zmax ds c hc) (le_max_right _ _)

def pmax (P : List ℤ) : ℤ := zmax (P.map (fun p => |p|))

lemma le_pmax (P : List ℤ) (p : ℤ) (hp : p ∈ P) : |p| ≤ pmax P :=
  le_zmax _ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

lemma pmax_nonneg (P : List ℤ) : 0 ≤ pmax P := zmax_nonneg _

lemma PB_ladd {ba bb : Bnd} (ha : 0 ≤ ba.M) (hb : 0 ≤ bb.M) :
    ∀ (a b : List Poly3Z), (∀ F ∈ a, PB D ba F) → (∀ G ∈ b, PB D bb G) →
      ∀ H ∈ ladd a b, PB D (ba.join bb) H
  | [], b, _, hB, H, hH => PB_join_right (hB H (by simpa [ladd] using hH)) ha
  | x :: xs, [], hA, _, H, hH => PB_join_left (hA H (by simpa [ladd] using hH)) hb
  | x :: xs, y :: ys, hA, hB, H, hH => by
    simp only [ladd, List.mem_cons] at hH
    rcases hH with rfl | hH
    · exact PB_add (hA x (by simp)) (hB y (by simp))
    · exact PB_ladd ha hb xs ys (fun F hF => hA F (by simp [hF]))
        (fun G hG => hB G (by simp [hG])) H hH

lemma PB_lsub {ba bb : Bnd} (ha : 0 ≤ ba.M) (hb : 0 ≤ bb.M) :
    ∀ (a b : List Poly3Z), (∀ F ∈ a, PB D ba F) → (∀ G ∈ b, PB D bb G) →
      ∀ H ∈ lsub a b, PB D (ba.join bb) H
  | [], b, _, hB, H, hH => by
    simp only [lsub, List.mem_map] at hH
    obtain ⟨y, hy, rfl⟩ := hH
    exact PB_join_right (PB_neg (hB y hy)) ha
  | x :: xs, [], hA, _, H, hH => PB_join_left (hA H (by simpa [lsub] using hH)) hb
  | x :: xs, y :: ys, hA, hB, H, hH => by
    simp only [lsub, List.mem_cons] at hH
    rcases hH with rfl | hH
    · exact PB_sub (hA x (by simp)) (hB y (by simp))
    · exact PB_lsub ha hb xs ys (fun F hF => hA F (by simp [hF]))
        (fun G hG => hB G (by simp [hG])) H hH

lemma PB_lsmul {bc bl : Bnd} {c : Poly3Z} (hc : PB D bc c) (h1 : 0 ≤ bc.M) (h2 : 0 ≤ bl.M)
    (l : List Poly3Z) (hl : ∀ G ∈ l, PB D bl G) : ∀ H ∈ lsmul c l, PB D (bc.prod bl) H := by
  intro H hH
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hH
  exact PB_mul hc (hl y hy) h1 h2

lemma PB_shiftRed {b : Bnd} (hM : 0 ≤ b.M) (P : List ℤ) (v : List Poly3Z)
    (hv : ∀ F ∈ v, PB D b F) :
    ∀ H ∈ shiftRed (P.map C3) v, PB D (b.scale (1 + pmax P)) H := by
  intro H hH
  unfold shiftRed at hH
  rw [List.length_map] at hH
  have htop : PB D b (v.getD (P.length - 1) 0) := by
    rcases getD_mem_or v (P.length - 1) 0 with h | h
    · exact hv _ h
    · rw [h]; exact PB_zero hM
  have h1 : ∀ F ∈ (0 :: v.take (P.length - 1)), PB D b F := by
    intro F hF
    rcases List.mem_cons.mp hF with rfl | hF
    · exact PB_zero hM
    · exact hv F (List.mem_of_mem_take hF)
  have h2 : ∀ F ∈ (P.map C3).map (fun p => -p * v.getD (P.length - 1) 0),
      PB D (b.scale (pmax P)) F := by
    intro F hF
    rw [List.map_map] at hF
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hF
    have hneg : (-C3 p) = C3 (-p) := by simp [C3]
    simp only [Function.comp_apply, hneg]
    refine PB_mono (PB_Cmul (-p) htop) le_rfl le_rfl le_rfl ?_
    show |-p| * b.M ≤ pmax P * b.M
    rw [abs_neg]; exact mul_le_mul_of_nonneg_right (le_pmax P p hp) hM
  have hpm : 0 ≤ (b.scale (pmax P)).M := by
    show 0 ≤ pmax P * b.M
    exact mul_nonneg (pmax_nonneg P) hM
  have h3 := PB_ladd (ba := b) (bb := b.scale (pmax P)) hM hpm _ _ h1 h2 H hH
  refine PB_mono h3 (le_of_eq (max_self _)) (le_of_eq (max_self _)) (le_of_eq (max_self _)) ?_
  show b.M + pmax P * b.M ≤ (1 + pmax P) * b.M
  linarith

def hornM (c Mp : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => Mp + c * hornM c Mp n

lemma hornM_nonneg {c Mp : ℤ} (hc : 0 ≤ c) (hMp : 0 ≤ Mp) : ∀ n, 0 ≤ hornM c Mp n
  | 0 => le_rfl
  | n + 1 => by
    show 0 ≤ Mp + c * hornM c Mp n
    have := hornM_nonneg hc hMp n
    positivity

lemma hornM_mono {c Mp : ℤ} (hc : 1 ≤ c) (hMp : 0 ≤ Mp) : Monotone (hornM c Mp) := by
  refine monotone_nat_of_le_succ fun n => ?_
  show hornM c Mp n ≤ Mp + c * hornM c Mp n
  have := hornM_nonneg (c := c) (by linarith) hMp n
  nlinarith

def mulB (c : ℤ) (d : ℕ) (p : Bnd) : Bnd := ⟨p.dq, p.dv, p.dt, hornM c p.M d⟩

lemma prod_M_nonneg {a b : Bnd} (ha : 0 ≤ a.M) (hb : 0 ≤ b.M) : 0 ≤ (a.prod b).M := by
  show 0 ≤ (a.dt : ℤ) * (a.dv : ℤ) * a.M * b.M
  positivity

lemma PB_rmul (P : List ℤ) {ba bb : Bnd} (ha : 0 ≤ ba.M) (hb : 0 ≤ bb.M) (b : List Poly3Z)
    (hB : ∀ G ∈ b, PB D bb G) : ∀ (a : List Poly3Z), (∀ F ∈ a, PB D ba F) →
    ∀ H ∈ rmul (P.map C3) a b, PB D (mulB (1 + pmax P) a.length (ba.prod bb)) H
  | [], _, H, hH => by simp [rmul] at hH
  | c :: cs, hA, H, hH => by
    have hp := prod_M_nonneg ha hb
    have hc1 : 0 ≤ 1 + pmax P := by have := pmax_nonneg P; linarith
    have hIH := PB_rmul P ha hb b hB cs (fun F hF => hA F (List.mem_cons_of_mem _ hF))
    have hn : 0 ≤ (mulB (1 + pmax P) cs.length (ba.prod bb)).M := hornM_nonneg hc1 hp _
    have hS := PB_shiftRed hn P _ hIH
    have hL := PB_lsmul (hA c (by simp)) ha hb b hB
    have hsn : 0 ≤ ((mulB (1 + pmax P) cs.length (ba.prod bb)).scale (1 + pmax P)).M := by
      show 0 ≤ (1 + pmax P) * (mulB (1 + pmax P) cs.length (ba.prod bb)).M
      exact mul_nonneg hc1 hn
    have h3 := PB_ladd (ba := ba.prod bb)
      (bb := (mulB (1 + pmax P) cs.length (ba.prod bb)).scale (1 + pmax P)) hp hsn _ _ hL hS H hH
    exact PB_mono h3 (le_of_eq (max_self _)) (le_of_eq (max_self _)) (le_of_eq (max_self _))
      (le_of_eq rfl)

end Bounds

/-! ## Small explicit literals (`listToPoly3` per `α`-component) -/

section Lit

abbrev Lit := List (List (List (List ℤ)))

def fmax (l : List ℕ) : ℕ := l.foldr max 0

def litQ (a : Lit) : ℕ := fmax (a.map fun rows => fmax (rows.map fun r => fmax (r.map List.length)))
def litH (a : Lit) : ℕ := fmax (a.map fun rows => fmax (rows.map List.length))
def litT (a : Lit) : ℕ := fmax (a.map List.length)
def litM (a : Lit) : ℤ :=
  zmax (a.map fun rows => zmax (rows.map fun r => zmax (r.map fun row => zmax (row.map fun c => |c|))))
def litBnd (D : ℕ) (a : Lit) : Bnd := ⟨litQ a, D * litH a, litT a, litM a⟩

def rowsOK (dq dh : ℕ) (M : ℤ) (rows : List (List (List ℤ))) : Bool :=
  rows.all (fun r => decide (r.length ≤ dh) && r.all (fun row =>
    decide (row.length ≤ dq) && row.all (fun c => decide (|c| ≤ M))))

def litOK (D : ℕ) (a : Lit) : Bool :=
  decide (litQ a ≤ D) && a.all (fun rows => decide (rows.length ≤ litT a) &&
    rowsOK (litQ a) (litH a) (litM a) rows)

lemma coeff_listToPoly3_eq_zero_of_ge :
    ∀ (rows : List (List (List ℤ))) {j : ℕ}, rows.length ≤ j → (listToPoly3 rows).coeff j = 0
  | [], _, _ => by simp [listToPoly3]
  | _ :: _, 0, h => by simp at h
  | r :: rs, j + 1, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    simp [listToPoly3, Polynomial.coeff_C_succ, coeff_listToPoly3_eq_zero_of_ge rs h]

lemma PB_lit {D : ℕ} (hD : 0 < D) {a : Lit} (ha : litOK D a = true) :
    ∀ F ∈ a.map listToPoly3, PB D (litBnd D a) F := by
  simp only [litOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
  obtain ⟨hQ, hall⟩ := ha
  intro F hF
  obtain ⟨rows, hrows, rfl⟩ := List.mem_map.mp hF
  obtain ⟨hlen, hok⟩ := hall rows hrows
  obtain ⟨h1, h2, h3⟩ := listToPoly3_bounds (D := litQ a) (Dh := litH a) (zmax_nonneg _) rows hok
  exact ⟨h1, fun j hj => coeff_listToPoly3_eq_zero_of_ge rows (le_trans hlen hj),
    poly2CoeffBound_kron3Pack hD (qDegLt3_of_le h1 hQ) h2 h3⟩

lemma litM_nonneg (a : Lit) : 0 ≤ (litBnd D a).M := zmax_nonneg _

end Lit

/-! ## Balanced Kronecker decoding of packed integers -/

section Decode

/-- Slot `s` of the layout `(D, H)`: `x · w^(s/(D*H)) h^((s/D)%H) q^(s%D)`. -/
noncomputable def leaf3 (D H s : ℕ) (x : ℤ) : Poly3Z :=
  Polynomial.monomial (s / (D * H))
    (Polynomial.monomial ((s / D) % H) (Polynomial.monomial (s % D) x))

/-- Balanced decoding of `x` into the slots `s, …, s + 2^j - 1` (base `2^L`). -/
noncomputable def dec (L D H : ℕ) : ℤ → ℕ → ℕ → Poly3Z
  | x, s, 0 => leaf3 D H s x
  | x, s, j + 1 => dec L D H (Int.bmod x (2 ^ (L * 2 ^ j))) s j +
      dec L D H (Int.bdiv x (2 ^ (L * 2 ^ j))) (s + 2 ^ j) j

def inBox (D H dq dh dt s : ℕ) : Bool :=
  decide (s % D < dq) && decide ((s / D) % H < dh) && decide (s / (D * H) < dt)

/-- Kernel check of a decoding: every slot is zero or (inside the box and `|digit| ≤ M`). -/
def chk (L D H dq dh dt : ℕ) (M : ℤ) : ℤ → ℕ → ℕ → Bool
  | x, s, 0 => decide (x = 0) || (inBox D H dq dh dt s && decide (|x| ≤ M))
  | x, s, j + 1 => decide (x = 0) ||
      (chk L D H dq dh dt M (Int.bmod x (2 ^ (L * 2 ^ j))) s j &&
       chk L D H dq dh dt M (Int.bdiv x (2 ^ (L * 2 ^ j))) (s + 2 ^ j) j)

/-- Kronecker evaluation `(q, h, w) ↦ (B, B^D, B^(D*H))`, `B = 2^L`. -/
noncomputable def evB (L D H : ℕ) : Poly3Z →+* ℤ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.evalRingHom ((2 ^ L : ℕ) : ℤ))
    (((2 ^ L : ℕ) : ℤ) ^ D)) (((2 ^ L : ℕ) : ℤ) ^ (D * H))

lemma slot_decomp (D H s : ℕ) : s % D + (D * ((s / D) % H) + D * H * (s / (D * H))) = s := by
  have h2 := Nat.mod_add_div (s / D) H
  rw [Nat.div_div_eq_div_mul] at h2
  calc s % D + (D * ((s / D) % H) + D * H * (s / (D * H)))
      = s % D + D * ((s / D) % H + H * (s / (D * H))) := by ring
    _ = s % D + D * (s / D) := by rw [h2]
    _ = s := Nat.mod_add_div s D

lemma evB_leaf3 (L D H s : ℕ) (x : ℤ) :
    evB L D H (leaf3 D H s x) = x * ((2 ^ L : ℕ) : ℤ) ^ s := by
  simp only [evB, leaf3, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
  rw [← pow_mul, ← pow_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add, slot_decomp]

lemma evB_dec (L D H : ℕ) : ∀ (j : ℕ) (x : ℤ) (s : ℕ),
    evB L D H (dec L D H x s j) = x * ((2 ^ L : ℕ) : ℤ) ^ s
  | 0, x, s => evB_leaf3 L D H s x
  | j + 1, x, s => by
    rw [dec, map_add, evB_dec L D H j, evB_dec L D H j]
    have h := Int.bmod_add_bdiv x (2 ^ (L * 2 ^ j))
    have hB : (((2 ^ (L * 2 ^ j) : ℕ) : ℤ)) = ((2 ^ L : ℕ) : ℤ) ^ (2 ^ j) := by
      push_cast; rw [pow_mul]
    rw [pow_add, ← hB]
    linear_combination (((2 ^ L : ℕ) : ℤ) ^ s) * h

lemma bdiv_zero_pow (m : ℕ) : Int.bdiv 0 (2 ^ m) = 0 := by
  have h := Int.bmod_add_bdiv 0 (2 ^ m)
  have hm : ((2 ^ m : ℕ) : ℤ) ≠ 0 := by positivity
  simp only [Int.zero_bmod, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left hm

lemma dec_zero (L D H : ℕ) : ∀ (j s : ℕ), dec L D H 0 s j = 0
  | 0, s => by simp [dec, leaf3]
  | j + 1, s => by simp [dec, dec_zero L D H j, bdiv_zero_pow]

/-- Coefficient of `w^c h^b q^a`. -/
noncomputable def co (F : Poly3Z) (c b a : ℕ) : ℤ := ((F.coeff c).coeff b).coeff a

lemma co_add (F G : Poly3Z) (c b a : ℕ) : co (F + G) c b a = co F c b a + co G c b a := by
  simp [co]

lemma co_leaf3 (D H s c b a : ℕ) (x : ℤ) :
    co (leaf3 D H s x) c b a = if (s / (D * H) = c ∧ (s / D) % H = b ∧ s % D = a) then x else 0 := by
  unfold co leaf3
  simp only [Polynomial.coeff_monomial]
  by_cases h1 : s / (D * H) = c <;> by_cases h2 : (s / D) % H = b <;> by_cases h3 : s % D = a <;>
    simp [Polynomial.coeff_monomial, h1, h2, h3]

lemma dec_supp {L D H dq dh dt : ℕ} {M : ℤ} (hM : 0 ≤ M) : ∀ (j : ℕ) (x : ℤ) (s : ℕ),
    chk L D H dq dh dt M x s j = true →
    (∀ c b a, co (dec L D H x s j) c b a ≠ 0 →
      s ≤ a + (D * b + D * H * c) ∧ a + (D * b + D * H * c) < s + 2 ^ j ∧ a < dq ∧ b < dh ∧ c < dt) ∧
    (∀ c b a, |co (dec L D H x s j) c b a| ≤ M)
  | 0, x, s, h => by
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, inBox] at h
    rcases h with rfl | ⟨⟨⟨ha, hb⟩, hc⟩, hx⟩
    · refine ⟨fun c b a hne => ?_, fun c b a => ?_⟩
      · exact absurd (by simp [dec, leaf3, co]) hne
      · simp [dec, leaf3, co, hM]
    · refine ⟨fun c b a hne => ?_, fun c b a => ?_⟩
      · simp only [dec, co_leaf3] at hne
        split_ifs at hne with hcond
        · obtain ⟨rfl, rfl, rfl⟩ := hcond
          rw [slot_decomp]
          exact ⟨le_rfl, by simp, ha, hb, hc⟩
        · exact absurd rfl hne
      · simp only [dec, co_leaf3]
        split_ifs
        · exact hx
        · simpa using hM
  | j + 1, x, s, h => by
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ⟨h1, h2⟩
    · rw [dec_zero]
      exact ⟨fun c b a hne => absurd (by simp [co]) hne, fun c b a => by simp [co, hM]⟩
    · obtain ⟨s1, b1⟩ := dec_supp hM j _ s h1
      obtain ⟨s2, b2⟩ := dec_supp hM j _ (s + 2 ^ j) h2
      have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      refine ⟨fun c b a hne => ?_, fun c b a => ?_⟩
      · rw [dec, co_add] at hne
        by_cases hz : co (dec L D H (Int.bmod x (2 ^ (L * 2 ^ j))) s j) c b a = 0
        · rw [hz, zero_add] at hne
          obtain ⟨t1, t2, t3⟩ := s2 c b a hne
          exact ⟨by omega, by omega, t3⟩
        · obtain ⟨t1, t2, t3⟩ := s1 c b a hz
          exact ⟨t1, by omega, t3⟩
      · rw [dec, co_add]
        by_cases hz : co (dec L D H (Int.bmod x (2 ^ (L * 2 ^ j))) s j) c b a = 0
        · rw [hz, zero_add]; exact b2 c b a
        · have hz2 : co (dec L D H (Int.bdiv x (2 ^ (L * 2 ^ j))) (s + 2 ^ j) j) c b a = 0 := by
            by_contra hne
            have := (s1 c b a hz).2.1
            have := (s2 c b a hne).1
            omega
          rw [hz2, add_zero]; exact b1 c b a

lemma PB_dec {L D H dq dh dt : ℕ} {M : ℤ} (hM : 0 ≤ M) (hdq : dq ≤ D) (hD : 0 < D)
    {x : ℤ} {s j : ℕ} (h : chk L D H dq dh dt M x s j = true) :
    PB D ⟨dq, D * dh, dt, M⟩ (dec L D H x s j) := by
  obtain ⟨hs, hb⟩ := dec_supp hM j x s h
  have hq : QDegLt3 dq (dec L D H x s j) := fun c b a ha => by
    by_contra hne
    exact absurd (hs c b a hne).2.2.1 (by omega)
  have hh : ∀ c b, dh ≤ b → ((dec L D H x s j).coeff c).coeff b = 0 := fun c b hbb => by
    ext a
    by_contra hne
    exact absurd (hs c b a hne).2.2.2.1 (by omega)
  refine ⟨hq, fun c hc => ?_, poly2CoeffBound_kron3Pack hD (qDegLt3_of_le hq hdq) hh
    (fun c b a => hb c b a)⟩
  have hc' : dt ≤ c := hc
  ext b a
  rw [Polynomial.coeff_zero, Polynomial.coeff_zero]
  by_contra hne
  exact absurd (hs c b a hne).2.2.2.2 (by omega)

end Decode

end RP
end Saari.EqualMass
