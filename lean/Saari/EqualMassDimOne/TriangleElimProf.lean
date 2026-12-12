import Saari.EqualMassDimOne.TriangleElimMod

/-!
# Equal-Mass, dimension one: the elimination pipeline for one profile

For a profile (`Prof`): the kernel computes the `w`-resultants `G_j` of `F_2` with `F_j` on packed
integers, slices them by powers of `h` (`Cc`), divides out the recorded powers of the boundary
factors (`Ac`), and checks everything by Kronecker zero tests (`heavy`).  From the checks:
the weighted Sylvester determinant of `(G_3, G_j)` over `ℤ[α][q]` vanishes at every point where
`F_2, F_3, F_j` vanish and no boundary factor does (`det_eval_eq_zero`), has bounded degree
(`natDegree_det_le`) and has the kernel-computed reduction at each root (`det_map_eq`).
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
open RP ElimDet

lemma length_balDigits (B : ℤ) : ∀ (n : ℕ) (V : ℤ), (balDigits B n V).length = n
  | 0, _ => rfl
  | n + 1, V => by simp [balDigits, length_balDigits B n]

/-- Balanced base-`2^k` digits of a natural number by shifts and masks (no correctness proof
needed: the results are re-evaluated by the checks). -/
def bdN (k : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, M =>
    if M &&& (2 ^ k - 1) < 2 ^ (k - 1) then
      ((M &&& (2 ^ k - 1) : ℕ) : ℤ) :: bdN k n (M >>> k)
    else
      (((M &&& (2 ^ k - 1) : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ)) :: bdN k n ((M >>> k) + 1)

/-- Balanced base-`2^k` digits of an integer. -/
def bdZ (k n : ℕ) (V : ℤ) : List ℤ :=
  if 0 ≤ V then bdN k n V.natAbs else (bdN k n V.natAbs).map fun c => -c

lemma length_bdN (k : ℕ) : ∀ (n M : ℕ), (bdN k n M).length = n
  | 0, _ => rfl
  | n + 1, M => by
    unfold bdN
    split_ifs <;> simp [length_bdN k n]

lemma length_bdZ (k n : ℕ) (V : ℤ) : (bdZ k n V).length = n := by
  unfold bdZ
  split_ifs <;> simp [length_bdN]

/-- The `w^i`-coefficient of a literal, in place. -/
def wPart (i : ℕ) (a : Lit) : Lit := a.map fun rows => List.replicate i [] ++ [rows.getD i []]

lemma litVal_wPart {K : Type*} [CommRing K] (x q h w : K) (i : ℕ) (a : Lit) :
    litVal x q h w (wPart i a) = w ^ i * litVal x q h w (wSlice i a) := by
  simp only [litVal, wPart, wSlice, List.map_map]
  rw [← lev_lsmul, lsmul, List.map_map]
  congr 1
  refine List.map_congr_left fun rows _ => ?_
  simp only [Function.comp_apply, evL3_replicate]

/-- Powers of an expression. -/
def powE (a : E) : ℕ → E
  | 0 => E.ql [[1]]
  | n + 1 => powE a n * a

/-- `∏_{i<N} s i ^ e i` as an expression. -/
def monE (s : ℕ → E) (e : ℕ → ℕ) : ℕ → E
  | 0 => E.ql [[1]]
  | N + 1 => monE s e N * powE (s N) (e N)

section EvK
variable {K : Type*} [CommRing K] (x q h w : K)

@[simp] lemma qval_one : qval x q [[1]] = 1 := by simp [qval, lev, evL1]

lemma evK_powE (a : E) : ∀ n, evK x q h w (powE a n) = evK x q h w a ^ n
  | 0 => by simp [powE]
  | n + 1 => by simp only [powE, evK_mul, evK_powE a n, pow_succ]

lemma evK_monE (s : ℕ → E) (e : ℕ → ℕ) :
    ∀ N, evK x q h w (monE s e N) = monC (fun i => evK x q h w (s i)) e N
  | 0 => by simp [monE, monC]
  | N + 1 => by simp only [monE, monC, evK_mul, evK_monE s e N, evK_powE]

lemma lev_append_singleton (a : K) : ∀ l : List K, lev x (l ++ [a]) = lev x l + x ^ l.length * a
  | [] => by simp [lev]
  | c :: cs => by
    simp only [List.cons_append, lev, lev_append_singleton a cs, List.length_cons, pow_succ]
    ring

lemma sum_range_eq_lev (f : ℕ → K) : ∀ n,
    ((List.range n).map fun k => f k * x ^ k).sum = lev x ((List.range n).map f)
  | 0 => by simp [lev]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
      sum_range_eq_lev f n, List.map_singleton, List.map_singleton, lev_append_singleton]
    simp [mul_comm]

end EvK

/-! ### Table access -/

/-- `l[j][k][i]` with default `0`. -/
def tab3 (l : List (List (List ℕ))) (j k i : ℕ) : ℕ := ((l.getD j []).getD k []).getD i 0
/-- `l[j][k]` with default `0`. -/
def tab2 (l : List (List ℕ)) (j k : ℕ) : ℕ := (l.getD j []).getD k 0
/-- `l[j][k]` with default `0`. -/
def tabZ (l : List (List ℤ)) (j k : ℕ) : ℤ := (l.getD j []).getD k 0
/-- Little-endian unpacking of `n` digits in base `2^wd`. -/
def unpackU (wd : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, x => ((x % 2 ^ wd : ℕ) : ℤ) :: unpackU wd n (x / 2 ^ wd)
/-- A row of `p.1` integer coefficients packed in offset binary with `wd` bits each (the same
encoding as `RP.unpackRow` of the march modules). -/
def unpackRowE (wd : ℕ) (p : ℕ × ℕ) : List ℤ :=
  (List.range p.1).map fun k =>
    Int.ofNat ((p.2 >>> (wd * k)) % 2 ^ wd) - Int.ofNat (2 ^ (wd - 1))
/-- A packed literal: the coefficient width and the rows per `α`-component, `w`, `h`. -/
abbrev PLitE := ℕ × List (List (List (ℕ × ℕ)))
/-- Unpacking of a packed literal (the same encoding as `RP.unpackLit`). -/
def unpackLitE (p : PLitE) : Lit := p.2.map fun rows => rows.map fun hs => hs.map (unpackRowE p.1)
/-- `l[j][t][k]` unpacked. -/
def tabU (wd : ℕ) (l : List (List (List (ℕ × ℕ)))) (j t k : ℕ) : List ℤ :=
  unpackU wd (((l.getD j []).getD t []).getD k (0, 0)).1 (((l.getD j []).getD t []).getD k (0, 0)).2

/-- A profile: minimal polynomial, march polynomials, boundary factors with adjugates and norms,
packing parameters, exponent/weight/degree tables and reduced data at the roots. -/
structure Prof where
  P : List ℤ
  F : ℕ → Lit
  N : ℕ
  S : ℕ → List (List ℤ)
  adj : ℕ → List (List ℤ)
  nrm : ℕ → List ℤ
  LS : ℕ
  DS : ℕ
  HS : ℕ
  L : ℕ
  D : ℕ
  H : ℕ
  LB : ℕ
  DB : ℕ
  HB : ℕ
  dh : ℕ → ℕ
  v : ℕ → ℕ → ℕ → ℕ
  lenC : ℕ → ℕ → ℕ
  lenA : ℕ → ℕ → ℕ
  r : ℕ → ℕ → ℕ → ℕ
  cn : ℕ → ℕ → ℕ → ℕ
  dS : ℕ → ℕ
  rho : ℕ → ℕ → ℤ
  gam : ℕ → ℕ → ℤ
  p : ℕ
  roots : List ℤ
  abar : ℕ → ℕ → ℕ → List ℤ

namespace Prof
variable (Pr : Prof)

/-- The `w^i`-coefficient of `F_m`. -/
def fS (m i : ℕ) : E := E.lit (wSlice i (Pr.F m))

/-- Number of `w`-coefficients of `F_m`. -/
def wn (m : ℕ) : ℕ := if m ≤ 3 then 3 else 5

/-- `F_m = ∑ fS m i · w^i`. -/
def chkS (m : ℕ) : Bool :=
  chk Pr.P Pr.LS Pr.DS Pr.HS
    (E.lit (Pr.F m) - E.sum ((List.range (wn m)).map fun i => E.lit (wPart i (Pr.F m))))

/-- The `w`-resultant of `F_2` and `F_j`. -/
def resE (j : ℕ) : E :=
  if j = 3 then
    resG2 (E.int 2) (Pr.fS 2 2) (Pr.fS 2 1) (Pr.fS 2 0) (Pr.fS 3 0) (Pr.fS 3 1) (Pr.fS 3 2)
  else
    resG4 (E.int 2) (Pr.fS 2 2) (Pr.fS 2 1) (Pr.fS 2 0) (Pr.fS j 0) (Pr.fS j 1) (Pr.fS j 2)
      (Pr.fS j 3) (Pr.fS j 4)

/-- Packed resultant (kernel). -/
def resZ (j : ℕ) : List ℤ := evZ Pr.P Pr.L Pr.D Pr.H (Pr.resE j)

/-- `h`-slices of the packed resultant, per `α`-component. -/
def hsl (j : ℕ) : List (List ℤ) :=
  (Pr.resZ j).map (bdZ (Pr.L * Pr.D) (Pr.dh j + 1))

/-- The coefficient of `h^k` in `G_j` (components → `q`-coefficients). -/
def Cc (j k : ℕ) : List (List ℤ) :=
  (Pr.hsl j).map fun sl => bdZ Pr.L (Pr.lenC j k) (sl.getD k 0)

/-- `G_j = ∑ Cc j k · h^k`. -/
def chkA (j : ℕ) : Bool :=
  chk Pr.P Pr.L Pr.D Pr.H
    (Pr.resE j - E.sum ((List.range (Pr.dh j + 1)).map fun k =>
      E.ql (Pr.Cc j k) * E.lit (hPow k)))

/-- Packed `Cc j k` times the adjugate monomial. -/
def numZ (j k : ℕ) : List ℤ :=
  evZ Pr.P Pr.LB 1 1
    (monE (fun i => E.ql (Pr.adj i)) (Pr.v j k) Pr.N * E.ql (Pr.Cc j k))

/-- Packed norm monomial. -/
def denZ (j k : ℕ) : ℤ := monC (fun i => evalListInt (Bq Pr.LB) (Pr.nrm i)) (Pr.v j k) Pr.N

/-- The stripped coefficient: `Cc j k = (∏ S_i ^ v j k i) · Ac j k`. -/
def Ac (j k : ℕ) : List (List ℤ) :=
  (Pr.numZ j k).map fun z => bdZ Pr.LB (Pr.lenA j k) (z / Pr.denZ j k)

def chkB (j k : ℕ) : Bool :=
  chk Pr.P Pr.LB Pr.DB Pr.HB
    (E.ql (Pr.Cc j k) -
      monE (fun i => E.ql (Pr.S i)) (Pr.v j k) Pr.N * E.ql (Pr.Ac j k))

/-- The reductions of the stripped coefficients at the roots are the recorded lists. -/
def redOK (j : ℕ) : Bool :=
  allC (fun t => allC (fun k =>
    decide (redP Pr.p (Pr.roots.getD t 0) (Pr.Ac j k) = Pr.abar j t k)) (Pr.dh j + 1))
    Pr.roots.length

/-- All heavy checks for `G_j`. -/
def heavy (j : ℕ) : Bool :=
  Pr.chkA j && allC (fun k => Pr.chkB j k) (Pr.dh j + 1) && Pr.redOK j

/-- The weight tables of the pair `(G_3, G_j)`. -/
def W (j : ℕ) : WT := ⟨Pr.dh 3, Pr.dh j, Pr.N, Pr.v 3, Pr.v j, Pr.r j, Pr.cn j⟩

/-- The weighted Sylvester determinant of `(G_3, G_j)` in `ℤ[α][q]`. -/
noncomputable def det (j : ℕ) : ℤ[X][X] :=
  (wmat (Pr.W j) (fun k => biP (Pr.Ac 3 k)) (fun k => biP (Pr.Ac j k)) (fun i => biP (Pr.S i))).det

/-! ### Vanishing -/

section Vanish
variable {K : Type*} [Field K] (x q h w : K)
  (hx : x ^ Pr.P.length + lev x (Pr.P.map (Int.cast : ℤ → K)) = 0)
include hx

lemma split3 {m : ℕ} (hm : m ≤ 3) (hS : Pr.chkS m = true)
    (hF : litVal x q h w (Pr.F m) = 0) :
    evK x q h w (Pr.fS m 2) * w ^ 2 + evK x q h w (Pr.fS m 1) * w + evK x q h w (Pr.fS m 0) = 0 := by
  have h1 := chk_sound hS x q h w hx
  simp only [wn, hm, ite_true, evK_sub, evK_lit, evK_sum, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, litVal_wPart,
    List.sum_cons, List.sum_nil, hF] at h1
  simp only [fS, evK_lit]
  linear_combination -h1

lemma split5 {m : ℕ} (hm : ¬ m ≤ 3) (hS : Pr.chkS m = true)
    (hF : litVal x q h w (Pr.F m) = 0) :
    evK x q h w (Pr.fS m 0) + evK x q h w (Pr.fS m 1) * w + evK x q h w (Pr.fS m 2) * w ^ 2 +
      evK x q h w (Pr.fS m 3) * w ^ 3 + evK x q h w (Pr.fS m 4) * w ^ 4 = 0 := by
  have h1 := chk_sound hS x q h w hx
  simp only [wn, hm, ite_false, evK_sub, evK_lit, evK_sum, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, litVal_wPart,
    List.sum_cons, List.sum_nil, hF] at h1
  simp only [fS, evK_lit]
  linear_combination -h1

lemma resE_eq_zero (j : ℕ) (hj : j = 3 ∨ 3 < j) (hS2 : Pr.chkS 2 = true)
    (hSj : Pr.chkS j = true)
    (hF2 : litVal x q h w (Pr.F 2) = 0) (hFj : litVal x q h w (Pr.F j) = 0) :
    evK x q h w (Pr.resE j) = 0 := by
  have h2 := Pr.split3 x q h w hx (by norm_num) hS2 hF2
  have e2 : evK x q h w (E.int 2) = 2 := by simp
  rcases hj with rfl | hj
  · have h3 := Pr.split3 x q h w hx le_rfl hSj hFj
    have : evK x q h w (Pr.resE 3) = resG2 (evK x q h w (E.int 2)) (evK x q h w (Pr.fS 2 2))
        (evK x q h w (Pr.fS 2 1)) (evK x q h w (Pr.fS 2 0)) (evK x q h w (Pr.fS 3 0))
        (evK x q h w (Pr.fS 3 1)) (evK x q h w (Pr.fS 3 2)) := by
      simp only [resE, ite_true]; rfl
    rw [this, e2]
    exact resG2_eq_zero _ _ _ _ _ _ w h2 (by linear_combination h3)
  · have h5 := Pr.split5 x q h w hx (by omega) hSj hFj
    have : evK x q h w (Pr.resE j) = resG4 (evK x q h w (E.int 2)) (evK x q h w (Pr.fS 2 2))
        (evK x q h w (Pr.fS 2 1)) (evK x q h w (Pr.fS 2 0)) (evK x q h w (Pr.fS j 0))
        (evK x q h w (Pr.fS j 1)) (evK x q h w (Pr.fS j 2)) (evK x q h w (Pr.fS j 3))
        (evK x q h w (Pr.fS j 4)) := by
      simp only [resE, show ¬ j = 3 by omega, ite_false]; rfl
    rw [this, e2]
    exact resG4_eq_zero _ _ _ _ _ _ _ _ w h2 h5

lemma sumA (j : ℕ) (hj : j = 3 ∨ 3 < j) (hS2 : Pr.chkS 2 = true) (hSj : Pr.chkS j = true)
    (hA : Pr.chkA j = true)
    (hF2 : litVal x q h w (Pr.F 2) = 0) (hFj : litVal x q h w (Pr.F j) = 0) :
    lev h ((List.range (Pr.dh j + 1)).map fun k => qval x q (Pr.Cc j k)) = 0 := by
  have h1 := chk_sound hA x q h w hx
  rw [evK_sub, Pr.resE_eq_zero x q h w hx j hj hS2 hSj hF2 hFj, evK_sum, List.map_map] at h1
  have h2 := sum_range_eq_lev h (fun k => qval x q (Pr.Cc j k)) (Pr.dh j + 1)
  have h3 : (evK x q h w ∘ fun k => E.ql (Pr.Cc j k) * E.lit (hPow k)) =
      fun k => qval x q (Pr.Cc j k) * h ^ k := by
    funext k; simp
  rw [h3] at h1
  rw [← h2]
  linear_combination -h1

lemma coefB (j k : ℕ) (hB : Pr.chkB j k = true) :
    qval x q (Pr.Cc j k) =
      monC (fun i => qval x q (Pr.S i)) (Pr.v j k) Pr.N *
        qval x q (Pr.Ac j k) := by
  have h1 := chk_sound hB x q 0 0 hx
  simp only [evK_sub, evK_mul, evK_ql, evK_monE] at h1
  linear_combination h1

/-- **Vanishing of the weighted Sylvester determinant** at a point where `F_2, F_3, F_j` vanish
and no boundary factor does. -/
theorem det_eval_eq_zero (j : ℕ) (hj : 3 < j) (hmn : Pr.dh 3 ≠ 0 ∨ Pr.dh j ≠ 0)
    (hS2 : Pr.chkS 2 = true) (hS3 : Pr.chkS 3 = true) (hSj : Pr.chkS j = true)
    (hH3 : Pr.heavy 3 = true) (hHj : Pr.heavy j = true) (hW : (Pr.W j).ok = true)
    (hF2 : litVal x q h w (Pr.F 2) = 0) (hF3 : litVal x q h w (Pr.F 3) = 0)
    (hFj : litVal x q h w (Pr.F j) = 0)
    (hs : ∀ i < Pr.N, qval x q (Pr.S i) ≠ 0) :
    (Pr.det j).eval₂ (eval₂RingHom (Int.castRingHom K) x) q = 0 := by
  simp only [heavy, Bool.and_eq_true] at hH3 hHj
  obtain ⟨⟨hA3, hB3⟩, -⟩ := hH3
  obtain ⟨⟨hAj, hBj⟩, -⟩ := hHj
  have hbi : ∀ comps, eval₂RingHom (eval₂RingHom (Int.castRingHom K) x) q (biP comps) =
      qval x q comps := by
    intro comps; rw [coe_eval₂RingHom, eval₂_biP]
  show eval₂RingHom (eval₂RingHom (Int.castRingHom K) x) q (Pr.det j) = 0
  rw [det, map_det_wmat]
  simp only [hbi]
  refine wmat_det_eq_zero (Pr.W j) hW hmn _ _ _ hs
    ((List.range (Pr.dh 3 + 1)).map fun k => qval x q (Pr.Cc 3 k))
    ((List.range (Pr.dh j + 1)).map fun k => qval x q (Pr.Cc j k))
    (by simp [W]) (by simp [W]) ?_ ?_ h
    (Pr.sumA x q h w hx 3 (Or.inl rfl) hS2 hS3 hA3 hF2 hF3)
    (Pr.sumA x q h w hx j (Or.inr hj) hS2 hSj hAj hF2 hFj)
  · intro k hk
    have hk' : k < Pr.dh 3 + 1 := Nat.lt_succ_of_le hk
    rw [getD_map_range _ _ _ _ hk']
    exact Pr.coefB x q hx 3 k (allC_spec hB3 k hk')
  · intro k hk
    have hk' : k < Pr.dh j + 1 := Nat.lt_succ_of_le hk
    rw [getD_map_range _ _ _ _ hk']
    exact Pr.coefB x q hx j k (allC_spec hBj k hk')

end Vanish

/-! ### Degree -/

/-- Degree checks for the pair `(G_3, G_j)`. -/
def degChk (j Nb : ℕ) : Bool :=
  allC (fun i => (Pr.S i).all fun l => decide (l.length ≤ Pr.dS i + 1)) Pr.N &&
    (Pr.W j).degOK (fun k => Pr.lenA 3 k - 1) (fun k => Pr.lenA j k - 1) Pr.dS (Pr.rho j)
      (Pr.gam j) &&
    decide (sumC (Pr.rho j) (Pr.dh 3 + Pr.dh j) + sumC (Pr.gam j) (Pr.dh 3 + Pr.dh j) ≤ (Nb : ℤ))

lemma natDegree_biP_Ac (j k : ℕ) : (biP (Pr.Ac j k)).natDegree ≤ Pr.lenA j k - 1 := by
  refine natDegree_biP_le _ _ fun l hl => ?_
  simp only [Ac, List.mem_map] at hl
  obtain ⟨z, -, rfl⟩ := hl
  rw [length_bdZ]
  omega

theorem natDegree_det_le (j Nb : ℕ) (hc : Pr.degChk j Nb = true) : (Pr.det j).natDegree ≤ Nb := by
  simp only [degChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  refine natDegree_wmat_det_le (Pr.W j) _ _ _ _ _ Pr.dS (Pr.rho j) (Pr.gam j) Nb
    (fun k _ => Pr.natDegree_biP_Ac 3 k) (fun k _ => Pr.natDegree_biP_Ac j k) (fun i hi => ?_) h2 h3
  refine natDegree_biP_le _ _ fun l hl => ?_
  have := List.all_eq_true.mp (allC_spec h1 i hi) l hl
  simpa using this

/-! ### Reduction at the roots -/

/-- Reduced boundary factors at the root `t`. -/
def sbar (t i : ℕ) : List ℤ := redP Pr.p (Pr.roots.getD t 0) (Pr.S i)

/-- Entry certificates of the reduced matrix at the root `t`. -/
def modChk (j t : ℕ) (B : ℤ) : Bool :=
  modOK (Pr.W j) B (Pr.abar 3 t) (Pr.abar j t) (Pr.sbar t)

/-- The reduced matrix of digit lists at the root `t`. -/
def modMat (j t : ℕ) (B : ℤ) : List (List (List ℤ)) :=
  modD (Pr.W j) Pr.p B (Pr.abar 3 t) (Pr.abar j t) (Pr.sbar t)

theorem det_map_eq (j t : ℕ) (ht : t < Pr.roots.length) (B : ℤ) (hH3 : Pr.heavy 3 = true)
    (hHj : Pr.heavy j = true) (hm : Pr.modChk j t B = true) :
    (Pr.det j).map (eval₂RingHom (Int.castRingHom (ZMod Pr.p))
        ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p)) =
      ((polyMat (Pr.dh 3 + Pr.dh j) (Pr.modMat j t B)).det).map (Int.castRingHom (ZMod Pr.p)) := by
  simp only [heavy, Bool.and_eq_true] at hH3 hHj
  have hr3 := hH3.2
  have hrj := hHj.2
  have key := map_det_wmat_mod (Pr.W j) Pr.p B (Pr.abar 3 t) (Pr.abar j t) (Pr.sbar t)
    (mapRingHom (eval₂RingHom (Int.castRingHom (ZMod Pr.p)) ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p)))
    (fun k => biP (Pr.Ac 3 k)) (fun k => biP (Pr.Ac j k)) (fun i => biP (Pr.S i))
    (fun k hk => by
      rw [coe_mapRingHom, map_biP_redP,
        of_decide_eq_true (allC_spec (allC_spec hr3 t ht) k (Nat.lt_succ_of_le hk))])
    (fun k hk => by
      rw [coe_mapRingHom, map_biP_redP,
        of_decide_eq_true (allC_spec (allC_spec hrj t ht) k (Nat.lt_succ_of_le hk))])
    (fun i _ => by rw [coe_mapRingHom, map_biP_redP]; rfl) hm
  exact key

end Prof

/-! ### Packed determinant check and assembly -/

/-- All hypotheses of `det_map_eq_of_checks`, with the determinant value computed once. -/
def detOK (n p : ℕ) (D : List (List (List ℤ))) (B Mb : ℤ) (Ld : ℕ) (e : List ℤ) : Bool :=
  match bareiss n 1 (D.map fun r => r.map (evalListInt B)) with
  | none => false
  | some V =>
    decide (D.length = n) &&
    (D.all fun r => r.all fun c => c.all fun x => decide (0 ≤ x)) &&
    decide (∏ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      evalListInt 1 ((D.getD b []).getD a []) ≤ Mb) &&
    decide (evalListInt B (balDigits B Ld V) = V) &&
    ((balDigits B Ld V).all fun c => decide (|c| ≤ Mb)) &&
    decide (2 * (Mb + Mb) < B) &&
    digitsModEq p (balDigits B Ld V) e

theorem detOK_sound {n p : ℕ} {D : List (List (List ℤ))} {B Mb : ℤ} {Ld : ℕ} {e : List ℤ}
    (h : detOK n p D B Mb Ld e = true) :
    ((polyMat n D).det).map (Int.castRingHom (ZMod p)) =
      (listToPolyInt e).map (Int.castRingHom (ZMod p)) := by
  unfold detOK at h
  cases hb : bareiss n 1 (D.map fun r => r.map (evalListInt B)) with
  | none => rw [hb] at h; exact absurd h (by simp)
  | some V =>
    rw [hb] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact det_map_eq_of_checks p D B Mb V Ld e h1 h2 h3 hb h4 h5 h6 h7

lemma listToPolyInt_map_mul (c : ℤ) : ∀ l : List ℤ,
    listToPolyInt (l.map (c * ·)) = C c * listToPolyInt l
  | [] => by simp [listToPolyInt]
  | a :: as => by
    simp only [List.map_cons, listToPolyInt, listToPolyInt_map_mul c as, C_mul]
    ring

namespace Prof
variable (Pr : Prof)

/-- **Reduction of the scaled determinant** at the root `t`: if the packed determinant of the
reduced matrix is `lam · cop` modulo `p` and `c(ρ) · lam = 1`, then `C c · det` reduces to `cop`. -/
theorem map_scaled_det (j t : ℕ) (ht : t < Pr.roots.length) (B B2 Mb : ℤ) (Ld : ℕ)
    (cop : List ℤ) (lam : ℤ) (c : ℤ[X]) (ρ : ZMod Pr.p)
    (hρ : ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p) = ρ)
    (hH3 : Pr.heavy 3 = true) (hHj : Pr.heavy j = true) (hm : Pr.modChk j t B = true)
    (hdet : detOK (Pr.dh 3 + Pr.dh j) Pr.p (Pr.modMat j t B) B2 Mb Ld (cop.map (lam * ·)) = true)
    (hu : c.eval₂ (Int.castRingHom (ZMod Pr.p)) ρ * (lam : ZMod Pr.p) = 1) :
    (C c * Pr.det j).map (eval₂RingHom (Int.castRingHom (ZMod Pr.p)) ρ) =
      (listToPolyInt cop).map (Int.castRingHom (ZMod Pr.p)) := by
  subst hρ
  rw [Polynomial.map_mul, Polynomial.map_C, Pr.det_map_eq j t ht B hH3 hHj hm, detOK_sound hdet,
    listToPolyInt_map_mul, Polynomial.map_mul, Polynomial.map_C, ← mul_assoc, ← C_mul,
    coe_eval₂RingHom, eq_intCast, hu, C_1, one_mul]

/-- The scaled determinant vanishes where the determinant does. -/
theorem eval₂_scaled_det {K : Type*} [CommRing K] (j : ℕ) (c : ℤ[X]) (x q : K)
    (h : (Pr.det j).eval₂ (eval₂RingHom (Int.castRingHom K) x) q = 0) :
    (C c * Pr.det j).eval₂ (eval₂RingHom (Int.castRingHom K) x) q = 0 := by
  rw [eval₂_mul, h, mul_zero]

theorem natDegree_scaled_det_le (j Nb : ℕ) (c : ℤ[X]) (hc : Pr.degChk j Nb = true) :
    (C c * Pr.det j).natDegree ≤ Nb :=
  (natDegree_C_mul_le _ _).trans (Pr.natDegree_det_le j Nb hc)

end Prof

end Elim
end Saari.EqualMass
