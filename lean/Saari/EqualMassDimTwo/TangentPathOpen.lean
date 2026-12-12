import Saari.EqualMassDimTwo.TangentPath
import Saari.EqualMassDimTwo.TangentAdjacent
import Saari.EqualMassDimTwo.TangentTruePair

/-!
# Equal-Mass (`no_dim_two`): the two open terminal cases of a path (`0 sorry`)

`saari_equal_mass.tex` Section 4.14, at the level of leading coefficients in a flow box
`P : FlowCoeff C F` (`d = ∂_ξ`). This file excludes the two terminal cases left open in
`Saari.EqualMassDimTwo.TangentPath`:

* `PathAdjacentCrit.false` (Section `sec:d2-tangent-path`: `13, 12` maximal, `j = ℓ`). With
  `u = G'/G = 3B'/(2B) - R'/(2R)`, `R = k A`, the identity `G''' = (u'' + 3 u u' + u³) G` and
  `G² R = B³` give the polynomial identity `c⁶ W² = 64 λ² c² s² k⁷ A⁷` with
  `W = 8 p³ k³ A³ (u'' + 3 u u' + u³)`. At the root of `k`: `W = -15 s³ p³ A³`, so `A` vanishes
  there, `A = e k`; then `W = e³ s³ k³ W₂`, `W₂ = -48 p³` at the root of `k`: contradiction.
  (No square-class comparison is needed and `λ ≠ 0` is not used.)
* `PathEndsLog.false` (Section `sec:d2-tangent-path`: both ends maximal, `j = 0`), purely algebraically:
  `R' = c₁ + c₂/β` (`c₂ ≠ 0`); an algebraic element with derivative in the `d`-closed field
  `C(ξ) + C(ξ) β` lies in it (`mem_of_isAlgebraic_of_d_mem`); so `R = u + v β` and
  `2 B v' + B' v = 2 c₂` with `v ∈ C(ξ)`, which has no rational solution
  (`no_rational_solution`: pole analysis over the algebraic closure, then degrees).
* `path_pattern_excluded_open`: `path_pattern_excluded` without `hadj`, `hlog`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

section PathOpen

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-! ## The adjacent critical case (Section `sec:d2-tangent-path`) -/

/-- `8 p³ k³ A³ (u'' + 3 u u' + u³)` for `u = 3s/(2p) - s/(2k) - a/(2A)`. -/
def pathW8 {R : Type*} [CommRing R] (s a p k A : R) : R :=
  8 * (3 * s ^ 3 * k ^ 3 * A ^ 3 - s ^ 3 * p ^ 3 * A ^ 3 - a ^ 3 * p ^ 3 * k ^ 3) +
    6 * (3 * s * k * A - s * p * A - a * p * k) *
      (-3 * s ^ 2 * k ^ 2 * A ^ 2 + s ^ 2 * p ^ 2 * A ^ 2 + a ^ 2 * p ^ 2 * k ^ 2) +
    (3 * s * k * A - s * p * A - a * p * k) ^ 3

/-- `pathW8 s (e s) p k (e k) = e³ s³ k³ pathW2 p k`. -/
def pathW2 {R : Type*} [CommRing R] (p k : R) : R :=
  -3 * k ^ 3 - 18 * k ^ 2 * p + 72 * k * p ^ 2 - 48 * p ^ 3

lemma pathW8_prop {R : Type*} [CommRing R] (s e p k : R) :
    pathW8 s (e * s) p k (e * k) = e ^ 3 * s ^ 3 * k ^ 3 * pathW2 p k := by
  unfold pathW8 pathW2; ring

omit [CharZero C] in
private lemma log_deriv_G' (D : Derivation C F F) [CharZero F] {G B R : F} (hB : B ≠ 0)
    (hR : R ≠ 0) (hGR : G ^ 2 * R = B ^ 3) :
    D G = (3 / 2 * (D B / B) - 1 / 2 * (D R / R)) * G := by
  have hG : G ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 3 hB (by rw [← hGR]; ring)
  have h := congrArg D hGR
  rw [D.leibniz, D.leibniz_pow, D.leibniz_pow, smul_eq_mul, smul_eq_mul] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_eq_mul] at h
  have key : 2 * G * R * B * (D G - (3 / 2 * (D B / B) - 1 / 2 * (D R / R)) * G) = 0 := by
    field_simp
    linear_combination B * h - 3 * D B * hGR
  have hne : 2 * G * R * B ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hG) hR) hB
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)

omit [CharZero C] in
private lemma third_of_log' (D : Derivation C F F) {G u : F} (h : D G = u * G) :
    D (D (D G)) = (D (D u) + 3 * u * D u + u ^ 3) * G := by
  have h2 : D (D G) = (D u + u ^ 2) * G := by
    rw [h, D.leibniz, smul_eq_mul, smul_eq_mul, h]; ring
  rw [h2, D.leibniz, smul_eq_mul, smul_eq_mul, h, map_add, D.leibniz_pow, smul_eq_mul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

omit [CharZero C] in
/-- The cleared third-derivative identity of the adjacent critical case. -/
theorem path_crit_identity (D : Derivation C F F) [CharZero F] {p k A G B β s a c lam : F}
    (hs : D p = s) (hks : D k = s) (ha : D A = a) (ds : D s = 0) (da : D a = 0) (dc : D c = 0)
    (hp : p ≠ 0) (hk : k ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0)
    (hB : B = c * p) (hβ : β ^ 2 = B) (hGR : G ^ 2 * (k * A) = B ^ 3)
    (hthird : D (D (D G)) = lam * β⁻¹ ^ 3 * D B) :
    c ^ 6 * pathW8 s a p k A ^ 2 = 64 * lam ^ 2 * c ^ 2 * s ^ 2 * k ^ 7 * A ^ 7 := by
  have L : ∀ x y : F, D (x * y) = x * D y + y * D x := fun x y => by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  have I : ∀ x : F, D x⁻¹ = -(x⁻¹ * x⁻¹) * D x := fun x => by
    rw [D.leibniz_inv, smul_eq_mul]; ring
  have h12 : D (1 / 2 : F) = 0 := by
    have : (1 / 2 : F) = algebraMap C F (1 / 2) := by rw [map_div₀, map_one, map_ofNat]
    rw [this]; exact D.map_algebraMap _
  have h32 : D (3 / 2 : F) = 0 := by
    have : (3 / 2 : F) = algebraMap C F (3 / 2) := by rw [map_div₀, map_ofNat, map_ofNat]
    rw [this]; exact D.map_algebraMap _
  have d3 : D (3 : F) = 0 := d_ofNat D 3
  have hB0 : B ≠ 0 := by rw [hB]; exact mul_ne_zero hc hp
  have hβ0 : β ≠ 0 := by rintro rfl; exact hB0 (by rw [← hβ]; ring)
  have hR0 : k * A ≠ 0 := mul_ne_zero hk hA
  have hdB : D B = c * s := by rw [hB, L, hs, dc]; ring
  have h1 := log_deriv_G' D hB0 hR0 hGR
  set u : F := 3 / 2 * (s * p⁻¹) - 1 / 2 * (s * k⁻¹) - 1 / 2 * (a * A⁻¹) with hu
  have hGu : D G = u * G := by
    rw [h1, hdB, L, hks, ha, hB, hu]
    congr 1
    field_simp
    ring
  have du : D u = -(3 / 2) * (s * s * (p⁻¹ * p⁻¹)) + 1 / 2 * (s * s * (k⁻¹ * k⁻¹)) +
      1 / 2 * (a * a * (A⁻¹ * A⁻¹)) := by
    rw [hu]
    simp only [map_sub, L, I, hs, hks, ha, ds, da, h12, h32]
    ring
  have ddu : D (D u) = 3 * (s ^ 3 * p⁻¹ ^ 3) - s ^ 3 * k⁻¹ ^ 3 - a ^ 3 * A⁻¹ ^ 3 := by
    rw [du]
    simp only [map_add, map_neg, L, I, hs, hks, ha, ds, da, h12, h32]
    ring
  have h3 := third_of_log' D hGu
  set Q : F := D (D u) + 3 * u * D u + u ^ 3 with hQ
  have hW : 8 * p ^ 3 * k ^ 3 * A ^ 3 * Q = pathW8 s a p k A := by
    rw [hQ, ddu, du, hu]
    unfold pathW8
    field_simp
    ring
  have hQG : Q * G = lam * β⁻¹ ^ 3 * (c * s) := by rw [← h3, hthird, hdB]
  have hinv : β ^ 6 * (β⁻¹ ^ 3) ^ 2 = 1 := by
    rw [← pow_mul, ← mul_pow, mul_inv_cancel₀ hβ0, one_pow]
  have e1 : (Q * G) ^ 2 = (lam * β⁻¹ ^ 3 * (c * s)) ^ 2 := by rw [hQG]
  have f1 : Q ^ 2 * G ^ 2 * β ^ 6 = lam ^ 2 * c ^ 2 * s ^ 2 := by
    linear_combination β ^ 6 * e1 + lam ^ 2 * c ^ 2 * s ^ 2 * hinv
  have hβ6 : β ^ 6 = (c * p) ^ 3 := by rw [← hB, ← hβ]; ring
  rw [hβ6] at f1
  rw [hB] at hGR
  have f2 : Q ^ 2 * (c * p) ^ 6 = lam ^ 2 * c ^ 2 * s ^ 2 * (k * A) := by
    linear_combination (k * A) * f1 - Q ^ 2 * (c * p) ^ 3 * hGR
  rw [← hW]
  linear_combination 64 * k ^ 6 * A ^ 6 * f2

/-- **Section `sec:d2-tangent-path`** (`13, 12` maximal, `j = ℓ`): the adjacent critical case is impossible. -/
theorem PathAdjacentCrit.false {P : FlowCoeff C F} (H : PathAdjacentCrit P) : False := by
  have := FlowCoeff.charZero P
  obtain ⟨p, k, B, β, A, G, c, b, lam, hc, hb, -, hp1, hp2, hk, hB, hβ, hA, hGR, h3⟩ := H
  obtain ⟨s, x, y, hs, hxy, hpq, hkq⟩ := P.exists_frame hb hp1 hp2 hk
  obtain ⟨a1, a0, hAq⟩ := P.affine_of_dd_eq_zero hA
  have hcF : algebraMap C F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hsF : algebraMap C F s ≠ 0 := (_root_.map_ne_zero _).mpr hs
  have hdp : P.d p = algebraMap C F s := by
    rw [hpq, P.d_aeval]; simp
  have hdk : P.d k = algebraMap C F s := by rw [hk, map_add, P.d_algebraMap, add_zero, hdp]
  have hdA : P.d A = algebraMap C F a1 := by
    rw [hAq, P.d_aeval]; simp
  have hp0 : p ≠ 0 := by rintro rfl; exact hp1 (map_zero _)
  have hk0 : k ≠ 0 := by rintro rfl; rw [map_zero] at hdk; exact hsF hdk.symm
  have hB0 : B ≠ 0 := by rw [hB]; exact mul_ne_zero hcF hp0
  have hA0 : A ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 3 hB0 (by rw [← hGR]; ring)
  have hid := path_crit_identity P.d hdp hdk hdA (P.d_algebraMap s) (P.d_algebraMap a1)
    (P.d_algebraMap c) hp0 hk0 hA0 hcF hB hβ hGR h3
  -- to polynomials
  obtain ⟨pq, hpy, hpq⟩ : ∃ pq : C[X], pq.eval y ≠ 0 ∧ p = aeval P.ξ pq :=
    ⟨_, by
      simp only [eval_mul, eval_sub, eval_C, eval_X]
      exact mul_ne_zero hs (sub_ne_zero.mpr (Ne.symm hxy)), hpq⟩
  have hkq' := hkq
  obtain ⟨kq, hky, hkq⟩ : ∃ kq : C[X], kq.eval y = 0 ∧ k = aeval P.ξ kq := ⟨_, by simp, hkq⟩
  have hAq' := hAq
  obtain ⟨Aq, hAy, hAq⟩ : ∃ Aq : C[X], Aq.eval y = a1 * y + a0 ∧ A = aeval P.ξ Aq :=
    ⟨_, by simp, hAq⟩
  have hpoly : Polynomial.C c ^ 6 *
      pathW8 (Polynomial.C s) (Polynomial.C a1) pq kq Aq ^ 2 =
      Polynomial.C (64 * lam ^ 2 * c ^ 2 * s ^ 2) * kq ^ 7 * Aq ^ 7 := by
    apply P.aeval_xi_injective
    unfold pathW8 at hid ⊢
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, aeval_C, ← hpq, ← hkq,
      ← hAq]
    linear_combination hid
  have hev := congrArg (eval y) hpoly
  unfold pathW8 at hev
  simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_neg, eval_ofNat, eval_C, hky] at hev
  have hAy0 : Aq.eval y = 0 := by
    have h0 : c ^ 6 * (15 * s ^ 3 * pq.eval y ^ 3 * Aq.eval y ^ 3) ^ 2 = 0 := by
      linear_combination hev
    have h15 : (15 : C) ≠ 0 := by norm_num
    by_contra hne
    exact mul_ne_zero (pow_ne_zero 6 hc) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero
      (mul_ne_zero h15 (pow_ne_zero 3 hs)) (pow_ne_zero 3 hpy)) (pow_ne_zero 3 hne))) h0
  rw [hAy] at hAy0
  -- `A = e k`
  have hAk : A = algebraMap C F (a1 / s) * k := by
    rw [hAq', hkq']
    simp only [map_mul, map_add, map_sub, aeval_C, aeval_X, map_div₀]
    have : algebraMap C F a0 = -(algebraMap C F a1 * algebraMap C F y) := by
      rw [← map_mul, ← map_neg]; congr 1; linear_combination hAy0
    rw [this]; field_simp; ring
  have ha1 : a1 ≠ 0 := by
    rintro rfl
    apply hA0
    rw [hAk]; simp
  have heF : algebraMap C F (a1 / s) ≠ 0 := (_root_.map_ne_zero _).mpr (div_ne_zero ha1 hs)
  have hae : algebraMap C F a1 = algebraMap C F (a1 / s) * algebraMap C F s := by
    rw [← map_mul]; congr 1; field_simp
  rw [hAk, hae, pathW8_prop] at hid
  have hid2 : algebraMap C F c ^ 6 * (algebraMap C F (a1 / s)) ^ 6 * algebraMap C F s ^ 6 *
      pathW2 p k ^ 2 = 64 * algebraMap C F lam ^ 2 * algebraMap C F c ^ 2 * algebraMap C F s ^ 2 *
        algebraMap C F (a1 / s) ^ 7 * k ^ 8 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hk0)
    linear_combination hid
  have hpoly2 : Polynomial.C (c ^ 6 * (a1 / s) ^ 6 * s ^ 6) * pathW2 pq kq ^ 2 =
      Polynomial.C (64 * lam ^ 2 * c ^ 2 * s ^ 2 * (a1 / s) ^ 7) * kq ^ 8 := by
    apply P.aeval_xi_injective
    unfold pathW2 at hid2 ⊢
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, aeval_C, ← hpq, ← hkq]
    linear_combination hid2
  have hev2 := congrArg (eval y) hpoly2
  unfold pathW2 at hev2
  simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_neg, eval_ofNat, eval_C, hky] at hev2
  have h0 : c ^ 6 * (a1 / s) ^ 6 * s ^ 6 * (48 * pq.eval y ^ 3) ^ 2 = 0 := by
    linear_combination hev2
  have h48 : (48 : C) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hc)
    (pow_ne_zero 6 (div_ne_zero ha1 hs))) (pow_ne_zero 6 hs))
    (pow_ne_zero 2 (mul_ne_zero h48 (pow_ne_zero 3 hpy))) h0

/-! ## Both ends maximal, `j = 0` (Section `sec:d2-tangent-path`) -/

omit [CharZero C] in
/-- **Algebraic integrals are rational** (characteristic zero). If `K` is a `D`-closed
intermediate field containing the constants of `D`, `R` is algebraic over `K` and `D R ∈ K`, then
`R ∈ K`. (Differentiate the minimal polynomial: the next-to-leading coefficient `a` satisfies
`D (a + n R) = 0`.) -/
theorem mem_of_isAlgebraic_of_d_mem (D : Derivation C F F) [CharZero F]
    (K : IntermediateField C F) (hcl : ∀ x ∈ K, D x ∈ K) (hconst : ∀ x : F, D x = 0 → x ∈ K)
    {R : F} (halg : IsAlgebraic K R) (hR : D R ∈ K) : R ∈ K := by
  classical
  have hint : IsIntegral K R := halg.isIntegral
  obtain ⟨m, hm⟩ : ∃ m : K[X], m = minpoly K R := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m.natDegree = n := ⟨_, rfl⟩
  have hnpos : 0 < n := by rw [← hn, hm]; exact minpoly.natDegree_pos hint
  have hcn : m.coeff n = 1 := by rw [← hn, hm]; exact (minpoly.monic hint).coeff_natDegree
  let g : ℕ → F := fun i => (m.coeff i : F)
  let cf : ℕ → F := fun i => D (g i) + ((i : F) + 1) * g (i + 1) * D R
  have hcf : ∀ i, cf i ∈ K := fun i =>
    K.add_mem (hcl _ (m.coeff i).2)
      (K.mul_mem (K.mul_mem (K.add_mem (natCast_mem K i) K.one_mem) (m.coeff (i + 1)).2) hR)
  let q : K[X] := ∑ i ∈ Finset.range n, Polynomial.monomial i (⟨cf i, hcf i⟩ : K)
  have hqc : ∀ j, q.coeff j = if j < n then (⟨cf j, hcf j⟩ : K) else 0 := by
    intro j
    simp only [q, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  have hsum : ∑ i ∈ Finset.range (n + 1), g i * R ^ i = 0 := by
    have h0 : aeval R m = 0 := by rw [hm]; exact minpoly.aeval K R
    rw [aeval_eq_sum_range, hn] at h0
    simp only [Algebra.smul_def] at h0
    exact h0
  have hterm : ∀ i, D (g i * R ^ i) = R ^ i * D (g i) + g i * ((i : F) * R ^ (i - 1) * D R) := by
    intro i
    rw [D.leibniz, D.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  have hgn : D (g n) = 0 := by
    have : g n = 1 := by simp only [g, hcn]; rfl
    rw [this]; exact D.map_one_eq_zero
  have key : D (∑ i ∈ Finset.range (n + 1), g i * R ^ i) = ∑ i ∈ Finset.range n, cf i * R ^ i := by
    rw [map_sum]
    simp only [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ,
      Finset.sum_range_succ' (fun i => g i * ((i : F) * R ^ (i - 1) * D R))]
    simp only [hgn, mul_zero, add_zero, Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [cf]
    ring
  have hq0 : aeval R q = 0 := by
    have e : aeval R q = ∑ i ∈ Finset.range n, cf i * R ^ i := by
      simp only [q, map_sum, aeval_monomial]
      rfl
    rw [e, ← key, hsum, map_zero]
  have hqz : q = 0 := by
    by_contra hq
    have hle := minpoly.degree_le_of_ne_zero K R hq hq0
    have hlt : q.degree < n :=
      (degree_lt_iff_coeff_zero q n).mpr (fun j hj => by rw [hqc]; simp only [not_lt.mpr hj, ite_false])
    have hmd : (minpoly K R).degree = n := by
      rw [← hm, degree_eq_natDegree (by rw [hm]; exact minpoly.ne_zero hint), hn]
    rw [hmd] at hle
    exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)
  have hc := hqc (n - 1)
  rw [hqz, coeff_zero] at hc
  simp only [show n - 1 < n by omega, ite_true] at hc
  have hcf0 : cf (n - 1) = 0 := (congrArg Subtype.val hc).symm
  have hn1 : n - 1 + 1 = n := by omega
  have hcast : ((n - 1 : ℕ) : F) + 1 = (n : F) := by rw [← Nat.cast_add_one, hn1]
  have hg1 : g (n - 1 + 1) = 1 := by
    rw [hn1]; simp only [g, hcn]; rfl
  simp only [cf] at hcf0
  rw [hcast, hg1, mul_one] at hcf0
  have hd : D (g (n - 1) + (n : F) * R) = 0 := by
    have hDn : D (n : F) = 0 := by
      rw [← map_natCast (algebraMap C F) n]; exact D.map_algebraMap _
    rw [map_add, D.leibniz, hDn, smul_zero, add_zero, smul_eq_mul]
    exact hcf0
  have hmem := hconst _ hd
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : R = ((g (n - 1) + (n : F) * R) - g (n - 1)) * (n : F)⁻¹ := by field_simp; ring
  rw [this]
  exact K.mul_mem (K.sub_mem hmem (m.coeff (n - 1)).2) (K.inv_mem (natCast_mem K n))

omit [CharZero C] in
/-- The field `K + K β` for `β² ∈ K`. -/
def sqrtExt (K : IntermediateField C F) (β : F) (hβ : β ^ 2 ∈ K) : IntermediateField C F where
  carrier := {z | ∃ u ∈ K, ∃ v ∈ K, z = u + v * β}
  mul_mem' := by
    rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    exact ⟨u * u' + v * v' * β ^ 2, K.add_mem (K.mul_mem hu hu') (K.mul_mem (K.mul_mem hv hv') hβ),
      u * v' + v * u', K.add_mem (K.mul_mem hu hv') (K.mul_mem hv hu'), by ring⟩
  one_mem' := ⟨1, K.one_mem, 0, K.zero_mem, by ring⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    exact ⟨u + u', K.add_mem hu hu', v + v', K.add_mem hv hv', by ring⟩
  zero_mem' := ⟨0, K.zero_mem, 0, K.zero_mem, by ring⟩
  algebraMap_mem' := fun r => ⟨algebraMap C F r, K.algebraMap_mem r, 0, K.zero_mem, by ring⟩
  inv_mem' := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    by_cases hv0 : v = 0
    · exact ⟨u⁻¹, K.inv_mem hu, 0, K.zero_mem, by rw [hv0]; ring⟩
    by_cases h : u ^ 2 - v ^ 2 * β ^ 2 = 0
    · have hβK : β ∈ K := by
        have h2 : (β - u / v) * (β + u / v) = 0 := by
          field_simp
          linear_combination -h
        rcases mul_eq_zero.mp h2 with h3 | h3
        · have : β = u / v := by linear_combination h3
          rw [this]; exact K.div_mem hu hv
        · have : β = -(u / v) := by linear_combination h3
          rw [this]; exact K.neg_mem (K.div_mem hu hv)
      exact ⟨(u + v * β)⁻¹, K.inv_mem (K.add_mem hu (K.mul_mem hv hβK)), 0, K.zero_mem, by ring⟩
    · refine ⟨u / (u ^ 2 - v ^ 2 * β ^ 2), K.div_mem hu
          (K.sub_mem (K.pow_mem hu 2) (K.mul_mem (K.pow_mem hv 2) hβ)),
        -v / (u ^ 2 - v ^ 2 * β ^ 2), K.div_mem (K.neg_mem hv)
          (K.sub_mem (K.pow_mem hu 2) (K.mul_mem (K.pow_mem hv 2) hβ)), ?_⟩
      apply inv_eq_of_mul_eq_one_right
      field_simp
      ring

omit [CharZero C] in
/-- Coprime representation of an element of `C(ξ)`. -/
lemma exists_coprime_rep (P : FlowCoeff C F) {v : F}
    (hv : v ∈ IntermediateField.adjoin C {P.ξ}) :
    ∃ N D : C[X], IsCoprime N D ∧ aeval P.ξ D ≠ 0 ∧ v = aeval P.ξ N / aeval P.ξ D := by
  classical
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff C v).mp hv
  by_cases hs : aeval P.ξ s = 0
  · exact ⟨0, 1, isCoprime_zero_left.mpr isUnit_one, by simp, by rw [hrs, hs]; simp⟩
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    obtain ⟨g, N, D, a, b, hN, hD, hab⟩ : ∃ g N D a b : C[X], r = g * N ∧ s = g * D ∧
        g = r * a + s * b := by
      obtain ⟨N, hN⟩ := EuclideanDomain.gcd_dvd_left r s
      obtain ⟨D, hD⟩ := EuclideanDomain.gcd_dvd_right r s
      exact ⟨_, N, D, _, _, hN, hD, EuclideanDomain.gcd_eq_gcd_ab r s⟩
    have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hD; exact hs0 hD
    have hgF : aeval P.ξ g ≠ 0 := by intro h; apply hs; rw [hD, map_mul, h, zero_mul]
    refine ⟨N, D, ⟨a, b, ?_⟩, ?_, ?_⟩
    · apply mul_left_cancel₀ hg0
      linear_combination -hab - a * hN - b * hD
    · intro h; apply hs; rw [hD, map_mul, h, mul_zero]
    · rw [hrs, hN, hD, map_mul, map_mul, mul_div_mul_left _ _ hgF]

/-- A quadratic with two distinct roots is squarefree of degree two. -/
lemma quad_facts {K : Type*} [Field K] {κ a b : K} (hκ : κ ≠ 0) (hab : a ≠ b) :
    (∀ r, (Polynomial.C κ * (X - Polynomial.C a) * (X - Polynomial.C b)).eval r = 0 →
      (derivative (Polynomial.C κ * (X - Polynomial.C a) * (X - Polynomial.C b))).eval r ≠ 0) ∧
    (Polynomial.C κ * (X - Polynomial.C a) * (X - Polynomial.C b)).natDegree = 2 := by
  constructor
  · intro r hr h0
    have hd : derivative (Polynomial.C κ * (X - Polynomial.C a) * (X - Polynomial.C b)) =
        Polynomial.C κ * ((X - Polynomial.C b) + (X - Polynomial.C a)) := by
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C]
      ring
    rw [hd] at h0
    simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C] at hr h0
    have h1 : (r - a) * (r - b) = 0 := by
      apply mul_left_cancel₀ hκ; linear_combination hr
    have h2 : (r - b) + (r - a) = 0 := by
      apply mul_left_cancel₀ hκ; linear_combination h0
    have h3 : (r - a) ^ 2 = 0 := by linear_combination (r - a) * h2 - h1
    have h4 : r - a = 0 := by simpa using h3
    exact hab (by linear_combination h2 - 2 * h4)
  · rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hκ) (X_sub_C_ne_zero a)) (X_sub_C_ne_zero b),
      natDegree_C_mul hκ, natDegree_X_sub_C, natDegree_X_sub_C]

/-- **No rational solution** of `2 B v' + B' v = e` (`e ≠ 0`) for a squarefree quadratic `B`,
over an algebraically closed field of characteristic zero; `v = N / D` in lowest terms. -/
theorem no_rational_solution {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {B N D : K[X]}
    {e : K} (he : e ≠ 0) (hcop : IsCoprime N D) (hD : D ≠ 0)
    (hBsf : ∀ r, B.eval r = 0 → (derivative B).eval r ≠ 0) (hB2 : B.natDegree = 2)
    (h : Polynomial.C 2 * B * (derivative N * D - N * derivative D) + derivative B * N * D =
      Polynomial.C e * D ^ 2) : False := by
  have hroot : ∀ r, ¬ D.IsRoot r := by
    intro r hr
    have hNr : N.eval r ≠ 0 := by
      obtain ⟨a, b, hab⟩ := hcop
      intro h0
      have := congrArg (eval r) hab
      simp [h0, hr.eq_zero] at this
    have hpos : 0 < D.rootMultiplicity r := (rootMultiplicity_pos hD).mpr hr
    obtain ⟨m, hm⟩ : ∃ m, D.rootMultiplicity r = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    obtain ⟨T, hT⟩ : ∃ T : K[X], T = X - Polynomial.C r := ⟨_, rfl⟩
    obtain ⟨E, hE, hDE⟩ : ∃ E : K[X], E.eval r ≠ 0 ∧ D = T ^ (m + 1) * E := by
      refine ⟨D /ₘ (X - Polynomial.C r) ^ D.rootMultiplicity r,
        eval_divByMonic_pow_rootMultiplicity_ne_zero r hD, ?_⟩
      rw [hT, ← hm]; exact (pow_mul_divByMonic_rootMultiplicity_eq D r).symm
    have hT0 : T.eval r = 0 := by simp [hT]
    have hTn : T ≠ 0 := by rw [hT]; exact X_sub_C_ne_zero r
    have hdT : derivative T = 1 := by simp [hT]
    have hdD : derivative D = Polynomial.C ((m : K) + 1) * T ^ m * E +
        T ^ (m + 1) * derivative E := by
      rw [hDE, derivative_mul, derivative_pow, hdT]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
      ring
    have hm1 : ((m : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
    have h1 : Polynomial.C 2 * B * derivative N * T * E -
        Polynomial.C 2 * Polynomial.C ((m : K) + 1) * B * N * E -
        Polynomial.C 2 * B * N * T * derivative E + derivative B * N * T * E =
        Polynomial.C e * T ^ (m + 2) * E ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero m hTn)
      rw [hdD, hDE] at h
      linear_combination h
    have hBr : B.eval r = 0 := by
      have h2 := congrArg (eval r) h1
      simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, hT0] at h2
      rw [zero_pow (by omega)] at h2
      have h3 : 2 * ((m : K) + 1) * (N.eval r * E.eval r) * B.eval r = 0 := by
        linear_combination -h2
      exact (mul_eq_zero.mp h3).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero hm1) (mul_ne_zero hNr hE))
    obtain ⟨B₁, hB₁⟩ : T ∣ B := by rw [hT]; exact dvd_iff_isRoot.mpr hBr
    have hdB : derivative B = B₁ + T * derivative B₁ := by
      rw [hB₁, derivative_mul, hdT]; ring
    have h4 : Polynomial.C 2 * B₁ * derivative N * T * E -
        Polynomial.C 2 * Polynomial.C ((m : K) + 1) * B₁ * N * E -
        Polynomial.C 2 * B₁ * N * T * derivative E + (B₁ + T * derivative B₁) * N * E =
        Polynomial.C e * T ^ (m + 1) * E ^ 2 := by
      apply mul_left_cancel₀ hTn
      rw [hdB, hB₁] at h1
      linear_combination h1
    have h5 := congrArg (eval r) h4
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, hT0] at h5
    rw [zero_pow (by omega)] at h5
    have h6 : (2 * (m : K) + 1) * (N.eval r * E.eval r) * B₁.eval r = 0 := by
      linear_combination -h5
    have h21 : (2 * (m : K) + 1) ≠ 0 := by
      have : ((2 * m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa using this
    have hB₁r : B₁.eval r = 0 :=
      (mul_eq_zero.mp h6).resolve_left (mul_ne_zero h21 (mul_ne_zero hNr hE))
    apply hBsf r hBr
    rw [hdB]
    simp only [eval_add, eval_mul, hT0, hB₁r, zero_mul, add_zero]
  have hdeg : D.degree = 0 := by
    by_contra hne
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root D hne
    exact hroot r hr
  obtain ⟨d0, hd0⟩ : ∃ d0, D = Polynomial.C d0 := ⟨_, eq_C_of_degree_eq_zero hdeg⟩
  have hd0n : d0 ≠ 0 := by rintro rfl; exact hD (by rw [hd0, C_0])
  rw [hd0, derivative_C] at h
  have h1 : Polynomial.C 2 * (B * derivative N) + derivative B * N = Polynomial.C (e * d0) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hd0n)
    rw [C_mul]
    linear_combination h
  have hN : N ≠ 0 := by
    rintro rfl
    simp only [derivative_zero, mul_zero, add_zero] at h1
    exact mul_ne_zero he hd0n (C_eq_zero.mp h1.symm)
  obtain ⟨m, hm⟩ : ∃ m, N.natDegree = m := ⟨_, rfl⟩
  have hB0 : B ≠ 0 := by rintro rfl; simp at hB2
  have hb2 : B.coeff 2 ≠ 0 := by rw [← hB2]; exact leadingCoeff_ne_zero.mpr hB0
  have hnm : N.coeff m ≠ 0 := by rw [← hm]; exact leadingCoeff_ne_zero.mpr hN
  have hdB1 : (derivative B).natDegree ≤ 1 := (natDegree_derivative_le B).trans (by rw [hB2])
  have c2 : (derivative B * N).coeff (1 + m) = (B.coeff 2 * 2) * N.coeff m := by
    rw [coeff_mul_add_eq_of_natDegree_le hdB1 hm.le, coeff_derivative]; norm_num
  have c1 : (B * derivative N).coeff (1 + m) = B.coeff 2 * (N.coeff m * m) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [derivative_of_natDegree_zero (hm.trans h0), h0]; simp
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hdN : (derivative N).natDegree ≤ m' := (natDegree_derivative_le N).trans (by omega)
      rw [show 1 + (m' + 1) = 2 + m' by ring, coeff_mul_add_eq_of_natDegree_le hB2.le hdN,
        coeff_derivative]
      push_cast; ring
  have hc := congrArg (fun q => q.coeff (1 + m)) h1
  simp only [coeff_add, coeff_C_mul, c1, c2, coeff_C] at hc
  simp only [show ¬(1 + m = 0) by omega, ite_false] at hc
  have h0 : 2 * B.coeff 2 * N.coeff m * ((m : K) + 1) = 0 := by linear_combination hc
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb2) hnm) (Nat.cast_add_one_ne_zero m) h0

/-- **Section `sec:d2-tangent-path`** (both ends maximal, `j = 0`): an algebraic `R` cannot have
`R'' = μ (p + k) B^{-3/2}`, `μ ≠ 0`, `B = c p k` (logarithmic residue of `dξ/√B`). -/
theorem PathEndsLog.false {P : FlowCoeff C F} (H : PathEndsLog P) : False := by
  have := FlowCoeff.charZero P
  obtain ⟨p, k, B, β, R, c, b, mu, hc, hb, hmu, hp1, hp2, hk, hB, hβ, hRdd, halg⟩ := H
  obtain ⟨s, x, y, hs, hxy, hpq, hkq⟩ := P.exists_frame hb hp1 hp2 hk
  have L : ∀ x y : F, P.d (x * y) = x * P.d y + y * P.d x := fun x y => by
    rw [P.d.leibniz, smul_eq_mul, smul_eq_mul]
  have hcF : algebraMap C F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hsF : algebraMap C F s ≠ 0 := (_root_.map_ne_zero _).mpr hs
  have hpe : p = algebraMap C F s * (P.ξ - algebraMap C F x) := by rw [hpq]; simp
  have hke : k = algebraMap C F s * (P.ξ - algebraMap C F y) := by rw [hkq]; simp
  obtain ⟨Bq, hBq⟩ : ∃ Bq : C[X], Bq = Polynomial.C (c * s ^ 2) * (X - Polynomial.C x) *
      (X - Polynomial.C y) := ⟨_, rfl⟩
  have hκ : c * s ^ 2 ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 hs)
  have hBe : B = algebraMap C F (c * s ^ 2) * (P.ξ - algebraMap C F x) *
      (P.ξ - algebraMap C F y) := by
    rw [hB, hpe, hke, map_mul, map_pow]; ring
  have hBa : B = aeval P.ξ Bq := by
    rw [hBe, hBq]; simp only [map_mul, map_sub, aeval_C, aeval_X]
  have hcl0 := adjoin_xi_d_mem P
  obtain ⟨K0, hK0⟩ : ∃ K0 : IntermediateField C F, K0 = IntermediateField.adjoin C {P.ξ} :=
    ⟨_, rfl⟩
  rw [← hK0] at hcl0
  have hBm : B ∈ K0 := by rw [hBa, hK0]; exact aeval_mem_adjoin_xi P _
  have hdp : P.d p = algebraMap C F s := by rw [hpq, P.d_aeval]; simp
  have hdk : P.d k = algebraMap C F s := by rw [hk, map_add, P.d_algebraMap, add_zero, hdp]
  have hp0 : p ≠ 0 := by rintro rfl; exact hp1 (map_zero _)
  have hk0 : k ≠ 0 := by rintro rfl; rw [map_zero] at hdk; exact hsF hdk.symm
  have hB0 : B ≠ 0 := by rw [hB]; exact mul_ne_zero (mul_ne_zero hcF hp0) hk0
  have hβ0 : β ≠ 0 := by rintro rfl; exact hB0 (by rw [← hβ]; ring)
  have hdB : P.d B = algebraMap C F c * algebraMap C F s * (p + k) := by
    rw [hB, L, L, P.d_algebraMap, hdp, hdk]; ring
  have h2β : 2 * β * P.d β = P.d B := by
    have h := congrArg P.d hβ
    rw [pow_two, L] at h
    linear_combination h
  have hdβ : P.d β = P.d B / (2 * B) * β := by
    rw [← h2β, ← hβ]; field_simp
  have hi : β⁻¹ = β / B := by rw [← hβ]; field_simp
  have hi3 : β⁻¹ ^ 3 = β⁻¹ / B := by rw [← hβ]; field_simp
  have hdβi : P.d β⁻¹ = -(P.d B / (2 * B)) * β⁻¹ := by
    rw [P.d.leibniz_inv, smul_eq_mul, hdβ]; field_simp
  -- first integral: `R' = c₁ + c₂ β⁻¹`
  obtain ⟨c2, hc2d⟩ : ∃ c2 : C, c2 = -2 * mu / (c * s) := ⟨_, rfl⟩
  have hc2 : c2 ≠ 0 := by
    rw [hc2d]; exact div_ne_zero (mul_ne_zero (by norm_num) hmu) (mul_ne_zero hc hs)
  have hc2F : algebraMap C F c2 * (algebraMap C F c * algebraMap C F s) =
      -2 * algebraMap C F mu := by
    rw [← map_mul, ← map_mul, hc2d, ← map_ofNat (algebraMap C F) 2, ← map_neg, ← map_mul]
    congr 1; field_simp
  have hz : P.d (P.d R - algebraMap C F c2 * β⁻¹) = 0 := by
    rw [map_sub, L, P.d_algebraMap, hRdd, hdβi, hdB, hi3]
    field_simp
    linear_combination (p + k) * hc2F
  obtain ⟨c1, hc1⟩ := P.const _ hz
  have hdR : P.d R = algebraMap C F c1 + algebraMap C F c2 * β⁻¹ := by rw [hc1]; ring
  -- the field `K₁ = C(ξ) + C(ξ) β`
  have hβK : β ^ 2 ∈ K0 := by rw [hβ]; exact hBm
  obtain ⟨K1, hK1⟩ : ∃ K1 : IntermediateField C F, K1 = sqrtExt K0 β hβK := ⟨_, rfl⟩
  have hK1m : ∀ z : F, z ∈ K1 ↔ ∃ u ∈ K0, ∃ v ∈ K0, z = u + v * β := by
    intro z; rw [hK1]; rfl
  have hK01 : ∀ z ∈ K0, z ∈ K1 := fun z hz => (hK1m z).mpr ⟨z, hz, 0, K0.zero_mem, by ring⟩
  have h2B : P.d B / (2 * B) ∈ K0 :=
    K0.div_mem (hcl0 B hBm) (K0.mul_mem (ofNat_mem K0 2) hBm)
  have hcl : ∀ z ∈ K1, P.d z ∈ K1 := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := (hK1m z).mp hz
    refine (hK1m _).mpr ⟨P.d u, hcl0 u hu, P.d v + v * (P.d B / (2 * B)),
      K0.add_mem (hcl0 v hv) (K0.mul_mem hv h2B), ?_⟩
    rw [map_add, L, hdβ]; ring
  have hconst : ∀ z : F, P.d z = 0 → z ∈ K1 := fun z hz => by
    obtain ⟨a, rfl⟩ := P.const z hz
    exact K1.algebraMap_mem a
  have hpK1 : p ∈ K1 := hK01 p (by rw [hpq, hK0]; exact aeval_mem_adjoin_xi P _)
  have hle : IntermediateField.adjoin C {p} ≤ K1 := IntermediateField.adjoin_simple_le_iff.mpr hpK1
  have halg1 : IsAlgebraic K1 R :=
    IsAlgebraic.tower_top_of_subalgebra_le (A := (IntermediateField.adjoin C {p}).toSubalgebra)
      (B := K1.toSubalgebra) hle halg
  have hβK1 : β ∈ K1 := (hK1m β).mpr ⟨0, K0.zero_mem, 1, K0.one_mem, by ring⟩
  have hdRK : P.d R ∈ K1 := by
    rw [hdR]
    exact K1.add_mem (K1.algebraMap_mem _) (K1.mul_mem (K1.algebraMap_mem _) (K1.inv_mem hβK1))
  have hRK1 := mem_of_isAlgebraic_of_d_mem P.d K1 hcl hconst halg1 hdRK
  obtain ⟨u, hu, v, hv, hRuv⟩ := (hK1m R).mp hRK1
  -- comparison of the coefficients of `1, β`
  obtain ⟨δ, hδ⟩ : ∃ δ : F, δ = P.d v + v * (P.d B / (2 * B)) - algebraMap C F c2 / B := ⟨_, rfl⟩
  have hδm : δ ∈ K0 := by
    rw [hδ]
    exact K0.sub_mem (K0.add_mem (hcl0 v hv) (K0.mul_mem hv h2B))
      (K0.div_mem (K0.algebraMap_mem _) hBm)
  have hrel : (P.d u - algebraMap C F c1) + δ * β = 0 := by
    have h1 : P.d R = P.d u + (P.d v + v * (P.d B / (2 * B))) * β := by
      rw [hRuv, map_add, L, hdβ]; ring
    rw [hdR, hi] at h1
    rw [hδ]; linear_combination -h1
  have hδ0 : δ = 0 := by
    by_contra hne
    have hβm : β ∈ K0 := by
      have : β = -(P.d u - algebraMap C F c1) / δ := by field_simp; linear_combination hrel
      rw [this]
      exact K0.div_mem (K0.neg_mem (K0.sub_mem (hcl0 u hu) (K0.algebraMap_mem _))) hδm
    rw [hK0] at hβm
    exact not_sq_two_roots P hxy hκ hβm (hβ.trans hBe)
  have hode : 2 * B * P.d v + P.d B * v = 2 * algebraMap C F c2 := by
    have h1 : 2 * B * δ = 0 := by rw [hδ0, mul_zero]
    have h2 : 2 * B * δ = 2 * B * P.d v + P.d B * v - 2 * algebraMap C F c2 := by
      rw [hδ]; field_simp
    rw [h2] at h1
    linear_combination h1
  -- `v = N / D` in lowest terms and the polynomial identity
  rw [hK0] at hv
  obtain ⟨N, D, hcop, hD0, hvND⟩ := exists_coprime_rep P hv
  have hDn : D ≠ 0 := by rintro rfl; simp at hD0
  have hdv : P.d v = (aeval P.ξ (derivative N) * aeval P.ξ D -
      aeval P.ξ N * aeval P.ξ (derivative D)) / aeval P.ξ D ^ 2 := by
    rw [hvND, div_eq_mul_inv, L, P.d.leibniz_inv, smul_eq_mul, P.d_aeval, P.d_aeval]
    field_simp
    ring
  have hpoly : Polynomial.C 2 * Bq * (derivative N * D - N * derivative D) +
      derivative Bq * N * D = Polynomial.C (2 * c2) * D ^ 2 := by
    apply P.aeval_xi_injective
    simp only [map_mul, map_add, map_sub, map_pow, aeval_C, map_ofNat]
    rw [← P.d_aeval Bq, ← hBa]
    rw [hdv, hvND] at hode
    field_simp at hode
    linear_combination hode
  -- pass to the algebraic closure
  have hf : Function.Injective (algebraMap C (AlgebraicClosure C)) :=
    (algebraMap C (AlgebraicClosure C)).injective
  have h' := congrArg (Polynomial.map (algebraMap C (AlgebraicClosure C))) hpoly
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_C, ← derivative_map] at h'
  have e2 : Polynomial.C (algebraMap C (AlgebraicClosure C) 2) = Polynomial.C 2 := by
    rw [map_ofNat]
  rw [e2] at h'
  have hcop' : IsCoprime (N.map (algebraMap C (AlgebraicClosure C)))
      (D.map (algebraMap C (AlgebraicClosure C))) :=
    hcop.map (Polynomial.mapRingHom (algebraMap C (AlgebraicClosure C)))
  have hBmap : Bq.map (algebraMap C (AlgebraicClosure C)) =
      Polynomial.C (algebraMap C (AlgebraicClosure C) (c * s ^ 2)) *
        (X - Polynomial.C (algebraMap C (AlgebraicClosure C) x)) *
        (X - Polynomial.C (algebraMap C (AlgebraicClosure C) y)) := by
    rw [hBq]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X]
  obtain ⟨q1, q2⟩ := quad_facts (K := AlgebraicClosure C)
    ((_root_.map_ne_zero (algebraMap C (AlgebraicClosure C))).mpr hκ) (hf.ne hxy)
  rw [← hBmap] at q1 q2
  exact no_rational_solution
    ((_root_.map_ne_zero (algebraMap C (AlgebraicClosure C))).mpr
      (mul_ne_zero two_ne_zero hc2))
    hcop'
    ((Polynomial.map_ne_zero_iff hf).mpr hDn) q1 q2 h'

/-- **Sections 4.14-4.15** with the two open terminal cases of Section 4.14 discharged: only
the series-level reduction `hred` and the critical system `hcrit` (Section 4.15) remain. -/
theorem path_pattern_excluded_open (P : FlowCoeff C F) (mP mM : Fin 6 → Bool)
    (hred : PatternD mP mM →
      PathCase P ∨ PathAdjacentCrit P ∨ PathEndsLog P ∨ PathCritical P)
    (hcrit : PathCritical P → False) : PatternD mP mM → False :=
  path_pattern_excluded P mP mM hred PathAdjacentCrit.false PathEndsLog.false hcrit

end PathOpen

end DimTwoTangent
end Saari.EqualMass
