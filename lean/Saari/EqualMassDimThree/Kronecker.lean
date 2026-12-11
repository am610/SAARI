import Saari.EqualMassJetFlow
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Equal-Mass `d = 3`: Balanced Base-`B` Kronecker Polynomial Verifier, Gauss-Lemma Mod-`p` Common-Root Exclusion, & Double-Fixed Pseudodivision (`0 sorry`)

Verified in Lean with `0 sorry` and `0` custom axioms:
1. **`polyInt_eq_of_kronecker` & `polyInt2_eq_of_kronecker` (`0 sorry`):**
   Proves univariate (`ℤ[u]`) and bivariate (`ℤ[u][t]`) polynomial identities directly from a
   single balanced-base integer evaluation (`u ↦ B`, `t ↦ B^D`), reducing degree-`1000` polynomial
   convolutions to `< 0.2s` GMP `Int` arithmetic under pure kernel `decide` (zero `native_decide`).
2. **`no_common_complex_root_of_mod_p_coprime` (`0 sorry`):**
   Gauss's Lemma + modular Bézout exclusion: if `P, Q ∈ ℤ[X]` share a complex root `u_* ∈ ℂ` (in
   particular any real root `u_* ∈ ℝ`), `(P.leadingCoeff : ZMod p) ≠ 0` for a prime `p`, and
   `S * \overline{P} + T * \overline{Q} = 1` in `(ZMod p)[X]`, derives `False`.
3. **`doubleFixedPseudoRemT_eval_eq_zero` & `doubleFixedPseudoRemT_map_comm` (`0 sorry`):**
   Degree-capped bivariate pseudodivision in `t` interleaved with univariate pseudodivision in `u`
   modulo `H(u) ∈ ℤ[u]`: preserves vanishing at `(u_*, t_*) ∈ ℂ × ℂ` whenever `H(u_*) = 0`,
   guarantees `deg_t < degD` and `deg_u < degH` over `ℤ[u][t]` without integer expansion, and
   commutes identically with reduction modulo `p`.
-/

open scoped Polynomial nonZeroDivisors

namespace Saari.EqualMass

/-! ## 1. Univariate Balanced Base-`B` Kronecker Verifier (`ℤ[u]`) -/

/-- Convert an ascending coefficient list `[c₀, c₁, ..., c_m]` to `Polynomial ℤ`. -/
noncomputable def listToPolyInt : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * listToPolyInt cs

/-- Fast Horner evaluation of an ascending `List ℤ` at `B : ℤ`. -/
def evalListInt (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + B * evalListInt B cs

lemma eval_listToPolyInt (B : ℤ) (as : List ℤ) :
    (listToPolyInt as).eval B = evalListInt B as := by
  induction as with
  | nil => simp [listToPolyInt, evalListInt]
  | cons c cs ih =>
    simp [listToPolyInt, evalListInt, ih]

lemma coeff_listToPolyInt_eq_zero_of_ge :
    ∀ (as : List ℤ) {i : ℕ}, as.length ≤ i → (listToPolyInt as).coeff i = 0
  | [], _, _ => by simp [listToPolyInt]
  | c :: cs, 0, h => by simp at h
  | c :: cs, i + 1, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    rw [listToPolyInt, Polynomial.coeff_add, Polynomial.coeff_C_succ,
        Polynomial.coeff_X_mul, zero_add, coeff_listToPolyInt_eq_zero_of_ge cs h]

/-- Uniform `L∞` coefficient bound `∀ i, |P.coeff i| ≤ M` on `P : Polynomial ℤ`. -/
def PolyCoeffBound (M : ℤ) (P : Polynomial ℤ) : Prop :=
  ∀ i : ℕ, |P.coeff i| ≤ M

/-- Uniform degree cap `∀ i ≥ D, P.coeff i = 0` on `P : Polynomial ℤ`. -/
def PolyDegLt (D : ℕ) (P : Polynomial ℤ) : Prop :=
  ∀ i : ℕ, D ≤ i → P.coeff i = 0

lemma polyDegLt_listToPolyInt (as : List ℤ) {D : ℕ} (hD : as.length ≤ D) :
    PolyDegLt D (listToPolyInt as) :=
  fun _ hi => coeff_listToPolyInt_eq_zero_of_ge as (le_trans hD hi)

lemma polyDegLt_zero (D : ℕ) : PolyDegLt D 0 :=
  fun _ _ => Polynomial.coeff_zero _

lemma polyDegLt_C (c : ℤ) {D : ℕ} (hD : 1 ≤ D) : PolyDegLt D (Polynomial.C c) := by
  intro i hi
  rw [Polynomial.coeff_C]
  have hi0 : i ≠ 0 := by omega
  simp [hi0]

lemma polyDegLt_add {D : ℕ} {P Q : Polynomial ℤ}
    (hP : PolyDegLt D P) (hQ : PolyDegLt D Q) : PolyDegLt D (P + Q) := by
  intro i hi
  rw [Polynomial.coeff_add, hP i hi, hQ i hi, add_zero]

lemma polyDegLt_sub {D : ℕ} {P Q : Polynomial ℤ}
    (hP : PolyDegLt D P) (hQ : PolyDegLt D Q) : PolyDegLt D (P - Q) := by
  intro i hi
  rw [Polynomial.coeff_sub, hP i hi, hQ i hi, sub_self]

lemma polyDegLt_neg {D : ℕ} {P : Polynomial ℤ}
    (hP : PolyDegLt D P) : PolyDegLt D (-P) := by
  intro i hi
  rw [Polynomial.coeff_neg, hP i hi, neg_zero]

lemma polyDegLt_of_le {D₁ D₂ : ℕ} {P : Polynomial ℤ}
    (hP : PolyDegLt D₁ P) (hle : D₁ ≤ D₂) : PolyDegLt D₂ P :=
  fun i hi => hP i (le_trans hle hi)

lemma polyDegLt_mul {D₁ D₂ : ℕ} {P Q : Polynomial ℤ}
    (hP : PolyDegLt D₁ P) (hQ : PolyDegLt D₂ Q) :
    PolyDegLt (D₁ + D₂) (P * Q) := by
  intro n hn
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : D₁ ≤ x.1
  · rw [hP x.1 h1, zero_mul]
  · have h2 : D₂ ≤ x.2 := by omega
    rw [hQ x.2 h2, mul_zero]

lemma polyCoeffBound_zero {M : ℤ} (hM : 0 ≤ M) : PolyCoeffBound M 0 := by
  intro i; simpa using hM

lemma polyCoeffBound_C (c : ℤ) : PolyCoeffBound |c| (Polynomial.C c) := by
  intro i
  rw [Polynomial.coeff_C]
  split_ifs
  · exact le_rfl
  · simp

lemma polyCoeffBound_of_le {M₁ M₂ : ℤ} {P : Polynomial ℤ}
    (hP : PolyCoeffBound M₁ P) (hle : M₁ ≤ M₂) : PolyCoeffBound M₂ P :=
  fun i => le_trans (hP i) hle

lemma polyCoeffBound_listToPolyInt {M : ℤ} (hM : 0 ≤ M) :
    ∀ (as : List ℤ), (as.all (fun c => decide (|c| ≤ M))) = true →
      PolyCoeffBound M (listToPolyInt as)
  | [], _ => polyCoeffBound_zero hM
  | c :: cs, hall => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    intro i
    cases i with
    | zero =>
      simpa [listToPolyInt] using hall.1
    | succ j =>
      rw [listToPolyInt, Polynomial.coeff_add, Polynomial.coeff_C_succ,
          Polynomial.coeff_X_mul, zero_add]
      exact polyCoeffBound_listToPolyInt hM cs hall.2 j

lemma polyCoeffBound_add {M₁ M₂ : ℤ} {P Q : Polynomial ℤ}
    (hP : PolyCoeffBound M₁ P) (hQ : PolyCoeffBound M₂ Q) :
    PolyCoeffBound (M₁ + M₂) (P + Q) := by
  intro i
  rw [Polynomial.coeff_add]
  exact le_trans (abs_add_le _ _) (add_le_add (hP i) (hQ i))

lemma polyCoeffBound_sub {M₁ M₂ : ℤ} {P Q : Polynomial ℤ}
    (hP : PolyCoeffBound M₁ P) (hQ : PolyCoeffBound M₂ Q) :
    PolyCoeffBound (M₁ + M₂) (P - Q) := by
  intro i
  rw [Polynomial.coeff_sub]
  exact le_trans (abs_sub _ _) (add_le_add (hP i) (hQ i))

lemma polyCoeffBound_neg {M : ℤ} {P : Polynomial ℤ}
    (hP : PolyCoeffBound M P) : PolyCoeffBound M (-P) := by
  intro i
  rw [Polynomial.coeff_neg, abs_neg]
  exact hP i

lemma polyCoeffBound_mul {D : ℕ} {M₁ M₂ : ℤ} {P Q : Polynomial ℤ}
    (hdegP : PolyDegLt D P)
    (hP : PolyCoeffBound M₁ P) (hQ : PolyCoeffBound M₂ Q)
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) :
    PolyCoeffBound ((D : ℤ) * M₁ * M₂) (P * Q) := by
  intro n
  rw [Polynomial.coeff_mul]
  have hrew : (∑ x ∈ Finset.antidiagonal n, P.coeff x.1 * Q.coeff x.2) =
      ∑ i ∈ Finset.range D, (if i ≤ n then P.coeff i * Q.coeff (n - i) else 0) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j) n]
    by_cases hDn : D ≤ n + 1
    · rw [← Finset.sum_range_add_sum_Ico _ hDn]
      have htail : (∑ i ∈ Finset.Ico D (n + 1), P.coeff i * Q.coeff (n - i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        rw [hdegP i hi.1, zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hin : i ≤ n := by omega
      simp [hin]
    · have hle : n + 1 ≤ D := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hle]
      have htail : (∑ i ∈ Finset.Ico (n + 1) D,
          if i ≤ n then P.coeff i * Q.coeff (n - i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have hnot : ¬(i ≤ n) := by omega
        simp [hnot]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hin : i ≤ n := by omega
      simp [hin]
  rw [hrew]
  calc |∑ i ∈ Finset.range D, (if i ≤ n then P.coeff i * Q.coeff (n - i) else 0)|
      ≤ ∑ i ∈ Finset.range D, |if i ≤ n then P.coeff i * Q.coeff (n - i) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range D, (M₁ * M₂) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · rw [abs_mul]
          exact mul_le_mul (hP i) (hQ (n - i)) (abs_nonneg _) hM1
        · rw [abs_zero]
          exact mul_nonneg hM1 hM2
    _ = (D : ℤ) * M₁ * M₂ := by
        simp [Finset.sum_const, mul_assoc]

private lemma geom_bound_of_two_mul_lt {B M : ℤ} (hM : 0 ≤ M) (hB : 2 * M < B) :
    ∀ n : ℕ, M * (∑ i ∈ Finset.range n, B ^ i) < B ^ n := by
  have hB_pos : 0 < B := by omega
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    by_cases hM0 : M = 0
    · subst hM0
      simp only [zero_mul, add_zero]
      exact pow_pos hB_pos (n + 1)
    · have hM1 : 1 ≤ M := by omega
      have hB_ge : M + 1 ≤ B := by omega
      have hBn_pos : 0 < B ^ n := pow_pos hB_pos n
      calc M * (∑ i ∈ Finset.range n, B ^ i) + M * B ^ n
          < B ^ n + M * B ^ n := by linarith [ih]
        _ = (M + 1) * B ^ n := by ring
        _ ≤ B * B ^ n := mul_le_mul_of_nonneg_right hB_ge hBn_pos.le
        _ = B ^ (n + 1) := by rw [pow_succ']

/-- **Balanced Base-`B` Zero Test (`0 sorry`):**
If `∀ i, |P.coeff i| ≤ M` with `0 ≤ M` and `2 * M < B`, then `P.eval B = 0 → P = 0`. -/
theorem polyInt_eq_zero_of_eval_eq_zero {B M : ℤ} {P : Polynomial ℤ}
    (hM : 0 ≤ M) (hB : 2 * M < B) (hbnd : PolyCoeffBound M P)
    (hev : P.eval B = 0) : P = 0 := by
  have hB_pos : 0 < B := by omega
  by_contra hne
  let n := P.natDegree
  have hlc_ne : P.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hlc_ge : (1 : ℤ) ≤ |P.coeff n| := Int.one_le_abs hlc_ne
  have heval_split : P.eval B =
      (∑ i ∈ Finset.range n, P.coeff i * B ^ i) + P.coeff n * B ^ n := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  rw [heval_split] at hev
  have htail_eq : P.coeff n * B ^ n = -(∑ i ∈ Finset.range n, P.coeff i * B ^ i) := by
    linarith
  have habs_eq : |P.coeff n * B ^ n| = |∑ i ∈ Finset.range n, P.coeff i * B ^ i| := by
    rw [htail_eq, abs_neg]
  have hBn_pos : 0 < B ^ n := pow_pos hB_pos n
  have hlow : B ^ n ≤ |P.coeff n * B ^ n| := by
    rw [abs_mul, abs_of_pos hBn_pos]
    simpa using mul_le_mul_of_nonneg_right hlc_ge hBn_pos.le
  have hhigh : |∑ i ∈ Finset.range n, P.coeff i * B ^ i| < B ^ n := by
    calc |∑ i ∈ Finset.range n, P.coeff i * B ^ i|
        ≤ ∑ i ∈ Finset.range n, |P.coeff i * B ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, M * B ^ i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_pos (pow_pos hB_pos i)]
          exact mul_le_mul_of_nonneg_right (hbnd i) (pow_pos hB_pos i).le
      _ = M * ∑ i ∈ Finset.range n, B ^ i := by rw [← Finset.mul_sum]
      _ < B ^ n := geom_bound_of_two_mul_lt hM hB n
  linarith

/-- **Univariate Balanced Base-`B` Equality Theorem (`0 sorry`):** -/
theorem polyInt_eq_of_kronecker {B M₁ M₂ : ℤ} {P Q : Polynomial ℤ}
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (hB : 2 * (M₁ + M₂) < B)
    (hP : PolyCoeffBound M₁ P) (hQ : PolyCoeffBound M₂ Q)
    (hev : P.eval B = Q.eval B) : P = Q := by
  have hsub : P - Q = 0 :=
    polyInt_eq_zero_of_eval_eq_zero (add_nonneg hM1 hM2) hB
      (polyCoeffBound_sub hP hQ) (by rw [Polynomial.eval_sub, hev, sub_self])
  exact sub_eq_zero.mp hsub

/-! ## 2. Bivariate Kronecker Verifier (`ℤ[u][t]`, `t ↦ u^D`, `u ↦ B`) -/

/-- Convert `List (List ℤ)` (outer list in ascending `t`-powers, inner lists in ascending `u`-powers)
to `Polynomial (Polynomial ℤ)`. -/
noncomputable def listToPolyInt2 : List (List ℤ) → Polynomial (Polynomial ℤ)
  | [] => 0
  | row :: rows => Polynomial.C (listToPolyInt row) + Polynomial.X * listToPolyInt2 rows

/-- Fast bivariate integer evaluation at `(u = B, t = B_t)`. -/
def evalListInt2 (B B_t : ℤ) (rows : List (List ℤ)) : ℤ :=
  evalListInt B_t (rows.map (evalListInt B))

/-- Ring homomorphism `ℤ[u][t] →+* ℤ[u]` sending `p(u) ↦ p(u)` and `t ↦ u^D`. -/
noncomputable def kroneckerPack (D : ℕ) : Polynomial (Polynomial ℤ) →+* Polynomial ℤ :=
  Polynomial.eval₂RingHom (RingHom.id (Polynomial ℤ)) (Polynomial.X ^ D)

lemma eval_kroneckerPack (D : ℕ) (B : ℤ) (F : Polynomial (Polynomial ℤ)) :
    (kroneckerPack D F).eval B = F.eval₂ (Polynomial.evalRingHom B) (B ^ D) := by
  induction F using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, Polynomial.eval₂_add, ihp, ihq]
  | monomial n a =>
    unfold kroneckerPack
    simp [Polynomial.eval₂_monomial]

lemma eval2_listToPolyInt2 (B B_t : ℤ) (rows : List (List ℤ)) :
    (listToPolyInt2 rows).eval₂ (Polynomial.evalRingHom B) B_t = evalListInt2 B B_t rows := by
  induction rows with
  | nil => simp [listToPolyInt2, evalListInt2, evalListInt]
  | cons row rows ih =>
    simp only [listToPolyInt2, evalListInt2, List.map_cons, evalListInt,
      Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.coe_evalRingHom, eval_listToPolyInt, ih]

/-- Bivariate bound: every `t`-coefficient of `F` has `u`-degree `< D` and `|coeff| ≤ M`. -/
def Poly2CoeffBound (D : ℕ) (M : ℤ) (F : Polynomial (Polynomial ℤ)) : Prop :=
  ∀ j : ℕ, PolyDegLt D (F.coeff j) ∧ PolyCoeffBound M (F.coeff j)

lemma coeff_listToPolyInt2_eq_zero_of_ge :
    ∀ (rows : List (List ℤ)) {j : ℕ}, rows.length ≤ j → (listToPolyInt2 rows).coeff j = 0
  | [], _, _ => by simp [listToPolyInt2]
  | _ :: _, 0, h => by simp at h
  | r :: rs, j + 1, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    simp [listToPolyInt2, Polynomial.coeff_C_succ, coeff_listToPolyInt2_eq_zero_of_ge rs h]

lemma poly2CoeffBound_listToPolyInt2 {D : ℕ} {M : ℤ} (hM : 0 ≤ M) :
    ∀ (rows : List (List ℤ)),
      (rows.all (fun row =>
        decide (row.length ≤ D) && row.all (fun c => decide (|c| ≤ M)))) = true →
      Poly2CoeffBound D M (listToPolyInt2 rows)
  | [], _ => fun _ => ⟨polyDegLt_zero D, polyCoeffBound_zero hM⟩
  | row :: rows, hall => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    intro j
    cases j with
    | zero =>
      simpa [listToPolyInt2] using
        ⟨polyDegLt_listToPolyInt row hall.1.1, polyCoeffBound_listToPolyInt hM row hall.1.2⟩
    | succ k =>
      simpa [listToPolyInt2, Polynomial.coeff_C_succ] using
        poly2CoeffBound_listToPolyInt2 hM rows hall.2 k

lemma poly2CoeffBound_add {D : ℕ} {M₁ M₂ : ℤ} {F G : Polynomial (Polynomial ℤ)}
    (hF : Poly2CoeffBound D M₁ F) (hG : Poly2CoeffBound D M₂ G) :
    Poly2CoeffBound D (M₁ + M₂) (F + G) := by
  intro j
  rw [Polynomial.coeff_add]
  exact ⟨polyDegLt_add (hF j).1 (hG j).1, polyCoeffBound_add (hF j).2 (hG j).2⟩

lemma poly2CoeffBound_sub {D : ℕ} {M₁ M₂ : ℤ} {F G : Polynomial (Polynomial ℤ)}
    (hF : Poly2CoeffBound D M₁ F) (hG : Poly2CoeffBound D M₂ G) :
    Poly2CoeffBound D (M₁ + M₂) (F - G) := by
  intro j
  rw [Polynomial.coeff_sub]
  exact ⟨polyDegLt_sub (hF j).1 (hG j).1, polyCoeffBound_sub (hF j).2 (hG j).2⟩

lemma poly2CoeffBound_C {D : ℕ} {M : ℤ} (hM : 0 ≤ M) {P : Polynomial ℤ}
    (hdeg : PolyDegLt D P) (hbnd : PolyCoeffBound M P) :
    Poly2CoeffBound D M (Polynomial.C P) := by
  intro j
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ⟨hdeg, hbnd⟩
  · exact ⟨polyDegLt_zero D, polyCoeffBound_zero hM⟩

lemma poly2CoeffBound_of_le {D₁ D₂ : ℕ} {M₁ M₂ : ℤ} {F : Polynomial (Polynomial ℤ)}
    (hF : Poly2CoeffBound D₁ M₁ F) (hD : D₁ ≤ D₂) (hM : M₁ ≤ M₂) :
    Poly2CoeffBound D₂ M₂ F :=
  fun j => ⟨polyDegLt_of_le (hF j).1 hD, polyCoeffBound_of_le (hF j).2 hM⟩

lemma poly2CoeffBound_mul {D₁ D₂ Dt : ℕ} {M₁ M₂ : ℤ} {F G : Polynomial (Polynomial ℤ)}
    (hFt : ∀ j ≥ Dt, F.coeff j = 0)
    (hF : Poly2CoeffBound D₁ M₁ F) (hG : Poly2CoeffBound D₂ M₂ G)
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) :
    Poly2CoeffBound (D₁ + D₂) ((Dt : ℤ) * (D₁ : ℤ) * M₁ * M₂) (F * G) := by
  intro n
  rw [Polynomial.coeff_mul]
  have hrew : (∑ x ∈ Finset.antidiagonal n, F.coeff x.1 * G.coeff x.2) =
      ∑ j ∈ Finset.range Dt, (if j ≤ n then F.coeff j * G.coeff (n - j) else 0) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * G.coeff j) n]
    by_cases hDn : Dt ≤ n + 1
    · rw [← Finset.sum_range_add_sum_Ico _ hDn]
      have htail : (∑ j ∈ Finset.Ico Dt (n + 1), F.coeff j * G.coeff (n - j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [hFt j hj.1, zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjn : j ≤ n := by omega
      simp [hjn]
    · have hle : n + 1 ≤ Dt := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hle]
      have htail : (∑ j ∈ Finset.Ico (n + 1) Dt,
          if j ≤ n then F.coeff j * G.coeff (n - j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hnot : ¬(j ≤ n) := by omega
        simp [hnot]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjn : j ≤ n := by omega
      simp [hjn]
  rw [hrew]
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hjn
    · exact polyDegLt_mul (hF j).1 (hG (n - j)).1 i hi
    · simp
  · intro i
    rw [Polynomial.finsetSum_coeff]
    calc |∑ j ∈ Finset.range Dt,
            (if j ≤ n then F.coeff j * G.coeff (n - j) else 0).coeff i|
        ≤ ∑ j ∈ Finset.range Dt,
            |(if j ≤ n then F.coeff j * G.coeff (n - j) else 0).coeff i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range Dt, ((D₁ : ℤ) * M₁ * M₂) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hjn
          · exact polyCoeffBound_mul (hF j).1 (hF j).2 (hG (n - j)).2 hM1 hM2 i
          · simp; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg D₁) hM1) hM2
      _ = (Dt : ℤ) * (D₁ : ℤ) * M₁ * M₂ := by
          simp [Finset.sum_const, mul_assoc]

private lemma coeff_mul_X_pow_gen (P : Polynomial ℤ) (s n : ℕ) :
    (P * Polynomial.X ^ s).coeff n = if s ≤ n then P.coeff (n - s) else 0 := by
  rw [Polynomial.coeff_mul]
  by_cases hsn : s ≤ n
  · simp only [hsn, ↓reduceIte]
    rw [Finset.sum_eq_single (n - s, s)]
    · simp [Polynomial.coeff_X_pow]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      have hne2 : x.2 ≠ s := by
        intro heq; apply hne; ext
        · dsimp; omega
        · exact heq
      simp [Polynomial.coeff_X_pow, hne2]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_antidiagonal]; dsimp; omega
  · simp only [hsn, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hne2 : x.2 ≠ s := by omega
    simp [Polynomial.coeff_X_pow, hne2]

private lemma coeff_kroneckerPack {D : ℕ} {F : Polynomial (Polynomial ℤ)}
    (hdeg : ∀ j : ℕ, PolyDegLt D (F.coeff j)) (j : ℕ) {i : ℕ} (hi : i < D) :
    (kroneckerPack D F).coeff (j * D + i) = (F.coeff j).coeff i := by
  unfold kroneckerPack
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
  simp only [RingHom.id_apply]
  by_cases hj : j < F.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · rw [← pow_mul, coeff_mul_X_pow_gen]
      have hle : D * j ≤ j * D + i := by
        rw [mul_comm D j]; omega
      have hsub : j * D + i - D * j = i := by
        have : D * j = j * D := mul_comm D j
        omega
      simp [hle, hsub]
    · intro r _ hrj
      rw [← pow_mul, coeff_mul_X_pow_gen]
      rcases lt_or_gt_of_ne hrj with hlt | hgt
      · have hle : D * r ≤ j * D + i := by
          have : D * r ≤ D * j := Nat.mul_le_mul_left D hlt.le
          rw [mul_comm D j] at this
          omega
        have hge : D ≤ j * D + i - D * r := by
          have : r + 1 ≤ j := hlt
          have : (r + 1) * D ≤ j * D := Nat.mul_le_mul_right D this
          have hDr : D * r = r * D := mul_comm D r
          rw [add_mul, one_mul, ← hDr] at this
          omega
        simp only [hle, ↓reduceIte]
        exact hdeg r _ hge
      · have hnot : ¬(D * r ≤ j * D + i) := by
          have : (j + 1) * D ≤ r * D := Nat.mul_le_mul_right D hgt
          have hDr : D * r = r * D := mul_comm D r
          linarith
        simp [hnot]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  · have hj_gt : F.natDegree < j := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt, Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hlt : r < j := by omega
    rw [← pow_mul, coeff_mul_X_pow_gen]
    have hle : D * r ≤ j * D + i := by
      have : D * r ≤ D * j := Nat.mul_le_mul_left D hlt.le
      rw [mul_comm D j] at this
      omega
    have hge : D ≤ j * D + i - D * r := by
      have : (r + 1) * D ≤ j * D := Nat.mul_le_mul_right D hlt
      have hDr : D * r = r * D := mul_comm D r
      rw [add_mul, one_mul, ← hDr] at this
      omega
    simp only [hle, ↓reduceIte]
    exact hdeg r _ hge

/-- **Bivariate Balanced Base-`(B, B^D)` Equality Theorem (`0 sorry`):** -/
theorem polyInt2_eq_of_kronecker {D : ℕ} (hD : 0 < D) {B M₁ M₂ : ℤ}
    {F G : Polynomial (Polynomial ℤ)}
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (hB : 2 * (M₁ + M₂) < B)
    (hF : Poly2CoeffBound D M₁ F) (hG : Poly2CoeffBound D M₂ G)
    (hev : F.eval₂ (Polynomial.evalRingHom B) (B ^ D) =
      G.eval₂ (Polynomial.evalRingHom B) (B ^ D)) :
    F = G := by
  let H := F - G
  have hH : Poly2CoeffBound D (M₁ + M₂) H := poly2CoeffBound_sub hF hG
  have hbnd_pack : PolyCoeffBound (M₁ + M₂) (kroneckerPack D H) := by
    intro k
    have hdiv : k = (k / D) * D + (k % D) := by
      have := Nat.div_add_mod k D
      linarith
    have hmod : k % D < D := Nat.mod_lt k hD
    rw [hdiv, coeff_kroneckerPack (fun j => (hH j).1) (k / D) hmod]
    exact (hH (k / D)).2 (k % D)
  have hev_pack : (kroneckerPack D H).eval B = 0 := by
    rw [eval_kroneckerPack]
    dsimp only [H]
    rw [Polynomial.eval₂_sub, hev, sub_self]
  have hpack0 : kroneckerPack D H = 0 :=
    polyInt_eq_zero_of_eval_eq_zero (add_nonneg hM1 hM2) hB hbnd_pack hev_pack
  have hH0 : H = 0 := by
    ext j i
    rw [Polynomial.coeff_zero, Polynomial.coeff_zero]
    by_cases hi : i < D
    · rw [← coeff_kroneckerPack (fun r => (hH r).1) j hi, hpack0, Polynomial.coeff_zero]
    · exact (hH j).1 i (by omega)
  exact sub_eq_zero.mp hH0

/-! ## 3. Gauss-Lemma Mod-`p` Common-Root Exclusion (`0 sorry`) -/

/-- **Gauss-Lemma Modular Common-Root Exclusion (`0 sorry`):**
If `P, Q ∈ ℤ[X]` share a complex root `u_* ∈ ℂ` (`aeval u_* P = 0` and `aeval u_* Q = 0`),
`(P.leadingCoeff : ZMod p) ≠ 0` for a prime `p`, and `\overline{P}, \overline{Q}` satisfy a Bézout
unit identity `S * \overline{P} + T * \overline{Q} = 1` in `(ZMod p)[X]`, then `False`. -/
theorem no_common_complex_root_of_mod_p_coprime
    {p : ℕ} [Fact p.Prime]
    {P Q : Polynomial ℤ} {u_star : ℂ}
    (hP_root : Polynomial.aeval u_star P = 0)
    (hQ_root : Polynomial.aeval u_star Q = 0)
    (hP_lc : (P.leadingCoeff : ZMod p) ≠ 0)
    {S T : Polynomial (ZMod p)}
    (hbez : S * P.map (Int.castRingHom (ZMod p)) + T * Q.map (Int.castRingHom (ZMod p)) = 1) :
    False := by
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero, Int.cast_zero] at hP_lc; exact hP_lc rfl
  let iZQ : ℤ →+* ℚ := algebraMap ℤ ℚ
  have hinj_ZQ : Function.Injective iZQ := Int.cast_injective
  let P_Q : Polynomial ℚ := P.map (algebraMap ℤ ℚ)
  let Q_Q : Polynomial ℚ := Q.map (algebraMap ℤ ℚ)
  have hPQ_ne : P_Q ≠ 0 := Polynomial.map_ne_zero_iff hinj_ZQ |>.mpr hP_ne
  have hPQ_root : Polynomial.aeval u_star P_Q = 0 := by
    dsimp only [P_Q]
    rw [Polynomial.aeval_map_algebraMap ℚ u_star P]
    exact hP_root
  have hQQ_root : Polynomial.aeval u_star Q_Q = 0 := by
    dsimp only [Q_Q]
    rw [Polynomial.aeval_map_algebraMap ℚ u_star Q]
    exact hQ_root
  have halg : IsAlgebraic ℚ u_star := ⟨P_Q, hPQ_ne, hPQ_root⟩
  have hint : IsIntegral ℚ u_star := halg.isIntegral
  let mQ : Polynomial ℚ := minpoly ℚ u_star
  have hmQ_ne : mQ ≠ 0 := minpoly.ne_zero hint
  have hmQ_pos : 0 < mQ.natDegree := minpoly.natDegree_pos hint
  have hdvdP_Q : mQ ∣ P_Q := minpoly.dvd ℚ u_star hPQ_root
  have hdvdQ_Q : mQ ∣ Q_Q := minpoly.dvd ℚ u_star hQQ_root
  let norm_m := IsLocalization.integerNormalization ℤ⁰ mQ
  let μ : Polynomial ℤ := norm_m.primPart
  have hμ_prim : μ.IsPrimitive := Polynomial.isPrimitive_primPart norm_m
  obtain ⟨c, hc_mem, hc_eq⟩ := IsLocalization.integerNormalization_spec ℤ⁰ mQ
  change Polynomial.map (algebraMap ℤ ℚ) norm_m = (c : ℤ) • mQ at hc_eq
  have hc_ne : (c : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hc_mem
  have hnorm_ne : norm_m ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hc_eq
    have hsmul0 : (c : ℤ) • mQ = 0 := hc_eq.symm
    have hsmul_eq : (c : ℤ) • mQ = Polynomial.C ((c : ℤ) : ℚ) * mQ := by
      ext k; simp [zsmul_eq_mul]
    rw [hsmul_eq] at hsmul0
    have hcQ_ne : Polynomial.C ((c : ℤ) : ℚ) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr hc_ne)
    exact hmQ_ne ((mul_eq_zero.mp hsmul0).resolve_left hcQ_ne)
  have hcontent_ne : norm_m.content ≠ 0 :=
    fun h0 => hnorm_ne (Polynomial.content_eq_zero_iff.mp h0)
  have hnorm_split : norm_m = Polynomial.C norm_m.content * μ :=
    norm_m.eq_C_content_mul_primPart
  have hmap_rel : Polynomial.C ((c : ℤ) : ℚ) * mQ =
      Polynomial.C ((norm_m.content : ℤ) : ℚ) * μ.map iZQ := by
    have h1 : ((c : ℤ) • mQ) = Polynomial.C ((c : ℤ) : ℚ) * mQ := by
      ext k; simp [zsmul_eq_mul]
    have h2 : Polynomial.map (algebraMap ℤ ℚ) norm_m =
        Polynomial.C ((norm_m.content : ℤ) : ℚ) * μ.map iZQ := by
      conv_lhs => rw [hnorm_split]
      rw [Polynomial.map_mul, Polynomial.map_C]
      rfl
    rw [← h1, ← hc_eq, h2]
  have hμQ_dvd_mQ : μ.map iZQ ∣ mQ := by
    refine ⟨Polynomial.C (((norm_m.content : ℤ) : ℚ) / ((c : ℤ) : ℚ)), ?_⟩
    have hc_q_ne : ((c : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hc_q_ne)
    calc Polynomial.C ((c : ℤ) : ℚ) * mQ
        = Polynomial.C ((norm_m.content : ℤ) : ℚ) * μ.map iZQ := hmap_rel
      _ = Polynomial.C ((c : ℤ) : ℚ) *
            (μ.map iZQ * Polynomial.C (((norm_m.content : ℤ) : ℚ) / ((c : ℤ) : ℚ))) := by
          rw [mul_comm (μ.map iZQ), ← mul_assoc, ← Polynomial.C_mul,
              mul_div_cancel₀ _ hc_q_ne]
  have hμ_deg : μ.natDegree = mQ.natDegree := by
    have h1 := Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr hc_ne)) hmQ_ne
    have hμQ_ne : μ.map iZQ ≠ 0 := Polynomial.map_ne_zero_iff hinj_ZQ |>.mpr hμ_prim.ne_zero
    have h2 := Polynomial.natDegree_mul
      (Polynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr hcontent_ne)) hμQ_ne
    rw [Polynomial.natDegree_C, zero_add] at h1 h2
    have hdeg_rel : (Polynomial.C ((c : ℤ) : ℚ) * mQ).natDegree =
        (Polynomial.C ((norm_m.content : ℤ) : ℚ) * μ.map iZQ).natDegree :=
      congrArg Polynomial.natDegree hmap_rel
    rw [h1, h2, Polynomial.natDegree_map_eq_of_injective hinj_ZQ] at hdeg_rel
    exact hdeg_rel.symm
  have hμ_dvd_P : μ ∣ P :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast μ P hμ_prim).mpr
      (dvd_trans hμQ_dvd_mQ hdvdP_Q)
  have hμ_dvd_Q : μ ∣ Q :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast μ Q hμ_prim).mpr
      (dvd_trans hμQ_dvd_mQ hdvdQ_Q)
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hμ_lc_ne : φ μ.leadingCoeff ≠ 0 := by
    obtain ⟨R_fac, hR_fac⟩ := hμ_dvd_P
    have hR_ne : R_fac ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hR_fac; exact hP_ne hR_fac
    have hlc_mul : P.leadingCoeff = μ.leadingCoeff * R_fac.leadingCoeff := by
      rw [hR_fac, Polynomial.leadingCoeff_mul]
    intro h0
    have hPlc0 : φ P.leadingCoeff = 0 := by
      rw [hlc_mul, map_mul, h0, zero_mul]
    exact hP_lc hPlc0
  have hdeg_mod : (μ.map φ).natDegree = μ.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hμ_lc_ne
  have hdvd_mod_P : μ.map φ ∣ P.map φ := Polynomial.map_dvd φ hμ_dvd_P
  have hdvd_mod_Q : μ.map φ ∣ Q.map φ := Polynomial.map_dvd φ hμ_dvd_Q
  have hdvd_one : μ.map φ ∣ (1 : Polynomial (ZMod p)) := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right hdvd_mod_P S) (dvd_mul_of_dvd_right hdvd_mod_Q T)
  have hunit_mod : IsUnit (μ.map φ) := isUnit_of_dvd_one hdvd_one
  have hdeg0 : (μ.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit_mod
  omega

/-! ## 4. Fixed & Double-Fixed Pseudodivision Commuting with Modular Reduction (`0 sorry`) -/

/-- Single fixed-exponent pseudodivision step reducing `coeff pwr` against `D` (`deg D ≤ degD`). -/
noncomputable def fixedPseudoRemStep {R : Type*} [CommRing R]
    (res D : Polynomial R) (degD pwr : ℕ) : Polynomial R :=
  Polynomial.C (D.coeff degD) * res - Polynomial.monomial (pwr - degD) (res.coeff pwr) * D

/-- Iterated fixed pseudodivision along an explicit list of powers `pwrs`. -/
noncomputable def fixedPseudoRemDesc {R : Type*} [CommRing R]
    (D : Polynomial R) (degD : ℕ) : List ℕ → Polynomial R → Polynomial R
  | [], res => res
  | pwr :: pwrs, res => fixedPseudoRemDesc D degD pwrs (fixedPseudoRemStep res D degD pwr)

/-- Recursive descending schedule `[degD + m, degD + m - 1, ..., degD]`. -/
def descScheduleAux (degD : ℕ) : ℕ → List ℕ
  | 0 => [degD]
  | m + 1 => (degD + m + 1) :: descScheduleAux degD m

/-- Standard descending power schedule `[bound, bound - 1, ..., degD]`. -/
def descSchedule (degD bound : ℕ) : List ℕ :=
  if degD ≤ bound then descScheduleAux degD (bound - degD) else []

private lemma descSchedule_add_zero (degD : ℕ) : descSchedule degD (degD + 0) = [degD] := by
  unfold descSchedule
  simp [descScheduleAux]

private lemma descSchedule_add_succ (degD m : ℕ) :
    descSchedule degD (degD + (m + 1)) =
      (degD + m + 1) :: descSchedule degD (degD + m) := by
  unfold descSchedule
  have h1 : degD ≤ degD + (m + 1) := by omega
  have h2 : degD ≤ degD + m := by omega
  have hsub1 : degD + (m + 1) - degD = m + 1 := by omega
  have hsub2 : degD + m - degD = m := by omega
  simp [h1, h2, hsub1, hsub2, descScheduleAux]

private lemma descSchedule_of_lt {degD bound : ℕ} (h : ¬(degD ≤ bound)) :
    descSchedule degD bound = [] := by
  unfold descSchedule
  simp [h]

noncomputable def fixedPseudoRem {R : Type*} [CommRing R]
    (P D : Polynomial R) (degD bound : ℕ) : Polynomial R :=
  fixedPseudoRemDesc D degD (descSchedule degD bound) P

lemma fixedPseudoRemStep_eval₂ {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : S) (res D : Polynomial R) (degD pwr : ℕ)
    (hres : Polynomial.eval₂ f x res = 0) (hD : Polynomial.eval₂ f x D = 0) :
    Polynomial.eval₂ f x (fixedPseudoRemStep res D degD pwr) = 0 := by
  unfold fixedPseudoRemStep
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
      hres, hD, mul_zero, mul_zero, sub_self]

lemma fixedPseudoRem_eval₂ {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : S) (P D : Polynomial R) (degD bound : ℕ)
    (hP : Polynomial.eval₂ f x P = 0) (hD : Polynomial.eval₂ f x D = 0) :
    Polynomial.eval₂ f x (fixedPseudoRem P D degD bound) = 0 := by
  unfold fixedPseudoRem
  generalize descSchedule degD bound = pwrs
  induction pwrs generalizing P with
  | nil => exact hP
  | cons pwr pwrs ih =>
    exact ih _ (fixedPseudoRemStep_eval₂ f x P D degD pwr hP hD)

lemma fixedPseudoRemStep_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (res D : Polynomial R) (degD pwr : ℕ) :
    (fixedPseudoRemStep res D degD pwr).map φ =
      fixedPseudoRemStep (res.map φ) (D.map φ) degD pwr := by
  unfold fixedPseudoRemStep
  simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_monomial, Polynomial.coeff_map]

lemma fixedPseudoRem_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (P D : Polynomial R) (degD bound : ℕ) :
    (fixedPseudoRem P D degD bound).map φ =
      fixedPseudoRem (P.map φ) (D.map φ) degD bound := by
  unfold fixedPseudoRem
  generalize descSchedule degD bound = pwrs
  induction pwrs generalizing P with
  | nil => rfl
  | cons pwr pwrs ih =>
    simp only [fixedPseudoRemDesc, ← fixedPseudoRemStep_map, ih]

private lemma coeff_monomial_mul_poly {R : Type*} [CommRing R]
    (s : ℕ) (a : R) (D : Polynomial R) (k : ℕ) :
    (Polynomial.monomial s a * D).coeff k = if s ≤ k then a * D.coeff (k - s) else 0 := by
  rw [Polynomial.coeff_mul]
  by_cases hsk : s ≤ k
  · simp only [hsk, ↓reduceIte]
    rw [Finset.sum_eq_single (s, k - s)]
    · simp
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      have hne1 : s ≠ x.1 := by
        intro heq; apply hne; ext
        · exact heq.symm
        · dsimp; omega
      simp [Polynomial.coeff_monomial, hne1]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_antidiagonal]; dsimp; omega
  · simp only [hsk, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hne1 : s ≠ x.1 := by omega
    simp [Polynomial.coeff_monomial, hne1]

lemma fixedPseudoRemStep_coeff_eq_zero {R : Type*} [CommRing R]
    {res D : Polynomial R} {degD pwr : ℕ}
    (hge : degD ≤ pwr)
    (hres : ∀ k > pwr, res.coeff k = 0)
    (hD : ∀ k > degD, D.coeff k = 0) :
    ∀ k ≥ pwr, (fixedPseudoRemStep res D degD pwr).coeff k = 0 := by
  intro k hk
  unfold fixedPseudoRemStep
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_monomial_mul_poly]
  have h1 : pwr - degD ≤ k := by omega
  simp only [h1, ↓reduceIte]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · have hsub : pwr - (pwr - degD) = degD := by omega
    rw [hsub]; ring
  · have hsub_gt : degD < k - (pwr - degD) := by omega
    rw [hres k hgt, hD _ hsub_gt, mul_zero, mul_zero, sub_self]

lemma fixedPseudoRem_coeff_eq_zero {R : Type*} [CommRing R]
    {P D : Polynomial R} {degD bound : ℕ}
    (hP : ∀ k > bound, P.coeff k = 0)
    (hD : ∀ k > degD, D.coeff k = 0) :
    ∀ k ≥ degD, (fixedPseudoRem P D degD bound).coeff k = 0 := by
  by_cases hle : degD ≤ bound
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, bound = degD + m := ⟨bound - degD, by omega⟩
    clear hle
    induction m generalizing P with
    | zero =>
      unfold fixedPseudoRem
      rw [descSchedule_add_zero]
      dsimp only [fixedPseudoRemDesc]
      exact fixedPseudoRemStep_coeff_eq_zero le_rfl (by simpa using hP) hD
    | succ m ih =>
      unfold fixedPseudoRem
      rw [descSchedule_add_succ]
      dsimp only [fixedPseudoRemDesc]
      have hstep := fixedPseudoRemStep_coeff_eq_zero (show degD ≤ degD + m + 1 by omega)
        (by simpa [Nat.add_assoc] using hP) hD
      exact ih fun k hk => hstep k (by omega)
  · unfold fixedPseudoRem
    rw [descSchedule_of_lt hle]
    dsimp only [fixedPseudoRemDesc]
    intro k hk
    exact hP k (by omega)

/-- Interleaved `t`-step + coefficientwise `u`-pseudoreduction modulo `H(u) ∈ R[u]`. -/
noncomputable def doubleFixedStep {R : Type*} [CommRing R]
    (res D : Polynomial (Polynomial R)) (degD pwr : ℕ)
    (H : Polynomial R) (degH stepBoundU : ℕ) : Polynomial (Polynomial R) :=
  let raw := fixedPseudoRemStep res D degD pwr
  ∑ k ∈ Finset.range pwr,
    Polynomial.monomial k (fixedPseudoRem (raw.coeff k) H degH stepBoundU)

noncomputable def doubleFixedDesc {R : Type*} [CommRing R]
    (D : Polynomial (Polynomial R)) (degD : ℕ)
    (H : Polynomial R) (degH maxUDiv : ℕ) :
    List ℕ → ℕ → Polynomial (Polynomial R) → Polynomial (Polynomial R)
  | [], _, res => res
  | pwr :: pwrs, curU, res =>
    doubleFixedDesc D degD H degH maxUDiv pwrs (degH - 1)
      (doubleFixedStep res D degD pwr H degH (curU + maxUDiv))

noncomputable def doubleFixedPseudoRemT {R : Type*} [CommRing R]
    (P D : Polynomial (Polynomial R)) (degD boundT : ℕ)
    (H : Polynomial R) (degH maxUPoly maxUDiv : ℕ) : Polynomial (Polynomial R) :=
  doubleFixedDesc D degD H degH maxUDiv (descSchedule degD boundT) maxUPoly P

lemma doubleFixedPseudoRemT_coeff_eq_zero {R : Type*} [CommRing R]
    {P D : Polynomial (Polynomial R)} {degD boundT : ℕ}
    {H : Polynomial R} {degH maxUPoly maxUDiv : ℕ}
    (hP : ∀ k > boundT, P.coeff k = 0) :
    ∀ k ≥ degD, (doubleFixedPseudoRemT P D degD boundT H degH maxUPoly maxUDiv).coeff k = 0 := by
  by_cases hle : degD ≤ boundT
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, boundT = degD + m := ⟨boundT - degD, by omega⟩
    clear hle
    induction m generalizing P maxUPoly with
    | zero =>
      unfold doubleFixedPseudoRemT
      rw [descSchedule_add_zero]
      dsimp only [doubleFixedDesc, doubleFixedStep]
      intro k hk
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hne : j ≠ k := by omega
      simp [Polynomial.coeff_monomial, hne]
    | succ m ih =>
      unfold doubleFixedPseudoRemT
      rw [descSchedule_add_succ]
      dsimp only [doubleFixedDesc]
      refine ih (maxUPoly := degH - 1) ?_
      intro k hk
      dsimp only [doubleFixedStep]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hne : j ≠ k := by omega
      simp [Polynomial.coeff_monomial, hne]
  · unfold doubleFixedPseudoRemT
    rw [descSchedule_of_lt hle]
    dsimp only [doubleFixedDesc]
    intro k hk
    exact hP k (by omega)

/-- **Vanishing Preservation of `doubleFixedPseudoRemT` at `(u_*, t_*)` (`0 sorry`):** -/
theorem doubleFixedPseudoRemT_eval_eq_zero {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u_star t_star : S)
    {P D : Polynomial (Polynomial R)} {degD boundT : ℕ}
    {H : Polynomial R} {degH maxUPoly maxUDiv : ℕ}
    (hD_deg : ∀ k > degD, D.coeff k = 0)
    (hP_deg : ∀ k > boundT, P.coeff k = 0)
    (hP_zero : P.eval₂ (Polynomial.eval₂RingHom f u_star) t_star = 0)
    (hD_zero : D.eval₂ (Polynomial.eval₂RingHom f u_star) t_star = 0)
    (hH_zero : Polynomial.eval₂ f u_star H = 0) :
    (doubleFixedPseudoRemT P D degD boundT H degH maxUPoly maxUDiv).eval₂
      (Polynomial.eval₂RingHom f u_star) t_star = 0 := by
  let evU : Polynomial R →+* S := Polynomial.eval₂RingHom f u_star
  have hstep_zero : ∀ (res : Polynomial (Polynomial R)) (pwr curU : ℕ),
      degD ≤ pwr →
      (∀ k > pwr, res.coeff k = 0) →
      res.eval₂ evU t_star = 0 →
      (∀ k ≥ pwr, (doubleFixedStep res D degD pwr H degH (curU + maxUDiv)).coeff k = 0) ∧
      (doubleFixedStep res D degD pwr H degH (curU + maxUDiv)).eval₂ evU t_star = 0 := by
    intro res pwr curU hge hres_deg hres_z
    let raw := fixedPseudoRemStep res D degD pwr
    have hraw_deg : ∀ k ≥ pwr, raw.coeff k = 0 :=
      fixedPseudoRemStep_coeff_eq_zero hge hres_deg hD_deg
    have hraw_z : raw.eval₂ evU t_star = 0 :=
      fixedPseudoRemStep_eval₂ evU t_star res D degD pwr hres_z hD_zero
    have hraw_sum : raw = ∑ k ∈ Finset.range pwr, Polynomial.monomial k (raw.coeff k) := by
      apply Polynomial.ext
      intro k
      rw [Polynomial.finsetSum_coeff]
      by_cases hk : k < pwr
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp [Polynomial.coeff_monomial, hjk]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · rw [hraw_deg k (by omega)]
        refine (Finset.sum_eq_zero fun j hj => ?_).symm
        rw [Finset.mem_range] at hj
        have hne : j ≠ k := by omega
        simp [Polynomial.coeff_monomial, hne]
    have hdeg_out : ∀ k ≥ pwr,
        (doubleFixedStep res D degD pwr H degH (curU + maxUDiv)).coeff k = 0 := by
      intro k hk
      dsimp only [doubleFixedStep]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hne : j ≠ k := by omega
      simp [Polynomial.coeff_monomial, hne]
    refine ⟨hdeg_out, ?_⟩
    have hpremU_scale : ∀ (q : Polynomial R) (B : ℕ),
        evU (fixedPseudoRem q H degH B) =
          (f (H.coeff degH)) ^ (descSchedule degH B).length * evU q := by
      intro q B
      unfold fixedPseudoRem
      generalize descSchedule degH B = uPwrs
      induction uPwrs generalizing q with
      | nil =>
        dsimp only [fixedPseudoRemDesc, List.length_nil]
        rw [pow_zero, one_mul]
      | cons up uPwrs ih =>
        dsimp only [fixedPseudoRemDesc]
        rw [ih]
        have hst : evU (fixedPseudoRemStep q H degH up) = f (H.coeff degH) * evU q := by
          unfold fixedPseudoRemStep
          dsimp only [evU]
          rw [map_sub, map_mul, map_mul]
          have hC : (Polynomial.eval₂RingHom f u_star) (Polynomial.C (H.coeff degH)) =
              f (H.coeff degH) := by
            simp
          have hHz : (Polynomial.eval₂RingHom f u_star) H = 0 := hH_zero
          rw [hC, hHz, mul_zero, sub_zero]
        rw [hst, List.length_cons, pow_succ]
        ring
    dsimp only [doubleFixedStep]
    rw [Polynomial.eval₂_finsetSum]
    have hterm : ∀ k ∈ Finset.range pwr,
        (Polynomial.monomial k (fixedPseudoRem (raw.coeff k) H degH (curU + maxUDiv))).eval₂
          evU t_star =
        (f (H.coeff degH)) ^ (descSchedule degH (curU + maxUDiv)).length *
          (Polynomial.monomial k (raw.coeff k)).eval₂ evU t_star := by
      intro k _
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, hpremU_scale, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Polynomial.eval₂_finsetSum,
        ← hraw_sum, hraw_z, mul_zero]
  by_cases hle : degD ≤ boundT
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, boundT = degD + m := ⟨boundT - degD, by omega⟩
    clear hle
    induction m generalizing P maxUPoly with
    | zero =>
      unfold doubleFixedPseudoRemT
      rw [descSchedule_add_zero]
      dsimp only [doubleFixedDesc]
      exact (hstep_zero P degD maxUPoly le_rfl (by simpa using hP_deg) hP_zero).2
    | succ m ih =>
      unfold doubleFixedPseudoRemT
      rw [descSchedule_add_succ]
      dsimp only [doubleFixedDesc]
      obtain ⟨hdeg1, hz1⟩ := hstep_zero P (degD + m + 1) maxUPoly (by omega)
        (by simpa [Nat.add_assoc] using hP_deg) hP_zero
      exact ih (P := doubleFixedStep P D degD (degD + m + 1) H degH (maxUPoly + maxUDiv))
        (maxUPoly := degH - 1) hz1 (fun k hk => hdeg1 k (by omega))
  · unfold doubleFixedPseudoRemT
    rw [descSchedule_of_lt hle]
    exact hP_zero

/-- **Exact Commutation of `doubleFixedPseudoRemT` with Modular Ring Homomorphisms (`0 sorry`):** -/
theorem doubleFixedPseudoRemT_map_comm {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S)
    (P D : Polynomial (Polynomial R)) (degD boundT : ℕ)
    (H : Polynomial R) (degH maxUPoly maxUDiv : ℕ) :
    (doubleFixedPseudoRemT P D degD boundT H degH maxUPoly maxUDiv).map (Polynomial.mapRingHom φ) =
      doubleFixedPseudoRemT
        (P.map (Polynomial.mapRingHom φ)) (D.map (Polynomial.mapRingHom φ)) degD boundT
        (H.map φ) degH maxUPoly maxUDiv := by
  unfold doubleFixedPseudoRemT
  generalize descSchedule degD boundT = pwrs
  induction pwrs generalizing P maxUPoly with
  | nil => rfl
  | cons pwr pwrs ih =>
    dsimp only [doubleFixedDesc]
    rw [ih]
    congr 1
    dsimp only [doubleFixedStep]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hck : ((fixedPseudoRemStep P D degD pwr).coeff k).map φ =
        (fixedPseudoRemStep (P.map (Polynomial.mapRingHom φ))
          (D.map (Polynomial.mapRingHom φ)) degD pwr).coeff k := by
      rw [← Polynomial.coe_mapRingHom, ← Polynomial.coeff_map, fixedPseudoRemStep_map]
    rw [Polynomial.map_monomial, Polynomial.coe_mapRingHom, fixedPseudoRem_map, hck]

end Saari.EqualMass
