import Saari.EqualMassDimThree.RectFlow

/-!
# Equal-Mass `d = 3`: Computable GMP-Kronecker Mod-`p` Bézout & Double-Fixed Pseudodivision Certificate Bridge (`0 sorry`)

Provides reusable `O(deg)` GMP-Kronecker computable bridges discharging:
1. `poly1Maj_eq_of_eval`, `poly2Maj_eq_of_eval2`, `bqPoly2_eq_of_eval2_Bt` (with fast `Int.ofNat (2 ^ (b * D))` bases),
2. `aeval` non-vanishing of known rectangle `u`-factors on `u ∈ Ioo (0 : ℝ) 1` (`u² + 2u - 1 ≠ 0`),
3. `no_common_complex_root_of_kronecker_mod_p` (computable balanced base-`B` mod-`p` Bézout verifier),
4. `doubleFixedPseudoRemT_mod_p_eq_of_cert` (computable Euclidean-quotient GMP-Kronecker verifier for `doubleFixedPseudoRemT` over `(ZMod p)[u][t]`).
-/

open Set
open scoped Polynomial

namespace Saari.EqualMass

/-! ## 1. Fast Power-of-Two Base & Majorant Equality Wrappers -/

lemma int_ofNat_two_pow_mul (b D : ℕ) :
    (Int.ofNat (2 ^ (b * D)) : ℤ) = (Int.ofNat (2 ^ b) : ℤ) ^ D := by
  simp only [Int.ofNat_eq_natCast, Nat.cast_pow, pow_mul]

def poly1MajBoundOK (mx my : MajPair) (B : ℤ) : Bool :=
  decide (2 * (mx.m + my.m) < B)

theorem poly1Maj_eq_of_eval {mx my : MajPair} {x y : Polynomial ℤ}
    (hx : Poly1MajValid mx x) (hy : Poly1MajValid my y) {B : ℤ}
    (hbnd : poly1MajBoundOK mx my B = true)
    (hev : x.eval B = y.eval B) :
    x = y := by
  unfold poly1MajBoundOK at hbnd
  rw [decide_eq_true_eq] at hbnd
  exact polyInt_eq_of_kronecker hx.1 hy.1 hbnd
    (poly1MajValid_to_polyCoeffBound hx) (poly1MajValid_to_polyCoeffBound hy) hev

def poly2MajBoundOK (mx my : MajPair) (D : ℕ) (B : ℤ) : Bool :=
  decide (0 < D) && decide (mx.d ≤ D) && decide (my.d ≤ D) &&
  decide (2 * (mx.m + my.m) < B)

theorem poly2Maj_eq_of_eval2 {mx my : MajPair} {x y : Polynomial (Polynomial ℤ)}
    (hx : Poly2MajValid mx x) (hy : Poly2MajValid my y) {D : ℕ} {B Bt : ℤ}
    (hBt : Bt = B ^ D)
    (hbnd : poly2MajBoundOK mx my D B = true)
    (hev : x.eval₂ (Polynomial.evalRingHom B) Bt = y.eval₂ (Polynomial.evalRingHom B) Bt) :
    x = y := by
  subst hBt
  unfold poly2MajBoundOK at hbnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
  rcases hbnd with ⟨⟨⟨hD, hdx⟩, hdy⟩, hB⟩
  exact polyInt2_eq_of_kronecker hD hx.1 hy.1 hB
    (poly2MajValid_to_poly2CoeffBound hx hdx)
    (poly2MajValid_to_poly2CoeffBound hy hdy) hev

theorem bqPoly2_eq_of_eval2_Bt {w₁ w₂ : Polynomial (Polynomial ℤ)}
    {mx my : BQMaj} {x y : BiQuad (Polynomial (Polynomial ℤ)) w₁ w₂}
    (hx : BQMajValid mx x) (hy : BQMajValid my y) {D : ℕ} {B Bt : ℤ}
    (hBt : Bt = B ^ D)
    (hbnd : bqMajBound2OK mx my D B = true)
    (hev : BiQuad.mapHom (Polynomial.eval₂RingHom (Polynomial.evalRingHom B) Bt) w₁ w₂ x =
      BiQuad.mapHom (Polynomial.eval₂RingHom (Polynomial.evalRingHom B) Bt) w₁ w₂ y) :
    x = y := by
  subst hBt
  exact bqPoly2_eq_of_eval2 hx hy hbnd hev

/-! ## 2. Complex Evaluation Homomorphisms & Non-Vanishing of Known Rectangle `u`-Factors -/

noncomputable def evalPolyIntC (u_c : ℂ) : Polynomial ℤ →+* ℂ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℂ) u_c

lemma evalPolyIntC_eq_aeval (u_c : ℂ) (P : Polynomial ℤ) :
    evalPolyIntC u_c P = Polynomial.aeval u_c P := by
  rw [Polynomial.aeval_def]
  rfl

noncomputable def evalPolyInt2C (u_c t_c : ℂ) : Polynomial (Polynomial ℤ) →+* ℂ :=
  Polynomial.eval₂RingHom (evalPolyIntC u_c) t_c

@[simp] lemma evalPolyInt2C_C (u_c t_c : ℂ) (P : Polynomial ℤ) :
    evalPolyInt2C u_c t_c (Polynomial.C P) = Polynomial.aeval u_c P := by
  simp [evalPolyInt2C, evalPolyIntC_eq_aeval]

@[simp] lemma evalPolyInt2C_X (u_c t_c : ℂ) :
    evalPolyInt2C u_c t_c Polynomial.X = t_c := by
  simp [evalPolyInt2C]

lemma coeff_listToPolyInt_eq_getD :
    ∀ (as : List ℤ) (i : ℕ), (listToPolyInt as).coeff i = as.getD i 0
  | [], _ => by simp [listToPolyInt, List.getD]
  | c :: cs, 0 => by simp [listToPolyInt, List.getD]
  | c :: cs, i + 1 => by
    rw [listToPolyInt, Polynomial.coeff_add, Polynomial.coeff_C_succ,
        Polynomial.coeff_X_mul, zero_add, coeff_listToPolyInt_eq_getD cs i]
    simp [List.getD]

lemma coeff_listToPolyInt2_eq_getD :
    ∀ (rows : List (List ℤ)) (k : ℕ),
      (listToPolyInt2 rows).coeff k = listToPolyInt (rows.getD k [])
  | [], _ => by simp [listToPolyInt2, listToPolyInt, List.getD]
  | r :: rs, 0 => by simp [listToPolyInt2, List.getD]
  | r :: rs, k + 1 => by
    rw [listToPolyInt2, Polynomial.coeff_add, Polynomial.coeff_C_succ,
        Polynomial.coeff_X_mul, zero_add, coeff_listToPolyInt2_eq_getD rs k]
    simp [List.getD]

lemma rect_u_ne_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : (u : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hu.1.ne'

lemma rect_u_sub_one_ne_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : (u : ℂ) - 1 ≠ 0 := by
  have : u - 1 ≠ 0 := by linarith [hu.2]
  simpa using Complex.ofReal_ne_zero.mpr this

lemma rect_u_add_one_ne_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : (u : ℂ) + 1 ≠ 0 := by
  have : u + 1 ≠ 0 := by linarith [hu.1]
  simpa using Complex.ofReal_ne_zero.mpr this

lemma rect_u_sq_add_one_ne_zero (u : ℝ) : (u : ℂ) ^ 2 + 1 ≠ 0 := by
  have : u ^ 2 + 1 ≠ 0 := by positivity
  simpa using Complex.ofReal_ne_zero.mpr this

lemma rect_one_sub_u_sq_ne_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by
  have : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  simpa using Complex.ofReal_ne_zero.mpr this

lemma rect_u_sq_poly_ne_zero {u : ℝ} (hnsq : u ^ 2 + 2 * u - 1 ≠ 0) :
    (u : ℂ) ^ 2 + 2 * (u : ℂ) - 1 ≠ 0 := by
  simpa using Complex.ofReal_ne_zero.mpr hnsq

lemma rect_u_kpos_ne_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (u : ℂ) ^ 4 - 2 * (u : ℂ) ^ 3 + 2 * (u : ℂ) ^ 2 + 2 * (u : ℂ) + 1 ≠ 0 := by
  have hpos : 0 < u ^ 4 - 2 * u ^ 3 + 2 * u ^ 2 + 2 * u + 1 := by
    have hid : u ^ 4 - 2 * u ^ 3 + 2 * u ^ 2 + 2 * u + 1 =
        (u ^ 2 - u) ^ 2 + (u + 1) ^ 2 := by ring
    rw [hid]
    have h1 : 0 < u + 1 := by linarith [hu.1]
    positivity
  simpa using Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Product of scalar `c : ℤ` and standard non-vanishing rectangle factors in `ℤ[u]`. -/
noncomputable def knownUFactorPoly (c : ℤ) (e0 e1 e2 e3 esq ek : ℕ) : Polynomial ℤ :=
  Polynomial.C c *
    listToPolyInt [0, 1] ^ e0 *
    listToPolyInt [-1, 1] ^ e1 *
    listToPolyInt [1, 1] ^ e2 *
    listToPolyInt [1, 0, 1] ^ e3 *
    listToPolyInt [-1, 2, 1] ^ esq *
    listToPolyInt [1, 2, 2, -2, 1] ^ ek

def majPow (p : MajPair) : ℕ → MajPair
  | 0 => ⟨1, 1⟩
  | n + 1 => majMul (majPow p n) p

lemma poly1MajValid_pow {p : MajPair} {P : Polynomial ℤ} (hP : Poly1MajValid p P) :
    ∀ n : ℕ, Poly1MajValid (majPow p n) (P ^ n)
  | 0 => by
    change HasPolyMajorant.Valid ⟨1, 1⟩ (1 : Polynomial ℤ)
    exact HasPolyMajorant.valid_one
  | n + 1 => by
    rw [pow_succ]
    have ih : HasPolyMajorant.Valid (majPow p n) (P ^ n) := poly1MajValid_pow hP n
    have hP' : HasPolyMajorant.Valid p P := hP
    exact HasPolyMajorant.valid_mul ih hP'

lemma poly1MajValid_C_int (c : ℤ) :
    Poly1MajValid (if c == 0 then majZero else ⟨1, |c|⟩) (Polynomial.C c) := by
  by_cases hc : c = 0
  · subst hc; simp only [beq_self_eq_true, ↓reduceIte, Polynomial.C_0]
    change HasPolyMajorant.Valid majZero (0 : Polynomial ℤ)
    exact HasPolyMajorant.valid_zero
  · have hb : (c == 0) = false := beq_false_of_ne hc
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hlist := poly1MajValid_listToPolyInt [c]
    have hpoly : listToPolyInt [c] = Polynomial.C c := by simp [listToPolyInt]
    have hm_eq : listPoly1Maj [c] = ⟨1, |c|⟩ := by
      unfold listPoly1Maj
      have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc
      change ({ d := 1, m := max 1 (|c| + 0) } : MajPair) = ⟨1, |c|⟩
      rw [add_zero, max_eq_right h1]
    rwa [hpoly, hm_eq] at hlist

def knownUFactorMaj (c : ℤ) (e0 e1 e2 e3 esq ek : ℕ) : MajPair :=
  let mc : MajPair := if c == 0 then majZero else ⟨1, |c|⟩
  majMul
    (majMul
      (majMul
        (majMul
          (majMul
            (majMul mc (majPow (listPoly1Maj [0, 1]) e0))
            (majPow (listPoly1Maj [-1, 1]) e1))
          (majPow (listPoly1Maj [1, 1]) e2))
        (majPow (listPoly1Maj [1, 0, 1]) e3))
      (majPow (listPoly1Maj [-1, 2, 1]) esq))
    (majPow (listPoly1Maj [1, 2, 2, -2, 1]) ek)

lemma poly1MajValid_knownUFactorPoly (c : ℤ) (e0 e1 e2 e3 esq ek : ℕ) :
    Poly1MajValid (knownUFactorMaj c e0 e1 e2 e3 esq ek)
      (knownUFactorPoly c e0 e1 e2 e3 esq ek) := by
  have hmul : ∀ {p q : MajPair} {x y : Polynomial ℤ},
      Poly1MajValid p x → Poly1MajValid q y → Poly1MajValid (majMul p q) (x * y) :=
    fun hx hy => HasPolyMajorant.valid_mul (R := Polynomial ℤ) hx hy
  exact hmul
    (hmul
      (hmul
        (hmul
          (hmul
            (hmul (poly1MajValid_C_int c)
              (poly1MajValid_pow (poly1MajValid_listToPolyInt [0, 1]) e0))
            (poly1MajValid_pow (poly1MajValid_listToPolyInt [-1, 1]) e1))
          (poly1MajValid_pow (poly1MajValid_listToPolyInt [1, 1]) e2))
        (poly1MajValid_pow (poly1MajValid_listToPolyInt [1, 0, 1]) e3))
      (poly1MajValid_pow (poly1MajValid_listToPolyInt [-1, 2, 1]) esq))
    (poly1MajValid_pow (poly1MajValid_listToPolyInt [1, 2, 2, -2, 1]) ek)

def evalKnownUFactor (B c : ℤ) (e0 e1 e2 e3 esq ek : ℕ) : ℤ :=
  c * B ^ e0 * (B - 1) ^ e1 * (B + 1) ^ e2 * (B ^ 2 + 1) ^ e3 *
    (B ^ 2 + 2 * B - 1) ^ esq * (B ^ 4 - 2 * B ^ 3 + 2 * B ^ 2 + 2 * B + 1) ^ ek

lemma eval_knownUFactorPoly (B c : ℤ) (e0 e1 e2 e3 esq ek : ℕ) :
    (knownUFactorPoly c e0 e1 e2 e3 esq ek).eval B =
      evalKnownUFactor B c e0 e1 e2 e3 esq ek := by
  unfold knownUFactorPoly evalKnownUFactor
  have h0 : (listToPolyInt [0, 1]).eval B = B := by simp [eval_listToPolyInt, evalListInt]
  have h1 : (listToPolyInt [-1, 1]).eval B = B - 1 := by simp [eval_listToPolyInt, evalListInt]; ring
  have h2 : (listToPolyInt [1, 1]).eval B = B + 1 := by simp [eval_listToPolyInt, evalListInt]; ring
  have h3 : (listToPolyInt [1, 0, 1]).eval B = B ^ 2 + 1 := by simp [eval_listToPolyInt, evalListInt]; ring
  have hsq : (listToPolyInt [-1, 2, 1]).eval B = B ^ 2 + 2 * B - 1 := by
    simp [eval_listToPolyInt, evalListInt]; ring
  have hk : (listToPolyInt [1, 2, 2, -2, 1]).eval B = B ^ 4 - 2 * B ^ 3 + 2 * B ^ 2 + 2 * B + 1 := by
    simp [eval_listToPolyInt, evalListInt]; ring
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, h0, h1, h2, h3, hsq, hk]

lemma aeval_knownUFactorPoly_ne_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hnsq : u ^ 2 + 2 * u - 1 ≠ 0) {c : ℤ} (hc : c ≠ 0)
    (e0 e1 e2 e3 esq ek : ℕ) :
    Polynomial.aeval (u : ℂ) (knownUFactorPoly c e0 e1 e2 e3 esq ek) ≠ 0 := by
  unfold knownUFactorPoly
  simp only [map_mul, map_pow, Polynomial.aeval_C, algebraMap_int_eq, Int.coe_castRingHom]
  have hf0 : Polynomial.aeval (u : ℂ) (listToPolyInt [0, 1]) = (u : ℂ) := by
    simp [listToPolyInt]
  have hf1 : Polynomial.aeval (u : ℂ) (listToPolyInt [-1, 1]) = (u : ℂ) - 1 := by
    simp [listToPolyInt]; ring
  have hf2 : Polynomial.aeval (u : ℂ) (listToPolyInt [1, 1]) = (u : ℂ) + 1 := by
    simp [listToPolyInt]; ring
  have hf3 : Polynomial.aeval (u : ℂ) (listToPolyInt [1, 0, 1]) = (u : ℂ) ^ 2 + 1 := by
    simp [listToPolyInt]; ring
  have hfsq : Polynomial.aeval (u : ℂ) (listToPolyInt [-1, 2, 1]) =
      (u : ℂ) ^ 2 + 2 * (u : ℂ) - 1 := by
    simp only [listToPolyInt, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_int_eq, Int.coe_castRingHom, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      mul_zero, add_zero]
    ring
  have hfk : Polynomial.aeval (u : ℂ) (listToPolyInt [1, 2, 2, -2, 1]) =
      (u : ℂ) ^ 4 - 2 * (u : ℂ) ^ 3 + 2 * (u : ℂ) ^ 2 + 2 * (u : ℂ) + 1 := by
    simp only [listToPolyInt, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_int_eq, Int.coe_castRingHom, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      mul_zero, add_zero]
    ring
  rw [hf0, hf1, hf2, hf3, hfsq, hfk]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero e0 (rect_u_ne_zero hu)))
            (pow_ne_zero e1 (rect_u_sub_one_ne_zero hu)))
          (pow_ne_zero e2 (rect_u_add_one_ne_zero hu)))
        (pow_ne_zero e3 (rect_u_sq_add_one_ne_zero u)))
      (pow_ne_zero esq (rect_u_sq_poly_ne_zero hnsq)))
    (pow_ne_zero ek (rect_u_kpos_ne_zero hu))

/-! ## 3. GMP-Kronecker Computable Mod-`p` Bézout Common-Root Exclusion (`0 sorry`) -/

def modPList (pz : ℤ) (xs : List ℤ) : List ℤ :=
  xs.map (fun c => c % pz)

private lemma intCast_emod_zmod (p : ℕ) (c : ℤ) :
    ((c % (p : ℤ) : ℤ) : ZMod p) = (c : ZMod p) := by
  rw [Int.emod_def]
  push_cast
  simp []

lemma map_listToPolyInt_modPList (p : ℕ) (xs : List ℤ) :
    (listToPolyInt (modPList (p : ℤ) xs)).map (Int.castRingHom (ZMod p)) =
      (listToPolyInt xs).map (Int.castRingHom (ZMod p)) := by
  unfold modPList
  induction xs with
  | nil => simp [listToPolyInt]
  | cons c cs ih =>
    simp only [List.map_cons, listToPolyInt, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, ih]
    congr 2
    exact intCast_emod_zmod p c

lemma map2_listToPolyInt2_modPList (p : ℕ) (rows : List (List ℤ)) :
    (listToPolyInt2 (rows.map (modPList (p : ℤ)))).map
        (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
      (listToPolyInt2 rows).map
        (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
  induction rows with
  | nil => simp [listToPolyInt2]
  | cons r rs ih =>
    simp only [List.map_cons, listToPolyInt2, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.coe_mapRingHom,
      map_listToPolyInt_modPList, ih]

def extractModPQuot (pz B halfB M : ℤ) : ℕ → ℤ → Option (List ℤ)
  | 0, v => if v == 0 then some [] else none
  | n + 1, v =>
    let r0 := v % B
    let d := if halfB ≤ r0 then r0 - B else r0
    let qNext := (v - d) / B
    let qp := d / pz
    if (d + B * qNext == v) && decide (|d| ≤ M) && (pz * qp == d) then
      match extractModPQuot pz B halfB M n qNext with
      | some qs => some (qp :: qs)
      | none => none
    else none

lemma extractModPQuot_sound {pz B halfB M : ℤ} (hM : 0 ≤ M) :
    ∀ (n : ℕ) (v : ℤ) (qs : List ℤ),
      extractModPQuot pz B halfB M n v = some qs →
      (Polynomial.C pz * listToPolyInt qs).eval B = v ∧
      PolyCoeffBound M (Polynomial.C pz * listToPolyInt qs)
  | 0, v, qs, h => by
    unfold extractModPQuot at h
    split_ifs at h with hv0
    simp only [Option.some.injEq] at h
    subst h
    have hv : v = 0 := beq_iff_eq.mp hv0
    subst hv
    simp only [listToPolyInt, mul_zero, Polynomial.eval_zero, true_and]
    exact polyCoeffBound_zero hM
  | n + 1, v, qs, h => by
    unfold extractModPQuot at h
    dsimp only at h
    set r0 := v % B
    set d := if halfB ≤ r0 then r0 - B else r0
    set qNext := (v - d) / B
    set qp := d / pz
    by_cases hcond : ((d + B * qNext == v) && decide (|d| ≤ M) && (pz * qp == d)) = true
    · rw [ite_eq_left hcond] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hdv, hdM⟩, hpq⟩
      cases hrec : extractModPQuot pz B halfB M n qNext with
      | none => rw [hrec] at h; simp at h
      | some qs' =>
        rw [hrec] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hev', hbnd'⟩ := extractModPQuot_sound hM n qNext qs' hrec
        have hpoly : Polynomial.C pz * listToPolyInt (qp :: qs') =
            Polynomial.C d + Polynomial.X * (Polynomial.C pz * listToPolyInt qs') := by
          dsimp only [listToPolyInt]
          rw [mul_add, ← Polynomial.C_mul, hpq, mul_left_comm]
        rw [hpoly]
        refine ⟨?_, ?_⟩
        · rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
              Polynomial.eval_X, hev', hdv]
        · intro i
          cases i with
          | zero =>
            rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
                add_zero]
            exact hdM
          | succ k =>
            rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add]
            exact hbnd' k
    · rw [ite_eq_right hcond] at h; simp at h

lemma map_C_natCast_mul_mod_p (p : ℕ) (Q : Polynomial ℤ) :
    (Polynomial.C (p : ℤ) * Q).map (Int.castRingHom (ZMod p)) = 0 := by
  simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast,
    CharP.cast_eq_zero (ZMod p) p, Polynomial.C_0, zero_mul]

lemma leadingCoeff_listToPolyInt_mod_p_ne_zero {p : ℕ} [Fact p.Prime] {as : List ℤ} {degP : ℕ}
    (hlen : as.length = degP + 1)
    (hmod : (as.getD degP 0 % (p : ℤ)) ≠ 0) :
    ((listToPolyInt as).leadingCoeff : ZMod p) ≠ 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hcast_ne : ((as.getD degP 0 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hc : ((as.getD degP 0 % (p : ℤ) : ℤ) : ZMod p) = 0 := by
      rw [intCast_emod_zmod, h0]
    have hdvd : (p : ℤ) ∣ (as.getD degP 0 % (p : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
    have hpz : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp_pos
    have hge : 0 ≤ as.getD degP 0 % (p : ℤ) := Int.emod_nonneg _ hpz.ne'
    have hlt : as.getD degP 0 % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpz
    have hle := Int.le_of_dvd (lt_of_le_of_ne hge hmod.symm) hdvd
    omega
  have hc_ne : as.getD degP 0 ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero] at hcast_ne; exact hcast_ne rfl
  have hdeg_le : (listToPolyInt as).natDegree ≤ degP := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    exact coeff_listToPolyInt_eq_zero_of_ge as (by omega)
  have hcoeff_d : (listToPolyInt as).coeff degP = as.getD degP 0 :=
    coeff_listToPolyInt_eq_getD as degP
  have hdeg_eq : (listToPolyInt as).natDegree = degP :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg_le (by rwa [hcoeff_d])
  rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_d]
  exact hcast_ne

def checkListAbsLe (M : ℤ) (xs : List ℤ) : Bool :=
  xs.all (fun c => decide (|c| ≤ M))

def checkModPBezout (p : ℕ) (P_list Q_list S_list T_list : List ℤ) : Bool :=
  let pz : ℤ := (p : ℤ)
  match P_list.length with
  | 0 => false
  | degP + 1 =>
    if (P_list.getD degP 0 % pz) == 0 then false
    else
      let Pm := modPList pz P_list
      let Qm := modPList pz Q_list
      let L := max S_list.length T_list.length + 1
      let M : ℤ := (L : ℤ) * pz * pz + (L : ℤ) * pz * pz + 1
      let B : ℤ := Int.ofNat (2 ^ 38)
      let halfB : ℤ := Int.ofNat (2 ^ 37)
      let N : ℕ := max (S_list.length + Pm.length) (T_list.length + Qm.length) + 2
      decide (0 ≤ pz) &&
      checkListAbsLe pz Pm && checkListAbsLe pz Qm &&
      checkListAbsLe pz S_list && checkListAbsLe pz T_list &&
      decide (2 * (M + M) < B) &&
      let V := evalListInt B S_list * evalListInt B Pm +
               evalListInt B T_list * evalListInt B Qm - 1
      (extractModPQuot pz B halfB M N V).isSome

/-- **One-Line Computable GMP-Kronecker Mod-`p` Common-Root Exclusion (`0 sorry`):** -/
theorem no_common_complex_root_of_kronecker_mod_p
    {p : ℕ} [Fact p.Prime]
    {P_list Q_list S_list T_list : List ℤ} {u_star : ℂ}
    (hP_root : Polynomial.aeval u_star (listToPolyInt P_list) = 0)
    (hQ_root : Polynomial.aeval u_star (listToPolyInt Q_list) = 0)
    (hchk : checkModPBezout p P_list Q_list S_list T_list = true) :
    False := by
  unfold checkModPBezout at hchk
  cases hlen : P_list.length with
  | zero => rw [hlen] at hchk; simp at hchk
  | succ degP =>
    rw [hlen] at hchk
    dsimp only at hchk
    set pz : ℤ := (p : ℤ)
    by_cases hlc0 : (P_list.getD degP 0 % pz == 0) = true
    · rw [ite_eq_left hlc0] at hchk; simp at hchk
    · rw [ite_eq_right hlc0] at hchk
      have hlc_mod : P_list.getD degP 0 % pz ≠ 0 := fun h => hlc0 (beq_iff_eq.mpr h)
      have hP_lc : ((listToPolyInt P_list).leadingCoeff : ZMod p) ≠ 0 :=
        leadingCoeff_listToPolyInt_mod_p_ne_zero hlen hlc_mod
      set Pm := modPList pz P_list
      set Qm := modPList pz Q_list
      set L := max S_list.length T_list.length + 1
      set M : ℤ := (L : ℤ) * pz * pz + (L : ℤ) * pz * pz + 1
      set B : ℤ := Int.ofNat (2 ^ 38)
      set halfB : ℤ := Int.ofNat (2 ^ 37)
      set N : ℕ := max (S_list.length + Pm.length) (T_list.length + Qm.length) + 2
      set V : ℤ := evalListInt B S_list * evalListInt B Pm +
                   evalListInt B T_list * evalListInt B Qm - 1
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨hpz0, bPm⟩, bQm⟩, bS⟩, bT⟩, hB⟩, ⟨qs, hqs⟩⟩
      have hM0 : 0 ≤ M := by
        dsimp only [M]; positivity
      obtain ⟨hev_q, hbnd_q⟩ := extractModPQuot_sound hM0 N V qs hqs
      let LHS : Polynomial ℤ :=
        listToPolyInt S_list * listToPolyInt Pm +
          listToPolyInt T_list * listToPolyInt Qm - 1
      have hdegS : PolyDegLt L (listToPolyInt S_list) :=
        polyDegLt_listToPolyInt S_list (by dsimp [L]; omega)
      have hdegT : PolyDegLt L (listToPolyInt T_list) :=
        polyDegLt_listToPolyInt T_list (by dsimp [L]; omega)
      have hbnd_LHS : PolyCoeffBound M LHS := by
        have h1 := polyCoeffBound_mul hdegS
          (polyCoeffBound_listToPolyInt hpz0 S_list bS)
          (polyCoeffBound_listToPolyInt hpz0 Pm bPm) hpz0 hpz0
        have h2 := polyCoeffBound_mul hdegT
          (polyCoeffBound_listToPolyInt hpz0 T_list bT)
          (polyCoeffBound_listToPolyInt hpz0 Qm bQm) hpz0 hpz0
        have h3 : PolyCoeffBound 1 (1 : Polynomial ℤ) := by
          simpa using polyCoeffBound_C (1 : ℤ)
        exact polyCoeffBound_sub (polyCoeffBound_add h1 h2) h3
      have hev_LHS : LHS.eval B = (Polynomial.C pz * listToPolyInt qs).eval B := by
        rw [hev_q]
        dsimp only [LHS, V]
        simp [eval_listToPolyInt]
      have hLHS_eq : LHS = Polynomial.C pz * listToPolyInt qs :=
        polyInt_eq_of_kronecker hM0 hM0 hB hbnd_LHS hbnd_q hev_LHS
      let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
      have hmap0 := congrArg (Polynomial.map φ) hLHS_eq
      rw [map_C_natCast_mul_mod_p p] at hmap0
      dsimp only [LHS, φ] at hmap0
      rw [show Pm = modPList (p : ℤ) P_list from rfl,
          show Qm = modPList (p : ℤ) Q_list from rfl] at hmap0
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_one, map_listToPolyInt_modPList] at hmap0
      have hbez := sub_eq_zero.mp hmap0
      exact no_common_complex_root_of_mod_p_coprime hP_root hQ_root hP_lc hbez

/-! ## 4. Computable Euclidean-Quotient Verifier for `doubleFixedPseudoRemT` Over `(ZMod p)[u][t]` -/

private lemma coeff_mul_eq_zero_of_gt {R : Type*} [CommRing R]
    {A B : Polynomial R} {a b : ℕ}
    (hA : ∀ i > a, A.coeff i = 0) (hB : ∀ j > b, B.coeff j = 0) :
    ∀ n > a + b, (A * B).coeff n = 0 := by
  intro n hn
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases ha : a < x.1
  · rw [hA x.1 ha, zero_mul]
  · have hb : b < x.2 := by omega
    rw [hB x.2 hb, mul_zero]

lemma fixedPseudoRem_mod_div_exists {R : Type*} [CommRing R]
    (q H : Polynomial R) (degH boundU : ℕ) :
    ∃ Q₁ : Polynomial R,
      fixedPseudoRem q H degH boundU + Q₁ * H =
        Polynomial.C ((H.coeff degH) ^ (descSchedule degH boundU).length) * q := by
  unfold fixedPseudoRem
  generalize descSchedule degH boundU = pwrs
  induction pwrs generalizing q with
  | nil =>
    refine ⟨0, ?_⟩
    dsimp only [fixedPseudoRemDesc, List.length_nil]
    rw [pow_zero, Polynomial.C_1, one_mul, zero_mul, add_zero]
  | cons up pwrs ih =>
    dsimp only [fixedPseudoRemDesc, List.length_cons]
    obtain ⟨Q₁', hQ₁'⟩ := ih (fixedPseudoRemStep q H degH up)
    refine ⟨Q₁' + Polynomial.C ((H.coeff degH) ^ pwrs.length) *
      Polynomial.monomial (up - degH) (q.coeff up), ?_⟩
    calc fixedPseudoRemDesc H degH pwrs (fixedPseudoRemStep q H degH up) +
          (Q₁' + Polynomial.C ((H.coeff degH) ^ pwrs.length) *
            Polynomial.monomial (up - degH) (q.coeff up)) * H
        = (fixedPseudoRemDesc H degH pwrs (fixedPseudoRemStep q H degH up) + Q₁' * H) +
            Polynomial.C ((H.coeff degH) ^ pwrs.length) *
              (Polynomial.monomial (up - degH) (q.coeff up) * H) := by ring
      _ = Polynomial.C ((H.coeff degH) ^ pwrs.length) *
            (fixedPseudoRemStep q H degH up +
              Polynomial.monomial (up - degH) (q.coeff up) * H) := by
            rw [hQ₁', mul_add]
      _ = Polynomial.C ((H.coeff degH) ^ (pwrs.length + 1)) * q := by
            unfold fixedPseudoRemStep
            rw [sub_add_cancel, ← mul_assoc, ← Polynomial.C_mul, pow_succ]

theorem fixedPseudoRem_eq_of_div {F : Type*} [Field F]
    {q H rem : Polynomial F} {degH boundU : ℕ}
    (hq : ∀ i > boundU, q.coeff i = 0)
    (hH_deg : ∀ i > degH, H.coeff i = 0)
    (hH_lc : H.coeff degH ≠ 0)
    (hrem_deg : ∀ i ≥ degH, rem.coeff i = 0)
    {Q : Polynomial F}
    (hdiv : rem + Q * H =
      Polynomial.C ((H.coeff degH) ^ (descSchedule degH boundU).length) * q) :
    fixedPseudoRem q H degH boundU = rem := by
  obtain ⟨Q₁, hQ₁⟩ := fixedPseudoRem_mod_div_exists q H degH boundU
  have hfp_deg := fixedPseudoRem_coeff_eq_zero hq hH_deg
  have hdiff : fixedPseudoRem q H degH boundU - rem = (Q - Q₁) * H := by
    calc fixedPseudoRem q H degH boundU - rem
        = (fixedPseudoRem q H degH boundU + Q₁ * H) - (rem + Q * H) + (Q - Q₁) * H := by ring
      _ = (Q - Q₁) * H := by rw [hQ₁, hdiv, sub_self, zero_add]
  have hH_ne : H ≠ 0 := fun h0 => hH_lc (by rw [h0, Polynomial.coeff_zero])
  have hH_nd : H.natDegree = degH := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hH_deg
    · exact hH_lc
  by_contra hne
  have hdiff_ne : fixedPseudoRem q H degH boundU - rem ≠ 0 := sub_ne_zero.mpr hne
  have hQ_ne : Q - Q₁ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdiff; exact hdiff_ne hdiff
  have hprod_ne : (Q - Q₁) * H ≠ 0 := mul_ne_zero hQ_ne hH_ne
  let d := ((Q - Q₁) * H).natDegree
  have hd_ge : degH ≤ d := by
    dsimp only [d]
    rw [Polynomial.natDegree_mul hQ_ne hH_ne, hH_nd]
    omega
  have hlc_ne : ((Q - Q₁) * H).coeff d ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hprod_ne
  have hlc_z : ((Q - Q₁) * H).coeff d = 0 := by
    rw [← hdiff, Polynomial.coeff_sub, hfp_deg d hd_ge, hrem_deg d hd_ge, sub_self]
  exact hlc_ne hlc_z

def powModInt (a : ℤ) : ℕ → ℤ → ℤ
  | 0, pz => 1 % pz
  | e + 1, pz => (powModInt a e pz * a) % pz

lemma cast_powModInt (p : ℕ) (a : ℤ) :
    ∀ e : ℕ, ((powModInt a e (p : ℤ) : ℤ) : ZMod p) = (a : ZMod p) ^ e
  | 0 => by
    unfold powModInt
    rw [intCast_emod_zmod, Int.cast_one, pow_zero]
  | e + 1 => by
    unfold powModInt
    rw [intCast_emod_zmod, Int.cast_mul, cast_powModInt p a e, pow_succ]

def checkDFStepEntryModP (pz B halfB M : ℤ) (N_u Du degD pwr degH : ℕ)
    (scale H_val : ℤ) (D_vals res_vals : List ℤ)
    (k : ℕ) (qr : List ℤ × List ℤ) : Bool :=
  let Qk := qr.1
  let remk := qr.2
  decide (remk.length ≤ degH) &&
  decide (Qk.length ≤ Du) &&
  checkListAbsLe pz Qk &&
  checkListAbsLe pz remk &&
  let raw_val := D_vals.getD degD 0 * res_vals.getD k 0 -
    (if pwr - degD ≤ k then res_vals.getD pwr 0 * D_vals.getD (k - (pwr - degD)) 0 else 0)
  let diff_val := evalListInt B remk + evalListInt B Qk * H_val - scale * raw_val
  (extractModPQuot pz B halfB M N_u diff_val).isSome

def checkDFStepEntriesAux (pz B halfB M : ℤ) (N_u Du degD pwr degH : ℕ)
    (scale H_val : ℤ) (D_vals res_vals : List ℤ) :
    ℕ → List (List ℤ × List ℤ) → Bool
  | _, [] => true
  | k, qr :: qrs =>
    checkDFStepEntryModP pz B halfB M N_u Du degD pwr degH scale H_val D_vals res_vals k qr &&
    checkDFStepEntriesAux pz B halfB M N_u Du degD pwr degH scale H_val D_vals res_vals (k + 1) qrs

lemma checkDFStepEntriesAux_get {pz B halfB M : ℤ} {N_u Du degD pwr degH : ℕ}
    {scale H_val : ℤ} {D_vals res_vals : List ℤ} :
    ∀ (base : ℕ) (qrs : List (List ℤ × List ℤ)),
      checkDFStepEntriesAux pz B halfB M N_u Du degD pwr degH scale H_val D_vals res_vals base qrs = true →
      ∀ idx < qrs.length,
        checkDFStepEntryModP pz B halfB M N_u Du degD pwr degH scale H_val D_vals res_vals
          (base + idx) (qrs.getD idx ([], [])) = true
  | _, [], _, idx, hlt => by simp at hlt
  | base, qr :: qrs, h, 0, _ => by
    unfold checkDFStepEntriesAux at h
    simp only [Bool.and_eq_true] at h
    simpa [List.getD] using h.1
  | base, qr :: qrs, h, i + 1, hlt => by
    unfold checkDFStepEntriesAux at h
    simp only [Bool.and_eq_true] at h
    have hsub : i < qrs.length := by simp at hlt; omega
    have hrec := checkDFStepEntriesAux_get (base + 1) qrs h.2 i hsub
    have hidx : base + 1 + i = base + (i + 1) := by omega
    rw [hidx] at hrec
    simpa [List.getD] using hrec

def checkDFDescModP (pz : ℤ) (Dm : List (List ℤ)) (degD : ℕ)
    (Hm : List ℤ) (degH maxUDiv : ℕ) :
    List ℕ → ℕ → List (List ℤ) → List (List (List ℤ × List ℤ)) → List (List ℤ) → Bool
  | [], _, res_m, [], out_rows => res_m == out_rows
  | [], _, _, _ :: _, _ => false
  | _ :: _, _, _, [], _ => false
  | pwr :: pwrs, curU, res_m, step_cert :: rest_cert, out_rows =>
    let Lu := (descSchedule degH (curU + maxUDiv)).length
    let scale := powModInt (Hm.getD degH 0) Lu pz
    let Du := max (curU + maxUDiv + 2) (max (curU + 1) (maxUDiv + 1))
    let M : ℤ := pz + (Du : ℤ) * pz * pz + pz * ((Du : ℤ) * pz * pz + (Du : ℤ) * pz * pz)
    let B : ℤ := Int.ofNat (2 ^ 44)
    let halfB : ℤ := Int.ofNat (2 ^ 43)
    let Nu : ℕ := 2 * Du + degH + 4
    let H_val := evalListInt B Hm
    let D_vals := Dm.map (evalListInt B)
    let res_vals := res_m.map (evalListInt B)
    decide (degD ≤ pwr) &&
    decide (step_cert.length = pwr) &&
    decide (|scale| ≤ pz) &&
    decide (2 * (M + M) < B) &&
    checkDFStepEntriesAux pz B halfB M Nu Du degD pwr degH scale H_val D_vals res_vals 0 step_cert &&
    checkDFDescModP pz Dm degD Hm degH maxUDiv pwrs (degH - 1)
      (step_cert.map Prod.snd) rest_cert out_rows

def checkDoubleFixedCertModP (p : ℕ)
    (P_rows D_rows : List (List ℤ)) (degD boundT : ℕ)
    (H_list : List ℤ) (degH maxUPoly maxUDiv : ℕ)
    (cert : List (List (List ℤ × List ℤ))) (out_rows : List (List ℤ)) : Bool :=
  let pz : ℤ := (p : ℤ)
  let Pm := P_rows.map (modPList pz)
  let Dm := D_rows.map (modPList pz)
  let Hm := modPList pz H_list
  decide (0 < degH) &&
  decide (0 ≤ pz) &&
  decide (Pm.length ≤ boundT + 1) &&
  decide (Dm.length ≤ degD + 1) &&
  decide (Hm.length = degH + 1) &&
  ((Hm.getD degH 0 % pz) != 0) &&
  checkListAbsLe pz Hm &&
  Pm.all (fun r => decide (r.length ≤ maxUPoly + 1) && checkListAbsLe pz r) &&
  Dm.all (fun r => decide (r.length ≤ maxUDiv + 1) && checkListAbsLe pz r) &&
  checkDFDescModP pz Dm degD Hm degH maxUDiv (descSchedule degD boundT) maxUPoly Pm cert out_rows

private lemma evalListInt_map_getD (B : ℤ) (rows : List (List ℤ)) (k : ℕ) :
    (rows.map (evalListInt B)).getD k 0 = (listToPolyInt (rows.getD k [])).eval B := by
  induction rows generalizing k with
  | nil => simp [List.getD, listToPolyInt]
  | cons r rs ih =>
    cases k with
    | zero => simp [List.getD, eval_listToPolyInt]
    | succ j => simpa [List.getD] using ih j

private lemma rows_all_getD_bounds {pz : ℤ} (hpz : 0 ≤ pz) {maxU : ℕ} {rows : List (List ℤ)}
    (hall : (rows.all (fun r => decide (r.length ≤ maxU + 1) && checkListAbsLe pz r)) = true) :
    ∀ k : ℕ, (rows.getD k []).length ≤ maxU + 1 ∧
      PolyCoeffBound pz (listToPolyInt (rows.getD k [])) := by
  induction rows with
  | nil =>
    intro k; simp only [List.getD, List.getElem?_nil, Option.getD_none, List.length_nil,
      Nat.zero_le, true_and, listToPolyInt]
    exact polyCoeffBound_zero hpz
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    intro k
    cases k with
    | zero =>
      simpa [List.getD] using ⟨hall.1.1, polyCoeffBound_listToPolyInt hpz r hall.1.2⟩
    | succ j =>
      simpa [List.getD] using ih hall.2 j

/-- **Computable GMP-Kronecker Verification of `doubleFixedPseudoRemT` Over `ZMod p` (`0 sorry`):** -/
theorem doubleFixedPseudoRemT_mod_p_eq_of_cert
    {p : ℕ} [Fact p.Prime]
    {P_rows D_rows : List (List ℤ)} {degD boundT : ℕ}
    {H_list : List ℤ} {degH maxUPoly maxUDiv : ℕ}
    {cert : List (List (List ℤ × List ℤ))} {out_rows : List (List ℤ)}
    (hchk : checkDoubleFixedCertModP p P_rows D_rows degD boundT
      H_list degH maxUPoly maxUDiv cert out_rows = true) :
    (doubleFixedPseudoRemT
        (listToPolyInt2 P_rows) (listToPolyInt2 D_rows) degD boundT
        (listToPolyInt H_list) degH maxUPoly maxUDiv).map
      (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
      (listToPolyInt2 out_rows).map
        (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let φ2 : Polynomial ℤ →+* Polynomial (ZMod p) := Polynomial.mapRingHom φ
  rw [doubleFixedPseudoRemT_map_comm φ, ← map2_listToPolyInt2_modPList p P_rows,
      ← map2_listToPolyInt2_modPList p D_rows, ← map_listToPolyInt_modPList p H_list]
  unfold checkDoubleFixedCertModP at hchk
  set pz : ℤ := (p : ℤ)
  set Pm := P_rows.map (modPList pz)
  set Dm := D_rows.map (modPList pz)
  set Hm := modPList pz H_list
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdegH_pos, hpz0⟩, hPm_len⟩, _hDm_len⟩, hHm_len⟩, hHlc_mod⟩, bHm⟩, aPm⟩, aDm⟩, hdesc⟩
  have hDm_b := rows_all_getD_bounds hpz0 aDm
  have hPm_b := rows_all_getD_bounds hpz0 aPm
  let Dp := (listToPolyInt2 Dm).map φ2
  let Hp := (listToPolyInt Hm).map φ
  have hHp_deg : ∀ i > degH, Hp.coeff i = 0 := by
    intro i hi
    dsimp only [Hp]
    have hle : Hm.length ≤ i := by
      have hlen' : Hm.length = degH + 1 := hHm_len
      omega
    rw [Polynomial.coeff_map, coeff_listToPolyInt_eq_zero_of_ge Hm hle, map_zero]
  have hHp_lc : Hp.coeff degH ≠ 0 := by
    dsimp only [Hp]
    rw [Polynomial.coeff_map, coeff_listToPolyInt_eq_getD]
    intro h0
    change (Hm.getD degH 0 : ZMod p) = 0 at h0
    have hc : ((Hm.getD degH 0 % (p : ℤ) : ℤ) : ZMod p) = 0 := by
      rw [intCast_emod_zmod, h0]
    have hdvd : (p : ℤ) ∣ (Hm.getD degH 0 % pz) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hpz_pos : (0 : ℤ) < pz := Nat.cast_pos.mpr hp_pos
    have hge : 0 ≤ Hm.getD degH 0 % pz := Int.emod_nonneg _ hpz_pos.ne'
    have hlt : Hm.getD degH 0 % pz < pz := Int.emod_lt_of_pos _ hpz_pos
    have hle := Int.le_of_dvd (lt_of_le_of_ne hge (Ne.symm hHlc_mod)) hdvd
    omega
  have hDp_u : ∀ j : ℕ, ∀ i > maxUDiv, (Dp.coeff j).coeff i = 0 := by
    intro j i hi
    dsimp only [Dp]
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
        coeff_listToPolyInt2_eq_getD,
        coeff_listToPolyInt_eq_zero_of_ge _ (le_trans (hDm_b j).1 (by omega)), map_zero]
  unfold doubleFixedPseudoRemT
  -- Induct along `pwrs := descSchedule degD boundT`:
  have hmain : ∀ (pwrs : List ℕ) (curU : ℕ) (res_m : List (List ℤ))
      (c_list : List (List (List ℤ × List ℤ))),
      (∀ k : ℕ, (res_m.getD k []).length ≤ curU + 1 ∧
        PolyCoeffBound pz (listToPolyInt (res_m.getD k []))) →
      checkDFDescModP pz Dm degD Hm degH maxUDiv pwrs curU res_m c_list out_rows = true →
      doubleFixedDesc Dp degD Hp degH maxUDiv pwrs curU ((listToPolyInt2 res_m).map φ2) =
        (listToPolyInt2 out_rows).map φ2 := by
    intro pwrs
    induction pwrs with
    | nil =>
      intro curU res_m c_list _ h
      cases c_list with
      | nil =>
        unfold checkDFDescModP at h
        rw [beq_iff_eq.mp h]
        rfl
      | cons _ _ =>
        unfold checkDFDescModP at h; simp at h
    | cons pwr pwrs ih =>
      intro curU res_m c_list hres_b h
      cases c_list with
      | nil => unfold checkDFDescModP at h; simp at h
      | cons step_cert rest_cert =>
        unfold checkDFDescModP at h
        dsimp only at h
        set Lu := (descSchedule degH (curU + maxUDiv)).length
        set scale := powModInt (Hm.getD degH 0) Lu pz
        set Du := max (curU + maxUDiv + 2) (max (curU + 1) (maxUDiv + 1))
        set M : ℤ := pz + (Du : ℤ) * pz * pz + pz * ((Du : ℤ) * pz * pz + (Du : ℤ) * pz * pz)
        set B : ℤ := Int.ofNat (2 ^ 44)
        set halfB : ℤ := Int.ofNat (2 ^ 43)
        set Nu : ℕ := 2 * Du + degH + 4
        set H_val := evalListInt B Hm
        set D_vals := Dm.map (evalListInt B)
        set res_vals := res_m.map (evalListInt B)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨⟨hge_pwr, hsc_len⟩, hsc_abs⟩, hB⟩, hentries⟩, hrest⟩
        have hstep_eq : doubleFixedStep ((listToPolyInt2 res_m).map φ2) Dp degD pwr
            Hp degH (curU + maxUDiv) =
            (listToPolyInt2 (step_cert.map Prod.snd)).map φ2 := by
          dsimp only [doubleFixedStep]
          have hsum_rhs : (listToPolyInt2 (step_cert.map Prod.snd)).map φ2 =
              ∑ k ∈ Finset.range pwr,
                Polynomial.monomial k
                  ((listToPolyInt ((step_cert.getD k ([], [])).2)).map φ) := by
            apply Polynomial.ext; intro k
            rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, coeff_listToPolyInt2_eq_getD,
                Polynomial.finsetSum_coeff]
            by_cases hk : k < pwr
            · rw [Finset.sum_eq_single k]
              · have hk_lt : k < step_cert.length := by omega
                have hget : (step_cert.map Prod.snd).getD k [] = (step_cert.getD k ([], [])).2 := by
                  simp [List.getD, List.getElem?_eq_getElem hk_lt]
                rw [hget, Polynomial.coeff_monomial_same]
              · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
              · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
            · have hnone : (step_cert.map Prod.snd)[k]? = none :=
                List.getElem?_eq_none (by simp [hsc_len]; omega)
              simp only [List.getD, hnone, Option.getD_none, listToPolyInt, Polynomial.map_zero]
              refine (Finset.sum_eq_zero fun j hj => ?_).symm
              rw [Finset.mem_range] at hj
              have hne : j ≠ k := by omega
              simp [Polynomial.coeff_monomial, hne]
          rw [hsum_rhs]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          congr 1
          have hent := checkDFStepEntriesAux_get 0 step_cert hentries k (by omega)
          rw [zero_add] at hent
          unfold checkDFStepEntryModP at hent
          dsimp only at hent
          set Qk := (step_cert.getD k ([], [])).1
          set remk := (step_cert.getD k ([], [])).2
          simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hent
          rcases hent with ⟨⟨⟨⟨hrem_len, hQ_len⟩, bQk⟩, bremk⟩, ⟨qs, hqs⟩⟩
          have hM0 : 0 ≤ M := by dsimp only [M]; positivity
          obtain ⟨hev_q, hbnd_q⟩ := extractModPQuot_sound hM0 Nu _ qs hqs
          let RawZ : Polynomial ℤ :=
            listToPolyInt (Dm.getD degD []) * listToPolyInt (res_m.getD k []) -
              (if pwr - degD ≤ k then
                listToPolyInt (res_m.getD pwr []) * listToPolyInt (Dm.getD (k - (pwr - degD)) [])
              else 0)
          let DiffZ : Polynomial ℤ :=
            listToPolyInt remk + listToPolyInt Qk * listToPolyInt Hm -
              Polynomial.C scale * RawZ
          have hbnd_Diff : PolyCoeffBound M DiffZ := by
            have h1 := polyCoeffBound_listToPolyInt hpz0 remk bremk
            have h2 := polyCoeffBound_mul (polyDegLt_listToPolyInt Qk hQ_len)
              (polyCoeffBound_listToPolyInt hpz0 Qk bQk)
              (polyCoeffBound_listToPolyInt hpz0 Hm bHm) hpz0 hpz0
            have hdD : PolyDegLt Du (listToPolyInt (Dm.getD degD [])) :=
              polyDegLt_listToPolyInt _ (le_trans (hDm_b degD).1 (by dsimp [Du]; omega))
            have hdR : PolyDegLt Du (listToPolyInt (res_m.getD pwr [])) :=
              polyDegLt_listToPolyInt _ (le_trans (hres_b pwr).1 (by dsimp [Du]; omega))
            have hmA := polyCoeffBound_mul hdD (hDm_b degD).2 (hres_b k).2 hpz0 hpz0
            have hmB : PolyCoeffBound ((Du : ℤ) * pz * pz)
                (if pwr - degD ≤ k then
                  listToPolyInt (res_m.getD pwr []) * listToPolyInt (Dm.getD (k - (pwr - degD)) [])
                else 0) := by
              split_ifs
              · exact polyCoeffBound_mul hdR (hres_b pwr).2 (hDm_b _).2 hpz0 hpz0
              · exact polyCoeffBound_zero (by positivity)
            have hRawB := polyCoeffBound_sub hmA hmB
            have hscB : PolyCoeffBound pz (Polynomial.C scale) :=
              polyCoeffBound_of_le (polyCoeffBound_C scale) hsc_abs
            have hCdeg : PolyDegLt 1 (Polynomial.C scale) := polyDegLt_C scale le_rfl
            have h3 := polyCoeffBound_mul hCdeg hscB hRawB hpz0 (by positivity)
            simp only [Nat.cast_one, one_mul] at h3
            exact polyCoeffBound_sub (polyCoeffBound_add h1 h2) h3
          have hev_Diff : DiffZ.eval B = (Polynomial.C pz * listToPolyInt qs).eval B := by
            rw [hev_q]
            dsimp only [DiffZ, RawZ, H_val, D_vals, res_vals]
            simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, eval_listToPolyInt, evalListInt_map_getD]
            split_ifs <;> simp [eval_listToPolyInt]
          have hDiff_eq : DiffZ = Polynomial.C pz * listToPolyInt qs :=
            polyInt_eq_of_kronecker hM0 hM0 hB hbnd_Diff hbnd_q hev_Diff
          have hmap0 := congrArg (Polynomial.map φ) hDiff_eq
          rw [map_C_natCast_mul_mod_p p] at hmap0
          dsimp only [DiffZ] at hmap0
          rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
              Polynomial.map_mul, Polynomial.map_C] at hmap0
          have hmod_id := sub_eq_zero.mp hmap0
          -- Match `RawZ.map φ` to `(fixedPseudoRemStep ((listToPolyInt2 res_m).map φ2) Dp degD pwr).coeff k`:
          have hRaw_map : RawZ.map φ =
              (fixedPseudoRemStep ((listToPolyInt2 res_m).map φ2) Dp degD pwr).coeff k := by
            unfold fixedPseudoRemStep
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            have hmon : (Polynomial.monomial (pwr - degD)
                (((listToPolyInt2 res_m).map φ2).coeff pwr) * Dp).coeff k =
                if pwr - degD ≤ k then
                  (((listToPolyInt2 res_m).map φ2).coeff pwr) * Dp.coeff (k - (pwr - degD))
                else 0 := by
              rw [Polynomial.coeff_mul]
              by_cases hsk : pwr - degD ≤ k
              · simp only [hsk, ↓reduceIte]
                rw [Finset.sum_eq_single (pwr - degD, k - (pwr - degD))]
                · simp
                · intro x hx hne
                  rw [Finset.mem_antidiagonal] at hx
                  have hne1 : pwr - degD ≠ x.1 := by
                    intro heq; apply hne; ext; exact heq.symm; dsimp; omega
                  simp [Polynomial.coeff_monomial, hne1]
                · intro hnot; exfalso; apply hnot; rw [Finset.mem_antidiagonal]; dsimp; omega
              · simp only [hsk, ↓reduceIte]
                refine Finset.sum_eq_zero fun x hx => ?_
                rw [Finset.mem_antidiagonal] at hx
                have hne1 : pwr - degD ≠ x.1 := by omega
                simp [Polynomial.coeff_monomial, hne1]
            rw [hmon]
            dsimp only [RawZ, Dp, φ2]
            simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.coeff_map,
              Polynomial.coe_mapRingHom, coeff_listToPolyInt2_eq_getD]
            split_ifs <;> simp
          have hscale_eq : φ scale = (Hp.coeff degH) ^ Lu := by
            dsimp only [scale, Hp, φ, pz]
            simp only [Int.coe_castRingHom, cast_powModInt,
              Polynomial.coeff_map, coeff_listToPolyInt_eq_getD]
          rw [hRaw_map, hscale_eq] at hmod_id
          have hraw_deg : ∀ i > curU + maxUDiv,
              ((fixedPseudoRemStep ((listToPolyInt2 res_m).map φ2) Dp degD pwr).coeff k).coeff i = 0 := by
            rw [← hRaw_map]
            intro i hi
            rw [Polynomial.coeff_map]
            dsimp only [RawZ]
            rw [Polynomial.coeff_sub]
            have h1 : (listToPolyInt (Dm.getD degD []) * listToPolyInt (res_m.getD k [])).coeff i = 0 := by
              rw [mul_comm]
              exact coeff_mul_eq_zero_of_gt
                (fun a ha => coeff_listToPolyInt_eq_zero_of_ge _ (le_trans (hres_b k).1 ha))
                (fun b hb => coeff_listToPolyInt_eq_zero_of_ge _ (le_trans (hDm_b degD).1 hb)) i hi
            have h2 : (if pwr - degD ≤ k then
                listToPolyInt (res_m.getD pwr []) * listToPolyInt (Dm.getD (k - (pwr - degD)) [])
              else 0).coeff i = 0 := by
              split_ifs
              · exact coeff_mul_eq_zero_of_gt
                  (fun a ha => coeff_listToPolyInt_eq_zero_of_ge _ (le_trans (hres_b pwr).1 ha))
                  (fun b hb => coeff_listToPolyInt_eq_zero_of_ge _ (le_trans (hDm_b _).1 hb)) i hi
              · simp
            rw [h1, h2, sub_self, map_zero]
          have hrem_deg : ∀ i ≥ degH, ((listToPolyInt remk).map φ).coeff i = 0 := by
            intro i hi
            rw [Polynomial.coeff_map, coeff_listToPolyInt_eq_zero_of_ge remk (le_trans hrem_len hi),
                map_zero]
          exact fixedPseudoRem_eq_of_div hraw_deg hHp_deg hHp_lc hrem_deg hmod_id
        dsimp only [doubleFixedDesc]
        rw [hstep_eq]
        refine ih (degH - 1) (step_cert.map Prod.snd) rest_cert ?_ hrest
        intro k
        by_cases hk : k < step_cert.length
        · have hget : (step_cert.map Prod.snd).getD k [] = (step_cert.getD k ([], [])).2 := by
            simp [List.getD, List.getElem?_eq_getElem hk]
          rw [hget]
          have hent := checkDFStepEntriesAux_get 0 step_cert hentries k hk
          rw [zero_add] at hent
          unfold checkDFStepEntryModP at hent
          dsimp only at hent
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hent
          exact ⟨by omega, polyCoeffBound_listToPolyInt hpz0 _ hent.1.2⟩
        · have hnone : (step_cert.map Prod.snd)[k]? = none :=
            List.getElem?_eq_none (by simp; omega)
          simp only [List.getD, hnone, Option.getD_none, List.length_nil, Nat.zero_le,
            true_and, listToPolyInt]
          exact polyCoeffBound_zero hpz0
  exact hmain (descSchedule degD boundT) maxUPoly Pm cert hPm_b hdesc

end Saari.EqualMass
