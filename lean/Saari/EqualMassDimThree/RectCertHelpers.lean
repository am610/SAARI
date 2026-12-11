import Saari.EqualMassDimThree.RectModBridge

/-!
# Equal-Mass `d = 3`: Reusable Helpers for Rectangle Certificate Modules (`0 sorry`)

Provides compact, zero-duplication lemmas shared across `Saari.EqualMassDimThree.RectCertsBase`,
`Saari.EqualMassDimThree.RectCertsP`, and `Saari.EqualMassDimThree.RectCertsQ`:
1. `knownUWithExtraPoly` (combining `knownUFactorPoly` with a branch-nonzero polynomial factor),
2. `no_common_complex_root_of_kronecker_mod_p_map` & `doubleFixedChainStep` / `doubleFixedChainFinal`
   for chained `doubleFixedPseudoRemT` reductions over `ℤ[u][t]` certified modulo `p`,
3. `HasPolyMajorant (Polynomial (Polynomial (Polynomial ℤ)))` (`t`-degree tracker) and
   `bqPoly3_eq_of_packX` (`X ↦ Y ^ Dt` Kronecker injection into `ℤ[u][Y]`) for 3-variable `(u, t, X)`
   critical-locus certificates.
-/

open Set
open scoped Polynomial

namespace Saari.EqualMass

/-! ## 1. Known `u`-Factor with Branch-Nonzero Extra Polynomial Factor -/

noncomputable def knownUWithExtraPoly (c : ℤ) (e0 e1 e2 e3 esq ek : ℕ)
    (extra : List ℤ) (e_ext : ℕ) : Polynomial ℤ :=
  knownUFactorPoly c e0 e1 e2 e3 esq ek * listToPolyInt extra ^ e_ext

def knownUWithExtraMaj (c : ℤ) (e0 e1 e2 e3 esq ek : ℕ)
    (extra : List ℤ) (e_ext : ℕ) : MajPair :=
  majMul (knownUFactorMaj c e0 e1 e2 e3 esq ek) (majPow (listPoly1Maj extra) e_ext)

lemma poly1MajValid_knownUWithExtraPoly (c : ℤ) (e0 e1 e2 e3 esq ek : ℕ)
    (extra : List ℤ) (e_ext : ℕ) :
    Poly1MajValid (knownUWithExtraMaj c e0 e1 e2 e3 esq ek extra e_ext)
      (knownUWithExtraPoly c e0 e1 e2 e3 esq ek extra e_ext) :=
  HasPolyMajorant.valid_mul (R := Polynomial ℤ)
    (poly1MajValid_knownUFactorPoly c e0 e1 e2 e3 esq ek)
    (poly1MajValid_pow (poly1MajValid_listToPolyInt extra) e_ext)

def evalKnownUWithExtra (B c : ℤ) (e0 e1 e2 e3 esq ek : ℕ)
    (extra : List ℤ) (e_ext : ℕ) : ℤ :=
  evalKnownUFactor B c e0 e1 e2 e3 esq ek * evalListInt B extra ^ e_ext

lemma eval_knownUWithExtraPoly (B c : ℤ) (e0 e1 e2 e3 esq ek : ℕ)
    (extra : List ℤ) (e_ext : ℕ) :
    (knownUWithExtraPoly c e0 e1 e2 e3 esq ek extra e_ext).eval B =
      evalKnownUWithExtra B c e0 e1 e2 e3 esq ek extra e_ext := by
  unfold knownUWithExtraPoly evalKnownUWithExtra
  rw [Polynomial.eval_mul, eval_knownUFactorPoly, Polynomial.eval_pow, eval_listToPolyInt]

lemma aeval_knownUWithExtraPoly_ne_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hnsq : u ^ 2 + 2 * u - 1 ≠ 0) {c : ℤ} (hc : c ≠ 0)
    (e0 e1 e2 e3 esq ek : ℕ) (extra : List ℤ) (e_ext : ℕ)
    (hext : e_ext = 0 ∨ Polynomial.aeval (u : ℂ) (listToPolyInt extra) ≠ 0) :
    Polynomial.aeval (u : ℂ) (knownUWithExtraPoly c e0 e1 e2 e3 esq ek extra e_ext) ≠ 0 := by
  unfold knownUWithExtraPoly
  rw [map_mul, map_pow]
  refine mul_ne_zero (aeval_knownUFactorPoly_ne_zero hu hnsq hc e0 e1 e2 e3 esq ek) ?_
  rcases hext with rfl | hne
  · simp
  · exact pow_ne_zero e_ext hne

lemma poly2MajValid_C_listToPolyInt (as : List ℤ) :
    Poly2MajValid (listPoly1Maj as) (Polynomial.C (listToPolyInt as)) := by
  cases as with
  | nil =>
    simp only [listPoly1Maj, List.isEmpty_nil, ↓reduceIte, listToPolyInt, Polynomial.C_0]
    exact HasPolyMajorant.valid_zero (R := Polynomial (Polynomial ℤ))
  | cons c cs =>
    have hpoly : Polynomial.C (listToPolyInt (c :: cs)) = listToPolyInt2 [c :: cs] := by
      simp [listToPolyInt2, listToPolyInt]
    have hm_eq : listPoly1Maj (c :: cs) = listPoly2Maj (c :: cs).length [c :: cs] := by
      simp [listPoly1Maj, listPoly2Maj, evalList2AbsSum]
    rw [hpoly, hm_eq]
    exact poly2MajValid_listToPolyInt2 [c :: cs] (c :: cs).length (Nat.succ_pos _) (by simp)

lemma poly2MajValid_C_mul {p q : MajPair} {x y : Polynomial ℤ}
    (hx : Poly2MajValid p (Polynomial.C x)) (hy : Poly2MajValid q (Polynomial.C y)) :
    Poly2MajValid (majMul p q) (Polynomial.C (x * y)) := by
  rw [Polynomial.C_mul]
  exact HasPolyMajorant.valid_mul (R := Polynomial (Polynomial ℤ)) hx hy

lemma poly2MajValid_C_pow {p : MajPair} {P : Polynomial ℤ}
    (hP : Poly2MajValid p (Polynomial.C P)) :
    ∀ n : ℕ, Poly2MajValid (majPow p n) (Polynomial.C (P ^ n))
  | 0 => by
    rw [pow_zero, Polynomial.C_1]
    exact HasPolyMajorant.valid_one (R := Polynomial (Polynomial ℤ))
  | n + 1 => by
    rw [pow_succ]
    exact poly2MajValid_C_mul (poly2MajValid_C_pow hP n) hP

lemma poly2MajValid_C_int (c : ℤ) :
    Poly2MajValid (if c == 0 then majZero else ⟨1, |c|⟩) (Polynomial.C (Polynomial.C c)) := by
  by_cases hc : c = 0
  · subst hc
    simp only [beq_self_eq_true, ↓reduceIte, Polynomial.C_0]
    exact HasPolyMajorant.valid_zero (R := Polynomial (Polynomial ℤ))
  · have hb : (c == 0) = false := beq_false_of_ne hc
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hlist := poly2MajValid_C_listToPolyInt [c]
    have hpoly : listToPolyInt [c] = Polynomial.C c := by simp [listToPolyInt]
    have hm_eq : listPoly1Maj [c] = ⟨1, |c|⟩ := by
      unfold listPoly1Maj
      have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc
      change ({ d := 1, m := max 1 (|c| + 0) } : MajPair) = ⟨1, |c|⟩
      rw [add_zero, max_eq_right h1]
    rwa [hpoly, hm_eq] at hlist

lemma poly2MajValid_C_knownUFactorPoly (c : ℤ) (e0 e1 e2 e3 esq ek : ℕ) :
    Poly2MajValid (knownUFactorMaj c e0 e1 e2 e3 esq ek)
      (Polynomial.C (knownUFactorPoly c e0 e1 e2 e3 esq ek)) :=
  poly2MajValid_C_mul
    (poly2MajValid_C_mul
      (poly2MajValid_C_mul
        (poly2MajValid_C_mul
          (poly2MajValid_C_mul
            (poly2MajValid_C_mul (poly2MajValid_C_int c)
              (poly2MajValid_C_pow (poly2MajValid_C_listToPolyInt [0, 1]) e0))
            (poly2MajValid_C_pow (poly2MajValid_C_listToPolyInt [-1, 1]) e1))
          (poly2MajValid_C_pow (poly2MajValid_C_listToPolyInt [1, 1]) e2))
        (poly2MajValid_C_pow (poly2MajValid_C_listToPolyInt [1, 0, 1]) e3))
      (poly2MajValid_C_pow (poly2MajValid_C_listToPolyInt [-1, 2, 1]) esq))
    (poly2MajValid_C_pow (poly2MajValid_C_listToPolyInt [1, 2, 2, -2, 1]) ek)

lemma poly2MajValid_C_knownUWithExtraPoly (c : ℤ) (e0 e1 e2 e3 esq ek : ℕ)
    (extra : List ℤ) (e_ext : ℕ) :
    Poly2MajValid (knownUWithExtraMaj c e0 e1 e2 e3 esq ek extra e_ext)
      (Polynomial.C (knownUWithExtraPoly c e0 e1 e2 e3 esq ek extra e_ext)) :=
  poly2MajValid_C_mul
    (poly2MajValid_C_knownUFactorPoly c e0 e1 e2 e3 esq ek)
    (poly2MajValid_C_pow (poly2MajValid_C_listToPolyInt extra) e_ext)

/-! ## 2. Mod-`p` Common-Root Exclusion with Modular Equality & Chained `doubleFixedPseudoRemT` -/

theorem no_common_complex_root_of_kronecker_mod_p_map
    {p : ℕ} [Fact p.Prime]
    {P_list Q_list S_list T_list : List ℤ} {Q_Z : Polynomial ℤ} {u_star : ℂ}
    (hP_root : Polynomial.aeval u_star (listToPolyInt P_list) = 0)
    (hQ_root : Polynomial.aeval u_star Q_Z = 0)
    (hQ_map : Q_Z.map (Int.castRingHom (ZMod p)) =
      (listToPolyInt Q_list).map (Int.castRingHom (ZMod p)))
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
      have hM0 : 0 ≤ M := by dsimp only [M]; positivity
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
        rw [hev_q]; dsimp only [LHS, V]; simp [eval_listToPolyInt]
      have hLHS_eq : LHS = Polynomial.C pz * listToPolyInt qs :=
        polyInt_eq_of_kronecker hM0 hM0 hB hbnd_LHS hbnd_q hev_LHS
      let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
      have hmap0 := congrArg (Polynomial.map φ) hLHS_eq
      rw [map_C_natCast_mul_mod_p p] at hmap0
      dsimp only [LHS, φ] at hmap0
      rw [show Pm = modPList (p : ℤ) P_list from rfl,
          show Qm = modPList (p : ℤ) Q_list from rfl] at hmap0
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_one, map_listToPolyInt_modPList, ← hQ_map] at hmap0
      have hbez := sub_eq_zero.mp hmap0
      exact no_common_complex_root_of_mod_p_coprime hP_root hQ_root hP_lc hbez

lemma coeff_listToPolyInt2_gt_of_len (rows : List (List ℤ)) {deg : ℕ}
    (hlen : rows.length ≤ deg + 1) :
    ∀ k > deg, (listToPolyInt2 rows).coeff k = 0 :=
  fun _ hk => coeff_listToPolyInt2_eq_zero_of_ge rows (by omega)

theorem doubleFixedChainStep
    {p : ℕ} [Fact p.Prime]
    {P_Z D_Z : Polynomial (Polynomial ℤ)}
    {P_mod D_mod out_rows : List (List ℤ)}
    {degD boundT : ℕ}
    {H_list : List ℤ} {degH maxUPoly maxUDiv : ℕ}
    {cert : List (List (List ℤ × List ℤ))}
    {u_c t_c : ℂ}
    (hD_deg : ∀ k > degD, D_Z.coeff k = 0)
    (hP_deg : ∀ k > boundT, P_Z.coeff k = 0)
    (hP_zero : evalPolyInt2C u_c t_c P_Z = 0)
    (hD_zero : evalPolyInt2C u_c t_c D_Z = 0)
    (hH_zero : Polynomial.aeval u_c (listToPolyInt H_list) = 0)
    (hP_map : P_Z.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
      (listToPolyInt2 P_mod).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
    (hD_map : D_Z.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
      (listToPolyInt2 D_mod).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
    (hchk : checkDoubleFixedCertModP p P_mod D_mod degD boundT
      H_list degH maxUPoly maxUDiv cert out_rows = true) :
    let R_Z := doubleFixedPseudoRemT P_Z D_Z degD boundT
      (listToPolyInt H_list) degH maxUPoly maxUDiv
    (∀ k ≥ degD, R_Z.coeff k = 0) ∧
    evalPolyInt2C u_c t_c R_Z = 0 ∧
    R_Z.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
      (listToPolyInt2 out_rows).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
  dsimp only
  have hdeg := doubleFixedPseudoRemT_coeff_eq_zero
    (D := D_Z) (degD := degD) (H := listToPolyInt H_list)
    (degH := degH) (maxUPoly := maxUPoly) (maxUDiv := maxUDiv) hP_deg
  have hHz : Polynomial.eval₂ (Int.castRingHom ℂ) u_c (listToPolyInt H_list) = 0 := by
    rwa [← evalPolyIntC_eq_aeval] at hH_zero
  have hzero := doubleFixedPseudoRemT_eval_eq_zero (Int.castRingHom ℂ) u_c t_c
    (degH := degH) (maxUPoly := maxUPoly) (maxUDiv := maxUDiv)
    hD_deg hP_deg hP_zero hD_zero hHz
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hmap : (doubleFixedPseudoRemT P_Z D_Z degD boundT
      (listToPolyInt H_list) degH maxUPoly maxUDiv).map (Polynomial.mapRingHom φ) =
      (listToPolyInt2 out_rows).map (Polynomial.mapRingHom φ) := by
    rw [doubleFixedPseudoRemT_map_comm φ, hP_map, hD_map,
        ← doubleFixedPseudoRemT_map_comm φ]
    exact doubleFixedPseudoRemT_mod_p_eq_of_cert hchk
  exact ⟨hdeg, hzero, hmap⟩

theorem doubleFixedChainFinal_false
    {p : ℕ} [Fact p.Prime]
    {R0_Z : Polynomial (Polynomial ℤ)}
    {H_list N_mod S_list T_list : List ℤ}
    {u_c t_c : ℂ}
    (hH_zero : Polynomial.aeval u_c (listToPolyInt H_list) = 0)
    (hR0_deg : ∀ k ≥ 1, R0_Z.coeff k = 0)
    (hR0_zero : evalPolyInt2C u_c t_c R0_Z = 0)
    (hR0_map : R0_Z.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
      (listToPolyInt2 [N_mod]).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
    (hbez : checkModPBezout p H_list N_mod S_list T_list = true) :
    False := by
  have hR0_C : R0_Z = Polynomial.C (R0_Z.coeff 0) := by
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_C]
    split_ifs with hk0
    · subst hk0; rfl
    · exact hR0_deg k (Nat.pos_of_ne_zero hk0)
  have hN_zero : Polynomial.aeval u_c (R0_Z.coeff 0) = 0 := by
    rw [hR0_C, evalPolyInt2C_C] at hR0_zero
    exact hR0_zero
  have hN_map : (R0_Z.coeff 0).map (Int.castRingHom (ZMod p)) =
      (listToPolyInt N_mod).map (Int.castRingHom (ZMod p)) := by
    have hc0 := congrArg (fun Q => Q.coeff 0) hR0_map
    simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom, listToPolyInt2,
      Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
      add_zero] at hc0
    exact hc0
  exact no_common_complex_root_of_kronecker_mod_p_map hH_zero hN_zero hN_map hbez

/-! ## 3. Three-Variable `(u, t, X)` Packing (`packXHom Dt : ℤ[u][t][X] →+* ℤ[u][Y]`) -/

abbrev PolyInt3 := Polynomial (Polynomial (Polynomial ℤ))

def Poly3TDegValid (p : MajPair) (F : PolyInt3) : Prop :=
  0 ≤ p.m ∧ (p.m = 0 → F = 0) ∧ (p.m ≠ 0 → 0 < p.d) ∧
  ∀ i : ℕ, ∀ j ≥ p.d, (F.coeff i).coeff j = 0

lemma poly3TDegValid_zero : Poly3TDegValid majZero (0 : PolyInt3) :=
  ⟨le_rfl, fun _ => rfl, fun h => absurd rfl h, fun _ _ _ => by simp⟩

lemma poly3TDegValid_one : Poly3TDegValid ⟨1, 1⟩ (1 : PolyInt3) :=
  ⟨zero_le_one, fun h => absurd h one_ne_zero, fun _ => Nat.zero_lt_one,
    fun i j hj => by
      dsimp only at hj
      rw [← Polynomial.C_1, Polynomial.coeff_C]
      split_ifs
      · rw [← Polynomial.C_1, Polynomial.coeff_C, ite_eq_right (by omega : j ≠ 0)]
      · simp⟩

lemma poly3TDegValid_neg {p : MajPair} {x : PolyInt3} (hx : Poly3TDegValid p x) :
    Poly3TDegValid p (-x) :=
  ⟨hx.1, fun hm => Polynomial.ext fun i => by
      rw [hx.2.1 hm, Polynomial.coeff_neg, Polynomial.coeff_zero, neg_zero], hx.2.2.1,
    fun i j hj => by rw [Polynomial.coeff_neg, Polynomial.coeff_neg, hx.2.2.2 i j hj, neg_zero]⟩

lemma poly3TDegValid_add {p q : MajPair} {x y : PolyInt3}
    (hx : Poly3TDegValid p x) (hy : Poly3TDegValid q y) :
    Poly3TDegValid (majAdd p q) (x + y) := by
  unfold majAdd
  by_cases hp : p.m == 0
  · simp only [hp, ↓reduceIte]; rw [hx.2.1 (beq_iff_eq.mp hp), zero_add]; exact hy
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    by_cases hq : q.m == 0
    · simp only [hq, ↓reduceIte]; rw [hy.2.1 (beq_iff_eq.mp hq), add_zero]; exact hx
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      have hp_pos : 0 < p.m := lt_of_le_of_ne hx.1 (Ne.symm (fun h => hp (beq_iff_eq.mpr h)))
      have hsum_pos : 0 < p.m + q.m := by linarith [hy.1]
      refine ⟨add_nonneg hx.1 hy.1, fun h0 => absurd h0 hsum_pos.ne',
        fun _ => lt_of_lt_of_le (hx.2.2.1 hp_pos.ne') (le_max_left _ _), fun i j hj => ?_⟩
      dsimp only at hj
      rw [Polynomial.coeff_add, Polynomial.coeff_add,
          hx.2.2.2 i j (le_trans (le_max_left _ _) hj),
          hy.2.2.2 i j (le_trans (le_max_right _ _) hj), add_zero]

lemma poly3TDegValid_sub {p q : MajPair} {x y : PolyInt3}
    (hx : Poly3TDegValid p x) (hy : Poly3TDegValid q y) :
    Poly3TDegValid (majAdd p q) (x - y) := by
  have hsub : x - y = x + -y := Polynomial.ext fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg, sub_eq_add_neg]
  rw [hsub]
  exact poly3TDegValid_add hx (poly3TDegValid_neg hy)

lemma poly3TDegValid_mul {p q : MajPair} {x y : PolyInt3}
    (hx : Poly3TDegValid p x) (hy : Poly3TDegValid q y) :
    Poly3TDegValid (majMul p q) (x * y) := by
  unfold majMul
  by_cases hp : p.m == 0
  · simp only [hp, Bool.true_or, ↓reduceIte]
    rw [hx.2.1 (beq_iff_eq.mp hp), zero_mul]
    exact poly3TDegValid_zero
  · by_cases hq : q.m == 0
    · simp only [hp, hq, Bool.or_true, ↓reduceIte]
      rw [hy.2.1 (beq_iff_eq.mp hq), mul_zero]
      exact poly3TDegValid_zero
    · simp only [hp, hq, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have hp_pos : 0 < p.m := lt_of_le_of_ne hx.1 (Ne.symm (fun h => hp (beq_iff_eq.mpr h)))
      have hq_pos : 0 < q.m := lt_of_le_of_ne hy.1 (Ne.symm (fun h => hq (beq_iff_eq.mpr h)))
      have hmul_pos : 0 < p.m * q.m := mul_pos hp_pos hq_pos
      have hdp : 0 < p.d := hx.2.2.1 hp_pos.ne'
      have hdq : 0 < q.d := hy.2.2.1 hq_pos.ne'
      have hd_pos : 0 < p.d + q.d - 1 := by omega
      refine ⟨hmul_pos.le, fun h0 => absurd h0 hmul_pos.ne', fun _ => hd_pos, fun i j hj => ?_⟩
      dsimp only at hj
      rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun ab _ => ?_
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu : p.d ≤ uv.1
      · rw [hx.2.2.2 ab.1 uv.1 hu, zero_mul]
      · have hv : q.d ≤ uv.2 := by omega
        rw [hy.2.2.2 ab.2 uv.2 hv, mul_zero]

instance : HasPolyMajorant PolyInt3 where
  Valid := Poly3TDegValid
  valid_zero := poly3TDegValid_zero
  valid_one := poly3TDegValid_one
  valid_natCast n := by
    by_cases hn : n = 0
    · subst hn; simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero]
      exact poly3TDegValid_zero
    · have hb : (n == 0) = false := beq_false_of_ne hn
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hpos : (0 : ℤ) < (n : ℤ) := by positivity
      refine ⟨hpos.le, fun h => absurd h hpos.ne', fun _ => Nat.zero_lt_one, fun i j hj => ?_⟩
      dsimp only at hj
      have hc : (n : PolyInt3) = Polynomial.C (Polynomial.C (Polynomial.C (n : ℤ))) := by simp
      rw [hc, Polynomial.coeff_C]
      split_ifs
      · rw [Polynomial.coeff_C, ite_eq_right (by omega : j ≠ 0)]
      · simp
  valid_neg := poly3TDegValid_neg
  valid_add := poly3TDegValid_add
  valid_sub := poly3TDegValid_sub
  valid_mul := poly3TDegValid_mul

noncomputable def packXHom (Dt : ℕ) : PolyInt3 →+* Polynomial (Polynomial ℤ) :=
  Polynomial.evalRingHom (Polynomial.X ^ Dt)

noncomputable def evalPolyInt3C (u_c t_c X_c : ℂ) : PolyInt3 →+* ℂ :=
  Polynomial.eval₂RingHom (evalPolyInt2C u_c t_c) X_c

@[simp] lemma evalPolyInt3C_C (u_c t_c X_c : ℂ) (P : Polynomial (Polynomial ℤ)) :
    evalPolyInt3C u_c t_c X_c (Polynomial.C P) = evalPolyInt2C u_c t_c P := by
  simp [evalPolyInt3C]

@[simp] lemma evalPolyInt3C_X (u_c t_c X_c : ℂ) :
    evalPolyInt3C u_c t_c X_c Polynomial.X = X_c := by
  simp [evalPolyInt3C]

@[simp] lemma packXHom_C (Dt : ℕ) (P : Polynomial (Polynomial ℤ)) :
    packXHom Dt (Polynomial.C P) = P := by
  simp [packXHom]

@[simp] lemma packXHom_X (Dt : ℕ) :
    packXHom Dt Polynomial.X = Polynomial.X ^ Dt := by
  simp [packXHom]

lemma coeff_packXHom {Dt : ℕ} {P : PolyInt3}
    (hP : ∀ i : ℕ, ∀ j ≥ Dt, (P.coeff i).coeff j = 0)
    (i : ℕ) {j : ℕ} (hj : j < Dt) :
    (packXHom Dt P).coeff (Dt * i + j) = (P.coeff i).coeff j := by
  unfold packXHom
  change (P.eval (Polynomial.X ^ Dt)).coeff (Dt * i + j) = (P.coeff i).coeff j
  rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
  by_cases hi : i < P.natDegree + 1
  · rw [Finset.sum_eq_single i]
    · rw [← pow_mul, mul_comm (P.coeff i), add_comm (Dt * i) j, Polynomial.coeff_X_pow_mul]
    · intro k _ hki
      rw [← pow_mul]
      by_cases hlt : i < k
      · have hgt : Dt * i + j < Dt * k := by
          have h1 : i + 1 ≤ k := hlt
          have h2 : Dt * (i + 1) ≤ Dt * k := Nat.mul_le_mul_left Dt h1
          nlinarith
        rw [mul_comm (P.coeff k), Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        rw [Finset.mem_antidiagonal] at hab
        have hne : ab.1 ≠ Dt * k := by omega
        rw [Polynomial.coeff_X_pow, ite_eq_right hne, zero_mul]
      · have hkl : k < i := by omega
        have hge : Dt ≤ Dt * (i - k) + j := by
          have h1 : 1 ≤ i - k := by omega
          have h2 : Dt * 1 ≤ Dt * (i - k) := Nat.mul_le_mul_left Dt h1
          omega
        have hexp : Dt * i + j = (Dt * (i - k) + j) + Dt * k := by
          have hsub : k + (i - k) = i := Nat.add_sub_of_le hkl.le
          nlinarith
        rw [hexp, mul_comm (P.coeff k), Polynomial.coeff_X_pow_mul]
        exact hP k _ hge
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · have hzero_i : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero_i, Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hkl : k < i := by omega
    rw [← pow_mul]
    have hge : Dt ≤ Dt * (i - k) + j := by
      have h1 : 1 ≤ i - k := by omega
      have h2 : Dt * 1 ≤ Dt * (i - k) := Nat.mul_le_mul_left Dt h1
      omega
    have hexp : Dt * i + j = (Dt * (i - k) + j) + Dt * k := by
      have hsub : k + (i - k) = i := Nat.add_sub_of_le hkl.le
      nlinarith
    rw [hexp, mul_comm (P.coeff k), Polynomial.coeff_X_pow_mul]
    exact hP k _ hge

theorem poly3_eq_of_packX {Dt : ℕ} {P Q : PolyInt3}
    (hP : ∀ i : ℕ, ∀ j ≥ Dt, (P.coeff i).coeff j = 0)
    (hQ : ∀ i : ℕ, ∀ j ≥ Dt, (Q.coeff i).coeff j = 0)
    (heq : packXHom Dt P = packXHom Dt Q) :
    P = Q := by
  apply Polynomial.ext; intro i
  apply Polynomial.ext; intro j
  by_cases hj : j < Dt
  · rw [← coeff_packXHom hP i hj, ← coeff_packXHom hQ i hj, heq]
  · rw [hP i j (by omega), hQ i j (by omega)]

def bqMajTDegOK (mx my : BQMaj) (Dt : ℕ) : Bool :=
  decide (0 < Dt) &&
  decide (mx.p0.d ≤ Dt) && decide (my.p0.d ≤ Dt) &&
  decide (mx.p1.d ≤ Dt) && decide (my.p1.d ≤ Dt) &&
  decide (mx.p2.d ≤ Dt) && decide (my.p2.d ≤ Dt) &&
  decide (mx.p3.d ≤ Dt) && decide (my.p3.d ≤ Dt)

theorem bqPoly3_eq_of_packX {Dt : ℕ} {w₁ w₂ : PolyInt3}
    {mx my : BQMaj} {x y : BiQuad PolyInt3 w₁ w₂}
    (hx : BQMajValid mx x) (hy : BQMajValid my y)
    (hDt : bqMajTDegOK mx my Dt = true)
    (heq : BiQuad.mapHom (packXHom Dt) w₁ w₂ x = BiQuad.mapHom (packXHom Dt) w₁ w₂ y) :
    x = y := by
  unfold bqMajTDegOK at hDt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hDt
  rcases hDt with ⟨⟨⟨⟨⟨⟨⟨⟨_, hx0⟩, hy0⟩, hx1⟩, hy1⟩, hx2⟩, hy2⟩, hx3⟩, hy3⟩
  apply BiQuad.ext
  · exact poly3_eq_of_packX
      (fun i j hj => hx.1.2.2.2 i j (le_trans hx0 hj))
      (fun i j hj => hy.1.2.2.2 i j (le_trans hy0 hj))
      (congrArg BiQuad.c0 heq)
  · exact poly3_eq_of_packX
      (fun i j hj => hx.2.1.2.2.2 i j (le_trans hx1 hj))
      (fun i j hj => hy.2.1.2.2.2 i j (le_trans hy1 hj))
      (congrArg BiQuad.c1 heq)
  · exact poly3_eq_of_packX
      (fun i j hj => hx.2.2.1.2.2.2 i j (le_trans hx2 hj))
      (fun i j hj => hy.2.2.1.2.2.2 i j (le_trans hy2 hj))
      (congrArg BiQuad.c2 heq)
  · exact poly3_eq_of_packX
      (fun i j hj => hx.2.2.2.2.2.2 i j (le_trans hx3 hj))
      (fun i j hj => hy.2.2.2.2.2.2 i j (le_trans hy3 hj))
      (congrArg BiQuad.c3 heq)

lemma poly3TDegValid_C {d : ℕ} (hd : 0 < d) {P : Polynomial (Polynomial ℤ)}
    (hP : ∀ j ≥ d, P.coeff j = 0) :
    Poly3TDegValid ⟨d, 1⟩ (Polynomial.C P) := by
  refine ⟨zero_le_one, fun h => absurd h one_ne_zero, fun _ => hd, fun i j hj => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hP j hj
  · simp

lemma poly3TDegValid_CC (P : Polynomial ℤ) :
    Poly3TDegValid ⟨1, 1⟩ (Polynomial.C (Polynomial.C P)) :=
  poly3TDegValid_C Nat.zero_lt_one (fun j hj => by
    rw [Polynomial.coeff_C, ite_eq_right (by omega : j ≠ 0)])

lemma poly3TDegValid_X : Poly3TDegValid ⟨1, 1⟩ (Polynomial.X : PolyInt3) := by
  refine ⟨zero_le_one, fun h => absurd h one_ne_zero, fun _ => Nat.zero_lt_one, fun i j hj => ?_⟩
  dsimp only at hj
  rw [Polynomial.coeff_X]
  split_ifs
  · rw [← Polynomial.C_1, Polynomial.coeff_C, ite_eq_right (by omega : j ≠ 0)]
  · simp

lemma poly3TDegValid_list2 {d : ℕ} (hd : 0 < d) (rows : List (List ℤ))
    (hlen : rows.length ≤ d) :
    Poly3TDegValid ⟨d, 1⟩ (Polynomial.C (listToPolyInt2 rows)) :=
  poly3TDegValid_C hd (fun _ hj => coeff_listToPolyInt2_eq_zero_of_ge rows (le_trans hlen hj))

/-! ## 4. Universal Algebraic Elimination Helpers (`2x2` Cramer, `k = 2` Unpacking, & `(2, 3)` `X`-Resultant) -/

lemma cramer2x2_solve {R : Type*} [CommRing R] [IsDomain R]
    {a11 a12 rhs1 a21 a22 rhs2 v1 v2 g den n1 n2 : R}
    (heq1 : a11 * v1 + a12 * v2 - rhs1 = 0)
    (heq2 : a21 * v1 + a22 * v2 - rhs2 = 0)
    (hg : g ≠ 0)
    (hden : a11 * a22 - a12 * a21 = g * den)
    (hn1 : rhs1 * a22 - a12 * rhs2 = g * n1)
    (hn2 : a11 * rhs2 - rhs1 * a21 = g * n2) :
    den * v1 = n1 ∧ den * v2 = n2 := by
  have h1 : g * (den * v1 - n1) = 0 := by
    calc g * (den * v1 - n1)
        = (g * den) * v1 - g * n1 := by ring
      _ = (a11 * a22 - a12 * a21) * v1 - (rhs1 * a22 - a12 * rhs2) := by rw [← hden, ← hn1]
      _ = a22 * (a11 * v1 + a12 * v2 - rhs1) - a12 * (a21 * v1 + a22 * v2 - rhs2) := by ring
      _ = 0 := by rw [heq1, heq2]; ring
  have h2 : g * (den * v2 - n2) = 0 := by
    calc g * (den * v2 - n2)
        = (g * den) * v2 - g * n2 := by ring
      _ = (a11 * a22 - a12 * a21) * v2 - (a11 * rhs2 - rhs1 * a21) := by rw [← hden, ← hn2]
      _ = a11 * (a21 * v1 + a22 * v2 - rhs2) - a21 * (a11 * v1 + a12 * v2 - rhs1) := by ring
      _ = 0 := by rw [heq1, heq2]; ring
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hg),
         sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hg)⟩

lemma rectPotScaled_two_zero_of_eq_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {dsq b c p q : ℂ} {K : ℕ} (hK : 2 ≤ K)
    (h2 : rectPotScaled dsq (u : ℂ) b c p q K 2 = 0) :
    rectU2Reduced dsq (u : ℂ) b c p q = 0 := by
  rw [rectPotScaled_two_eq dsq (u : ℂ) b c p q hK] at h2
  have hfac : (131072 : ℂ) * (u : ℂ) ^ 7 * ((u : ℂ) - 1) ^ 7 *
      ((u : ℂ) + 1) ^ 7 * ((u : ℂ) ^ 2 + 1) ^ 7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 7 (rect_u_ne_zero hu)))
      (pow_ne_zero 7 (rect_u_sub_one_ne_zero hu)))
      (pow_ne_zero 7 (rect_u_add_one_ne_zero hu)))
      (pow_ne_zero 7 (rect_u_sq_add_one_ne_zero u))
  exact (mul_eq_zero.mp h2).resolve_left hfac

def elimX23 {R : Type*} [CommRing R] (c0 c1 c2 d0 d1 d2 d3 : R) : R :=
  let e0 := c2 * d0
  let e1 := c2 * d1 - d3 * c0
  let e2 := c2 * d2 - d3 * c1
  let l0 := c2 * e0 - e2 * c0
  let l1 := c2 * e1 - e2 * c1
  l1 ^ 2 * c0 - l1 * l0 * c1 + l0 ^ 2 * c2

lemma elimX23_eq_zero {R : Type*} [CommRing R] {c0 c1 c2 d0 d1 d2 d3 x : R}
    (hG6 : c0 + c1 * x + c2 * x ^ 2 = 0)
    (hG8 : d0 + d1 * x + d2 * x ^ 2 + d3 * x ^ 3 = 0) :
    elimX23 c0 c1 c2 d0 d1 d2 d3 = 0 := by
  unfold elimX23
  dsimp only
  linear_combination
    ((c2 * (c2 * d1 - d3 * c0) - (c2 * d2 - d3 * c1) * c1) ^ 2 +
      (c2 * ((c2 * (c2 * d1 - d3 * c0) - (c2 * d2 - d3 * c1) * c1) * x -
        (c2 * (c2 * d0) - (c2 * d2 - d3 * c1) * c0)) +
        c1 * (c2 * (c2 * d1 - d3 * c0) - (c2 * d2 - d3 * c1) * c1)) *
      (c2 * d3 * x + (c2 * d2 - d3 * c1))) * hG6 -
    ((c2 * ((c2 * (c2 * d1 - d3 * c0) - (c2 * d2 - d3 * c1) * c1) * x -
        (c2 * (c2 * d0) - (c2 * d2 - d3 * c1) * c0)) +
        c1 * (c2 * (c2 * d1 - d3 * c0) - (c2 * d2 - d3 * c1) * c1)) * c2 ^ 2) * hG8

lemma exists_sq_eq_complex (z : ℂ) : ∃ s : ℂ, s ^ 2 = z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare z
  exact ⟨s, by rw [sq, ← hs]⟩

def bqEqComponents {w₁ w₂ w₁' w₂' : ℤ} (x : BiQuad ℤ w₁ w₂) (y : BiQuad ℤ w₁' w₂') : Prop :=
  x.c0 = y.c0 ∧ x.c1 = y.c1 ∧ x.c2 = y.c2 ∧ x.c3 = y.c3

theorem checkFastPotScaledSpecs_sound_eval {R : Type*} [CommRing R] (φ : R →+* ℤ)
    (w₁ w₂ dsq u : R) (b c p q y : BiQuad R w₁ w₂)
    {w1_B w2_B dsq_B u_B : ℤ} {b_B c_B p_B q_B tgt_B : BiQuad ℤ w1_B w2_B}
    {K k : ℕ} {specs : List (ℕ × BiQuad ℤ w1_B w2_B)}
    (hw1 : φ w₁ = w1_B) (hw2 : φ w₂ = w2_B)
    (hdsq : φ dsq = dsq_B) (hu : φ u = u_B)
    (hb : bqEqComponents (BiQuad.mapHom φ w₁ w₂ b) b_B)
    (hc : bqEqComponents (BiQuad.mapHom φ w₁ w₂ c) c_B)
    (hp : bqEqComponents (BiQuad.mapHom φ w₁ w₂ p) p_B)
    (hq : bqEqComponents (BiQuad.mapHom φ w₁ w₂ q) q_B)
    (hchk : checkFastPotScaledSpecs w1_B w2_B dsq_B u_B b_B c_B p_B q_B K specs = true)
    (hy : bqEqComponents (BiQuad.mapHom φ w₁ w₂ y) tgt_B)
    (hmem : (k, tgt_B) ∈ specs) (hk : k ≤ K) :
    BiQuad.mapHom φ w₁ w₂
      (rectPotScaled (BiQuad.inlHom w₁ w₂ dsq) (BiQuad.inlHom w₁ w₂ u) b c p q K k) =
      BiQuad.mapHom φ w₁ w₂ y := by
  subst hw1; subst hw2; subst hdsq; subst hu
  have hb' : BiQuad.mapHom φ w₁ w₂ b = b_B := BiQuad.ext hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have hc' : BiQuad.mapHom φ w₁ w₂ c = c_B := BiQuad.ext hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  have hp' : BiQuad.mapHom φ w₁ w₂ p = p_B := BiQuad.ext hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hq' : BiQuad.mapHom φ w₁ w₂ q = q_B := BiQuad.ext hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hy' : BiQuad.mapHom φ w₁ w₂ y = tgt_B := BiQuad.ext hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
  rw [← hb', ← hc', ← hp', ← hq'] at hchk
  rw [hy']
  exact checkFastPotScaledSpecs_sound φ w₁ w₂ dsq u b c p q K specs hchk hmem hk

def u2B2List : List ℤ :=
  [0, 0, 0, 32, 0, 32, -512, -128, 4096, -128, -11776, 192, 16384, 192, -11776, -128, 4096, -128, -512, 32, 0, 32]
def u2BCList : List ℤ :=
  [0, 0, 0, 0, 0, 0, -1536, 0, 9216, 0, -23040, 0, 30720, 0, -23040, 0, 9216, 0, -1536]
def u2C2List : List ℤ :=
  [0, 0, 0, 0, 128, 0, -896, 0, 4736, 0, -11648, 0, 14720, 0, -10880, 0, 4992, 0, -1152]
def u2P2List : List ℤ :=
  [0, 8, 0, 8, -128, -32, -512, -32, -640, 48, 0, 48, 640, -32, 512, -32, 128, 8, 0, 8]
def u2Q2List : List ℤ :=
  [0, -16, 0, -16, 64, 64, 256, 64, 320, -96, 0, -96, -320, 64, -256, 64, -64, -16, 0, -16]
def u2DsqList : List ℤ :=
  [1, 0, 1, 16, 60, -32, -4, -16, 134, 64, 262, -16, 60, -32, -4, 16, 1, 0, 1]
def virDenList : List ℤ := [0, 8, 0, 0, 0, -8]
def virB2List : List ℤ := [0, 0, 0, 32, 0, 0, 0, -32]
def virC2List : List ℤ := [0, 8, 0, -16, 0, 0, 0, 16, 0, -8]
def virRhsList : List ℤ := [1, 4, 0, 0, -1]

lemma rectU2Reduced_eq_aeval (u dsq b c p q : ℂ) :
    rectU2Reduced dsq u b c p q =
      Polynomial.aeval u (listToPolyInt u2B2List) * b ^ 2 +
      Polynomial.aeval u (listToPolyInt u2BCList) * (b * c) +
      Polynomial.aeval u (listToPolyInt u2C2List) * c ^ 2 +
      Polynomial.aeval u (listToPolyInt u2P2List) * p ^ 2 +
      Polynomial.aeval u (listToPolyInt u2Q2List) * q ^ 2 -
      Polynomial.aeval u (listToPolyInt u2DsqList) * dsq := by
  unfold rectU2Reduced u2B2List u2BCList u2C2List u2P2List u2Q2List u2DsqList
  simp only [listToPolyInt, map_add, map_mul, map_zero, mul_zero, add_zero,
    Polynomial.aeval_C, Polynomial.aeval_X,
    algebraMap_int_eq, Int.coe_castRingHom, Int.cast_one, Int.cast_neg,
    Int.cast_ofNat]
  ring

lemma virial_eq_aeval (u b c p q : ℂ) :
    8 * u * (1 - u ^ 2) * (1 + u ^ 2) *
        (4 * u ^ 2 * b ^ 2 + (1 - u ^ 2) ^ 2 * c ^ 2 + p ^ 2 + q ^ 2) -
      (1 + 4 * u - u ^ 4) =
      Polynomial.aeval u (listToPolyInt virB2List) * b ^ 2 +
      Polynomial.aeval u (listToPolyInt virC2List) * c ^ 2 +
      Polynomial.aeval u (listToPolyInt virDenList) * p ^ 2 +
      Polynomial.aeval u (listToPolyInt virDenList) * q ^ 2 -
      Polynomial.aeval u (listToPolyInt virRhsList) := by
  unfold virB2List virC2List virDenList virRhsList
  simp only [listToPolyInt, map_add, map_mul, map_zero, mul_zero, add_zero,
    Polynomial.aeval_C, Polynomial.aeval_X,
    algebraMap_int_eq, Int.coe_castRingHom, Int.cast_one, Int.cast_neg,
    Int.cast_ofNat]
  ring

end Saari.EqualMass
