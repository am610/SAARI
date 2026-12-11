import Saari.EqualMassDimThree.Kronecker

/-!
# Equal-Mass: trivariate balanced Kronecker zero test (`0 sorry`)

`ℤ[q][h][w] → ℤ[v][w]` by `h ↦ q^D` (coefficientwise), then the bivariate test
`polyInt2_eq_of_kronecker` at `(v, w) = (B, B^Dv)`.  Inner-degree propagation and explicit
list atoms (`listToPoly3`, `evalList3`) for kernel certificates.  The two packing lemmas below
are copies of private lemmas of `Saari.EqualMassDimThree.Kronecker` (renamed).
-/

open scoped Polynomial

namespace Saari.EqualMass

lemma kron3_coeff_mul_X_pow_gen (P : Polynomial ℤ) (s n : ℕ) :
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

lemma kron3_coeff_kroneckerPack {D : ℕ} {F : Polynomial (Polynomial ℤ)}
    (hdeg : ∀ j : ℕ, PolyDegLt D (F.coeff j)) (j : ℕ) {i : ℕ} (hi : i < D) :
    (kroneckerPack D F).coeff (j * D + i) = (F.coeff j).coeff i := by
  unfold kroneckerPack
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
  simp only [RingHom.id_apply]
  by_cases hj : j < F.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · rw [← pow_mul, kron3_coeff_mul_X_pow_gen]
      have hle : D * j ≤ j * D + i := by
        rw [mul_comm D j]; omega
      have hsub : j * D + i - D * j = i := by
        have : D * j = j * D := mul_comm D j
        omega
      simp [hle, hsub]
    · intro r _ hrj
      rw [← pow_mul, kron3_coeff_mul_X_pow_gen]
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
    rw [← pow_mul, kron3_coeff_mul_X_pow_gen]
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

/-! ## Trivariate packing `ℤ[q][h][w] → ℤ[v][w]` (`h ↦ q^D`) -/

/-- `ℤ[q][h][w]`: outer variable `w`, middle `h`, inner `q`. -/
abbrev Poly3Z := Polynomial (Polynomial (Polynomial ℤ))

/-- Pack the middle variable into the inner one (`h ↦ q^D`), coefficientwise in `w`. -/
noncomputable def kron3Pack (D : ℕ) : Poly3Z →+* Polynomial (Polynomial ℤ) :=
  Polynomial.mapRingHom (kroneckerPack D)

lemma kron3Pack_coeff (D : ℕ) (F : Poly3Z) (j : ℕ) :
    (kron3Pack D F).coeff j = kroneckerPack D (F.coeff j) := by
  simp [kron3Pack, Polynomial.coeff_map]

/-- Every inner (`q`) coefficient polynomial has degree `< D`. -/
def QDegLt3 (D : ℕ) (F : Poly3Z) : Prop := ∀ j i, PolyDegLt D ((F.coeff j).coeff i)

lemma kroneckerPack_eq_zero_of_deg {D : ℕ} {f : Polynomial (Polynomial ℤ)}
    (hdeg : ∀ i, PolyDegLt D (f.coeff i)) (h0 : kroneckerPack D f = 0) : f = 0 := by
  ext i k
  rw [Polynomial.coeff_zero, Polynomial.coeff_zero]
  by_cases hk : k < D
  · rw [← kron3_coeff_kroneckerPack hdeg i hk, h0, Polynomial.coeff_zero]
  · exact hdeg i k (by omega)

lemma kron3Pack_eq_zero_of_qdeg {D : ℕ} {F : Poly3Z} (hF : QDegLt3 D F)
    (h0 : kron3Pack D F = 0) : F = 0 := by
  ext j : 1
  rw [Polynomial.coeff_zero]
  apply kroneckerPack_eq_zero_of_deg (hF j)
  rw [← kron3Pack_coeff, h0, Polynomial.coeff_zero]

lemma eval_kron3Pack (D : ℕ) (B Bw : ℤ) (F : Poly3Z) :
    (kron3Pack D F).eval₂ (Polynomial.evalRingHom B) Bw =
      F.eval₂ (Polynomial.eval₂RingHom (Polynomial.evalRingHom B) (B ^ D)) Bw := by
  have hcomp : (Polynomial.evalRingHom B).comp (kroneckerPack D) =
      Polynomial.eval₂RingHom (Polynomial.evalRingHom B) (B ^ D) := by
    refine RingHom.ext fun f => ?_
    rw [RingHom.comp_apply, Polynomial.coe_evalRingHom, eval_kroneckerPack,
      Polynomial.coe_eval₂RingHom]
  rw [kron3Pack, Polynomial.coe_mapRingHom, Polynomial.eval₂_map, hcomp]

/-- Bounds of the packed polynomial from per-coefficient bounds. -/
lemma poly2CoeffBound_kron3Pack {D Dh : ℕ} (hD : 0 < D) {M : ℤ} {F : Poly3Z}
    (hq : QDegLt3 D F) (hh : ∀ j i, Dh ≤ i → (F.coeff j).coeff i = 0)
    (hc : ∀ j i, PolyCoeffBound M ((F.coeff j).coeff i)) :
    Poly2CoeffBound (D * Dh) M (kron3Pack D F) := by
  intro j
  rw [kron3Pack_coeff]
  refine ⟨fun k hk => ?_, fun k => ?_⟩
  · rw [← Nat.div_add_mod' k D, kron3_coeff_kroneckerPack (hq j) (k / D) (Nat.mod_lt k hD),
      hh j (k / D) ((Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact hk)),
      Polynomial.coeff_zero]
  · rw [← Nat.div_add_mod' k D, kron3_coeff_kroneckerPack (hq j) (k / D) (Nat.mod_lt k hD)]
    exact hc j (k / D) (k % D)

/-- **Trivariate balanced Kronecker zero test.**  If the inner degrees are `< D`, the packed
polynomial has `v`-degree `< Dv` and coefficients bounded by `M` with `2M < B`, and the
evaluation at `(q, h, w) = (B, B^D, B^Dv)` vanishes, then the polynomial is zero. -/
theorem poly3_eq_zero_of_kronecker {D Dv : ℕ} (hDv : 0 < Dv) {B M : ℤ} {F : Poly3Z}
    (hM : 0 ≤ M) (hB : 2 * M < B) (hq : QDegLt3 D F)
    (hbnd : Poly2CoeffBound Dv M (kron3Pack D F))
    (hev : F.eval₂ (Polynomial.eval₂RingHom (Polynomial.evalRingHom B) (B ^ D)) (B ^ Dv) = 0) :
    F = 0 := by
  apply kron3Pack_eq_zero_of_qdeg hq
  have hz : Poly2CoeffBound Dv 0 (0 : Polynomial (Polynomial ℤ)) := fun j => by
    rw [Polynomial.coeff_zero]
    exact ⟨polyDegLt_zero Dv, polyCoeffBound_zero le_rfl⟩
  refine polyInt2_eq_of_kronecker hDv hM le_rfl (by simpa using hB) hbnd hz ?_
  rw [eval_kron3Pack, hev, Polynomial.eval₂_zero]

/-! ## Inner-degree propagation -/

lemma polyDegLt_sum {ι : Type*} {D : ℕ} {s : Finset ι} {f : ι → Polynomial ℤ}
    (h : ∀ x ∈ s, PolyDegLt D (f x)) : PolyDegLt D (∑ x ∈ s, f x) := fun i hi => by
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun x hx => h x hx i hi

lemma qDegLt3_add {D : ℕ} {F G : Poly3Z} (hF : QDegLt3 D F) (hG : QDegLt3 D G) :
    QDegLt3 D (F + G) := fun j i => by
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact polyDegLt_add (hF j i) (hG j i)

lemma qDegLt3_sub {D : ℕ} {F G : Poly3Z} (hF : QDegLt3 D F) (hG : QDegLt3 D G) :
    QDegLt3 D (F - G) := fun j i => by
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub]
  exact polyDegLt_sub (hF j i) (hG j i)

lemma qDegLt3_neg {D : ℕ} {F : Poly3Z} (hF : QDegLt3 D F) : QDegLt3 D (-F) := fun j i => by
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg]
  exact polyDegLt_neg (hF j i)

lemma qDegLt3_of_le {D₁ D₂ : ℕ} {F : Poly3Z} (hF : QDegLt3 D₁ F) (hle : D₁ ≤ D₂) :
    QDegLt3 D₂ F := fun j i => polyDegLt_of_le (hF j i) hle

lemma qDegLt3_mul {D₁ D₂ : ℕ} {F G : Poly3Z} (hF : QDegLt3 D₁ F) (hG : QDegLt3 D₂ G) :
    QDegLt3 (D₁ + D₂) (F * G) := by
  intro j i
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine polyDegLt_sum fun x _ => ?_
  rw [Polynomial.coeff_mul]
  exact polyDegLt_sum fun y _ => polyDegLt_mul (hF _ _) (hG _ _)

/-! ## Explicit trivariate atoms -/

/-- Outer list in ascending `w`-powers, then `h`-rows, then ascending `q`-coefficients. -/
noncomputable def listToPoly3 : List (List (List ℤ)) → Poly3Z
  | [] => 0
  | r :: rs => Polynomial.C (listToPolyInt2 r) + Polynomial.X * listToPoly3 rs

/-- Fast integer evaluation at `(q, h, w) = (B, Bh, Bw)`. -/
def evalList3 (B Bh Bw : ℤ) (rows : List (List (List ℤ))) : ℤ :=
  evalListInt Bw (rows.map (evalListInt2 B Bh))

lemma eval_listToPoly3 (B Bh Bw : ℤ) (rows : List (List (List ℤ))) :
    (listToPoly3 rows).eval₂ (Polynomial.eval₂RingHom (Polynomial.evalRingHom B) Bh) Bw =
      evalList3 B Bh Bw rows := by
  induction rows with
  | nil => simp [listToPoly3, evalList3, evalListInt]
  | cons r rs ih =>
    simp only [evalList3] at ih
    simp only [listToPoly3, evalList3, List.map_cons, evalListInt, Polynomial.eval₂_add,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X, ih,
      Polynomial.coe_eval₂RingHom, eval2_listToPolyInt2]

lemma listToPoly3_bounds {D Dh : ℕ} {M : ℤ} (hM : 0 ≤ M) :
    ∀ rows : List (List (List ℤ)),
      rows.all (fun r => decide (r.length ≤ Dh) && r.all (fun row =>
        decide (row.length ≤ D) && row.all (fun c => decide (|c| ≤ M)))) = true →
      QDegLt3 D (listToPoly3 rows) ∧
      (∀ j i, Dh ≤ i → ((listToPoly3 rows).coeff j).coeff i = 0) ∧
      (∀ j i, PolyCoeffBound M (((listToPoly3 rows).coeff j).coeff i))
  | [], _ => ⟨fun j i => by simpa [listToPoly3] using polyDegLt_zero D,
      fun j i _ => by simp [listToPoly3],
      fun j i => by simpa [listToPoly3] using polyCoeffBound_zero hM⟩
  | r :: rs, hall => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨⟨hlen, hr⟩, hrs⟩ := hall
    have h2 := poly2CoeffBound_listToPolyInt2 hM r hr
    obtain ⟨ih1, ih2, ih3⟩ := listToPoly3_bounds hM rs hrs
    refine ⟨fun j i => ?_, fun j i hi => ?_, fun j i => ?_⟩
    · cases j with
      | zero => simpa [listToPoly3] using (h2 i).1
      | succ n => simpa [listToPoly3, Polynomial.coeff_C_succ] using ih1 n i
    · cases j with
      | zero => simpa [listToPoly3] using coeff_listToPolyInt2_eq_zero_of_ge r (le_trans hlen hi)
      | succ n => simpa [listToPoly3, Polynomial.coeff_C_succ] using ih2 n i hi
    · cases j with
      | zero => simpa [listToPoly3] using (h2 i).2
      | succ n => simpa [listToPoly3, Polynomial.coeff_C_succ] using ih3 n i

/-- Evaluation of `ℤ[q][h][w]` at a point of a commutative ring. -/
noncomputable def eval3 {R : Type*} [CommRing R] (q h w : R) : Poly3Z →+* R :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom R) q) h) w

end Saari.EqualMass
