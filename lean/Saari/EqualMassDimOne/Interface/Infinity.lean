import Saari.EqualMassDimOne.Interface.Laurent
import Saari.EqualMassDimOne.Infinity

/-!
# Equal-Mass `d = 1`: forced finite place with three zeros on the phase curve (`0 sorry`)

Section 2 of the infinity module (Part 3 of Section 8.3, `saari_equal_mass.tex:5334–5395`):
- `DimOneCurveModel.exists_finite_place_with_three_zeros`: on any one-dimensional differential phase
  curve `M : DimOneCurveModel` there is a finite-shape place `v : M.Place` where all six signed
  distances have nonnegative order and at least three vanish;
- `DimOneCurveModel.exists_finiteInertialModel_with_three_zeros`: that place packaged as a
  `FiniteInertialLaurentModel ℂ`.
The `private` root lemma of Section 1 of the infinity module is repeated here.
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

/-- Any root of a nonzero `Polynomial ℂ` in a `ℂ`-algebra field `F` lies in `ℂ` (`0 sorry`). -/
private lemma exists_complex_eq_of_aeval_zero {F : Type*} [Field F] [Algebra ℂ F]
    {f : F} {p : Polynomial ℂ} (hp_ne : p ≠ 0) (hp0 : Polynomial.aeval f p = 0) :
    ∃ c : ℂ, f = algebraMap ℂ F c := by
  suffices ∀ n : ℕ, ∀ q : Polynomial ℂ, q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval f q = 0 →
      ∃ c : ℂ, f = algebraMap ℂ F c from this p.natDegree p le_rfl hp_ne hp0
  intro n
  induction n with
  | zero =>
    intro q hdeg hq_ne hq0
    have h0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq_ne hq0
    rw [Polynomial.aeval_C] at hq0
    have hc_ne : q.coeff 0 ≠ 0 := fun hc => hq_ne (by rw [hc, map_zero])
    exact absurd hq0 ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hc_ne)
  | succ n ih =>
    intro q hdeg hq_ne hq0
    by_cases h0 : q.natDegree = 0
    · exact ih q (h0.le.trans (Nat.zero_le n)) hq_ne hq0
    · have hdeg_ne : q.degree ≠ 0 := fun hd =>
        h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
      rcases Polynomial.dvd_iff_isRoot.mpr hr with ⟨q', hq_fac⟩
      have hlin_ne : (Polynomial.X - Polynomial.C r) ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hq'_ne : q' ≠ 0 := fun h => hq_ne (by rw [hq_fac, h, mul_zero])
      have hq'_deg : q'.natDegree ≤ n := by
        have hsum := Polynomial.natDegree_mul hlin_ne hq'_ne
        rw [← hq_fac, Polynomial.natDegree_X_sub_C] at hsum
        omega
      rw [hq_fac, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hq0
      rcases mul_eq_zero.mp hq0 with hf_eq | hq'0
      · exact ⟨r, sub_eq_zero.mp hf_eq⟩
      · exact ih q' hq'_deg hq'_ne hq'0


namespace DimOneCurveModel

/-- Signed mutual distances `M.d e = M.Z e * M.r e ∈ M.L`. -/
noncomputable def d (M : DimOneCurveModel) (e : Fin 6) : M.L :=
  M.Z e * M.r e

lemma d_sq (M : DimOneCurveModel) (e : Fin 6) : (M.d e) ^ 2 = M.Z e := by
  calc (M.d e) ^ 2 = M.Z e * (M.Z e * (M.r e) ^ 2) := by dsimp [d]; ring
    _ = M.Z e := by rw [M.hZr_inv e, mul_one]

lemma d_mul_r (M : DimOneCurveModel) (e : Fin 6) : M.d e * M.r e = 1 := by
  dsimp [d]; rw [mul_assoc, ← sq, M.hZr_inv e]

lemma laurentArc_Z (M : DimOneCurveModel) (v : M.Place) (e : Fin 6) :
    (M.laurentArc v).Z e = M.laurentEval v (M.Z e) := rfl

lemma laurentArc_r (M : DimOneCurveModel) (v : M.Place) (e : Fin 6) :
    (M.laurentArc v).r e = M.laurentEval v (M.r e) := rfl

lemma laurentArc_d (M : DimOneCurveModel) (v : M.Place) (e : Fin 6) :
    (M.laurentArc v).d e = M.laurentEval v (M.d e) := by
  dsimp [LaurentPhaseArc.d, DimOneCurveModel.d]
  rw [map_mul]; rfl

lemma laurentEval_algebraMap_C (M : DimOneCurveModel) (v : M.Place) (c : ℂ) :
    M.laurentEval v (algebraMap ℂ M.L c) = HahnSeries.C c := by
  rw [(M.laurentEval v).commutes c, HahnSeries.algebraMap_apply',
      PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]

private lemma aeval_jetCurveCC_map_real (M : DimOneCurveModel) (t : ℝ)
    (F : MvPolynomial (Fin 17) ℝ) :
    MvPolynomial.aeval (jetCurveCC M.z_s M.w_s t) (MvPolynomial.map (algebraMap ℝ ℂ) F) =
      ((MvPolynomial.aeval (jetCurveC M.z_s M.w_s t) F : ℝ) : ℂ) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ihp => simp [map_mul, ihp, jetCurveCC]

/-- Any `c : ℂ` whose image `algebraMap ℂ M.L c` equals a real polynomial jet observable `F(M.x)`
that is strictly positive at `t_mid = (M.a_s + M.b_s) / 2` is a positive real number (`0 sorry`). -/
lemma exists_pos_real_of_eq_aeval_real (M : DimOneCurveModel)
    (F : MvPolynomial (Fin 17) ℝ) (c : ℂ)
    (heq : MvPolynomial.aeval M.x (MvPolynomial.map (algebraMap ℝ ℂ) F) = algebraMap ℂ M.L c)
    (hpos : 0 < MvPolynomial.aeval (jetCurveC M.z_s M.w_s ((M.a_s + M.b_s) / 2)) F) :
    ∃ r : ℝ, 0 < r ∧ c = (r : ℂ) := by
  let t_mid : ℝ := (M.a_s + M.b_s) / 2
  have ht_mid : t_mid ∈ Ioo M.a_s M.b_s :=
    ⟨by dsimp [t_mid]; linarith [M.hab_s], by dsimp [t_mid]; linarith [M.hab_s]⟩
  let P : MvPolynomial (Fin 17) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) F - MvPolynomial.C c
  have hP0 : MvPolynomial.aeval M.x P = 0 := by
    dsimp [P]; rw [map_sub, heq, MvPolynomial.aeval_C, sub_self]
  have ht0 := (M.haeval_zero_iff P).mp hP0 t_mid ht_mid
  dsimp only [P] at ht0
  rw [map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      M.aeval_jetCurveCC_map_real t_mid F] at ht0
  exact ⟨MvPolynomial.aeval (jetCurveC M.z_s M.w_s t_mid) F, hpos, (sub_eq_zero.mp ht0).symm⟩

private lemma jetCurveC_recip_pos (M : DimOneCurveModel) {t : ℝ} (ht : t ∈ Ioo M.a_s M.b_s)
    (e : Fin 6) :
    0 < jetCurveC M.z_s M.w_s t (jetEdgeRecipIdx e) := by
  have hinj := M.hSol_s.collisionFree t ht
  have hne : ∀ {i j : Fin 4}, i ≠ j → 0 < (‖M.z_s t j - M.z_s t i‖)⁻¹ := fun hij =>
    inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hij.symm)))
  fin_cases e <;> dsimp [jetEdgeRecipIdx, sqDistPair, Matrix.cons_val, jetRecipIdx, jetCurveC, jetStateC]
  · exact hne (by decide)
  · exact hne (by decide)
  · exact hne (by decide)
  · exact hne (by decide)
  · exact hne (by decide)
  · exact hne (by decide)

set_option maxHeartbeats 400000 in
/-- **Section 8.3 Main Curve Theorem (`saari_equal_mass.tex:5138–5395`, `0 sorry`):**
Every 1D differential phase curve `M : DimOneCurveModel` possesses a finite-shape place
`v : M.Place` where all `6` distances have nonnegative uniformizer order and at least `3`
distances vanish. -/
theorem exists_finite_place_with_three_zeros (M : DimOneCurveModel) :
    ∃ v : M.Place,
      (∀ e : Fin 6, 0 ≤ ((M.laurentArc v).d e).order) ∧
      3 ≤ maskCount (fun e : Fin 6 => decide (1 ≤ ((M.laurentArc v).d e).order)) := by
  by_contra hno_such
  have hlt3 : ∀ v : M.Place,
      (∀ e : Fin 6, 0 ≤ ((M.laurentArc v).d e).order) →
      maskCount (fun e : Fin 6 => decide (1 ≤ ((M.laurentArc v).d e).order)) < 3 := by
    intro v hfin
    by_contra hge3
    exact hno_such ⟨v, hfin, by omega⟩
  -- Step 1: Every complementary partial potential `r_0 + r_5`, `r_1 + r_4`, `r_2 + r_3` has
  -- `0 ≤ orderTop` at EVERY place `v : M.Place` (both finite-shape and shape-infinity):
  have hpots_holo : ∀ v : M.Place,
      (0 ≤ (M.laurentEval v (M.r 0 + M.r 5)).orderTop) ∧
      (0 ≤ (M.laurentEval v (M.r 1 + M.r 4)).orderTop) ∧
      (0 ≤ (M.laurentEval v (M.r 2 + M.r 3)).orderTop) := by
    intro v
    simp only [map_add, ← M.laurentArc_r v]
    by_cases hfin : ∀ e : Fin 6, 0 ≤ ((M.laurentArc v).d e).order
    · exact (M.laurentArc v).complementary_potentials_holomorphic_of_lt_three_zeros hfin
        (hlt3 v hfin)
    · have hinf : ∃ e : Fin 6, ((M.laurentArc v).d e).order < 0 := by
        by_contra hall; apply hfin; intro e; by_contra hlt; exact hall ⟨e, by omega⟩
      obtain ⟨_, hr_nn⟩ := (M.laurentArc v).no_distance_zeros_at_shape_infinity hinf
      exact ⟨orderTop_add_ge (hr_nn 0) (hr_nn 5),
        orderTop_add_ge (hr_nn 1) (hr_nn 4),
        orderTop_add_ge (hr_nn 2) (hr_nn 3)⟩
  -- Step 2: Deduce `M.r 0 + M.r 5 = C1 > 0`, `M.r 1 + M.r 4 = C2 > 0`, `M.r 2 + M.r 3 = C3 > 0`:
  obtain ⟨c1_c, hc1_eq⟩ := M.eq_const_of_laurent_orderTop_nonneg (M.r 0 + M.r 5)
    (fun v => (hpots_holo v).1)
  obtain ⟨c2_c, hc2_eq⟩ := M.eq_const_of_laurent_orderTop_nonneg (M.r 1 + M.r 4)
    (fun v => (hpots_holo v).2.1)
  obtain ⟨c3_c, hc3_eq⟩ := M.eq_const_of_laurent_orderTop_nonneg (M.r 2 + M.r 3)
    (fun v => (hpots_holo v).2.2)
  let t_mid : ℝ := (M.a_s + M.b_s) / 2
  have ht_mid : t_mid ∈ Ioo M.a_s M.b_s :=
    ⟨by dsimp [t_mid]; linarith [M.hab_s], by dsimp [t_mid]; linarith [M.hab_s]⟩
  have hpair_pos : ∀ (e1 e2 : Fin 6) (cc : ℂ),
      M.r e1 + M.r e2 = algebraMap ℂ M.L cc →
      ∃ Cj : ℝ, 0 < Cj ∧ M.r e1 + M.r e2 = algebraMap ℂ M.L (Cj : ℂ) := by
    intro e1 e2 cc hcc
    let F : MvPolynomial (Fin 17) ℝ :=
      MvPolynomial.X (jetEdgeRecipIdx e1) + MvPolynomial.X (jetEdgeRecipIdx e2)
    have hF_ev : MvPolynomial.aeval M.x (MvPolynomial.map (algebraMap ℝ ℂ) F) =
        algebraMap ℂ M.L cc := by
      dsimp [F]
      rw [map_add, map_add, MvPolynomial.map_X, MvPolynomial.map_X,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← M.hr_def e1, ← M.hr_def e2, hcc]
    have hF_pos : 0 < MvPolynomial.aeval (jetCurveC M.z_s M.w_s t_mid) F := by
      dsimp only [F]
      rw [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      exact add_pos (M.jetCurveC_recip_pos ht_mid e1) (M.jetCurveC_recip_pos ht_mid e2)
    obtain ⟨Cj, hCj_pos, hcc_r⟩ := M.exists_pos_real_of_eq_aeval_real F cc hF_ev hF_pos
    rw [hcc_r] at hcc
    exact ⟨Cj, hCj_pos, hcc⟩
  obtain ⟨C1, hC1_pos, hpot1_L⟩ := hpair_pos 0 5 c1_c hc1_eq
  obtain ⟨C2, hC2_pos, hpot2_L⟩ := hpair_pos 1 4 c2_c hc2_eq
  obtain ⟨C3, hC3_pos, hpot3_L⟩ := hpair_pos 2 3 c3_c hc3_eq
  have hpot_v : ∀ v : M.Place,
      ((M.laurentArc v).r 0 + (M.laurentArc v).r 5 = HahnSeries.C (C1 : ℂ)) ∧
      ((M.laurentArc v).r 1 + (M.laurentArc v).r 4 = HahnSeries.C (C2 : ℂ)) ∧
      ((M.laurentArc v).r 2 + (M.laurentArc v).r 3 = HahnSeries.C (C3 : ℂ)) := by
    intro v
    simp [M.laurentArc_r v, ← map_add, hpot1_L, hpot2_L, hpot3_L, M.laurentEval_algebraMap_C]
  -- Step 3: Nonconstancy of `M.Z` forces existence of at least one shape-infinity place `v_inf`:
  have hex_inf : ∃ v_inf : M.Place, ∃ e : Fin 6, ((M.laurentArc v_inf).d e).order < 0 := by
    by_contra hno_inf
    apply M.hZ_not_all_const
    intro e
    refine M.eq_const_of_laurent_orderTop_nonneg (M.Z e) fun v => ?_
    have hfin_v : ∀ e' : Fin 6, 0 ≤ ((M.laurentArc v).d e').order := by
      intro e'
      by_contra hneg
      exact hno_inf ⟨v, e', by omega⟩
    exact ((M.laurentArc v).finite_shape_iff_order_d_nonneg.mpr hfin_v) e
  obtain ⟨v_inf, h_inf_v⟩ := hex_inf
  obtain ⟨⟨hC1_U, hC2_U, hC3_U⟩, hd05_pole, _⟩ :=
    (M.laurentArc v_inf).infinity_star_equal_potentials_and_principal_sum
      h_inf_v hC1_pos hC2_pos hC3_pos
      (hpot_v v_inf).1 (hpot_v v_inf).2.1 (hpot_v v_inf).2.2
  -- Step 4: Now `C1 = C2 = C3 = M.U0 / 3 =: C0 > 0`, and `∑ e : Fin 6, M.d e` has `0 ≤ orderTop`
  -- at EVERY place `v : M.Place`, hence equals a positive real constant `d_sum > 0`:
  let C0 : ℝ := M.U0 / 3
  change C1 = M.U0 / 3 at hC1_U
  change C2 = M.U0 / 3 at hC2_U
  change C3 = M.U0 / 3 at hC3_U
  have hC0_pos : 0 < C0 := by dsimp only [C0]; rw [← hC1_U]; exact hC1_pos
  rw [hC1_U] at hpot1_L
  rw [hC2_U] at hpot2_L
  rw [hC3_U] at hpot3_L
  have hsum_d_holo : ∀ v : M.Place, 0 ≤ (M.laurentEval v (∑ e : Fin 6, M.d e)).orderTop := by
    intro v
    rw [map_sum]
    simp_rw [← M.laurentArc_d v]
    by_cases hfin : ∀ e : Fin 6, 0 ≤ ((M.laurentArc v).d e).order
    · refine orderTop_sum_ge _ _ 0 fun e _ => ?_
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((M.laurentArc v).d_ne_zero e),
          WithTop.coe_le_coe]
      exact hfin e
    · have hinf : ∃ e : Fin 6, ((M.laurentArc v).d e).order < 0 := by
        by_contra hall; apply hfin; intro e; by_contra hlt; exact hall ⟨e, by omega⟩
      exact ((M.laurentArc v).infinity_star_equal_potentials_and_principal_sum
        hinf hC1_pos hC2_pos hC3_pos
        (hpot_v v).1 (hpot_v v).2.1 (hpot_v v).2.2).2.2
  obtain ⟨d_sum_c, hd_sum_eq⟩ :=
    M.eq_const_of_laurent_orderTop_nonneg (∑ e : Fin 6, M.d e) hsum_d_holo
  have hex_d_sum : ∃ d_sum : ℝ, 0 < d_sum ∧
      (∑ e : Fin 6, M.d e) = algebraMap ℂ M.L (d_sum : ℂ) := by
    let Fd_term (e : Fin 6) : MvPolynomial (Fin 17) ℝ :=
      ((jetPos1 (sqDistPair e).2 - jetPos1 (sqDistPair e).1) ^ 2 +
        (jetPos2 (sqDistPair e).2 - jetPos2 (sqDistPair e).1) ^ 2) *
      MvPolynomial.X (jetEdgeRecipIdx e)
    let Fd : MvPolynomial (Fin 17) ℝ := ∑ e : Fin 6, Fd_term e
    have hFd_ev : MvPolynomial.aeval M.x (MvPolynomial.map (algebraMap ℝ ℂ) Fd) =
        algebraMap ℂ M.L d_sum_c := by
      rw [← hd_sum_eq]
      dsimp [Fd]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [Fd_term, DimOneCurveModel.d]
      rw [M.hZ_def e, M.hr_def e]
      unfold jetSqDistC jetPos1C jetPos2C
      simp [map_mul, map_add, map_sub, map_pow]
    have hFd_pos : 0 < MvPolynomial.aeval (jetCurveC M.z_s M.w_s t_mid) Fd := by
      dsimp only [Fd]
      rw [map_sum]
      have hterm_nn : ∀ e : Fin 6,
          0 ≤ MvPolynomial.aeval (jetCurveC M.z_s M.w_s t_mid) (Fd_term e) := fun e => by
        dsimp only [Fd_term]
        rw [map_mul, map_add, map_pow, map_pow, MvPolynomial.aeval_X]
        exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (M.jetCurveC_recip_pos ht_mid e).le
      have hterm2_pos : 0 < MvPolynomial.aeval (jetCurveC M.z_s M.w_s t_mid) (Fd_term 2) := by
        dsimp only [Fd_term, sqDistPair, Matrix.cons_val, jetPos1, jetPos2]
        simp only [map_mul, map_add, map_sub, map_pow, map_zero, MvPolynomial.aeval_X]
        have hx0_pos : 0 < jetCurveC M.z_s M.w_s t_mid 0 := by
          dsimp [jetCurveC, jetStateC]
          exact norm_pos_iff.mpr
            (sub_ne_zero.mpr ((M.hSol_s.collisionFree t_mid ht_mid).ne (by decide)))
        have hr2_pos := M.jetCurveC_recip_pos ht_mid 2
        exact mul_pos (by nlinarith [hx0_pos]) hr2_pos
      exact Finset.sum_pos' (fun e _ => hterm_nn e) ⟨2, Finset.mem_univ 2, hterm2_pos⟩
    obtain ⟨d_sum, hd_pos, hdc_eq⟩ :=
      M.exists_pos_real_of_eq_aeval_real Fd d_sum_c hFd_ev hFd_pos
    rw [hdc_eq] at hd_sum_eq
    exact ⟨d_sum, hd_pos, hd_sum_eq⟩
  obtain ⟨d_sum, hd_sum_pos, hd_sum_L⟩ := hex_d_sum
  -- Step 5: Conic elimination on `z_j = C0 * (d_j + b_j)` forces `z1 ∈ ℂ`, contradicting `hd05_pole`!
  let C0_L : M.L := algebraMap ℂ M.L (C0 : ℂ)
  let u1 : M.L := C0_L * M.d 0
  let v1 : M.L := C0_L * M.d 5
  let u2 : M.L := C0_L * M.d 1
  let v2 : M.L := C0_L * M.d 4
  let u3 : M.L := C0_L * M.d 2
  let v3 : M.L := C0_L * M.d 3
  let z1 : M.L := u1 + v1
  let z2 : M.L := u2 + v2
  let z3 : M.L := u3 + v3
  let S_r : ℝ := C0 * d_sum
  have hS_pos : 0 < S_r := mul_pos hC0_pos hd_sum_pos
  let Q_r : ℝ := 4 * C0 ^ 2 + 2 * S_r
  let S : M.L := algebraMap ℂ M.L (S_r : ℂ)
  let Q : M.L := algebraMap ℂ M.L (Q_r : ℂ)
  have huv_prod : ∀ (e b : Fin 6), M.r e + M.r b = C0_L →
      (C0_L * M.d e) * (C0_L * M.d b) = C0_L * M.d e + C0_L * M.d b := by
    intro e b hpot
    have hde := M.d_mul_r e
    have hdb := M.d_mul_r b
    calc (C0_L * M.d e) * (C0_L * M.d b)
        = C0_L * (M.d e * M.d b * C0_L) := by ring
      _ = C0_L * (M.d e * M.d b * (M.r e + M.r b)) := by rw [← hpot]
      _ = C0_L * ((M.d e * M.r e) * M.d b + M.d e * (M.d b * M.r b)) := by ring
      _ = C0_L * M.d e + C0_L * M.d b := by rw [hde, hdb]; ring
  have hp1 : u1 * v1 = z1 := huv_prod 0 5 hpot1_L
  have hp2 : u2 * v2 = z2 := huv_prod 1 4 hpot2_L
  have hp3 : u3 * v3 = z3 := huv_prod 2 3 hpot3_L
  have hS_eq : z1 + z2 + z3 = S := by
    have hsum_rew : z1 + z2 + z3 = C0_L * (∑ e : Fin 6, M.d e) := by
      dsimp [z1, z2, z3, u1, v1, u2, v2, u3, v3]
      rw [Fin.sum_univ_six]; ring
    rw [hsum_rew, hd_sum_L]
    dsimp [C0_L, S, S_r]
    rw [← map_mul]; congr 1; push_cast; ring
  have hQ_eq : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = Q := by
    have huv_sq : u1 ^ 2 + v1 ^ 2 + u2 ^ 2 + v2 ^ 2 + u3 ^ 2 + v3 ^ 2 = 4 * C0_L ^ 2 := by
      have h1 : u1 ^ 2 + v1 ^ 2 + u2 ^ 2 + v2 ^ 2 + u3 ^ 2 + v3 ^ 2 =
          C0_L ^ 2 * (∑ e : Fin 6, (M.d e) ^ 2) := by
        dsimp [u1, v1, u2, v2, u3, v3]
        rw [Fin.sum_univ_six]; ring
      rw [h1, Finset.sum_congr rfl (fun e _ => M.d_sq e), M.hZ_sum]; ring
    have hz_sq : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = 4 * C0_L ^ 2 + 2 * S := by
      dsimp [z1, z2, z3] at hp1 hp2 hp3 hS_eq ⊢
      linear_combination huv_sq + 2 * hp1 + 2 * hp2 + 2 * hp3 + 2 * hS_eq
    rw [hz_sq]
    dsimp [C0_L, S, Q, Q_r]
    have h4 : (4 : M.L) = algebraMap ℂ M.L 4 := (map_ofNat (algebraMap ℂ M.L) 4).symm
    have h2 : (2 : M.L) = algebraMap ℂ M.L 2 := (map_ofNat (algebraMap ℂ M.L) 2).symm
    rw [h4, h2, ← map_pow, ← map_mul, ← map_mul, ← map_add]
    congr 1; push_cast; ring
  have hgram_uv :
      let r1sq := u1 ^ 2; let b1sq := v1 ^ 2
      let r2sq := u2 ^ 2; let b2sq := v2 ^ 2
      let r3sq := u3 ^ 2; let b3sq := v3 ^ 2
      let G01 := r1sq + r2sq - b3sq
      let G02 := r1sq + r3sq - b2sq
      let G12 := r2sq + r3sq - b1sq
      r1sq * (4 * r2sq * r3sq - G12 * G12) -
        r3sq * G01 * G01 - r2sq * G02 * G02 + G01 * G02 * G12 = 0 := by
    have hg0 := M.hZ_gram
    unfold planarGramClearedMvPoly6 at hg0
    simp only [map_add, map_sub, map_mul, map_ofNat, MvPolynomial.aeval_X] at hg0
    rw [← M.d_sq 0, ← M.d_sq 1, ← M.d_sq 2, ← M.d_sq 3, ← M.d_sq 4, ← M.d_sq 5] at hg0
    dsimp [u1, v1, u2, v2, u3, v3]
    linear_combination C0_L ^ 6 * hg0
  have hpoly_L := infinity_conic_degree9_elimination
    (z1 := z1) (z2 := z2) (z3 := z3) rfl rfl rfl hp1 hp2 hp3 hS_eq hQ_eq hgram_uv
  -- Lift `infinityConicCoeff S Q` to `U_poly : Polynomial ℂ`:
  let U_poly : Polynomial ℂ :=
    ∑ k : Fin 10, Polynomial.C (infinityConicCoeff (S_r : ℂ) (Q_r : ℂ) k) *
      Polynomial.X ^ (k : ℕ)
  have hcoeff_map : ∀ k : Fin 10,
      algebraMap ℂ M.L (infinityConicCoeff (S_r : ℂ) (Q_r : ℂ) k) =
        infinityConicCoeff S Q k := by
    intro k
    dsimp [S, Q]
    fin_cases k <;>
      simp [infinityConicCoeff, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  have hU_eval : Polynomial.aeval z1 U_poly = 0 := by
    dsimp [U_poly]
    rw [map_sum]
    have hcongr : (∑ k : Fin 10,
          (Polynomial.aeval z1)
            (Polynomial.C (infinityConicCoeff (S_r : ℂ) (Q_r : ℂ) k) *
              Polynomial.X ^ (k : ℕ))) =
        ∑ k : Fin 10, infinityConicCoeff S Q k * z1 ^ (k : ℕ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hcoeff_map k]
    rw [hcongr]
    exact hpoly_L
  have hU_ne : U_poly ≠ 0 := by
    intro h0
    have hc9 := congrArg (fun p : Polynomial ℂ => p.coeff 9) h0
    dsimp [U_poly] at hc9
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (9 : Fin 10)] at hc9
    · have h9val : ((9 : Fin 10) : ℕ) = 9 := rfl
      rw [h9val, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hc9
      change -6144 * (S_r : ℂ) = 0 at hc9
      exact mul_ne_zero (by norm_num : (-6144 : ℂ) ≠ 0)
        (Complex.ofReal_ne_zero.mpr hS_pos.ne') hc9
    · intro k _ hk9
      have hne_val : (9 : ℕ) ≠ (k : ℕ) := fun hv => hk9 (Fin.ext hv.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne_val]
    · intro h9; exact absurd (Finset.mem_univ (9 : Fin 10)) h9
  obtain ⟨z1_c, hz1_const⟩ := exists_complex_eq_of_aeval_zero hU_ne hU_eval
  -- Contradiction: `z1 = algebraMap ℂ M.L z1_c` has `0 ≤ orderTop` at `v_inf`,
  -- whereas `z1 = C0_L * (M.d 0 + M.d 5)` has `orderTop < 0` at `v_inf`!
  have hz1_nn : ((0 : ℤ) : WithTop ℤ) ≤ (M.laurentEval v_inf z1).orderTop := by
    rw [hz1_const, M.laurentEval_algebraMap_C]
    exact orderTop_C_nonneg z1_c
  have hz1_neg : (M.laurentEval v_inf z1).orderTop < ((0 : ℤ) : WithTop ℤ) := by
    have hev : M.laurentEval v_inf z1 =
        HahnSeries.C (C0 : ℂ) * ((M.laurentArc v_inf).d 0 + (M.laurentArc v_inf).d 5) := by
      dsimp [z1, u1, v1, C0_L]
      rw [← mul_add, map_mul, map_add, M.laurentEval_algebraMap_C,
          M.laurentArc_d, M.laurentArc_d]
    have hC0_ord : (HahnSeries.C (C0 : ℂ) : LaurentSeries ℂ).orderTop = ((0 : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.C_apply,
          HahnSeries.orderTop_single (Complex.ofReal_ne_zero.mpr hC0_pos.ne')]
    rw [hev, HahnSeries.orderTop_mul, hC0_ord]
    simpa using hd05_pole
  exact not_lt_of_ge hz1_nn hz1_neg

/-- Packages `exists_finite_place_with_three_zeros` directly into a `FiniteInertialLaurentModel ℂ`
with `≥ 3` vanishing distances (`0 sorry`). -/
theorem exists_finiteInertialModel_with_three_zeros (M : DimOneCurveModel) :
    ∃ F : FiniteInertialLaurentModel ℂ,
      (∀ e : Fin 6, 0 ≤ (F.d e).order) ∧
      3 ≤ maskCount (fun e : Fin 6 => decide (1 ≤ (F.d e).order)) := by
  obtain ⟨v, hfin_d, hge3⟩ := M.exists_finite_place_with_three_zeros
  have hfinZ : ∀ e : Fin 6, 0 ≤ ((M.laurentArc v).Z e).orderTop :=
    (M.laurentArc v).finite_shape_iff_order_d_nonneg.mpr hfin_d
  let F := (M.laurentArc v).finiteInertialModel hfinZ
  obtain ⟨_, _, _, _, _, hF_d⟩ := (M.laurentArc v).finiteInertialModel_spec hfinZ
  refine ⟨F, ?_, ?_⟩
  · dsimp only [F]; rw [hF_d]; exact hfin_d
  · dsimp only [F]; rw [hF_d]; exact hge3

end DimOneCurveModel

end Saari.EqualMass
