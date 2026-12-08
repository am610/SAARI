import SaariVerification.InfinityLaurentSystem
import SaariVerification.InfinityTransverseForceComparison

namespace SaariVerification

open scoped BigOperators LaurentSeries

set_option maxHeartbeats 6500000 in
/-- At a zero on a transverse star, two inner leaves cannot share their
leading value in the nonconstant circular column. -/
theorem infinity_star_equal_leading_leaves_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c : K⸨X⸩) (p j s : ℤ) (hp : p < 0) (hs : 0 < s)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K} (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (x y : Fin 4 → K) (hX : ∀ i, LaurentTermAt (S.x i) p (x i)) (hY : ∀ i, LaurentTermAt (S.y i) p (y i))
    (hx₁ : x 1 ≠ 0) (hx₂ : x 2 = x 1) (hx₃ : x 3 ≠ x 1)
    (hy₁ : y 1 ≠ 0) (hy₂ : y 2 = y 1) (hy₃ : y 3 = y 1)
    (a b d : K) (hAny : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) (hPot : a + b + d = 0) :
    let β : Fin 4 → Fin 4 → K := ![![0, 0, 0, 0], ![0, 0, a, b], ![0, a, 0, d], ![0, b, d, 0]]
    (∀ i l, LaurentTermAt (S.w i l) (-s) (β i l)) → False := by
  intro β hW
  let D := scaledLaurentEuler c (0 : Derivation k K K)
  let P (z : K⸨X⸩) := D z + S.angularRate * z
  let M (z : K⸨X⸩) := D z + (-S.angularRate) * z
  let F (u : Fin 4 → K) (i : Fin 4) := ∑ l, (u l - u i) * β i l ^ 3
  have hPX (i : Fin 4) : LaurentTermAt (P (P (S.x i))) (p - 3 * s) (F x i) := by
    have h : P (P (S.x i)) = ∑ l, (S.x l - S.x i) * S.w i l ^ 3 := S.acceleration_x i
    rw [h, sub_eq_add_neg, ← mul_neg]
    exact laurent_newton_force_term S.x S.w p (-s) x β hX hW i
  have hMY (i : Fin 4) : LaurentTermAt (M (M (S.y i))) (p - 3 * s) (F y i) := by
    have h : M (M (S.y i)) = ∑ l, (S.y l - S.y i) * S.w i l ^ 3 := S.acceleration_y i
    rw [h, sub_eq_add_neg, ← mul_neg]
    exact laurent_newton_force_term S.y S.w p (-s) y β hY hW i
  have hF₁ : F x 1 = (x 3 - x 1) * b ^ 3 := by simp [F, β, Fin.sum_univ_four, hx₂]
  have hF₂ : F x 2 = (x 3 - x 1) * d ^ 3 := by simp [F, β, Fin.sum_univ_four, hx₂]
  have hF₃ : F y 1 = 0 := by simp [F, β, Fin.sum_univ_four, hy₂, hy₃]
  have hBd : b ≠ 0 ∨ d ≠ 0 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    have ha : a = 0 := by linear_combination hPot - h.1 - h.2
    exact hAny.elim (fun hn => hn ha) (fun hn => hn.elim (fun hb => hb h.1) (fun hd => hd h.2))
  have hStrong : ∃ i, (P (P (S.x i))).coeff (p - 3 * s) ≠ 0 ∨ (M (M (S.y i))).coeff (p - 3 * s) ≠ 0 := by
    rcases hBd with hb | hd
    · exact ⟨1, Or.inl (by rw [(hPX 1).coeff, hF₁]; exact mul_ne_zero (sub_ne_zero.mpr hx₃) (pow_ne_zero 3 hb))⟩
    · exact ⟨2, Or.inl (by rw [(hPX 2).coeff, hF₂]; exact mul_ne_zero (sub_ne_zero.mpr hx₃) (pow_ne_zero 3 hd))⟩
  have hLower {z : K⸨X⸩} {r : ℤ} {e : K} (h : LaurentTermAt z r e) (l : ℤ) (hl : l < r) :
      z.coeff l = 0 := (h.earlier hl).coeff
  obtain ⟨hω, hTime⟩ := infinity_transverse_force_comparison (k := k) c S.angularRate p j (3 * s) hp (by omega)
    hc hc₀ S.x S.y (fun i => hLower (hX i)) (fun i => hLower (hY i)) 1 1
    (by rw [(hX 1).coeff]; exact hx₁) (by rw [(hY 1).coeff]; exact hy₁)
    (fun i => hLower (hPX i)) (fun i => hLower (hMY i)) hStrong ((hMY 1).coeff.trans hF₃)
  let L := ((((p + j : ℤ) : K) * c.coeff j) + S.angularRate.coeff j) *
    ((p : K) * c.coeff j + S.angularRate.coeff j)
  have hLead (i : Fin 4) : F x i = L * x i := by
    have h := (transverse_angular_acceleration_coeff (k := k) hc hω (hLower (hX i))).2
    change (P (P (S.x i))).coeff (p + 2 * j) = _ at h
    rwa [show p + 2 * j = p - 3 * s by omega, (hPX i).coeff, (hX i).coeff] at h
  have hEq : b ^ 3 = d ^ 3 := by
    have h₁ := hLead 1
    have h₂ := hLead 2
    rw [hF₁] at h₁
    rw [hF₂, hx₂] at h₂
    exact mul_left_cancel₀ (sub_ne_zero.mpr hx₃) (h₁.trans h₂.symm)
  have hb : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 3 ≠ 0)] at hEq
    have hd : d = 0 := pow_eq_zero hEq.symm
    exact hBd.elim (fun hn => hn h) (fun hn => hn hd)
  have hd : d ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 3 ≠ 0)] at hEq
    exact hb (pow_eq_zero hEq)
  have hSmall (i : Fin 4) (hi : i ≠ 3) (hDiff : x i - x 3 ≠ 0) (θ : K)
      (hRecip : LaurentTermAt (S.w i 3) (-s) θ) (hθ : θ ≠ 0) :
      LaurentTermAt (S.y i - S.y 3) (2 * s - p) (θ⁻¹ ^ 2 * (x i - x 3)⁻¹) := by
    have hXdiff := (hX i).sub (hX 3)
    have h := (hRecip.inv hθ).sq.mul (hXdiff.inv hDiff)
    have he : S.y i - S.y 3 = (S.w i 3)⁻¹ ^ 2 * (S.x i - S.x 3)⁻¹ := by
      rw [← S.square i 3 hi, mul_right_comm, mul_inv_cancel₀ (hXdiff.ne_zero hDiff), one_mul]
    rw [← he, neg_neg, ← sub_eq_add_neg] at h
    exact h
  have hDiff : x 1 - x 3 ≠ 0 := sub_ne_zero.mpr hx₃.symm
  have hSmall₁ := hSmall 1 (by decide) hDiff b (hW 1 3) hb
  have hSmall₂ := hSmall 2 (by decide) (by simpa only [hx₂] using hDiff) d (hW 2 3) hd
  have hSmall₁₂ := hSmall₁.sub hSmall₂
  have hIdentity : (S.y 1 - S.y 3) - (S.y 2 - S.y 3) = S.y 1 - S.y 2 := by ring
  rw [hIdentity] at hSmall₁₂
  have hProduct := ((hX 1).sub (hX 2)).mul hSmall₁₂
  rw [S.square 1 2 (by decide), hx₂, sub_self, zero_mul, show p + (2 * s - p) = 2 * s by omega] at hProduct
  have hOne := hProduct.mul (hW 1 2).sq
  rw [show 2 * s + 2 * -s = 0 by omega, zero_mul, ← mul_pow, inv_mul_cancel₀ (S.reciprocal_nonzero 1 2 (by decide)), one_pow] at hOne
  exact one_ne_zero (by simpa only [← HahnSeries.single_zero_one, HahnSeries.coeff_single_same] using hOne.coeff)

set_option maxHeartbeats 3100000 in
set_option maxRecDepth 4096 in
private theorem star_leaf_permutation_data : ∀ a b : Fin 3, a ≠ b →
    ∃ g : Fin 4 → Fin 4, Function.Injective g ∧ g 0 = 0 ∧ g 1 = a.succ ∧ g 2 = b.succ := by decide

private theorem star_matrix_from_reciprocal_coeffs {K : Type*} [Field K] (β : Fin 4 → Fin 4 → K)
    (hSym : ∀ i l, β i l = β l i) (hDiag : ∀ i, β i i = 0) (hZero : ∀ l, β 0 l = 0) :
    β = ![![0, 0, 0, 0], ![0, 0, β 1 2, β 1 3], ![0, β 1 2, 0, β 2 3], ![0, β 1 3, β 2 3, 0]] := by
  funext i l
  fin_cases i <;> fin_cases l <;>
    first | exact hDiag _ | rfl | exact hZero _ | exact (hSym _ 0).trans (hZero _) | exact hSym _ _

set_option maxHeartbeats 6500000 in
/-- For a transverse star with an internal zero, the large circular
column has distinct leading coefficients on the three leaves. -/
theorem LaurentCircularNewtonianSystem.star_large_column_injective_of_zero {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c : K⸨X⸩) (p j : ℤ) (hp : p < 0)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K} (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (x y : Fin 4 → K) (hX : ∀ i, LaurentTermAt (S.x i) p (x i)) (hY : ∀ i, LaurentTermAt (S.y i) p (y i))
    (hx₀ : x 0 = 0) (hx : ∀ i, i ≠ 0 → x i ≠ 0) (w : K) (hw : w ≠ 0) (hy : ∀ i, i ≠ 0 → y i = w)
    (hOuter : ∀ l, l ≠ 0 → LaurentTermAt (S.w 0 l) (-p) ((S.w 0 l).coeff (-p)))
    (hPole : ∃ e, ((S.edge e)⁻¹).order < 0) : Function.Injective (x ∘ Fin.succ) := by
  intro a b hab
  apply Classical.byContradiction
  intro hNe
  obtain ⟨g, hg, hg₀, hg₁, hg₂⟩ := star_leaf_permutation_data a b hNe
  let σ := Equiv.ofBijective g ((Finite.injective_iff_bijective (f := g)).mp hg)
  let T := S.relabel σ
  let x' := x ∘ σ
  let y' := y ∘ σ
  have hσ₀ : σ 0 = 0 := hg₀
  have hσ (i : Fin 4) (hi : i ≠ 0) : σ i ≠ 0 := hσ₀ ▸ σ.injective.ne hi
  have hx1 : x' 1 ≠ 0 := hx _ (hσ 1 (by decide))
  have hx2 : x' 2 = x' 1 := by change x (g 2) = x (g 1); rw [hg₂, hg₁]; exact hab.symm
  have hx3 : x' 3 ≠ x' 1 := by
    intro h
    have hXt (i : Fin 4) : LaurentTermAt (T.x i) p (x' i) := hX (σ i)
    have he := (LaurentTermAt.finset_sum Finset.univ (fun i _ => hXt i)).coeff.symm
    rw [T.centered_x, HahnSeries.coeff_zero, Fin.sum_univ_four, hx2, h] at he
    have hx0 : x' 0 = 0 := by change x (σ 0) = 0; rwa [hσ₀]
    rw [hx0, zero_add] at he
    exact hx1 ((mul_eq_zero.mp (show (3 : K) * x' 1 = 0 by linear_combination he)).resolve_left (by norm_num))
  have hy' (i : Fin 4) (hi : i ≠ 0) : y' i = w := hy _ (hσ i hi)
  have hy1 : y' 1 ≠ 0 := (hy' 1 (by decide)).symm ▸ hw
  have hy2 : y' 2 = y' 1 := (hy' 2 (by decide)).trans (hy' 1 (by decide)).symm
  have hy3 : y' 3 = y' 1 := (hy' 3 (by decide)).trans (hy' 1 (by decide)).symm
  have hPole' : ∃ e, ((T.edge e)⁻¹).order < 0 := by
    obtain ⟨e, he⟩ := hPole
    refine ⟨(fourEdgeOrder σ).symm e, ?_⟩
    rw [S.edge_relabel, (fourEdgeOrder σ).apply_symm_apply]
    exact he
  obtain ⟨s, hs, hTerm, hNZ, hSum⟩ := T.maximal_reciprocal_pole hPole'
  let β (i l : Fin 4) := (T.w i l).coeff (-s)
  have hDiag (i : Fin 4) : β i i = 0 := by simp only [β, T.diagonal, HahnSeries.coeff_zero]
  have hSym (i l : Fin 4) : β i l = β l i := by simp only [β, T.symmetric i l]
  have hZero (l : Fin 4) : β 0 l = 0 := by
    by_cases hl : l = 0
    · rw [hl]; exact hDiag 0
    change (S.w (σ 0) (σ l)).coeff (-s) = 0
    rw [hσ₀]
    exact ((hOuter (σ l) (hσ l hl)).earlier (by omega)).coeff
  have hβ := star_matrix_from_reciprocal_coeffs β hSym hDiag hZero
  have hAny : β 1 2 ≠ 0 ∨ β 1 3 ≠ 0 ∨ β 2 3 ≠ 0 := by
    obtain ⟨e, he⟩ := hNZ
    fin_cases e
    · exact (he (hZero 1)).elim
    · exact (he (hZero 2)).elim
    · exact (he (hZero 3)).elim
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  have hPot : β 1 2 + β 1 3 + β 2 3 = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hSum
    change β 0 1 + (β 0 2 + (β 0 3 + (β 1 2 + (β 1 3 + β 2 3)))) = 0 at hSum
    rw [hZero 1, hZero 2, hZero 3] at hSum
    linear_combination hSum
  apply infinity_star_equal_leading_leaves_false (k := k) c p j s hp hs hc hc₀ T x' y'
    (fun i => hX (σ i)) (fun i => hY (σ i)) hx1 hx2 hx3 hy1 hy2 hy3 _ _ _ hAny hPot
  rw [← hβ]
  exact hTerm

end SaariVerification
