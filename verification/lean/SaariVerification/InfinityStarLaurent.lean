import SaariVerification.InfinityStarCoincidentLeaves
import SaariVerification.InfinityStarLaurentInner
import SaariVerification.InfinityStarLaurentForces
import SaariVerification.InfinityStarGeometry

namespace SaariVerification

open scoped BigOperators LaurentSeries

private def starInnerEdge : Fin 3 → Fin 6 := ![3, 5, 4]

private def starDifferences {R : Type*} [AddGroup R] (X : Fin 3 → R) : Fin 3 → R :=
  ![X 1 - X 0, X 2 - X 1, X 0 - X 2]

private theorem star_difference_lead {K : Type*} [Field K] {X : Fin 3 → K⸨X⸩} {x : Fin 3 → K} {p : ℤ}
    (h : ∀ i, LaurentTermAt (X i) p (x i)) (i : Fin 3) :
    LaurentTermAt (starDifferences X i) p (starDifferences x i) := by
  fin_cases i
  · exact (h 1).sub (h 0)
  · exact (h 2).sub (h 1)
  · exact (h 0).sub (h 2)

private theorem star_difference_product {R : Type*} [Ring R] (X Y : Fin 3 → R) (i : Fin 3) :
    triangleEdgeProduct X Y i = starDifferences X i * starDifferences Y i := by fin_cases i <;> rfl

set_option maxHeartbeats 12000000 in
/-- The transverse Laurent equations exclude a zero on an oriented star. -/
theorem infinity_oriented_star_laurent_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c : K⸨X⸩) (p j : ℤ) (hp : p < 0) (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K} (hI : I ≠ 0)
    (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (x y : Fin 4 → K) (hX : ∀ i, LaurentTermAt (S.x i) p (x i)) (hY : ∀ i, LaurentTermAt (S.y i) p (y i))
    (hx₀ : x 0 = 0) (w : K) (hw : w ≠ 0) (hy₀ : y 0 = -3 * w)
    (hMain : ∀ i : Fin 3, y i.succ = w ∧ x i.succ ≠ 0)
    (hOuter : ∀ i : Fin 3, LaurentTermAt (S.w 0 i.succ) (-p) ((S.w 0 i.succ).coeff (-p)))
    (hPole : ∃ e, ((S.edge e)⁻¹).order < 0) : False := by
  classical
  let D := scaledLaurentEuler c (0 : Derivation k K K)
  let covariant (ω : K⸨X⸩) : K⸨X⸩ →+ K⸨X⸩ :=
    { toFun := fun u => D u + ω * u
      map_zero' := by simp
      map_add' := by intro a b; rw [map_add, mul_add]; abel }
  let P := covariant S.angularRate
  let M := covariant (-S.angularRate)
  have hXL (i : Fin 4) (hi : i ≠ 0) : x i ≠ 0 := by
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    exact (hMain a).2
  have hYL (i : Fin 4) (hi : i ≠ 0) : y i = w := by
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    exact (hMain a).1
  have hOuter' (i : Fin 4) (hi : i ≠ 0) : LaurentTermAt (S.w 0 i) (-p) ((S.w 0 i).coeff (-p)) := by
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    exact hOuter a
  have hInj : Function.Injective (x ∘ Fin.succ) :=
    S.star_large_column_injective_of_zero (k := k) c p j hp hc hc₀ x y hX hY hx₀ hXL w hw hYL hOuter' hPole
  obtain ⟨s, hs, hW, hAny, hSum⟩ := S.maximal_reciprocal_pole hPole
  let W (i : Fin 3) := ((S.edge (starInnerEdge i))⁻¹)
  let b (i : Fin 3) := (W i).coeff (-s)
  have hW₀ : W 0 = S.w 1 2 := inv_inv _
  have hW₁ : W 1 = S.w 2 3 := inv_inv _
  have hW₂ : W 2 = S.w 1 3 := inv_inv _
  have hβTerm (i : Fin 3) : LaurentTermAt (W i) (-s) (b i) := by
    simpa only [LaurentCircularNewtonianSystem.edge, inv_inv, b, W] using
      hW (fourPairs (starInnerEdge i)).1 (fourPairs (starInnerEdge i)).2
  have hOuterZero (i : Fin 3) : (S.w 0 i.succ).coeff (-s) = 0 := ((hOuter i).earlier (by omega)).coeff
  have hRecSum : ∑ i, b i = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hSum ⊢
    change (S.w 0 1).coeff (-s) + ((S.w 0 2).coeff (-s) + ((S.w 0 3).coeff (-s) +
      ((S.w 1 2).coeff (-s) + ((S.w 1 3).coeff (-s) + (S.w 2 3).coeff (-s))))) = 0 at hSum
    change (W 0).coeff (-s) + ((W 1).coeff (-s) + (W 2).coeff (-s)) = 0
    have h₁ : (S.w 0 1).coeff (-s) = 0 := hOuterZero 0
    have h₂ : (S.w 0 2).coeff (-s) = 0 := hOuterZero 1
    have h₃ : (S.w 0 3).coeff (-s) = 0 := hOuterZero 2
    simp only [h₁, h₂, h₃, zero_add] at hSum
    rw [hW₀, hW₁, hW₂]
    linear_combination hSum
  have hRecNZ : ∃ i, b i ≠ 0 := by
    obtain ⟨e, he⟩ := hAny
    fin_cases e
    · exact (he (hOuterZero 0)).elim
    · exact (he (hOuterZero 1)).elim
    · exact (he (hOuterZero 2)).elim
    · exact ⟨0, by dsimp only [b]; rwa [hW₀]⟩
    · exact ⟨2, by dsimp only [b]; rwa [hW₂]⟩
    · exact ⟨1, by dsimp only [b]; rwa [hW₁]⟩
  have hWnonzero (i : Fin 3) : W i ≠ 0 := by
    fin_cases i
    · exact hW₀ ▸ S.reciprocal_nonzero 1 2 (by decide)
    · exact hW₁ ▸ S.reciprocal_nonzero 2 3 (by decide)
    · exact hW₂ ▸ S.reciprocal_nonzero 1 3 (by decide)
  let A := starDifferences (S.x ∘ Fin.succ)
  let B := starDifferences (S.y ∘ Fin.succ)
  let a := starDifferences (x ∘ Fin.succ)
  have hA (i : Fin 3) : LaurentTermAt (A i) p (a i) := star_difference_lead (fun i => hX i.succ) i
  have ha (i : Fin 3) : a i ≠ 0 := by
    fin_cases i
    · exact sub_ne_zero.mpr (hInj.ne (by decide : (1 : Fin 3) ≠ 0))
    · exact sub_ne_zero.mpr (hInj.ne (by decide : (2 : Fin 3) ≠ 1))
    · exact sub_ne_zero.mpr (hInj.ne (by decide : (0 : Fin 3) ≠ 2))
  have hBSum : ∑ i, B i = 0 := by
    simp only [Fin.sum_univ_three]
    change (S.y 2 - S.y 1) + (S.y 3 - S.y 2) + (S.y 1 - S.y 3) = 0
    ring
  have hSq (i : Fin 3) : A i * B i = (W i)⁻¹ ^ 2 := by
    fin_cases i
    · exact hW₀ ▸ (S.square 2 1 (by decide) |>.trans (by rw [S.symmetric 2 1]))
    · exact hW₁ ▸ (S.square 3 2 (by decide) |>.trans (by rw [S.symmetric 3 2]))
    · exact hW₂ ▸ S.square 1 3 (by decide)
  obtain ⟨hb, hB⟩ := infinity_star_laurent_inner_common_order A B W p s a b hA ha hβTerm hWnonzero hSq hBSum hRecSum hRecNZ
  let β (i : Fin 3) := (b i)⁻¹
  have hβ (i : Fin 3) : β i ≠ 0 := inv_ne_zero (hb i)
  have hβU : ∑ i, (β i)⁻¹ = 0 := by simpa only [β, inv_inv] using hRecSum
  have hLength (i : Fin 3) : LaurentTermAt (S.edge (starInnerEdge i)) s (β i) := by
    simpa only [W, β, inv_inv, neg_neg] using (hβTerm i).inv (hb i)
  have hY0 : LaurentTermAt (S.y 0) p (-3 * w) := hy₀ ▸ hY 0
  have hY0NZ : -3 * w ≠ 0 := mul_ne_zero (by norm_num) hw
  obtain ⟨v, hv, hX0⟩ := S.star_outer_orders hI p s hs (β 0) (β 1) (β 2) (-3 * w) hY0NZ
    (hLength 0) (hLength 1) (hLength 2) hY0
  let X (i : Fin 3) := S.x i.succ + S.x 0 / 3
  let Y (i : Fin 3) := S.y i.succ + S.y 0 / 3
  let y' (i : Fin 3) := (Y i).coeff (2 * s - p)
  have hInv₃ : LaurentTermAt ((3 : K⸨X⸩)⁻¹) 0 ((3 : K)⁻¹) := by
    simpa only [Nat.cast_ofNat, neg_zero] using (laurent_nat_constant_term (K := K) 3).inv (by norm_num)
  have hDiv {u : K⸨X⸩} {d : ℤ} {a : K} (h : LaurentTermAt u d a) : LaurentTermAt (u / 3) d (a / 3) := by
    simpa only [div_eq_mul_inv, add_zero] using h.mul hInv₃
  have hXTerm (i : Fin 3) : LaurentTermAt (X i) p (x i.succ) := by
    simpa only [add_zero] using (hX i.succ).add ((hDiv hX0).earlier (show p < -p by omega))
  let previous : Fin 3 → Fin 3 := ![2, 0, 1]
  have hThree : (3 : K⸨X⸩) ≠ 0 := (laurent_nat_constant_term (K := K) 3).ne_zero (by norm_num)
  have hYRep (i : Fin 3) : Y i = (B (previous i) - B i) / 3 := by
    apply (eq_div_iff hThree).mpr
    dsimp only [Y, B]
    rw [add_mul, div_mul_cancel₀ _ hThree]
    have h := S.centered_y
    simp only [Fin.sum_univ_four] at h
    fin_cases i <;> change _ = _ <;> unfold starDifferences previous <;> simp <;> linear_combination h
  have hYTerm (i : Fin 3) : LaurentTermAt (Y i) (2 * s - p) (y' i) := by
    have h := hDiv ((hB (previous i)).sub (hB i))
    rw [← hYRep] at h
    change LaurentTermAt (Y i) (2 * s - p) ((Y i).coeff (2 * s - p))
    exact h.coeff.symm ▸ h
  have hCenterX : ∑ i : Fin 3, x i.succ = 0 := by
    have he := (LaurentTermAt.finset_sum Finset.univ (fun i _ => hX i)).coeff
    rw [S.centered_x, HahnSeries.coeff_zero, Fin.sum_univ_succ, hx₀, zero_add] at he
    exact he.symm
  have hCenterY : ∑ i, y' i = 0 := by
    have he := (LaurentTermAt.finset_sum Finset.univ (fun i _ => hYTerm i)).coeff
    have hYSum : ∑ i, Y i = 0 := by
      simp only [Finset.sum_add_distrib, Y, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      have hCancel : 3 * (S.y 0 / 3) = S.y 0 := by rw [mul_comm, div_mul_cancel₀ _ hThree]
      rw [hCancel, add_comm]
      simpa only [Fin.sum_univ_succ] using S.centered_y
    rw [hYSum, HahnSeries.coeff_zero] at he
    exact he.symm
  have hXY (i : Fin 3) : (β i) ^ 2 = triangleEdgeProduct (x ∘ Fin.succ) y' i := by
    have h := (star_difference_lead hXTerm i).mul (star_difference_lead hYTerm i)
    have he : starDifferences X i * starDifferences Y i = A i * B i := by
      fin_cases i <;> change _ = _ <;> simp [X, Y, A, B, starDifferences]
    rw [he, hSq, show p + (2 * s - p) = 2 * s by omega] at h
    have hR := (hLength i).sq
    change LaurentTermAt ((S.edge (starInnerEdge i)) ^ 2) (2 * s) (β i ^ 2) at hR
    simp only [W, inv_inv] at h
    rw [star_difference_product]
    exact hR.coeff.symm.trans h.coeff
  have hThird (T : K⸨X⸩ →+ K⸨X⸩) (u : K⸨X⸩) : T (u / 3) = T u / 3 := by
    have he (v : K⸨X⸩) : (3 : ℕ) • v = v * 3 := by simp [nsmul_eq_mul, mul_comm]
    apply (eq_div_iff hThree).mpr
    rw [← he, ← map_nsmul, he, div_mul_cancel₀ _ hThree]
  let γ : Fin 3 → Fin 3 → K := ![![0, (β 0)⁻¹, (β 2)⁻¹], ![(β 0)⁻¹, 0, (β 1)⁻¹], ![(β 2)⁻¹, (β 1)⁻¹, 0]]
  have hbTerm (i : Fin 3) : LaurentTermAt (W i) (-s) ((β i)⁻¹) := by simpa only [β, inv_inv] using hβTerm i
  have hWTerm (i l : Fin 3) : LaurentTermAt (S.w i.succ l.succ) (-s) (γ i l) := by
    have hDiag (i : Fin 4) : LaurentTermAt (S.w i i) (-s) 0 := by
      rw [S.diagonal]
      exact LaurentTermAt.of_coeffs (by simp)
    have h₀ := hbTerm 0
    have h₁ := hbTerm 1
    have h₂ := hbTerm 2
    rw [hW₀] at h₀
    rw [hW₁] at h₁
    rw [hW₂] at h₂
    have h₀' : LaurentTermAt (S.w 2 1) (-s) ((β 0)⁻¹) := by rwa [S.symmetric 2 1]
    have h₁' : LaurentTermAt (S.w 3 2) (-s) ((β 1)⁻¹) := by rwa [S.symmetric 3 2]
    have h₂' : LaurentTermAt (S.w 3 1) (-s) ((β 2)⁻¹) := by rwa [S.symmetric 3 1]
    fin_cases i <;> fin_cases l <;> first | exact hDiag _ | exact h₀ | exact h₁ | exact h₂ | exact h₀' | exact h₁' | exact h₂'
  obtain ⟨hFx, hCFx⟩ := star_inner_laurent_force_term P S.x S.w p s p (by omega) x hX
    hOuter S.symmetric (hThird P) S.acceleration_x (x ∘ Fin.succ) β hXTerm hWTerm
  obtain ⟨hFy, hCFy⟩ := star_inner_laurent_force_term M S.y S.w p s (2 * s - p) (by omega) y hY
    hOuter S.symmetric (hThird M) S.acceleration_y y' β hYTerm hWTerm
  exact infinity_star_raw_laurent_false (k := k) c S.angularRate (S.x 0) (S.y 0) p j s hp hs hc hc₀ v (-3 * w) hv
    hY0NZ hX0 hY0 X Y (x ∘ Fin.succ) y' β hβ hXTerm hYTerm hCenterX hCenterY hXY hβU hCFx hCFy hFx hFy

end SaariVerification
