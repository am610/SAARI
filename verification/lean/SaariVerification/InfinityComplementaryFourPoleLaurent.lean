import SaariVerification.AdjacentBoundaryLabeling
import SaariVerification.InfinityComplementaryFourPoleForces
import SaariVerification.InfinityComplementaryFourPoleOrders

namespace SaariVerification

open scoped BigOperators LaurentSeries

private theorem binary_position_lead_zero_of_weak_relative {K : Type*} [Field K] [CharZero K]
    (T : K⸨X⸩ →+ K⸨X⸩) (X Y W cross : K⸨X⸩) (p s : ℤ) (hp : p < 0) (hs : 0 < s)
    (x y β : K) (hβ : β ≠ 0) (hX : LaurentTermAt X p x) (hY : LaurentTermAt Y p y)
    (hW : LaurentTermAt W (-s) β) (hCross : LaurentTermAt cross (-2 * p) (cross.coeff (-2 * p)))
    (hRelative : T (T (X - Y)) = -2 * (X - Y) * W ^ 3 + cross)
    (hFX : (T (T X)).coeff (p - 3 * s) = 0) (hFY : (T (T Y)).coeff (p - 3 * s) = 0) : x = y := by
  have hForce := binary_relative_force_term (X - Y) W cross p s p hp hs (by omega) (x - y) β
    (hX.sub hY) hW hCross
  have h := congrArg (fun z : K⸨X⸩ => z.coeff (p - 3 * s)) hRelative
  change (T (T (X - Y))).coeff (p - 3 * s) = _ at h
  rw [map_sub, map_sub, HahnSeries.coeff_sub, hFX, hFY, zero_sub, neg_zero] at h
  change 0 = (-2 * (X - Y) * W ^ 3 + cross).coeff (p - 3 * s) at h
  rw [hForce.coeff] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right
    (pow_ne_zero 3 hβ))).resolve_left (by norm_num))

set_option maxHeartbeats 9000000 in
/-- A complementary pair of zeros contradicts the Laurent Newton equations
when the four crossing lengths all have maximal poles. -/
theorem infinity_complementary_four_pole_laurent_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c : K⸨X⸩) (p j s : ℤ) (hp : p < 0) (hs : 0 < s)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K} (hI : I ≠ 0)
    (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (x y : Fin 4 → K) (hX : ∀ i, LaurentTermAt (S.x i) p (x i))
    (hY : ∀ i, LaurentTermAt (S.y i) p (y i))
    (a : K) (ha : a ≠ 0) (hLen₁ : LaurentTermAt (S.edge 0) s a)
    (hLen₂ : LaurentTermAt (S.edge 5) s (-a))
    (hCross : ∀ i l, l ≠ i → l ≠ binaryPartner i →
      LaurentTermAt (S.w i l) (-p) ((S.w i l).coeff (-p)) ∧ (S.w i l).coeff (-p) ≠ 0) : False := by
  classical
  let D := scaledLaurentEuler c (0 : Derivation k K K)
  let P : K⸨X⸩ →+ K⸨X⸩ :=
    { toFun := fun u => D u + S.angularRate * u
      map_zero' := by simp
      map_add' := fun u v => by simp only [map_add, mul_add]; ring }
  let M : K⸨X⸩ →+ K⸨X⸩ :=
    { toFun := fun u => D u + (-S.angularRate) * u
      map_zero' := by simp
      map_add' := fun u v => by simp only [map_add, mul_add]; ring }
  let Cx := S.x 0 + S.x 1
  let Cy := S.y 0 + S.y 1
  let Xc := binaryCrossForce S.x S.w
  let Yc := binaryCrossForce S.y S.w
  let β := a⁻¹
  have hβ : β ≠ 0 := inv_ne_zero ha
  have hW₁ : LaurentTermAt (S.w 0 1) (-s) β := by simpa only [LaurentCircularNewtonianSystem.edge, inv_inv] using hLen₁.inv ha
  have hW₂ : LaurentTermAt (S.w 2 3) (-s) (-β) := by
    simpa only [LaurentCircularNewtonianSystem.edge, inv_inv, inv_neg] using hLen₂.inv (neg_ne_zero.mpr ha)
  have hInternal (i : Fin 4) : LaurentTermAt (S.w i (binaryPartner i)) (-s) ((S.w i (binaryPartner i)).coeff (-s)) := by
    have h₁ : LaurentTermAt (S.w 0 1) (-s) ((S.w 0 1).coeff (-s)) := hW₁.coeff.symm ▸ hW₁
    have h₂ : LaurentTermAt (S.w 2 3) (-s) ((S.w 2 3).coeff (-s)) := hW₂.coeff.symm ▸ hW₂
    fin_cases i
    · exact h₁
    · change LaurentTermAt (S.w 1 0) (-s) ((S.w 1 0).coeff (-s))
      rwa [S.symmetric 1 0]
    · exact h₂
    · change LaurentTermAt (S.w 3 2) (-s) ((S.w 3 2).coeff (-s))
      rwa [S.symmetric 3 2]
  have hW (i l : Fin 4) : LaurentTermAt (S.w i l) (-s) ((S.w i l).coeff (-s)) := by
    by_cases he : l = i
    · subst l
      rw [S.diagonal]
      exact LaurentTermAt.of_coeffs (by simp)
    by_cases hmate : l = binaryPartner i
    · rw [hmate]
      exact hInternal i
    have h := (hCross i l he hmate).1.earlier (show -s < -p by omega)
    exact h.coeff.symm ▸ h
  have hXc (i : Fin 4) : LaurentTermAt (Xc i) (-2 * p) ((Xc i).coeff (-2 * p)) :=
    binary_cross_force_lower S.x S.w p x hX (fun i l hi hl => (hCross i l hi hl).1) i
  have hYc (i : Fin 4) : LaurentTermAt (Yc i) (-2 * p) ((Yc i).coeff (-2 * p)) :=
    binary_cross_force_lower S.y S.w p y hY (fun i l hi hl => (hCross i l hi hl).1) i
  obtain ⟨hCXForce, hPX₁, hPX₂⟩ := binary_center_and_relative_forces P S.x S.w S.symmetric S.acceleration_x
  obtain ⟨hCYForce, hMY₁, hMY₂⟩ := binary_center_and_relative_forces M S.y S.w S.symmetric S.acceleration_y
  have hCX : LaurentTermAt (P (P Cx)) (-2 * p) (((Xc 0).coeff (-2 * p)) + ((Xc 1).coeff (-2 * p))) :=
    hCXForce.symm ▸ (hXc 0).add (hXc 1)
  have hCY : LaurentTermAt (M (M Cy)) (-2 * p) (((Yc 0).coeff (-2 * p)) + ((Yc 1).coeff (-2 * p))) :=
    hCYForce.symm ▸ (hYc 0).add (hYc 1)
  have hCprod : LaurentTermAt (Cx * Cy) 0 I := S.binary_center_product_term s hs a (-a) hLen₁ hLen₂
  obtain ⟨hCx, hCy, hCOrder⟩ := hCprod.factor_orders hI
  let q := Cx.order
  have hCOrderY : Cy.order = -q := by dsimp [q]; omega
  have hCxTerm : LaurentTermAt Cx q Cx.leadingCoeff := LaurentTermAt.of_series Cx
  have hCyTerm : LaurentTermAt Cy (-q) Cy.leadingCoeff := hCOrderY ▸ LaurentTermAt.of_series Cy
  have hqLow : p ≤ q := ((hX 0).add (hX 1)).index_le hCx
  have hqHigh : -q ≥ p := hCOrderY ▸ ((hY 0).add (hY 1)).index_le hCy
  have hCross₀₂ := hCross 0 2 (by decide) (by decide)
  have hCrossSq := (hCross₀₂.1.inv hCross₀₂.2).sq
  have hDiffProd := ((hX 0).sub (hX 2)).mul ((hY 0).sub (hY 2))
  rw [S.square 0 2 (by decide), ← two_mul] at hDiffProd
  rw [neg_neg] at hCrossSq
  have hXY : (x 0 - x 2) * (y 0 - y 2) ≠ 0 := by
    rw [← hDiffProd.coeff, hCrossSq.coeff]
    exact pow_ne_zero 2 (inv_ne_zero hCross₀₂.2)
  have hNonzero {v : Fin 4 → K} (h : v 0 - v 2 ≠ 0) : ∃ i, v i ≠ 0 := by
    by_cases h₀ : v 0 = 0
    · exact ⟨2, fun h₂ => h (by rw [h₀, h₂, sub_self])⟩
    · exact ⟨0, h₀⟩
  obtain ⟨i₀, hi₀⟩ := hNonzero (left_ne_zero_of_mul hXY)
  obtain ⟨k₀, hk₀⟩ := hNonzero (right_ne_zero_of_mul hXY)
  have hPX (i : Fin 4) : LaurentTermAt (P (P (S.x i))) (p - 3 * s)
      (∑ l, (x l - x i) * (S.w i l).coeff (-s) ^ 3) := by
    have h : P (P (S.x i)) = ∑ l, (S.x l - S.x i) * S.w i l ^ 3 := S.acceleration_x i
    rw [h, sub_eq_add_neg, ← mul_neg]
    exact laurent_newton_force_term S.x S.w p (-s) x _ hX hW i
  have hMY (i : Fin 4) : LaurentTermAt (M (M (S.y i))) (p - 3 * s)
      (∑ l, (y l - y i) * (S.w i l).coeff (-s) ^ 3) := by
    have h : M (M (S.y i)) = ∑ l, (S.y l - S.y i) * S.w i l ^ 3 := S.acceleration_y i
    rw [h, sub_eq_add_neg, ← mul_neg]
    exact laurent_newton_force_term S.y S.w p (-s) y _ hY hW i
  have hXC (i l : Fin 4) : LaurentTermAt (Xc i - Xc l) (-2 * p) ((Xc i - Xc l).coeff (-2 * p)) :=
    ((hXc i).sub (hXc l)).coeff.symm ▸ (hXc i).sub (hXc l)
  have hYC (i l : Fin 4) : LaurentTermAt (Yc i - Yc l) (-2 * p) ((Yc i - Yc l).coeff (-2 * p)) :=
    ((hYc i).sub (hYc l)).coeff.symm ▸ (hYc i).sub (hYc l)
  have hStrong : ∃ i, (P (P (S.x i))).coeff (p - 3 * s) ≠ 0 ∨ (M (M (S.y i))).coeff (p - 3 * s) ≠ 0 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    have h₁ := binary_position_lead_zero_of_weak_relative P _ _ _ _ p s hp hs _ _ _ hβ
      (hX 0) (hX 1) hW₁ (hXC 0 1) hPX₁ (h 0).1 (h 1).1
    have h₂ := binary_position_lead_zero_of_weak_relative P _ _ _ _ p s hp hs _ _ _ (neg_ne_zero.mpr hβ)
      (hX 2) (hX 3) hW₂ (hXC 2 3) hPX₂ (h 2).1 (h 3).1
    have h₃ := binary_position_lead_zero_of_weak_relative M _ _ _ _ p s hp hs _ _ _ hβ
      (hY 0) (hY 1) hW₁ (hYC 0 1) hMY₁ (h 0).2 (h 1).2
    have h₄ := binary_position_lead_zero_of_weak_relative M _ _ _ _ p s hp hs _ _ _ (neg_ne_zero.mpr hβ)
      (hY 2) (hY 3) hW₂ (hYC 2 3) hMY₂ (h 2).2 (h 3).2
    have hxSum := (LaurentTermAt.finset_sum Finset.univ (fun i _ => hX i)).coeff
    have hySum := (LaurentTermAt.finset_sum Finset.univ (fun i _ => hY i)).coeff
    rw [S.centered_x, HahnSeries.coeff_zero, Fin.sum_univ_four] at hxSum
    rw [S.centered_y, HahnSeries.coeff_zero, Fin.sum_univ_four] at hySum
    have hx : x 0 + x 1 = x 0 - x 2 := by linear_combination -hxSum / 2 - h₁ / 2 + h₂ / 2
    have hy : y 0 + y 1 = y 0 - y 2 := by linear_combination -hySum / 2 - h₃ / 2 + h₄ / 2
    have hC := ((hX 0).add (hX 1)).mul ((hY 0).add (hY 1))
    rw [← two_mul, show (S.x 0 + S.x 1) * (S.y 0 + S.y 1) = Cx * Cy from rfl] at hC
    rw [← hx, ← hy, ← hC.coeff] at hXY
    exact hXY ((hCprod.earlier (by omega : 2 * p < 0)).coeff)
  have hBound {u : K⸨X⸩} {i : ℤ} {b : K} (h : LaurentTermAt u i b) (l : ℤ) (hl : l < i) :
      u.coeff l = 0 := (h.earlier hl).coeff
  obtain ⟨hω, hTime⟩ := infinity_transverse_force_comparison_of_weak_coordinate (k := k)
    c S.angularRate p j (3 * s) hp (by omega) hc hc₀ S.x S.y
    (fun i => hBound (hX i)) (fun i => hBound (hY i)) i₀ k₀
    ((hX i₀).coeff ▸ hi₀) ((hY k₀).coeff ▸ hk₀) Cy (-q) (hBound hCyTerm)
    (hCyTerm.coeff ▸ HahnSeries.leadingCoeff_ne_iff.mpr hCy)
    (fun i => hBound (hPX i)) (fun i => hBound (hMY i)) hStrong
    (fun l hl => hBound hCY l (by omega))
  have hωCoeff := angular_coefficient_of_weak_center (k := k) c S.angularRate Cx Cy j q (by omega) hc hc₀ hω
    (HahnSeries.leadingCoeff_ne_iff.mpr hCx) (HahnSeries.leadingCoeff_ne_iff.mpr hCy) hCxTerm hCyTerm
    (hBound hCX _ (by omega)) (hBound hCY _ (by omega))
  have hωP : S.angularRate.coeff j = ((-q : ℤ) : K) * c.coeff j := by
    simpa only [Int.cast_neg, neg_mul] using hωCoeff
  have hωM : (-S.angularRate).coeff j = (q : K) * c.coeff j := by rw [HahnSeries.coeff_neg, hωCoeff, neg_neg]
  have hNeg (l : ℤ) (hl : l < j) : (-S.angularRate).coeff l = 0 := by
    rw [HahnSeries.coeff_neg, hω l hl, neg_zero]
  have hTime' : 2 * j = -3 * s := by omega
  have hBinary (X Y w : K⸨X⸩) (u v β : K)
      (hX : LaurentTermAt X p u) (hY : LaurentTermAt Y p v) (hW : LaurentTermAt w (-s) β)
      (hProduct : LaurentTermAt (X * Y) (2 * s) (a ^ 2)) (xForce yForce : K⸨X⸩)
      (hXForce : LaurentTermAt xForce (-2 * p) (xForce.coeff (-2 * p)))
      (hYForce : LaurentTermAt yForce (-2 * p) (yForce.coeff (-2 * p)))
      (hA : P (P X) = -2 * X * w ^ 3 + xForce) (hB : M (M Y) = -2 * Y * w ^ 3 + yForce) :
      ∃ d e : ℤ, d + e = 2 * s ∧
        c.coeff j ^ 2 * (((d : K) + (j : K)) * (d : K)) = -2 * β ^ 3 ∧
        c.coeff j ^ 2 * (((e : K) + (j : K)) * (e : K)) = -2 * β ^ 3 := by
    obtain ⟨hx, hy, hOrd⟩ := hProduct.factor_orders (pow_ne_zero 2 ha)
    have hxLower := hX.index_le hx
    have hyLower := hY.index_le hy
    refine ⟨X.order + -q, Y.order + q, by omega, ?_, ?_⟩
    · exact binary_relative_acceleration_multiplier (k := k) c S.angularRate X w xForce p j s
        X.order (-q) hp hs hTime' (by omega) hc hω hωP _ β
        (HahnSeries.leadingCoeff_ne_iff.mpr hx) (LaurentTermAt.of_series X) hW hXForce hA
    · exact binary_relative_acceleration_multiplier (k := k) c (-S.angularRate) Y w yForce p j s
        Y.order q hp hs hTime' (by omega) hc hNeg hωM _ β
        (HahnSeries.leadingCoeff_ne_iff.mpr hy) (LaurentTermAt.of_series Y) hW hYForce hB
  have hLen₁Sq : LaurentTermAt ((S.x 0 - S.x 1) * (S.y 0 - S.y 1)) (2 * s) (a ^ 2) := by
    rw [S.square 0 1 (by decide)]
    exact hLen₁.sq
  have hLen₂Sq : LaurentTermAt ((S.x 2 - S.x 3) * (S.y 2 - S.y 3)) (2 * s) (a ^ 2) := by
    rw [S.square 2 3 (by decide)]
    simpa only [neg_sq] using hLen₂.sq
  obtain ⟨g, h, hSum₁, hg, hh⟩ := hBinary _ _ _ _ _ β ((hX 0).sub (hX 1)) ((hY 0).sub (hY 1))
    hW₁ hLen₁Sq _ _ (hXC 0 1) (hYC 0 1) hPX₁ hMY₁
  obtain ⟨d, e, hSum₂, hd, he⟩ := hBinary _ _ _ _ _ (-β) ((hX 2).sub (hX 3)) ((hY 2).sub (hY 3))
    hW₂ hLen₂Sq _ _ (hXC 2 3) (hYC 2 3) hPX₂ hMY₂
  exact complementary_binary_multipliers_false s j g h d e hs hTime' hSum₁ hSum₂ (c.coeff j) β hc₀ hβ hg hh hd he

private theorem crossing_edge_not_internal : ∀ i l : Fin 4, l ≠ i → l ≠ binaryPartner i →
    ∀ e : Fin 6, fourPairs e = (i, l) ∨ fourPairs e = (l, i) → e ≠ 0 ∧ e ≠ 5 := by decide

set_option maxHeartbeats 6200000 in
/-- Four maximal poles exclude complementary vanishing edges in any labeling.
The conserved reciprocal sum forces the two zero lengths to have opposite leads. -/
theorem LaurentCircularNewtonianSystem.four_maximal_poles_complementary_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c : K⸨X⸩) (p j : ℤ) (hp : p < 0)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K} (hI : I ≠ 0)
    (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (x y : Fin 4 → K) (r : Fin 6 → K)
    (hX : ∀ i, LaurentTermAt (S.x i) p (x i)) (hY : ∀ i, LaurentTermAt (S.y i) p (y i))
    (hR : ∀ i, LaurentTermAt (S.edge i) p (r i))
    (a b : Fin 6) (hComp : ¬ ((fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2))
    (hPolar : ∀ e, e ≠ a → e ≠ b → r e ≠ 0) (hZero : ((S.edge a)⁻¹).order < 0) : False := by
  obtain ⟨σ, ha, hb⟩ := complementary_four_edges_reindexed a b hComp
  let T := S.relabel σ
  let V (i l : Fin 4) := T.w i l
  have hCross (i l : Fin 4) (hil : l ≠ i) (hPartner : l ≠ binaryPartner i) :
      LaurentTermAt (V i l) (-p) ((V i l).coeff (-p)) ∧ (V i l).coeff (-p) ≠ 0 := by
    obtain ⟨e, he⟩ := (NewtonianTrajectory.fourPairs_exhaustive i l).resolve_left hil.symm
    obtain ⟨he0, he5⟩ := crossing_edge_not_internal i l hil hPartner e he
    have heA : fourEdgeOrder σ e ≠ a := ha ▸ (fourEdgeOrder σ).injective.ne he0
    have heB : fourEdgeOrder σ e ≠ b := hb ▸ (fourEdgeOrder σ).injective.ne he5
    have hLen : LaurentTermAt (T.edge e) p (r (fourEdgeOrder σ e)) := by
      rw [S.edge_relabel σ e]
      exact hR _
    have heInv : (T.edge e)⁻¹ = V i l := by
      unfold LaurentCircularNewtonianSystem.edge
      rcases he with he | he
      · rw [inv_inv, he]
      · rw [inv_inv, he, T.symmetric l i]
    have hTerm := hLen.inv (hPolar _ heA heB)
    rw [heInv] at hTerm
    exact ⟨hTerm.coeff.symm ▸ hTerm, hTerm.coeff ▸ inv_ne_zero (hPolar _ heA heB)⟩
  have hV : V 0 1 = (S.edge a)⁻¹ := by
    have h : T.edge 0 = S.edge a := by rw [S.edge_relabel, ha]
    have hinv := congrArg Inv.inv h
    change ((V 0 1)⁻¹)⁻¹ = (S.edge a)⁻¹ at hinv
    simpa only [inv_inv] using hinv
  let s := -(V 0 1).order
  have hNeg : (V 0 1).order < 0 := by rwa [hV]
  have hs : 0 < s := neg_pos.mpr hNeg
  let β := (V 0 1).leadingCoeff
  have hβ : β ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr (T.reciprocal_nonzero 0 1 (by decide))
  have hT₁ : LaurentTermAt (V 0 1) (-s) β := by simpa only [s, neg_neg] using LaurentTermAt.of_series (V 0 1)
  let B := V 0 2 + V 0 3 + V 1 2 + V 1 3
  have hB : LaurentTermAt B (-p) (B.coeff (-p)) := by
    have h := (((hCross 0 2 (by decide) (by decide)).1.add (hCross 0 3 (by decide) (by decide)).1).add
      (hCross 1 2 (by decide) (by decide)).1).add (hCross 1 3 (by decide) (by decide)).1
    exact h.coeff.symm ▸ h
  have hLast : V 2 3 = HahnSeries.single 0 U - B - V 0 1 := by
    have h := T.potential
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
    change V 0 1 + (V 0 2 + (V 0 3 + (V 1 2 + (V 1 3 + V 2 3)))) = _ at h
    dsimp only [B]
    linear_combination h
  have hT₂ : LaurentTermAt (V 2 3) (-s) (-β) := by
    rw [hLast]
    have hu := (LaurentTermAt.const U).earlier (show -s < 0 by omega)
    have hB' := hB.earlier (show -s < -p by omega)
    simpa only [sub_zero, zero_sub] using (hu.sub hB').sub hT₁
  exact infinity_complementary_four_pole_laurent_false (k := k) c p j s hp hs hc hc₀ hI T
    (x ∘ σ) (y ∘ σ) (fun i => hX (σ i)) (fun i => hY (σ i)) β⁻¹ (inv_ne_zero hβ)
    (by simpa only [LaurentCircularNewtonianSystem.edge, neg_neg] using hT₁.inv hβ)
    (by simpa only [LaurentCircularNewtonianSystem.edge, neg_neg, inv_neg] using hT₂.inv (neg_ne_zero.mpr hβ)) hCross

end SaariVerification
