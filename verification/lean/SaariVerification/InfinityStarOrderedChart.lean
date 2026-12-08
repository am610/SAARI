import SaariVerification.InfinityStarLocalChart
import SaariVerification.InfinityStarRawTangent
import SaariVerification.InfinityStarRawTransverse

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 280000 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 18700000 in
/-- The primitive field on an ordered normalized star is excluded in
both circular orientations and for either local time type. -/
theorem infinity_star_ordered_chart_false {k A B₀ F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra k F]
    [Algebra A F] [IsFractionRing A F] [IsScalarTower k A F]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)]
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (n : ℕ) (hn : 0 < n)
    (ω : F) (X Y : Fin 4 → A) (r : Fin 6 → A) (ℓ : Fin 6 → F) (W : Fin 4 → Fin 4 → F)
    (u₀ : Aˣ) (c : Fin 6 → IsLocalRing.ResidueField A) (pivot : Fin 3) (I J E U₀ : k) (hI₀ : I ≠ 0) :
    let f := algebraMap A F
    let ρ := IsLocalRing.residue A
    let Z := f z
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    let U (i : Fin 4) := Z ^ (-(n : ℤ)) * f (X i)
    let V (i : Fin 4) := Z ^ (-(n : ℤ)) * f (Y i)
    let o (i : Fin 3) : Fin 6 := i.castLE (by decide)
    let e : Fin 3 → Fin 6 := ![3, 5, 4]
    (∀ a, Z ^ m * D (f a) ∈ f.range) → (∃ a, ∃ u : Aˣ, Z ^ m * D (f a) = f (u : A)) →
    ((∃ b : A, Z ^ m * D Z = f (z * b)) ∨ ∃ v : Aˣ, Z ^ m * D Z = f (v : A)) →
    (∑ i, X i) = 0 → (∑ i, Y i) = 0 → (∑ i, X i * Y i) = z ^ (2 * n) * algebraMap k A I →
    (∀ i, r i ≠ 0) → (∀ i, f (r i) = Z ^ n * ℓ i) →
    (∀ e, let i := (fourPairs e).1; let j := (fourPairs e).2
      r e ^ 2 = (X i - X j) * (Y i - Y j)) →
    (∀ e, c e = ρ (u₀ : A) * ρ (r e)) → (∀ e, e.val < 3 → c e ≠ 0) → (∀ e, 3 ≤ e.val → c e = 0) →
    c (o pivot) = 1 → (∃ e, c e ∉ (algebraMap k (IsLocalRing.ResidueField A)).range) →
    (∃ i j : Fin 3, i ≠ j ∧ z ^ (n + 1) ∣ r (e i) ∧ z ^ (n + 1) ∣ r (e j)) →
    (∀ i j, W i j = W j i) → (∀ e, W (fourPairs e).1 (fourPairs e).2 = (ℓ e)⁻¹) →
    (∀ i, P (P (U i)) = ∑ j, (U j - U i) * W i j ^ 3) →
    (∀ i, M (M (V i)) = ∑ j, (V j - V i) * W i j ^ 3) →
    (∑ i, U i * V i) = algebraMap k F I →
    (∑ i, (U i * M (V i) - P (U i) * V i)) = algebraMap k F J →
    (∑ i, P (U i) * M (V i)) = algebraMap k F E →
    (∑ i, (ℓ i)⁻¹) = algebraMap k F U₀ → False := by
  intro f ρ Z P M U V o e hReg hPrim hMode hx hy hI hNZ hLen hSq hC hOuter hInner hpiv hVar hZero
    hSym hW hX hY hIF hJ hE hU
  let fA := IsScalarTower.toAlgHom k A F
  letI : CharZero (IsLocalRing.ResidueField A) := Algebra.charZero_of_charZero k _
  have hf := IsFractionRing.injective A F
  have hZ : Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  let R (i : Fin 3) := r (e i)
  let v (i : Fin 3) : Aˣ := (show IsUnit (r (o i)) from (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (right_ne_zero_of_mul ((hC (o i)) ▸ hOuter (o i) i.isLt))).unit
  let w (i : Fin 3) := (v i)⁻¹
  have hv (i : Fin 3) : (v i : A) = r (o i) := IsUnit.unit_spec _
  have hOut (i : Fin 3) : (ℓ (o i))⁻¹ = Z ^ n * f (w i : A) := by
    have he := hLen (o i)
    rw [← hv i] at he
    rw [show (w i : A) = (↑(v i)⁻¹ : A) from rfl, map_units_inv, he, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hZ), one_mul]
  have hIn (i : Fin 3) : Z ^ n * (f (R i))⁻¹ = (ℓ (e i))⁻¹ := by
    change Z ^ n * (f (r (e i)))⁻¹ = _
    rw [hLen, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hZ), one_mul]
  have hSum : (∑ i, (ℓ (e i))⁻¹) + (∑ i, (ℓ (o i))⁻¹) = ∑ i, (ℓ i)⁻¹ := by
    simp only [Fin.sum_univ_three]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change ((ℓ 3)⁻¹ + (ℓ 5)⁻¹ + (ℓ 4)⁻¹) + ((ℓ 0)⁻¹ + (ℓ 1)⁻¹ + (ℓ 2)⁻¹) =
      (ℓ 0)⁻¹ + ((ℓ 1)⁻¹ + ((ℓ 2)⁻¹ + ((ℓ 3)⁻¹ + ((ℓ 4)⁻¹ + (ℓ 5)⁻¹))))
    ring
  have hInside : (∑ i, Z ^ n * (f (R i))⁻¹) ∈ f.range := by
    refine ⟨algebraMap k A U₀ - z ^ n * ∑ i, (w i : A), ?_⟩
    rw [map_sub, map_mul, map_pow, map_sum, Finset.mul_sum, ← IsScalarTower.algebraMap_apply k A F U₀]
    change algebraMap k F U₀ - (∑ i, Z ^ n * f (w i : A)) = ∑ i, Z ^ n * (f (R i))⁻¹
    simp_rw [← hOut, hIn]
    linear_combination -(hSum.trans hU)
  have hOutside (i : Fin 3) : W 0 i.succ = Z ^ n * f (w i : A) := by
    have he : fourPairs (o i) = (0, i.succ) := by fin_cases i <;> rfl
    have h := hW (o i)
    rw [he] at h
    exact h.trans (hOut i)
  obtain hFrame | hFrame := infinity_star_local_centered_chart (k := k) f hf hz n hn X Y hx hy I hI₀ hI
    r hSq u₀ c hC hOuter hInner pivot hpiv hVar (fun i => hNZ (e i)) hZero hInside
  all_goals
    obtain ⟨s, u, x, y, p, q, scale, hs, hR, hxc, hyc, hXR, hYR, hSquares, hCols, _⟩ := hFrame
    have hDiv (i : Fin 3) : ℓ (e i) = Z ^ s * f (u i : A) := by
      have h : f (r (e i)) = Z ^ n * ℓ (e i) := hLen (e i)
      rw [show r (e i) = z ^ (n + s) * (u i : A) from hR i, map_mul, map_pow, pow_add, mul_assoc] at h
      exact (mul_left_cancel₀ (pow_ne_zero n hZ) h).symm
    let L (i : Fin 3) := (Z ^ s * f (u i : A))⁻¹
    have h01 : W (Fin.succ 0) (Fin.succ 1) = L 0 := (hW 3).trans (congrArg Inv.inv (hDiv 0))
    have h12 : W (Fin.succ 1) (Fin.succ 2) = L 1 := (hW 5).trans (congrArg Inv.inv (hDiv 1))
    have h20 : W (Fin.succ 2) (Fin.succ 0) = L 2 :=
      (hSym (Fin.succ 2) (Fin.succ 0)).trans ((hW 4).trans (congrArg Inv.inv (hDiv 2)))
    have hPot : (∑ i, L i) + (∑ i, Z ^ n * f (w i : A)) = algebraMap k F U₀ := by
      simp_rw [← hOut]
      have hLl (i : Fin 3) : L i = (ℓ (e i))⁻¹ := (congrArg Inv.inv (hDiv i)).symm
      simp_rw [hLl]
      exact hSum.trans hU
    have hSolve (U₁ V₁ : Fin 4 → A) (θ J₁ : F) (J₀ : k)
        (hXRep : U₁ = Fin.cons (α := fun _ => A) (3 * (z ^ (2 * n) * (p : A)))
          (fun i => x i - z ^ (2 * n) * (p : A)))
        (hYRep : V₁ = Fin.cons (α := fun _ => A) (3 * (q : A))
          (fun i => z ^ (2 * (n + s)) * y i - (q : A))) :
        let P₁ (v : F) := D v + θ * v
        let M₁ (v : F) := D v + (-θ) * v
        let X₁ (i : Fin 4) := Z ^ (-(n : ℤ)) * f (U₁ i)
        let Y₁ (i : Fin 4) := Z ^ (-(n : ℤ)) * f (V₁ i)
        (∀ i, P₁ (P₁ (X₁ i)) = ∑ j, (X₁ j - X₁ i) * W i j ^ 3) →
        (∀ i, M₁ (M₁ (Y₁ i)) = ∑ j, (Y₁ j - Y₁ i) * W i j ^ 3) →
        (∑ i, X₁ i * Y₁ i) = algebraMap k F I →
        (∑ i, (X₁ i * M₁ (Y₁ i) - P₁ (X₁ i) * Y₁ i)) = J₁ →
        J₁ = algebraMap k F J₀ →
        (∑ i, P₁ (X₁ i) * M₁ (Y₁ i)) = algebraMap k F E → False := by
      intro P₁ M₁ X₁ Y₁ hPX hPY hMI hMJ hScalarJ hKE
      rcases hMode with ⟨b, hTan⟩ | ⟨τ, hTrans⟩
      · let Δ : Derivation k F F := Z ^ m • D
        let D₀ := regularDerivationRestrict fA hf Δ hReg
        have hD₀ (v : A) : f (D₀ v) = Z ^ m * D (f v) := regularDerivationRestrict_apply fA hf Δ hReg v
        have hDz : D₀ z = z * b := hf ((hD₀ z).trans hTan)
        have hPrim₀ : ∃ a, IsUnit (D₀ a) := by
          obtain ⟨a, v, hv⟩ := hPrim
          exact ⟨a, (hf ((hD₀ a).trans hv)).symm ▸ v.isUnit⟩
        obtain ⟨d₀, hdNZ, hd₀⟩ := exists_nonzero_residue_derivation D₀ hz ⟨b, hDz⟩ hPrim₀
        have hVar₀ : ∃ i : Fin 3, d₀ (c (o i)) ≠ 0 := by
          obtain ⟨j, hj⟩ := hVar
          have hSmall : j.val < 3 := by
            rcases Nat.lt_or_ge j.val 3 with he | he
            · exact he
            · exact (hj ⟨0, (map_zero _).trans (hInner j he).symm⟩).elim
          refine ⟨⟨j.val, hSmall⟩, ?_⟩
          change d₀ (c j) ≠ 0
          exact fun he => hj (derivation_constants_of_trdeg_le_one d₀ hdNZ hDim he)
        have hVar' := infinity_star_large_ratio_varies d₀ (ρ ∘ x) (c ∘ o) scale hCols pivot hpiv hVar₀
        exact infinity_star_tangent_false_of_scaled_columns (B₀ := B₀) fA rfl D D₀ d₀ hd₀ hDim hz b m n s hs
          hD₀ hDz θ U₁ V₁ x y p q u w hXRep hYRep hxc hyc hSquares pivot hVar' W hSym I J₀ E U₀
          hOutside h01 h12 h20 hPX hPY hMI (hMJ.trans hScalarJ) hKE hPot
      · exact infinity_star_transverse_false_of_scaled_columns D hz m τ n s hn hs θ U₁ V₁ x y p q u w
          hXRep hYRep hxc hyc hSquares W hSym U₀ hReg hTrans hOutside h01 h12 h20 hPX hPY hPot
  · exact hSolve X Y ω (algebraMap k F J) J hXR hYR hX hY hIF hJ rfl hE
  · refine hSolve Y X (-ω) (-algebraMap k F J) (-J) hXR hYR hY ?_ ?_ ?_ (map_neg _ _).symm ?_
    · simpa only [neg_neg, P] using hX
    · exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans hIF
    · change (∑ i, (V i * (D (U i) + (-(-ω)) * U i) - M (V i) * U i)) = _
      simp only [neg_neg]
      change (∑ i, (V i * P (U i) - M (V i) * U i)) = _
      have hS : (∑ i, (V i * P (U i) - M (V i) * U i)) =
          -(∑ i, (U i * M (V i) - P (U i) * V i)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hS, hJ]
    · change (∑ i, M (V i) * (D (U i) + (-(-ω)) * U i)) = _
      simp only [neg_neg]
      change (∑ i, M (V i) * P (U i)) = _
      exact (Finset.sum_congr rfl (fun i _ => mul_comm (M (V i)) (P (U i)))).trans hE

end SaariVerification
