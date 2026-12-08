import SaariVerification.FiniteAttachedTriangleOppositeForces
import SaariVerification.FiniteAttachedTriangleOppositeComparison
import SaariVerification.FiniteAttachedTriangleUnequalAffine
import SaariVerification.FiniteAttachedTriangleUnequalPotential
import SaariVerification.FiniteAlternatingPathCritical
import SaariVerification.FiniteAlternatingPathUnequalSquares

namespace SaariVerification

open scoped BigOperators

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 16400000 in
/-- If the maximal triangle edge is opposite the attachment, only
the critical weak time order can satisfy the potential comparison. -/
theorem finite_attached_triangle_opposite_critical_residues {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 4 → Aˣ) (x y extX extY : Fin 3 → A) (T : A) :
    let n : Fin 4 → ℕ := ![t, t, s, s]
    let r (i : Fin 4) := z ^ n i * (u i : A)
    (∀ i, Dtime (Dtime (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extY i)) →
    r 0 ^ 2 = x 0 * y 0 → r 1 ^ 2 = x 1 * y 1 →
    r 2 ^ 2 = (x 1 - x 0) * (y 1 - y 0) → r 3 ^ 2 = y 2 * x 2 →
    (∑ i, (f (r i))⁻¹) = f T →
    let ρ := IsLocalRing.residue A
    let p := ρ (x 0)
    let q := ρ (x 1)
    let w := ρ (y 2)
    let β := ρ (u 2 : A)
    let γ := ρ (u 0 : A)
    let η := ρ (u 1 : A)
    p ≠ 0 → q ≠ 0 → w ≠ 0 →
    (d (d p) = 0 → d (d q) = 0 → d (d w) = 0 →
      d w = 0 ∧ d (p + q) = 0 ∧ (p + q) ≠ 0 ∧ d p ≠ 0) →
    2 * m = 3 * s + 2 * t ∧
    d (d p) = 0 ∧ d p ≠ 0 ∧ d w = 0 ∧ d (p + q) = 0 ∧ (p + q) ≠ 0 ∧
    ∃ C scale weight : IsLocalRing.ResidueField A,
      C ≠ 0 ∧ scale ≠ 0 ∧ d scale = 0 ∧ d weight = 0 ∧
      β ^ 2 = scale * (q - p) ∧ γ ^ 2 = p * C ∧ η ^ 2 = q * C ∧
      d (d C) = w * β⁻¹ ^ 3 ∧
      d (d (d (2 * (β ^ 3 / γ + β ^ 3 / η)))) =
        weight * β⁻¹ ^ 3 + w * d ((γ⁻¹ + η⁻¹) / C) := by
  intro n r hForceX hForceY hS₀ hS₁ hS₂ hS₃ hPotential ρ p q w β γ η hp hq hw hGeometry
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hs : 0 < s := by omega
  let ℓ := s - t
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; omega
  have hPos (i : Fin 4) : 0 < n i := by fin_cases i <;> first | exact hs | exact ht
  have hMax (i : Fin 4) : n i ≤ s := by fin_cases i <;> first | exact le_rfl | exact hst.le
  have hZero (j : ℕ) (hj : j ≠ 0) (a : A) : ρ (z ^ j * a) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow hj, zero_mul]
  have hu (i : Fin 4) : ρ (u i : A) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  obtain ⟨a₀, ha₀, hSqa₀⟩ := path_small_factor (x 0) (y 0)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hp) (u 0) hS₀.symm
  obtain ⟨a₁, ha₁, hSqa₁⟩ := path_small_factor (x 1) (y 1)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hq) (u 1) hS₁.symm
  change y 0 = z ^ (2 * t) * (a₀ : A) at ha₀
  change y 1 = z ^ (2 * t) * (a₁ : A) at ha₁
  let a₀₁ : Fin 2 → A := ![(a₀ : A), (a₁ : A)]
  obtain ⟨hTime, hAffine, hSmall⟩ := finite_attached_triangle_maximal_attachment_residues
    f hf Dtime D d hd hz hDz m s hs hD n hPos hMax rfl u x y extX extY a₀₁
    (by intro i; fin_cases i; exact ha₀; exact ha₁) hForceX hForceY hw
  have hTime₀ : 3 * s + 2 * t ≤ 2 * m := hTime 0
  obtain ⟨hW, hSum, hSumNe, hMove⟩ := hGeometry (hAffine 0).1 (hAffine 1).1 (hAffine 2).2
  have hRateQ : d q = -d p := by
    have h := hSum
    rw [map_add] at h
    exact eq_neg_of_add_eq_zero_right h
  have hRateGap : d (q - p) = -2 * d p := by rw [map_sub, hRateQ]; ring
  have hMoveGap : d (q - p) ≠ 0 := hRateGap.trans_ne (mul_ne_zero (by norm_num) hMove)
  have hGap : q - p ≠ 0 := fun he => hMoveGap (he.symm ▸ d.map_zero)
  have hAffineGap : d (d (q - p)) = 0 := by rw [map_sub, map_sub, (hAffine 1).1, (hAffine 0).1, sub_self]
  have hGapUnit : IsUnit (x 1 - x 0) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ((map_sub ρ _ _).trans_ne hGap)
  obtain ⟨a, ha, haSq⟩ := path_small_factor (x 1 - x 0) (y 1 - y 0) hGapUnit (u 2) hS₂.symm
  obtain ⟨b, hb, hbSq⟩ := path_small_factor (y 2) (x 2)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hw) (u 3) hS₃.symm
  change y 1 - y 0 = z ^ (2 * s) * (a : A) at ha
  change x 2 = z ^ (2 * s) * (b : A) at hb
  have hPow : z ^ (2 * s) = z ^ (2 * t) * z ^ (2 * ℓ) := by
    rw [← pow_add]
    congr 1
    dsimp only [ℓ]
    omega
  have hDiff : (a₁ : A) - (a₀ : A) = z ^ (2 * ℓ) * (a : A) := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * t) hz.ne_zero)
    rw [mul_sub, ← ha₀, ← ha₁, ha, hPow, mul_assoc]
  have hDiffρ : ρ (a₁ : A) = ρ (a₀ : A) := by
    have he := congrArg ρ hDiff
    rw [map_sub, hZero (2 * ℓ) (by omega)] at he
    exact sub_eq_zero.mp he
  let C := ρ (a₀ : A)
  have hC : C ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr a₀.isUnit
  have hγSq : γ ^ 2 = p * C := by
    change ρ (u 0 : A) ^ 2 = ρ (x 0) * ρ (a₀ : A)
    rw [← map_pow, ← hSqa₀, map_mul]
  have hηSq : η ^ 2 = q * C := by
    change ρ (u 1 : A) ^ 2 = ρ (x 1) * ρ (a₀ : A)
    rw [← map_pow, ← hSqa₁, map_mul, hDiffρ]
  have hPot : (f (z ^ s * (u 2 : A)))⁻¹ + (f (z ^ s * (u 3 : A)))⁻¹ +
      (f (z ^ t * (u 0 : A)))⁻¹ + (f (z ^ t * (u 1 : A)))⁻¹ = f T := by
    rw [Fin.sum_univ_four] at hPotential
    change (f (z ^ t * (u 0 : A)))⁻¹ + (f (z ^ t * (u 1 : A)))⁻¹ +
      (f (z ^ s * (u 2 : A)))⁻¹ + (f (z ^ s * (u 3 : A)))⁻¹ = f T at hPotential
    linear_combination hPotential
  obtain ⟨hOpp, L, hSquareDiff, hL⟩ := attached_triangle_unequal_potential_difference
    f.toRingHom hf hzF hzR s t ht hst T (u 2) (u 3) (u 0) (u 1) hPot
  have hOdd : (ρ (u 3 : A))⁻¹ ^ 3 = -β⁻¹ ^ 3 := by
    rw [hOpp, inv_neg]
    change (-β⁻¹) ^ 3 = -β⁻¹ ^ 3
    ring
  have hβSq : (q - p) * ρ (a : A) = β ^ 2 := by
    change (ρ (x 1) - ρ (x 0)) * ρ (a : A) = ρ (u 2 : A) ^ 2
    rw [← map_sub, ← map_mul, haSq, map_pow]
  have hβSq' : w * ρ (b : A) = β ^ 2 := by
    change ρ (y 2) * ρ (b : A) = ρ (u 2 : A) ^ 2
    rw [← map_mul, hbSq, map_pow, hOpp, neg_sq]
  have hProd : (x 1 - x 0) * (a : A) - y 2 * (b : A) = z ^ ℓ * L := by
    rw [haSq, hbSq]
    exact hSquareDiff
  let δ := 2 * m - 3 * s
  let j := δ - 2 * t
  have hδ : 2 * m = 3 * s + δ := by dsimp only [δ]; omega
  have hj : δ = 2 * t + j := by dsimp only [j]; omega
  obtain ⟨H, W, U, V, M, ra, rb, hH, hWa, hA, hB, hHr, hWr, hUr, hVr, hMr⟩ :=
    finite_attached_triangle_opposite_force_expansions f hf Dtime D hz.ne_zero hzR hDz
      m s t δ j ht hst hδ hj hD u x y extX extY a₀ a₁ a b ha₀ ha₁ ha hb hForceX hForceY
  have hAa : d (d (ρ (a : A))) = 0 := by
    rw [hd, hd, hA, map_add, hZero δ (by omega), hZero (δ + 1) (by omega), add_zero]
  have hBa : d (d (ρ (b : A))) = 0 := by
    rw [hd, hd, hB, map_add, map_add, hZero δ (by omega), hZero (j + ℓ) (by omega),
      hZero (δ + 1) (by omega), add_zero, add_zero]
  obtain ⟨scale, hScale, hDScale, hSc⟩ := alternating_path_adjacent_affine_square d (q - p) w
    (ρ (a : A)) (ρ (b : A)) hMoveGap ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr a.isUnit)
    hAffineGap hW hAa hBa (hβSq.trans hβSq'.symm)
  have hShape : β ^ 2 = scale * (q - p) := hβSq.symm.trans hSc
  have hDB : d (β ^ 2) = scale * d (q - p) := by
    rw [hShape, d.leibniz, hDScale, smul_zero, add_zero, smul_eq_mul]
  have hBmove : d (β ^ 2) ≠ 0 := hDB.trans_ne (mul_ne_zero hScale hMoveGap)
  have hDDB : d (d (β ^ 2)) = 0 := by
    rw [hDB, d.leibniz, hDScale, hAffineGap, smul_zero, smul_zero, add_zero]
  change ρ W = -2 * w * (ρ (u 3 : A))⁻¹ ^ 3 at hWr
  change ρ V = -2 * ρ (b : A) * (ρ (u 3 : A))⁻¹ ^ 3 at hVr
  obtain ⟨_, hComparison⟩ := attached_triangle_opposite_force_comparison D d hd hz.ne_zero hzR hDz
    δ j ℓ (x 1 - x 0) (y 2) a b H W U V M L ra rb
    hH hWa hA hB hProd β (hu 2) hBmove hW
    ((map_sub ρ _ _).symm ▸ hβSq) hβSq' hHr hUr
    (by rw [hWr, hOdd]; ring) (by rw [hVr, hOdd]; ring)
  let weight := if δ = ℓ then -4 * d (β ^ 2) else 0
  have hDWeight : d weight = 0 := by
    have hFour : d (4 : K) = 0 := d.map_natCast 4
    by_cases he : δ = ℓ
    · simp only [weight, if_pos he, d.leibniz, map_neg, hFour, neg_zero, hDDB,
        smul_zero, add_zero]
    · rw [show weight = 0 from if_neg he, map_zero]
  have hWeight : (if δ = ℓ then -4 * d (β ^ 2) * β⁻¹ ^ 3 else 0) = weight * β⁻¹ ^ 3 := by
    by_cases he : δ = ℓ <;> simp only [weight, he, if_true, if_false, zero_mul]
  have hScaledM (r x : K) (hr : r ≠ 0) (he : r ^ 2 = x * C) :
      x * r⁻¹ ^ 3 = r⁻¹ / C := by
    rw [show x = r ^ 2 / C from (eq_div_iff hC).mpr he.symm, inv_pow]
    field_simp [hr, hC]
    ring
  have hM : ρ M = -((γ⁻¹ + η⁻¹) / C) := by
    change ρ M = -((γ⁻¹ + η⁻¹) / C)
    rw [hMr]
    change -p * γ⁻¹ ^ 3 - q * η⁻¹ ^ 3 = _
    simp only [neg_mul, hScaledM γ p (hu 0) hγSq, hScaledM η q (hu 1) hηSq, add_div]
    ring
  change d (d (d (ρ L))) =
    (if δ = ℓ then -4 * d (β ^ 2) * β⁻¹ ^ 3 else 0) -
      (if j = 0 then w * d (ρ M) else 0) at hComparison
  rw [hL, hWeight, hM, map_neg] at hComparison
  have hCTime : d (d C) =
      if 2 * m = 3 * s + 2 * t then w * β⁻¹ ^ 3 else 0 := by
    have h := hSmall 0
    change d (d C) = (if 2 * m = 3 * s + 2 * t then -w * (ρ (u 3 : A))⁻¹ ^ 3 else 0) at h
    rw [hOdd, mul_neg, neg_mul, neg_neg] at h
    exact h
  have hCritical : j = 0 := by
    by_cases hj₀ : j = 0
    · exact hj₀
    exfalso
    have hStrict : 2 * m ≠ 3 * s + 2 * t := by omega
    have hCaff := hCTime
    rw [if_neg hStrict] at hCaff
    rw [if_neg hj₀, sub_zero] at hComparison
    have hDTwo (x₀ : K) : d (2 * x₀) = 2 * d x₀ := by
      have h₂ : d (2 : K) = 0 := d.map_natCast 2
      simp only [d.leibniz, h₂, smul_zero, add_zero, smul_eq_mul, mul_zero]
    rw [hDTwo, hDTwo, hDTwo] at hComparison
    have hFinal : d (d (d (β ^ 3 / γ + β ^ 3 / η))) = (weight / 2) * β⁻¹ ^ 3 := by
      linear_combination (1 / 2 : K) * hComparison
    have hDHalf : d (weight / 2) = 0 := by
      rw [d.leibniz_div_const weight 2 (d.map_natCast 2), hDWeight, smul_zero]
    exact attached_triangle_delayed_unequal_residue_false d p q C scale (weight / 2) β γ η hMove
      (hAffine 0).1 hSum hSumNe hCaff hDScale hScale hDHalf (hu 2) (hu 0) (hu 1)
      0 1 2 (by decide) (by decide) (by decide) hShape hγSq hηSq hFinal
  have hTimeEq : 2 * m = 3 * s + 2 * t := by omega
  rw [if_pos hTimeEq] at hCTime
  rw [if_pos hCritical, mul_neg, sub_neg_eq_add] at hComparison
  exact ⟨hTimeEq, (hAffine 0).1, hMove, hW, hSum, hSumNe, C, scale, weight, hC, hScale,
    hDScale, hDWeight, hShape, hγSq, hηSq, hCTime, hComparison⟩

end SaariVerification
