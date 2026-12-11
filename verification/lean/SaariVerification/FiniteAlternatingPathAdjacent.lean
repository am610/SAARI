import SaariVerification.FiniteAlternatingPathAdjacentResidues
import SaariVerification.AdjacentTangentialHigherOrder

/-!
The horizontal Newtonian equations determine the third derivative of
the first divided square correction at an adjacent maximal pair.
-/

namespace SaariVerification

open scoped BigOperators

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 11500000 in
/-- A moving finite horizontal path cannot have its first end and
middle lengths at the same maximal order above the last end. -/
theorem finite_alternating_path_adjacent_maximum_false {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 3 → Aˣ) (x y extX extY : Fin 3 → A) (a b c : A)
    (ha : x 0 = z ^ (2 * s) * a) (hb : y 1 = z ^ (2 * s) * b) (hc : x 2 = z ^ (2 * t) * c)
    (haSq : y 0 * a = (u 0 : A) ^ 2) (hbSq : x 1 * b = (u 1 : A) ^ 2)
    (hcSq : y 2 * c = (u 2 : A) ^ 2) :
    let n : Fin 3 → ℕ := ![s, s, t]
    let r (i : Fin 3) := z ^ n i * (u i : A)
    (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range →
    (∀ i, Dtime (Dtime (f (x i))) = alternatingPathRelativeForce (f ∘ x)
      (fun i => (f (r i))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = alternatingPathRelativeForce (f ∘ y)
      (fun i => (f (r i))⁻¹ ^ 3) i + f (extY i)) →
    let ρ := IsLocalRing.residue A
    ρ (y 0) ≠ 0 → ρ (x 1) ≠ 0 → ρ (y 2) ≠ 0 →
    d (ρ (x 1)) = 0 → d (ρ (y 0)) ≠ 0 →
    ρ (y 2) - ρ (y 0) ≠ 0 → d (ρ (y 2) - ρ (y 0)) = 0 →
    False := by
  intro n r hPotential hForceX hForceY ρ hp hh hq hConst hMove hGap hShift
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  let p := ρ (y 0)
  let h := ρ (x 1)
  let q := ρ (y 2)
  let β (i : Fin 3) := ρ (u i : A)
  have hβ (i : Fin 3) : β i ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hZero (i : ℕ) (hi : i ≠ 0) (v : A) : ρ (z ^ i * v) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow hi, zero_mul]
  have hx₀ : ρ (x 0) = 0 := by rw [ha, hZero _ (by omega)]
  have hy₁ : ρ (y 1) = 0 := by rw [hb, hZero _ (by omega)]
  have hx₂ : ρ (x 2) = 0 := by rw [hc, hZero _ (by omega)]
  have hMax (i : Fin 3) : n i ≤ s := by
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact hst.le
  have hOpp : β 1 = -β 0 := by
    rcases alternating_path_maximal_orders f.toRingHom hf hz s (by omega) n u hMax ⟨0, rfl⟩
      hPotential with he | he | he | he
    · exact (hst.ne he.2.2.1).elim
    · exact he.2.2.2
    · exact ((Nat.lt_irrefl s) he.1).elim
    · exact ((Nat.lt_irrefl s) he.2.1).elim
  obtain ⟨hTime, corr, hCorr, hCorrRes⟩ :=
    finite_alternating_path_adjacent_maximum_order f hf Dtime D d hd hz hDz m s t ht hst hD
      u x y extX extY a b ha hb haSq hbSq hPotential hForceX hForceY hx₂ hp hh hq
  let j := 2 * m - 5 * s
  let gap := s - t
  let v := alternatingPathScaledWeight z s n u
  let force (values ext : Fin 3 → A) (i : Fin 3) :=
    alternatingPathRelativeForce values v i + z ^ (3 * s) * ext i
  have hScaleX := alternating_path_scaled_relative_accelerations f Dtime hzF s n u hMax x extX hForceX
  have hScaleY := alternating_path_scaled_relative_accelerations f Dtime hzF s n u hMax y extY hForceY
  have hSecond (coord a force : A) (exponent delay : ℕ) (he : coord = z ^ exponent * a)
      (hOrder : 2 * m = exponent + 3 * s + delay)
      (hForce : f force = f z ^ (3 * s) * Dtime (Dtime (f coord))) :
      D (D a) = z ^ delay * force := by
    rw [he, map_mul, map_pow] at hForce
    exact horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD a force
      exponent (3 * s) delay hOrder hForce
  have hAffine (a coeff : A) (delay : ℕ) (hDelay : delay ≠ 0)
      (he : D (D a) = z ^ delay * coeff) : d (d (ρ a)) = 0 := by
    rw [hd, hd, he, hZero _ hDelay]
  have hA := hSecond (x 0) a (force x extX 0) (2 * s) j ha (by dsimp [j]; omega) (hScaleX 0)
  have hB := hSecond (y 1) b (force y extY 1) (2 * s) j hb (by dsimp [j]; omega) (hScaleY 1)
  have hC := hSecond (x 2) c (force x extX 2) (2 * t) (j + 2 * gap) hc
    (by dsimp [j, gap]; omega) (hScaleX 2)
  have hP := hSecond (y 0) (y 0) (force y extY 0) 0 (j + 2 * s) (by simp)
    (by dsimp [j]; omega) (hScaleY 0)
  have hH := hSecond (x 1) (x 1) (force x extX 1) 0 (j + 2 * s) (by simp)
    (by dsimp [j]; omega) (hScaleX 1)
  have hJ : j ≠ 0 := by dsimp [j]; omega
  have hRate : d (d p) = 0 := hAffine _ _ _ (by omega) hP
  have hASquare : p * ρ a = β 0 ^ 2 := by simpa only [map_mul, map_pow] using congrArg ρ haSq
  have hBSquare : h * ρ b = β 0 ^ 2 := by
    have he : ρ (x 1 * b) = ρ ((u 1 : A) ^ 2) := congrArg ρ hbSq
    change h * ρ b = β 0 ^ 2
    change ρ (u 1 : A) = -β 0 at hOpp
    rwa [map_mul, map_pow, hOpp, neg_sq] at he
  have hCSquare : q * ρ c = β 2 ^ 2 := by simpa only [map_mul, map_pow] using congrArg ρ hcSq
  have haNe : ρ a ≠ 0 := (mul_ne_zero_iff.mp (hASquare.trans_ne (pow_ne_zero 2 (hβ 0)))).2
  obtain ⟨scale, hScaleNe, hScaleD, hCommon⟩ := alternating_path_adjacent_affine_square d p h
    (ρ a) (ρ b) hMove haNe hRate hConst (hAffine _ _ _ hJ hA) (hAffine _ _ _ hJ hB)
    (hASquare.trans hBSquare.symm)
  have hSq := hASquare.symm.trans hCommon
  have hV₀ : ρ (v 0) = (β 0)⁻¹ ^ 3 := by
    change ρ (z ^ (3 * (s - s)) * (↑(u 0)⁻¹ : A) ^ 3) = _
    simp only [Nat.sub_self, mul_zero, pow_zero, one_mul, map_pow, map_units_inv, β]
  have hV₁ : ρ (v 1) = -((β 0)⁻¹ ^ 3) := by
    change ρ (z ^ (3 * (s - s)) * (↑(u 1)⁻¹ : A) ^ 3) = _
    simp only [Nat.sub_self, mul_zero, pow_zero, one_mul, map_pow, map_units_inv]
    change (β 1)⁻¹ ^ 3 = _
    rw [hOpp, inv_neg]
    ring
  have hV₂ : ρ (v 2) = 0 := by
    change ρ (z ^ (3 * (s - t)) * (↑(u 2)⁻¹ : A) ^ 3) = 0
    exact hZero _ (by omega) _
  have hResA : ρ (force x extX 0) = h / (β 0) ^ 3 := by
    change ρ (-2 * x 0 * v 0 - x 1 * v 1 + z ^ (3 * s) * extX 0) = _
    simp only [map_add, map_sub, map_mul, hx₀, mul_zero, zero_mul, hV₁, hZero _ (by omega : 3 * s ≠ 0),
      add_zero, zero_sub, div_eq_mul_inv, inv_pow]
    change -(h * -(β 0 ^ 3)⁻¹) = _
    ring
  have hResB : ρ (force y extY 1) = -p / (β 0) ^ 3 := by
    change ρ (-y 0 * v 0 - 2 * y 1 * v 1 + y 2 * v 2 + z ^ (3 * s) * extY 1) = _
    simp only [map_add, map_sub, map_mul, map_neg, hV₀, hy₁, hV₂, hZero _ (by omega : 3 * s ≠ 0),
      mul_zero, zero_mul, add_zero, sub_zero, div_eq_mul_inv, inv_pow, p]
  have hLead := adjacent_third_force_coefficient d p h (β 0) (hβ 0)
  dsimp only at hLead
  have hConstH : d h = 0 := hConst
  have hDpH : d (p * h) = d p * h := by
    rw [d.leibniz, hConstH, smul_zero, zero_add, smul_eq_mul, mul_comm]
  have hDβ : d (β 0 ^ 2) = scale * d p := by
    rw [hSq, d.leibniz, hScaleD, smul_zero, add_zero, smul_eq_mul]
  have hCancel : (β 0)⁻¹ ^ 3 * β 0 ^ 5 = β 0 ^ 2 := by
    field_simp [hβ 0]
    ring
  have hKey :
      3 * d p * (h / β 0 ^ 3) + p * d (h / β 0 ^ 3) -
        (3 * d h * (-p / β 0 ^ 3) + h * d (-p / β 0 ^ 3)) =
      h * d p * (β 0)⁻¹ ^ 3 := by
    apply mul_right_cancel₀ (pow_ne_zero 5 (hβ 0))
    rw [neg_div] at *
    rw [hLead, hDpH, hDβ, mul_assoc (h * d p), hCancel, hSq]
    ring
  have hIdentity (i : ℕ) (hiJ : i ≤ j) (hiGap : i ≤ gap) :
      d (d (d (ρ (z ^ (gap - i) * (corr : A))))) =
        ρ (z ^ (j - i)) * (h * d p * (β 0)⁻¹ ^ 3) := by
    have hDiff : y 0 * a - x 1 * b = z ^ i * (z ^ (gap - i) * (corr : A)) := by
      rw [haSq, hbSq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hiGap]
      exact hCorr
    have hDvd (a coeff : A) (he : D (D a) = z ^ (j + 2 * s) * coeff) :
        z ^ (i + 1) ∣ D (D a) := by
      rw [he]
      exact (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)
    have he := adjacent_higher_order_third_residue D d hd hz.ne_zero hzM hDz i j hiJ (y 0) (x 1)
      a b (force x extX 0) (force y extY 1) _ (hDvd _ _ hP) (hDvd _ _ hH)
      ⟨0, by rw [hA, mul_zero, add_zero]⟩ ⟨0, by rw [hB, mul_zero, add_zero]⟩ hDiff
    change d (d (d (ρ (z ^ (gap - i) * (corr : A))))) = ρ (z ^ (j - i)) *
      (3 * d p * ρ (force x extX 0) + p * d (ρ (force x extX 0)) -
        (3 * d h * ρ (force y extY 1) + h * d (ρ (force y extY 1)))) at he
    rw [hResA, hResB, hKey] at he
    exact he
  have hGapLe : gap ≤ j := by
    apply le_of_not_gt
    intro he
    have hBad := hIdentity j le_rfl he.le
    rw [hZero _ (by omega), map_zero, map_zero, map_zero, Nat.sub_self, pow_zero, map_one, one_mul] at hBad
    exact (mul_ne_zero (mul_ne_zero hh hMove) (pow_ne_zero 3 (inv_ne_zero (hβ 0)))) hBad.symm
  have hFinal := hIdentity gap hGapLe le_rfl
  rw [Nat.sub_self, pow_zero, one_mul, hCorrRes, ← mul_assoc] at hFinal
  apply alternating_path_adjacent_correction_false d p q (ρ c) (β 0) (β 2) scale
    (ρ (z ^ (j - gap)) * (h * d p)) hMove hRate hGap hShift (hAffine _ _ _ (by omega) hC)
    (hβ 0) (hβ 2) hScaleNe hScaleD _ hSq hCSquare.symm hFinal
  have hConstZ : d (ρ (z ^ (j - gap))) = 0 := by
    rw [hd, D.leibniz_pow, hDz, smul_zero, nsmul_zero, map_zero]
  simp only [d.leibniz, smul_eq_mul, hConstZ, hConstH, hRate, zero_mul, mul_zero, add_zero]

end SaariVerification
