import SaariVerification.AdjacentTangentialHigherOrder
import SaariVerification.FiniteAlternatingPathUnequalSquares

/-!
For a maximal incident pair, the critical adjacent balance is
impossible. In the delayed case, the first nonzero differentiated
force gives the residue of the maximal product difference.
-/

namespace SaariVerification

private theorem attached_triangle_incident_third_force {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (d : Derivation k F F)
    (p w β scale : F) (hβ : β ≠ 0) (hw : d w = 0) (hScale : d scale = 0)
    (hB : β ^ 2 = scale * p) :
    let E := w / β ^ 3
    let G := -p / β ^ 3
    3 * d p * E + p * d E - (3 * d w * G + w * d G) = w * d p * β⁻¹ ^ 3 := by
  intro E G
  have h := adjacent_third_force_coefficient d p w β hβ
  have hProd : d (p * w) = w * d p := by
    simp only [d.leibniz, hw, smul_zero, zero_add, smul_eq_mul, mul_zero]
  have hB' : d (β ^ 2) = scale * d p := by
    simp only [hB, d.leibniz, hScale, smul_zero, add_zero, smul_eq_mul, mul_zero]
  apply mul_right_cancel₀ (pow_ne_zero 5 hβ)
  change _ = (w * d p * β⁻¹ ^ 3) * β ^ 5
  change (3 * d p * E + p * d E - (3 * d w * G + w * d G)) * β ^ 5 = _ at h
  rw [h, hProd, hB']
  calc
    _ = w * d p * β ^ 2 := by linear_combination 3 * w * d p * hB
    _ = _ := by
      field_simp [hβ]
      ring

set_option maxHeartbeats 9200000 in
/-- The maximal incident pair forces the correction to enter no
later than the first divided force. Its third derivative belongs
to the class of the maximal inverse cube. -/
theorem attached_triangle_incident_force_comparison {k A : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A) (hDz : D z = 0)
    (j ℓ : ℕ) (h ℓ₀ a b E G c : A)
    (hLarge : z ^ (j + 1) ∣ D (D h)) (hLarge' : z ^ (j + 1) ∣ D (D ℓ₀))
    (hA : D (D a) = z ^ j * E) (hB : D (D b) = z ^ j * G)
    (hPotential : h * a - ℓ₀ * b = z ^ ℓ * c)
    (β : IsLocalRing.ResidueField A) (hβ : β ≠ 0) :
    let ρ := IsLocalRing.residue A
    let p := ρ h
    let w := ρ ℓ₀
    p ≠ 0 → w ≠ 0 → d p ≠ 0 → d w = 0 →
    ρ E = w / β ^ 3 → ρ G = -p / β ^ 3 →
    p * ρ a = β ^ 2 → w * ρ b = β ^ 2 →
    ℓ ≤ j ∧ ∃ scale weight : IsLocalRing.ResidueField A,
      scale ≠ 0 ∧ d scale = 0 ∧ d weight = 0 ∧ β ^ 2 = scale * p ∧
      d (d (d (ρ c))) = weight * β⁻¹ ^ 3 := by
  intro ρ p w hp hw hMove hW hE hG hSq hSq'
  let F := IsLocalRing.ResidueField A
  letI : CharZero F := Algebra.charZero_of_charZero k F
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hZero (n : ℕ) (hn : n ≠ 0) (u : A) : ρ (z ^ n * u) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow hn, zero_mul]
  have hpRate : d (d p) = 0 := by
    obtain ⟨u, hu⟩ := hLarge
    change d (d (ρ h)) = 0
    rw [hd, hd, hu, hZero _ (by omega)]
  have hwRate : d (d w) = 0 := by rw [hW, map_zero]
  have hJpos : 0 < j := by
    by_contra! hNo
    have hj : j = 0 := by omega
    have ha : β ^ 2 / p = ρ a := by
      rw [← hSq, mul_comm, mul_div_cancel_right₀ _ hp]
    have hb : β ^ 2 / w = ρ b := by
      rw [← hSq', mul_comm, mul_div_cancel_right₀ _ hw]
    apply adjacent_tangential_critical_exclusion d p w β hp hw hβ hpRate hwRate
    · rw [ha, hd, hd, hA, hj, pow_zero, one_mul, hE]
    · rw [hb, hd, hd, hB, hj, pow_zero, one_mul, hG]
  have haRate : d (d (ρ a)) = 0 := by rw [hd, hd, hA, hZero j hJpos.ne']
  have hbRate : d (d (ρ b)) = 0 := by rw [hd, hd, hB, hZero j hJpos.ne']
  have ha : ρ a ≠ 0 := right_ne_zero_of_mul (hSq.trans_ne (pow_ne_zero _ hβ))
  obtain ⟨scale, hScale, hDs, hShape⟩ := alternating_path_adjacent_affine_square d p w
    (ρ a) (ρ b) hMove ha hpRate hW haRate hbRate (hSq.trans hSq'.symm)
  have hShape' : β ^ 2 = scale * p := hSq.symm.trans hShape
  have hForce := attached_triangle_incident_third_force d p w β scale hβ hW hDs hShape'
  dsimp only at hForce
  have hJet (n : ℕ) (hn : n ≤ j) (v : A) (hv : h * a - ℓ₀ * b = z ^ n * v) :
      d (d (d (ρ v))) = ρ (z ^ (j - n)) * (w * d p * β⁻¹ ^ 3) := by
    have hPow : z ^ (n + 1) ∣ z ^ (j + 1) := pow_dvd_pow z (by omega)
    have hThird := adjacent_higher_order_third_residue D d hd hz hzM hDz n j hn
      h ℓ₀ a b E G v (hPow.trans hLarge) (hPow.trans hLarge')
      ⟨0, by rw [hA, mul_zero, add_zero]⟩ ⟨0, by rw [hB, mul_zero, add_zero]⟩ hv
    dsimp only at hThird
    rwa [hE, hG, hForce] at hThird
  have hOrder : ℓ ≤ j := by
    by_contra! hStrict
    have hPot : h * a - ℓ₀ * b = z ^ j * (z ^ (ℓ - j) * c) := by
      rw [hPotential, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hStrict.le]
    have hBad := hJet j le_rfl _ hPot
    rw [hZero (ℓ - j) (by omega), map_zero, map_zero, map_zero, Nat.sub_self,
      pow_zero, map_one, one_mul] at hBad
    exact (mul_ne_zero (mul_ne_zero hw hMove) (pow_ne_zero _ (inv_ne_zero hβ))) hBad.symm
  let weight := ρ (z ^ (j - ℓ)) * (w * d p)
  have hPowD : d (ρ (z ^ (j - ℓ))) = 0 := by
    by_cases he : j - ℓ = 0
    · rw [he, pow_zero, map_one, d.map_one_eq_zero]
    · rw [map_pow, hzR, zero_pow he, map_zero]
  refine ⟨hOrder, scale, weight, hScale, hDs, ?_, hShape', ?_⟩
  · simp only [weight, d.leibniz, hPowD, hW, hpRate, smul_zero, add_zero]
  · simpa only [weight, mul_assoc] using hJet ℓ hOrder c hPotential

end SaariVerification
