import SaariVerification.FiniteAttachedTriangleIncidentComparison
import SaariVerification.FiniteAttachedTriangleUnequalAffine
import SaariVerification.FiniteAttachedTriangleUnequalPotential
import SaariVerification.FiniteAlternatingPathCritical

namespace SaariVerification

open scoped BigOperators

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 13000000 in
/-- A finite horizontal attached triangle cannot have a maximal
attachment and a single maximal triangle edge incident to it. -/
theorem finite_attached_triangle_incident_maximum_false {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 4 → Aˣ) (x y extX extY : Fin 3 → A) (U : A) :
    let n : Fin 4 → ℕ := ![s, t, t, s]
    let r (i : Fin 4) := z ^ n i * (u i : A)
    (∀ i, Dtime (Dtime (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extY i)) →
    r 0 ^ 2 = x 0 * y 0 → r 1 ^ 2 = x 1 * y 1 →
    r 2 ^ 2 = (x 1 - x 0) * (y 1 - y 0) → r 3 ^ 2 = y 2 * x 2 →
    (∑ i, (f (r i))⁻¹) = f U →
    let ρ := IsLocalRing.residue A
    let p := ρ (x 0)
    let q := ρ (x 1)
    let w := ρ (y 2)
    p ≠ 0 → q ≠ 0 → w ≠ 0 →
    (d (d p) = 0 → d (d q) = 0 → d (d w) = 0 →
      d w = 0 ∧ d (p + q) = 0 ∧ (p + q) ≠ 0 ∧ d p ≠ 0) →
    False := by
  intro n r hForceX hForceY hS₀ hS₁ hS₂ hS₃ hPotential ρ p q w hp hq hw hGeometry
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hs : 0 < s := by omega
  have hPos (i : Fin 4) : 0 < n i := by fin_cases i <;> first | exact hs | exact ht
  have hMax (i : Fin 4) : n i ≤ s := by fin_cases i <;> first | exact le_rfl | exact hst.le
  have hZero (j : ℕ) (hj : j ≠ 0) (a : A) : ρ (z ^ j * a) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow hj, zero_mul]
  let β := ρ (u 0 : A)
  let γ := ρ (u 1 : A)
  let η := ρ (u 2 : A)
  have hu (i : Fin 4) : ρ (u i : A) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  obtain ⟨a, ha, haSq⟩ := path_small_factor (x 0) (y 0)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hp) (u 0) hS₀.symm
  obtain ⟨b, hb, hbSq⟩ := path_small_factor (x 1) (y 1)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hq) (u 1) hS₁.symm
  obtain ⟨c, hc, hcSq⟩ := path_small_factor (y 2) (x 2)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hw) (u 3) hS₃.symm
  change y 0 = z ^ (2 * s) * (a : A) at ha
  change y 1 = z ^ (2 * t) * (b : A) at hb
  change x 2 = z ^ (2 * s) * (c : A) at hc
  have hPot : (f (z ^ s * (u 0 : A)))⁻¹ + (f (z ^ s * (u 3 : A)))⁻¹ +
      (f (z ^ t * (u 1 : A)))⁻¹ + (f (z ^ t * (u 2 : A)))⁻¹ = f U := by
    rw [Fin.sum_univ_four] at hPotential
    change (f (z ^ s * (u 0 : A)))⁻¹ + (f (z ^ t * (u 1 : A)))⁻¹ +
      (f (z ^ t * (u 2 : A)))⁻¹ + (f (z ^ s * (u 3 : A)))⁻¹ = f U at hPotential
    linear_combination hPotential
  obtain ⟨hOpp, L, hSquareDiff, hL⟩ := attached_triangle_unequal_potential_difference
    f.toRingHom hf hzF hzR s t ht hst U (u 0) (u 3) (u 1) (u 2) hPot
  let a₀ : Fin 2 → A := ![(a : A), (b : A)]
  obtain ⟨hTime, hAffine, hSm⟩ := finite_attached_triangle_maximal_attachment_residues
    f hf Dtime D d hd hz hDz m s hs hD n hPos hMax rfl u x y extX extY a₀
    (by intro i; fin_cases i; exact ha; exact hb) hForceX hForceY hw
  have hTime₀ : 5 * s ≤ 2 * m := by
    have h₀ : 3 * s + 2 * s ≤ 2 * m := hTime 0
    omega
  obtain ⟨hW, hSum, hSumNe, hMove⟩ := hGeometry (hAffine 0).1 (hAffine 1).1 (hAffine 2).2
  have hSmall : d (d (ρ (b : A))) = 0 := by
    have h := hSm 1
    change d (d (ρ (b : A))) =
      (if 2 * m = 3 * s + 2 * t then -w * (ρ (u 3 : A))⁻¹ ^ 3 else 0) at h
    rw [if_neg (by omega)] at h
    exact h
  have hLγ : γ ^ 2 = q * ρ (b : A) := by
    rw [← map_pow]
    exact (congrArg ρ hbSq.symm).trans (map_mul ρ _ _)
  let ℓ := s - t
  have hPow : z ^ (2 * s) = z ^ (2 * t) * z ^ (2 * ℓ) := by
    rw [← pow_add]
    congr 1
    dsimp only [ℓ]
    omega
  have hGap : y 1 - y 0 = z ^ (2 * t) * ((b : A) - z ^ (2 * ℓ) * (a : A)) := by
    rw [hb, ha, hPow]
    ring
  have hEtaSq : (u 2 : A) ^ 2 = (x 1 - x 0) * ((b : A) - z ^ (2 * ℓ) * (a : A)) := by
    change (z ^ t * (u 2 : A)) ^ 2 = _ at hS₂
    rw [mul_pow, ← pow_mul, Nat.mul_comm t 2, hGap] at hS₂
    apply mul_left_cancel₀ (pow_ne_zero (2 * t) hz.ne_zero)
    linear_combination hS₂
  have hLη : η ^ 2 = (q - p) * ρ (b : A) := by
    change ρ (u 2 : A) ^ 2 = (ρ (x 1) - ρ (x 0)) * ρ (b : A)
    rw [← map_pow, hEtaSq, map_mul, map_sub, map_sub, hZero (2 * ℓ) (by dsimp only [ℓ]; omega), sub_zero]
  let v := attachedTriangleScaledWeight z s n u
  let force (g ext : Fin 3 → A) (i : Fin 3) :=
    attachedTriangleRelativeForce g v i + z ^ (3 * s) * ext i
  have hX := attached_triangle_scaled_accelerations f Dtime hzF s n hMax u x extX hForceX
  have hY := attached_triangle_scaled_accelerations f Dtime hzF s n hMax u y extY hForceY
  let j := 2 * m - 5 * s
  have hLarge (g ext : Fin 3 → A) (i : Fin 3)
      (he : f (force g ext i) = f z ^ (3 * s) * Dtime (Dtime (f (g i)))) :
      z ^ (j + 1) ∣ D (D (g i)) := by
    have h := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
      (g i) (force g ext i) 0 (3 * s) (2 * m - 3 * s) (by omega)
      (by simpa only [pow_zero, one_mul] using he)
    rw [h]
    exact (pow_dvd_pow _ (by dsimp only [j]; omega)).trans (dvd_mul_right _ _)
  have hCoeff (g ext : Fin 3 → A) (i : Fin 3) (v₀ : A) (he : g i = z ^ (2 * s) * v₀)
      (hAcc : f (force g ext i) = f z ^ (3 * s) * Dtime (Dtime (f (g i)))) :
      D (D v₀) = z ^ j * force g ext i := by
    apply horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
      v₀ (force g ext i) (2 * s) (3 * s) j (by dsimp only [j]; omega)
    rwa [he, map_mul, map_pow] at hAcc
  have hY₀ : ρ (y 0) = 0 := by rw [ha, hZero _ (by omega)]
  have hY₁ : ρ (y 1) = 0 := by rw [hb, hZero _ (by omega)]
  have hE : ρ (force y extY 0) = w / β ^ 3 := by
    have he := attached_triangle_scaled_minus_residues hzR s hs n rfl u y extY hY₀ hY₁ 0
    change ρ (force y extY 0) = -w * (ρ (u 3 : A))⁻¹ ^ 3 at he
    rw [hOpp, inv_neg] at he
    rw [he, div_eq_mul_inv, ← inv_pow]
    change -w * (-β⁻¹) ^ 3 = w * β⁻¹ ^ 3
    ring
  have hv₀ : ρ (v 0) = β⁻¹ ^ 3 := by
    simpa only [if_pos (show n 0 = s from rfl)] using
      residue_attached_triangle_scaled_weight hzR s n u 0 (hMax 0)
  have hv₁ : ρ (v 1) = 0 := by
    simpa only [if_neg (show n 1 ≠ s from hst.ne)] using
      residue_attached_triangle_scaled_weight hzR s n u 1 (hMax 1)
  have hx₂ : ρ (x 2) = 0 := by rw [hc, hZero _ (by omega)]
  have hG : ρ (force x extX 2) = -p / β ^ 3 := by
    change ρ (-x 0 * v 0 - x 1 * v 1 - 2 * x 2 * v 3 + z ^ (3 * s) * extX 2) = _
    rw [map_add, hZero _ (by omega), add_zero]
    simp only [map_sub, map_mul, map_neg, hv₀, hv₁, hx₂, mul_zero, zero_mul, sub_zero,
      div_eq_mul_inv, inv_pow, p]
  have hPdiff : x 0 * (a : A) - y 2 * (c : A) = z ^ ℓ * L := by
    rw [haSq, hcSq]
    exact hSquareDiff
  have hβSq : p * ρ (a : A) = β ^ 2 := by
    change ρ (x 0) * ρ (a : A) = ρ (u 0 : A) ^ 2
    rw [← map_mul, haSq, map_pow]
  have hβSq' : w * ρ (c : A) = β ^ 2 := by
    change ρ (y 2) * ρ (c : A) = ρ (u 0 : A) ^ 2
    rw [← map_mul, hcSq, map_pow, hOpp, neg_sq]
  obtain ⟨_, scale, weight, hScale, hDScale, hDWeight, hβB, hDeriv⟩ :=
    attached_triangle_incident_force_comparison D d hd hz.ne_zero hzM hDz j ℓ
      (x 0) (y 2) a c (force y extY 0) (force x extX 2) L
      (hLarge x extX 0 (hX 0)) (hLarge y extY 2 (hY 2))
      (hCoeff y extY 0 a ha (hY 0)) (hCoeff x extX 2 c hc (hX 2)) hPdiff β (hu 0)
      hp hw hMove hW hE hG hβSq hβSq'
  have hDTwo (x₀ : K) : d (2 * x₀) = 2 * d x₀ := by
    have h₂ : d (2 : K) = 0 := d.map_natCast 2
    simp only [d.leibniz, h₂, smul_zero, add_zero, smul_eq_mul, mul_zero]
  rw [hL, hDTwo, hDTwo, hDTwo] at hDeriv
  have hFinal : d (d (d (β ^ 3 / γ + β ^ 3 / η))) = (weight / 2) * β⁻¹ ^ 3 := by
    linear_combination (1 / 2 : K) * hDeriv
  have hDHalf : d (weight / 2) = 0 := by
    rw [d.leibniz_div_const weight 2 (d.map_natCast 2), hDWeight, smul_zero]
  exact attached_triangle_delayed_unequal_residue_false d p q (ρ (b : A)) scale (weight / 2) β γ η
    hMove (hAffine 0).1 hSum hSumNe hSmall hDScale hScale hDHalf (hu 0) (hu 1) (hu 2)
    1 2 0 (by decide) (by decide) (by decide) hβB hLγ hLη hFinal

end SaariVerification
