import SaariVerification.DerivationModuloPowers
import SaariVerification.AdjacentTangentialLowerOrder

/-!
For opposite maximal edges the third derivative of their product
difference contains the two self forces and, at critical weak time
order, the force of the two weaker edges on the attached component.
-/

namespace SaariVerification

private theorem opposite_self_third_force {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (d : Derivation k F F)
    (h a β σ : F) (hβ : β ≠ 0) (hσ : d σ = 0) (hSq : h * a = β ^ 2) :
    let Q := β⁻¹ ^ 3
    let H := σ * h * Q
    let A := σ * a * Q
    d H * a + 3 * H * d a + 3 * d h * A + h * d A = σ * d (β ^ 2) * Q := by
  intro Q H A
  have hInv : 2 * β ^ 2 * d Q = -3 * d (β ^ 2) * Q := by
    simp only [Q, d.leibniz_pow, d.leibniz_inv, nsmul_eq_mul, smul_eq_mul,
      Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [hβ]
    ring
  have hCore : d H * a + 3 * H * d a + 3 * d h * A + h * d A =
      4 * σ * d (h * a) * Q + 2 * σ * (h * a) * d Q := by
    simp only [H, A, d.leibniz, hσ, smul_eq_mul, mul_zero, add_zero]
    ring
  rw [hCore, hSq]
  linear_combination σ * hInv

set_option maxHeartbeats 12500000 in
/-- Comparing the opposite maximal product difference with the
potential correction fixes the leading third-derivative identity. -/
theorem attached_triangle_opposite_force_comparison {k A : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (hDz : D z = 0)
    (δ j ℓ : ℕ) (h w a b H W U V M c ra rb : A)
    (hH : D (D h) = z ^ δ * H) (hW : D (D w) = z ^ δ * W)
    (hA : D (D a) = z ^ δ * U + z ^ (δ + 1) * ra)
    (hB : D (D b) = z ^ δ * V + z ^ (j + ℓ) * M + z ^ (δ + 1) * rb)
    (hPot : h * a - w * b = z ^ ℓ * c)
    (β : IsLocalRing.ResidueField A) (hβ : β ≠ 0) :
    let ρ := IsLocalRing.residue A
    let Q := β⁻¹ ^ 3
    let B := β ^ 2
    d B ≠ 0 → d (ρ w) = 0 → ρ h * ρ a = B → ρ w * ρ b = B →
    ρ H = -2 * ρ h * Q → ρ U = -2 * ρ a * Q →
    ρ W = 2 * ρ w * Q → ρ V = 2 * ρ b * Q →
    ℓ ≤ δ ∧ d (d (d (ρ c))) =
      (if δ = ℓ then -4 * d B * Q else 0) - (if j = 0 then ρ w * d (ρ M) else 0) := by
  intro ρ Q B hMove hDw hSq hSq' hHr hUr hWr hVr
  let F := IsLocalRing.ResidueField A
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let Φ (h a H U : A) := D H * a + 3 * H * D a + 3 * D h * U + h * D U
  let Ψ (h M : A) := 3 * D h * M + h * D M
  let E := Φ h a H U - Φ w b W V
  let J := Ψ w M
  let R := Ψ h ra - Ψ w rb
  have hThird (h a H U N S : A) (hH : D (D h) = z ^ δ * H)
      (hA : D (D a) = z ^ δ * U + z ^ (j + ℓ) * N + z ^ (δ + 1) * S) :
      D (D (D (h * a))) = z ^ δ * Φ h a H U + z ^ (j + ℓ) * Ψ h N + z ^ (δ + 1) * Ψ h S := by
    rw [derivation_three_apply_mul, hH, hA]
    simp only [map_add, derivation_mul_horizontal_pow D hDz, Φ, Ψ]
    ring
  have hExact : D (D (D (h * a - w * b))) =
      z ^ δ * E - z ^ (j + ℓ) * J + z ^ (δ + 1) * R := by
    simp only [map_sub]
    rw [hThird h a H U 0 ra hH (by rw [hA, mul_zero, add_zero]), hThird w b W V M rb hW hB]
    simp only [E, J, R, Ψ, D.map_zero, mul_zero, zero_add]
    ring
  have hTwo : d (2 : F) = 0 := d.map_natCast 2
  have hNegTwo : d (-2 : F) = 0 := by rw [map_neg, hTwo, neg_zero]
  have hρD (x : A) : ρ (D x) = d (ρ x) := (hd x).symm
  have hρE : ρ E = -4 * d B * Q := by
    have hPositive := opposite_self_third_force d (ρ w) (ρ b) β 2 hβ hTwo hSq'
    have hNegative := opposite_self_third_force d (ρ h) (ρ a) β (-2) hβ hNegTwo hSq
    dsimp only at hPositive hNegative
    simp only [E, Φ, map_sub, map_add, map_mul, map_ofNat, hρD, hHr, hUr, hWr, hVr]
    change _ = -4 * d (β ^ 2) * β⁻¹ ^ 3
    linear_combination hNegative - hPositive
  have hρJ : ρ J = ρ w * d (ρ M) := by
    simp only [J, Ψ, map_add, map_mul, map_ofNat, hρD, hDw, mul_zero, zero_mul, zero_add]
  have hZero (n : ℕ) (hn : n ≠ 0) (x : A) : ρ (z ^ n * x) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow hn, zero_mul]
  have hPow (n : ℕ) : ρ (z ^ n) = if n = 0 then 1 else 0 := by
    by_cases he : n = 0
    · rw [if_pos he, he, pow_zero, map_one]
    · rw [if_neg he, map_pow, hzR, zero_pow he]
  have hCoeff (n : ℕ) (hn : n ≤ δ) (hn' : n ≤ j + ℓ) (v : A)
      (hv : h * a - w * b = z ^ n * v) :
      d (d (d (ρ v))) = ρ (z ^ (δ - n)) * (-4 * d B * Q) -
        ρ (z ^ (j + ℓ - n)) * (ρ w * d (ρ M)) := by
    rw [hv, derivation_mul_horizontal_pow D hDz, derivation_mul_horizontal_pow D hDz,
      derivation_mul_horizontal_pow D hDz] at hExact
    have hSplit (m : ℕ) (hm : n ≤ m) : z ^ m = z ^ n * z ^ (m - n) := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    have he : D (D (D v)) =
        z ^ (δ - n) * E - z ^ (j + ℓ - n) * J + z ^ (δ + 1 - n) * R := by
      apply mul_left_cancel₀ (pow_ne_zero n hz)
      rw [hSplit δ hn, hSplit (j + ℓ) hn', hSplit (δ + 1) (by omega)] at hExact
      linear_combination hExact
    rw [hd, hd, hd, he, map_add, hZero (δ + 1 - n) (by omega), add_zero,
      map_sub, map_mul, map_mul, hρE, hρJ]
  have hLe : ℓ ≤ δ := by
    apply Nat.le_of_not_gt
    intro hStrict
    have he : h * a - w * b = z ^ δ * (z ^ (ℓ - δ) * c) := by
      rw [hPot, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hStrict.le]
    have h₀ := hCoeff δ le_rfl (by omega) _ he
    rw [hZero (ℓ - δ) (by omega), map_zero, map_zero, map_zero, Nat.sub_self, pow_zero, map_one,
      one_mul, hPow, if_neg (by omega), zero_mul, sub_zero] at h₀
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (-4 : F) ≠ 0) hMove)
      (pow_ne_zero _ (inv_ne_zero hβ))) h₀.symm
  have hEq : δ - ℓ = 0 ↔ δ = ℓ := by omega
  refine ⟨hLe, ?_⟩
  rw [hCoeff ℓ hLe (by omega) c hPot, Nat.add_sub_cancel, hPow, hPow]
  simp only [hEq]
  split <;> split <;> simp only [zero_mul, one_mul]

end SaariVerification
