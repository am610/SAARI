import SaariVerification.FiniteTrueTriangleOrders

import SaariVerification.FiniteTrueTriangleOuterResidues

namespace SaariVerification

set_option maxHeartbeats 4100000 in
/-- When the two exterior reciprocals of the true pair have opposite
residues, their first possible correction is determined by the two
circular components of the true separation. -/
theorem finite_true_triangle_exterior_reciprocal_correction {k A : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    {z : A} (hz : Irreducible z) (a b : ℕ) (ha : 0 < a)
    (x y P B : A) (u v : Aˣ)
    (hU : (u : A) ^ 2 = x * y)
    (hV : (v : A) ^ 2 = (x - z ^ a * P) * (y - z ^ b * B))
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A)) :
    let ρ := IsLocalRing.residue A
    let e := min a b
    ∃ c : A, (↑u⁻¹ : A) + (↑v⁻¹ : A) = z ^ e * c ∧
      ρ c = -((ρ (z ^ (a - e)) * ρ P * ρ y + ρ (z ^ (b - e)) * ρ x * ρ B) /
        (2 * ρ (u : A) ^ 3)) := by
  intro ρ e
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hzρ : ρ z = 0 := by
    by_contra h
    exact hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)
  have he₁ : e ≤ a := Nat.min_le_left _ _
  have he₂ : e ≤ b := Nat.min_le_right _ _
  let q := z ^ (a - e) * P * y + z ^ (b - e) * x * B - z ^ (a + b - e) * P * B
  have hFactor (n : ℕ) (hn : e ≤ n) : z ^ e * z ^ (n - e) = z ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hDifference : (u : A) ^ 2 - (v : A) ^ 2 = z ^ e * q := by
    rw [hU, hV]
    dsimp only [q]
    simp only [mul_sub, mul_add, ← mul_assoc, hFactor a he₁, hFactor b he₂,
      hFactor (a + b) (by omega), pow_add z a b]
    ring
  let β := ρ (u : A)
  have hβ : β ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  have hD : IsUnit ((u : A) - (v : A)) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_sub, hOpp]
    change β - -β ≠ 0
    rw [sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero (by norm_num) hβ
  let U := hD.unit * u * v
  let c := q * (↑U⁻¹ : A)
  have hDenom : (U : A) = ((u : A) - (v : A)) * (u : A) * (v : A) := by
    simp only [U, Units.val_mul, hD.unit_spec]
  have hRecip :
      ((↑u⁻¹ : A) + (↑v⁻¹ : A)) * ((u : A) * (v : A)) = (u : A) + (v : A) := by
    rw [add_mul, ← mul_assoc (↑u⁻¹ : A), Units.inv_mul, one_mul,
      mul_comm (u : A) (v : A), ← mul_assoc, Units.inv_mul, one_mul]
    ring
  have hNorm : ρ q = ρ (z ^ (a - e)) * ρ P * ρ y + ρ (z ^ (b - e)) * ρ x * ρ B := by
    have hLost : ρ (z ^ (a + b - e)) = 0 := by
      rw [map_pow, hzρ, zero_pow (by omega : a + b - e ≠ 0)]
    simp only [q, map_sub, map_add, map_mul, hLost, zero_mul, sub_zero]
  refine ⟨c, ?_, ?_⟩
  · apply mul_right_cancel₀ U.ne_zero
    calc
      _ = ((↑u⁻¹ : A) + (↑v⁻¹ : A)) * ((u : A) * (v : A)) * ((u : A) - (v : A)) := by
        rw [hDenom]
        ring
      _ = (u : A) ^ 2 - (v : A) ^ 2 := by rw [hRecip]; ring
      _ = z ^ e * q := hDifference
      _ = _ := by rw [show c = q * (↑U⁻¹ : A) from rfl, mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  · have hDρ : ρ (U : A) = -(2 * β ^ 3) := by
      rw [hDenom, map_mul, map_mul, map_sub, hOpp]
      change (β - -β) * β * -β = -(2 * β ^ 3)
      ring
    rw [show ρ c = ρ q * (ρ (U : A))⁻¹ by simp only [c, map_mul, map_units_inv],
      hDρ, inv_neg, mul_neg, ← div_eq_mul_inv, hNorm]

set_option maxHeartbeats 4200000 in
/-- At a place where the first exterior square vanishes, the true
separation correction has a pole in either possible component order.
The second formula uses the exterior square to cancel two powers of
the vanishing signed length. -/
theorem finite_true_triangle_exterior_correction_poles {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (length x : A) (hLength : length ≠ 0) (hLengthR : IsLocalRing.residue A length = 0)
    (y P B : Aˣ) (hSquare : length ^ 2 = x * (y : A)) :
    (∀ Q : A, -(f ((P : A) * (y : A) + x * Q)) / (2 * f length ^ 3) ∉ f.toRingHom.range) ∧
    -(f x * f (B : A)) / (2 * f length ^ 3) ∉ f.toRingHom.range := by
  let K := IsLocalRing.ResidueField A
  let ρ := IsLocalRing.residue A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  letI : CharZero F := Algebra.charZero_of_charZero k F
  have hLengthF : f length ≠ 0 := (map_ne_zero_iff f hf).mpr hLength
  have hLength₀ : ρ length = 0 := hLengthR
  have hyK : ρ (y : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr y.isUnit
  have hPK : ρ (P : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr P.isUnit
  have hX : ρ x = 0 := by
    have he := congrArg ρ hSquare
    simp only [map_pow, map_mul, hLength₀, zero_pow (by decide : 2 ≠ 0)] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hyK
  have hPole (w : A) (hw : ρ w ≠ 0) (n : ℕ) (hn : n ≠ 0) :
      -(f w) / (2 * f length ^ n) ∉ f.toRingHom.range := by
    rintro ⟨c, hc⟩
    change f c = -(f w) / (2 * f length ^ n) at hc
    have he := (eq_div_iff (mul_ne_zero (by norm_num : (2 : F) ≠ 0) (pow_ne_zero n hLengthF))).mp hc
    have hEq : c * (2 * length ^ n) = -w := hf (by simpa only [map_mul, map_pow, map_neg, map_ofNat] using he)
    have hr := congrArg ρ hEq
    simp only [map_mul, map_pow, map_neg, hLength₀, zero_pow hn, mul_zero] at hr
    exact hw (neg_eq_zero.mp hr.symm)
  have hLead (Q : A) : ρ ((P : A) * (y : A) + x * Q) ≠ 0 := by
    simpa only [map_add, map_mul, hX, zero_mul, add_zero] using mul_ne_zero hPK hyK
  refine ⟨fun Q => hPole _ (hLead Q) 3 (by decide), ?_⟩
  have hyF : f (y : A) ≠ 0 := (map_ne_zero_iff f hf).mpr y.ne_zero
  have hSqF : f length ^ 2 = f x * f (y : A) := by
    simpa only [map_pow, map_mul] using congrArg f hSquare
  have hxF : f x = f length ^ 2 / f (y : A) := (eq_div_iff hyF).mpr hSqF.symm
  have hSimplify : -(f x * f (B : A)) / (2 * f length ^ 3) =
      -(f ((B : A) * (↑y⁻¹ : A))) / (2 * f length ^ 1) := by
    simp only [hxF, map_mul, map_units_inv, pow_one]
    field_simp [hLengthF, hyF]
    ring
  rw [hSimplify]
  exact hPole _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (B * y⁻¹).isUnit) 1 (by decide)

/-- The exterior square of the third body has a different root from
the common exterior square of the true pair. A nonzero affine large
factor can vanish at at most one of them. -/
theorem finite_true_triangle_exterior_targets {K : Type*} [Field K] [CharZero K]
    (a m b : K) (ha : a ≠ 0) (hLine : m ≠ 0 ∨ b ≠ 0) :
    let first := -3 * a
    let third := 3 * a / 2
    first ≠ 0 ∧ third ≠ 0 ∧ first ≠ third ∧
    a + first / 3 = 0 ∧ a - 2 * first / 3 ≠ 0 ∧
    a - 2 * third / 3 = 0 ∧ a + third / 3 ≠ 0 ∧
    (m * third + b = 0 → m * first + b ≠ 0) := by
  intro first third
  have hFirst : first ≠ 0 := mul_ne_zero (by norm_num) ha
  have hThird : third ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) ha) (by norm_num)
  have hDistinct : first ≠ third := by
    intro he
    have hz : (9 : K) * a = 0 := by
      dsimp only [first, third] at he
      linear_combination -2 * he
    exact mul_ne_zero (by norm_num) ha hz
  have hFirstSquare : a + first / 3 = 0 := by dsimp only [first]; ring
  have hThirdSquare : a - 2 * third / 3 = 0 := by dsimp only [third]; ring
  have hFirstUnit : a - 2 * first / 3 ≠ 0 := by
    have he : a - 2 * first / 3 = 3 * a := by dsimp only [first]; ring
    rw [he]
    exact mul_ne_zero (by norm_num) ha
  have hThirdUnit : a + third / 3 ≠ 0 := by
    have he : a + third / 3 = third := by dsimp only [third]; ring
    exact he.trans_ne hThird
  refine ⟨hFirst, hThird, hDistinct, hFirstSquare, hFirstUnit, hThirdSquare, hThirdUnit, ?_⟩
  intro hThirdZero hFirstZero
  have he : m * (first - third) = 0 := by linear_combination hFirstZero - hThirdZero
  have hm : m = 0 := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hDistinct)
  have hb : b = 0 := by simpa only [hm, zero_mul, zero_add] using hThirdZero
  exact hLine.elim (fun h => h hm) (fun h => h hb)

end SaariVerification
