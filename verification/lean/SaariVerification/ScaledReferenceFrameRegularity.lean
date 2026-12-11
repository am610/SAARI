import SaariVerification.ReducedPositionRegularity

namespace SaariVerification

open scoped BigOperators

/-- Squared distances in an integrally closed ring give regular centered
positions in a frame whose reference edge is parallel to the first axis
and has invertible first component. The positions may already have been
scaled by any factor before applying the statement. -/
theorem centered_positions_regular_of_reference_squares
    {k A F ι : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    [Fintype ι] [Nonempty ι]
    (x y : ι → F) (hx : ∑ a, x a = 0) (hy : ∑ a, y a = 0) (i j : ι)
    (hY : y i = y j) (hX : x i - x j ≠ 0)
    (hRef : (x i - x j)⁻¹ ∈ (algebraMap A F).range)
    (hSq : ∀ a b, (x a - x b) ^ 2 + (y a - y b) ^ 2 ∈ (algebraMap A F).range) :
    ∀ a, x a ∈ (algebraMap A F).range ∧ y a ∈ (algebraMap A F).range := by
  let T := (algebraMap A F).range
  let s (a b : ι) := (x a - x b) ^ 2 + (y a - y b) ^ 2
  have hConst (u : k) : algebraMap k F u ∈ T :=
    ⟨algebraMap k A u, (IsScalarTower.algebraMap_apply k A F u).symm⟩
  have hTwo : (2 : F)⁻¹ ∈ T := by
    simpa only [map_inv₀, map_ofNat] using hConst (2 : k)⁻¹
  have hTwo₀ : (2 : F) ≠ 0 := by
    haveI : CharZero F := Algebra.charZero_of_charZero k F
    norm_num
  have hDx (a : ι) : x a - x j ∈ T := by
    have h := T.mul_mem (T.mul_mem hTwo hRef) (T.sub_mem (T.add_mem (hSq a j) (hSq i j)) (hSq a i))
    change (2 : F)⁻¹ * (x i - x j)⁻¹ * (s a j + s i j - s a i) ∈ T at h
    have he : s a j + s i j - s a i = 2 * (x i - x j) * (x a - x j) := by
      simp only [s, hY, sub_self, zero_pow (by decide : 2 ≠ 0)]
      ring
    rw [he, ← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ hTwo₀, inv_mul_cancel₀ hX,
      one_mul, one_mul] at h
    exact h
  have hDy (a : ι) : y a - y j ∈ T := by
    obtain ⟨b, hb⟩ := T.sub_mem (hSq a j) (T.pow_mem (hDx a) 2)
    have he : algebraMap A F b = (y a - y j) ^ 2 := by
      rw [hb, add_sub_cancel_left]
    have hInt : IsIntegral A (y a - y j) := by
      apply IsIntegral.of_pow (n := 2) (by decide)
      rw [← he]
      exact isIntegral_algebraMap
    exact IsIntegrallyClosed.algebraMap_eq_of_integral hInt
  have hCard : (Fintype.card ι : F) ≠ 0 := by
    haveI : CharZero F := Algebra.charZero_of_charZero k F
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hCardInv : (Fintype.card ι : F)⁻¹ ∈ T := by
    simpa only [map_inv₀, map_natCast] using hConst (Fintype.card ι : k)⁻¹
  have hCentered (v : ι → F) (hv : ∑ a, v a = 0) (hd : ∀ a, v a - v j ∈ T) (a : ι) : v a ∈ T := by
    have hSum : (∑ b, (v b - v j)) = -(Fintype.card ι : F) * v j := by
      rw [Finset.sum_sub_distrib, hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_sub, neg_mul]
    have hTotal : (∑ b, (v b - v j)) ∈ T := T.sum_mem fun b _ => hd b
    have h := T.mul_mem (T.neg_mem hCardInv) hTotal
    rw [hSum, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hCard, one_mul] at h
    simpa only [sub_add_cancel] using T.add_mem (hd a) h
  exact fun a => ⟨hCentered x hx hDx a, hCentered y hy hDy a⟩

end SaariVerification
