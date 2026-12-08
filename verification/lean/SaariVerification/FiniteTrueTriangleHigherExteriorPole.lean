import SaariVerification.FiniteTrueTriangleExterior

namespace SaariVerification

set_option maxHeartbeats 2500000 in
/-- At the paired exterior root, the order of the first nonzero true
separation component selects a polar term of the reciprocal correction. -/
theorem finite_true_triangle_first_exterior_correction_is_pole {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (length x : A) (hLength : length ≠ 0) (hLengthR : IsLocalRing.residue A length = 0)
    (y P B : Aˣ) (hSquare : length ^ 2 = x * (y : A)) (a b : ℕ) :
    let e := min a b;
    -( (if e = a then f (P : A) * f (y : A) else 0) +
       (if e = b then f x * f (B : A) else 0)) / (2 * f length ^ 3) ∉ f.toRingHom.range := by
  intro e
  obtain ⟨hPlus, hMinus⟩ :=
    finite_true_triangle_exterior_correction_poles f hf length x hLength hLengthR y P B hSquare
  by_cases hab : a ≤ b
  · have hea : e = a := Nat.min_eq_left hab
    by_cases heb : e = b
    · rw [if_pos hea, if_pos heb]
      simpa only [map_add, map_mul] using hPlus (B : A)
    · rw [if_pos hea, if_neg heb, add_zero]
      simpa only [map_add, map_mul, map_zero, mul_zero, add_zero] using hPlus 0
  · have heb : e = b := Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hab))
    have hea : e ≠ a := by omega
    simp only [if_neg hea, if_pos heb, zero_add]
    exact hMinus

/-- A regular third exterior reciprocal cannot cancel the pole from
the paired correction coefficient. -/
theorem finite_true_triangle_exterior_coeff_is_pole {A F : Type*}
    [CommRing A] [Field F] (f : A →+* F) (paired third exterior : F)
    (hExterior : exterior = paired + third)
    (hPaired : paired ∉ f.range) (hThird : third ∈ f.range) : exterior ∉ f.range := by
  intro h
  have he := f.range.sub_mem h hThird
  rw [hExterior, add_sub_cancel_right] at he
  exact hPaired he

set_option maxHeartbeats 5200000 in
/-- The signed exterior square identities in the divisor ring give
the exact paired coefficient, and its image is polar at the paired
root of the coefficient place. -/
theorem finite_true_triangle_paired_correction_at_coefficient_place {k A B F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra k B] [Field F] [Algebra k F]
    {z : A} (hz : Irreducible z) (a b : ℕ) (ha : 0 < a)
    (x y P Q : A) (u v : Aˣ)
    (hU : (u : A) ^ 2 = x * y)
    (hV : (v : A) ^ 2 = (x - z ^ a * P) * (y - z ^ b * Q))
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A))
    (g : IsLocalRing.ResidueField A →ₐ[k] F) (f : B →ₐ[k] F) (hf : Function.Injective f)
    (length xPlace : B) (hLength : length ≠ 0) (hLengthR : IsLocalRing.residue B length = 0)
    (yPlace PPlace QPlace : Bˣ)
    (hu : g (IsLocalRing.residue A (u : A)) = f length)
    (hx : g (IsLocalRing.residue A x) = f xPlace)
    (hy : g (IsLocalRing.residue A y) = f (yPlace : B))
    (hP : g (IsLocalRing.residue A P) = f (PPlace : B))
    (hQ : g (IsLocalRing.residue A Q) = f (QPlace : B)) :
    ∃ c : A, (↑u⁻¹ : A) + ↑v⁻¹ = z ^ (min a b) * c ∧
      g (IsLocalRing.residue A c) ∉ f.toRingHom.range := by
  let ρ := IsLocalRing.residue A
  let e := min a b
  have hzR : ρ z = 0 := by
    exact Classical.byContradiction fun h => hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)
  have hPower (j : ℕ) (hj : e ≤ j) :
      g (ρ (z ^ (j - e))) = if e = j then 1 else 0 := by
    by_cases he : e = j
    · rw [he, Nat.sub_self, pow_zero, map_one, map_one, if_pos rfl]
    · rw [if_neg he, map_pow, hzR, zero_pow (by omega : j - e ≠ 0), map_zero]
  have hSquare : length ^ 2 = xPlace * (yPlace : B) := by
    apply hf
    rw [map_pow, map_mul, ← hu, ← hx, ← hy, ← map_pow g, ← map_mul g, ← map_pow ρ, ← map_mul ρ, hU]
  obtain ⟨c, hExact, hCoeff⟩ :=
    finite_true_triangle_exterior_reciprocal_correction (k := k) hz a b ha x y P Q u v hU hV hOpp
  refine ⟨c, hExact, ?_⟩
  have hEq := congrArg g hCoeff
  change g (ρ c) = g (-((ρ (z ^ (a - e)) * ρ P * ρ y + ρ (z ^ (b - e)) * ρ x * ρ Q) /
      (2 * ρ (u : A) ^ 3))) at hEq
  have hA : g (ρ (z ^ (a - e))) = if e = a then 1 else 0 := hPower a (Nat.min_le_left _ _)
  have hB : g (ρ (z ^ (b - e))) = if e = b then 1 else 0 := hPower b (Nat.min_le_right _ _)
  simp only [map_neg, map_div₀, map_mul, map_add] at hEq
  have hTwo : g (2 : IsLocalRing.ResidueField A) = 2 := map_ofNat g 2
  rw [hA, hB, hP, hQ, hx, hy, hTwo, map_pow g, hu] at hEq
  have hIndicator (j : ℕ) (p q : F) :
      (if e = j then 1 else 0) * p * q = if e = j then p * q else 0 := by
    split_ifs <;> simp
  rw [hIndicator a, hIndicator b] at hEq
  rw [hEq, ← neg_div]
  exact finite_true_triangle_first_exterior_correction_is_pole f hf length xPlace hLength hLengthR
    yPlace PPlace QPlace hSquare a b

end SaariVerification
