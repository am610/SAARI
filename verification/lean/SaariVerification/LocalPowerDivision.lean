import SaariVerification.LocalPolynomialResidueField

namespace SaariVerification

/-- Dividing a coefficient by a power of its uniformizer descends along
an injective local map that reflects zero residues. -/
theorem lies_in_range_of_uniformizer_power_mul {A B : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsLocalRing B]
    (j : A →+* B) (hj : Function.Injective j)
    (hResidue : ∀ a, IsLocalRing.residue B (j a) = 0 ↔ IsLocalRing.residue A a = 0)
    {z : A} (hz : Irreducible z) (n : ℕ) (a : A) (b : B)
    (h : j a = j z ^ n * b) : ∃ c : A, j c = b := by
  have hzA : IsLocalRing.residue A z = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    rw [hz.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hzB : IsLocalRing.residue B (j z) = 0 := (hResidue z).mpr hzA
  have hjz : j z ≠ 0 := (map_ne_zero_iff j hj).mpr hz.ne_zero
  induction n generalizing a with
  | zero => exact ⟨a, by simpa only [pow_zero, one_mul] using h⟩
  | succ n ih =>
    have ha : IsLocalRing.residue A a = 0 := by
      apply (hResidue a).mp
      rw [h, map_mul, map_pow, hzB, zero_pow (Nat.succ_ne_zero n), zero_mul]
    have hdvd : z ∣ a := by
      apply Ideal.mem_span_singleton.mp
      rw [← hz.maximalIdeal_eq]
      exact (IsLocalRing.residue_eq_zero_iff _).mp ha
    obtain ⟨c, rfl⟩ := hdvd
    apply ih c
    rw [map_mul, pow_succ', mul_assoc] at h
    exact mul_left_cancel₀ hjz h

end SaariVerification
