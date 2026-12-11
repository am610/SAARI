import SaariVerification.DVRUniformizerOrder

namespace SaariVerification

/-- Two reciprocal poles whose sum is regular have equal orders and
opposite leading coefficients. -/
theorem two_reciprocal_poles_balance {A F : Type*} [CommRing A] [IsLocalRing A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz₀ : f z ≠ 0)
    (hz : z ∈ IsLocalRing.maximalIdeal A) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (u v : Aˣ)
    (hSum : f z ^ (-(n : ℤ)) * f (u : A) + f z ^ (-(m : ℤ)) * f (v : A) ∈ f.range) :
    n = m ∧ IsLocalRing.residue A (u : A) = -IsLocalRing.residue A (v : A) := by
  let a := f z ^ (-(n : ℤ)) * f (u : A)
  let b := f z ^ (-(m : ℤ)) * f (v : A)
  have ha : HasUniformizerOrder f z a (-(n : ℤ)) := ⟨u, rfl⟩
  have hb : HasUniformizerOrder f z b (-(m : ℤ)) := ⟨v, rfl⟩
  have hEqual : n = m := by
    rcases lt_trichotomy n m with h | h | h
    · have hOrd := hb.add_of_lt hz₀ hz ha (by omega : -(m : ℤ) < -(n : ℤ))
      have hBan := (hOrd.regular_iff hf hz₀ hz).mp (add_comm a b ▸ hSum)
      omega
    · exact h
    · have hOrd := ha.add_of_lt hz₀ hz hb (by omega : -(n : ℤ) < -(m : ℤ))
      have hBan := (hOrd.regular_iff hf hz₀ hz).mp hSum
      omega
  refine ⟨hEqual, ?_⟩
  obtain ⟨r, hr⟩ := hSum
  have he : z ^ n * r = (u : A) + (v : A) := by
    apply hf
    rw [map_mul, map_pow, hr, ← hEqual, ← mul_add, ← zpow_natCast (f z) n,
      ← mul_assoc, ← zpow_add₀ hz₀, add_neg_cancel, zpow_zero, one_mul, map_add]
  let ρ := IsLocalRing.residue A
  have hz' : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hz
  have hv := congrArg ρ he
  rw [map_mul, map_pow, hz', zero_pow hn.ne', zero_mul, map_add] at hv
  exact eq_neg_of_add_eq_zero_left hv.symm

end SaariVerification
