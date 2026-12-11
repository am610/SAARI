import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-!
A derivation preserving the base field preserves each square-root class.
-/
namespace SaariVerification

/-- The derivative of any scalar multiple of a nonzero square root
    stays in the same square-root class over a differential base field. -/
theorem derivation_preserves_square_root_class {k K F : Type*}
    [CommRing k] [Field K] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (f : K →+* F)
    (hStable : ∀ c : K, D (f c) ∈ f.range) (a : K) (s : F) (ha : a ≠ 0)
    (hs : s ^ 2 = f a) (c : K) (n : ℕ) :
    ∃ c' : K, ((D : F → F)^[n]) (f c * s) = f c' * s := by
  have hFA : f a ≠ 0 := (map_ne_zero_iff f f.injective).mpr ha
  have hs₀ : s ≠ 0 := fun h => hFA (by simpa [h] using hs.symm)
  obtain ⟨a', ha'⟩ := hStable a
  have hDerive : 2 * s * D s = f a' := by
    have h := congrArg D hs
    rw [← ha'] at h
    simpa only [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc]
      using h
  let q := a' / (2 * a)
  have hRoot : D s = f q * s := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : F) ≠ 0) hs₀)
    rw [hDerive]
    simp only [q, map_div₀, map_mul, map_ofNat, ← hs]
    field_simp [hs₀]
    ring
  induction n with
  | zero => exact ⟨c, rfl⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨d', hd'⟩ := hStable d
    refine ⟨d * q + d', ?_⟩
    rw [Function.iterate_succ_apply', hd, D.leibniz, hRoot, ← hd']
    simp only [map_add, map_mul, smul_eq_mul]
    ring

end SaariVerification
