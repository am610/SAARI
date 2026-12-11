import SaariVerification.FiniteTriangleHorizontal

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 4400000 in
/-- In a horizontal inertial frame, the powers shifting the two
circular columns at a star are constant for differentiation.
The exterior force orders then give the divided inner equations. -/
theorem infinity_star_horizontal_residue_dynamics {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : f z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (hDz : D z = 0)
    (m n s : ℕ) (hs : s ≠ 0) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 3 → Aˣ) (x y exteriorX exteriorY : Fin 3 → A)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (hU : (∑ i, (f z ^ s * f (u i : A))⁻¹) ∈ f.toRingHom.range) :
    let Z := f z
    let acc (v : F) := Dtime (Dtime v)
    (∀ i, acc (Z ^ (-(2 * (n : ℤ))) * f (x i)) =
      Z ^ (-(2 * (n : ℤ))) * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u x i)) +
        Z ^ n * f (exteriorX i)) →
    (∀ i, acc (Z ^ (2 * n) * (Z ^ (2 * s) * f (y i))) =
      Z ^ (2 * n) * ((Z ^ s)⁻¹ * f (triangleLiftedForce u y i)) + Z ^ (3 * n) * f (exteriorY i)) →
    let ρ := IsLocalRing.residue A
    let β (i : Fin 3) := ρ (u i : A)
    let X := ρ ∘ x
    let Y := ρ ∘ y
    3 * s ≤ 2 * m ∧ (∑ i, (β i)⁻¹) = 0 ∧
    (∀ i, d (d (X i)) = (ρ z) ^ (2 * m - 3 * s) * triangleNewtonForce β X i) ∧
    (∀ i, d (d (Y i)) = (ρ z) ^ (2 * m - 3 * s) * triangleNewtonForce β Y i) := by
  intro Z acc hPlus hMinus ρ β X Y
  have hDZ : Dtime Z = 0 := by
    have h := hD z
    rw [hDz, map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero m hz)
  have hAccel (a : ℤ) (v : F) : acc (Z ^ a * v) = Z ^ a * acc v := by
    have hPow : Dtime (Z ^ a) = 0 := by simp only [Dtime.leibniz_zpow, hDZ, smul_zero, mul_zero]
    have hOnce (b : F) : Dtime (Z ^ a * b) = Z ^ a * Dtime b := by
      rw [Dtime.leibniz, hPow, smul_zero, add_zero, smul_eq_mul]
    change Dtime (Dtime (Z ^ a * v)) = _
    rw [hOnce, hOnce]
  have hAccelNat (a : ℕ) (v : F) : acc (Z ^ a * v) = Z ^ a * acc v := by
    simpa only [zpow_natCast] using hAccel (a : ℤ) v
  have hX (i : Fin 3) : acc (f (x i)) =
      (Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u x i) + f (z ^ (3 * n) * exteriorX i) := by
    let a : ℤ := -(2 * (n : ℤ))
    apply mul_left_cancel₀ (zpow_ne_zero a hz)
    rw [← hAccel, hPlus, mul_add]
    have hE : Z ^ a * f (z ^ (3 * n) * exteriorX i) = Z ^ n * f (exteriorX i) := by
      rw [map_mul, map_pow, ← mul_assoc, ← zpow_natCast Z (3 * n), ← zpow_add₀ hz]
      dsimp only [a]
      rw [show -(2 * (n : ℤ)) + ((3 * n : ℕ) : ℤ) = (n : ℤ) by push_cast; omega, zpow_natCast]
    change Z ^ a * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u x i)) + Z ^ n * f (exteriorX i) =
      Z ^ a * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u x i)) + Z ^ a * f (z ^ (3 * n) * exteriorX i)
    rw [hE]
  have hY (i : Fin 3) : acc (Z ^ (2 * s) * f (y i)) =
      (Z ^ s)⁻¹ * f (triangleLiftedForce u y i) + f (z ^ n * exteriorY i) := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * n) hz)
    have hE : Z ^ (2 * n) * f (z ^ n * exteriorY i) = Z ^ (3 * n) * f (exteriorY i) := by
      rw [map_mul, map_pow]
      change Z ^ (2 * n) * (Z ^ n * f (exteriorY i)) = _
      rw [← mul_assoc, ← pow_add, show 2 * n + n = 3 * n by omega]
    change Z ^ (2 * n) * acc (Z ^ (2 * s) * f (y i)) = Z ^ (2 * n) * _
    rw [← hAccelNat, hMinus, mul_add, hE]
  exact finite_triangle_horizontal_of_regular_exterior_force f hf Dtime D d hd hz hzR hDz
    m s hs hD u x y (fun i => z ^ (3 * n) * exteriorX i) (fun i => z ^ n * exteriorY i)
    hSq hU hX hY

end SaariVerification
