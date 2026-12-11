import SaariVerification.LocalDifferentialOrder

/-!
A simple squared-length root has half the parameter order on the
signed-length branch. Its inverse cube is within the bound for the
transverse linear second-order equations.
-/
namespace SaariVerification

set_option maxHeartbeats 2200000 in
/-- At a transverse place, if a signed length squared is a unit times a
    parameter with unit physical derivative, its order is half the order
    drop of that derivative. The inverse cube is cleared by the power
    used in the second-order regularity criterion. -/
theorem transverse_simple_root_inverse_cube_regular {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F]
    (hf : Function.Injective (algebraMap A F))
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {c : A} (hc : IsUnit c) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F c)
    (s y : A) (hs : s ≠ 0) (hsM : ¬IsUnit s) (v d : Aˣ)
    (hSquare : s ^ 2 = y * (v : A)) (hy : D (algebraMap A F y) = algebraMap A F (d : A)) :
    (∃ n : ℕ, n ≠ 0 ∧ 2 * n = m + 1 ∧ ∃ u : Aˣ, s = z ^ n * (u : A)) ∧
    algebraMap A F z ^ (2 * (m + 1)) * (algebraMap A F s ^ 3)⁻¹ ∈ (algebraMap A F).range := by
  let f := algebraMap A F
  let Z := f z
  have hZ : Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨n, u, hsu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs hz
  have hn : n ≠ 0 := by
    intro hn
    apply hsM
    rw [hsu, hn, pow_zero, mul_one]
    exact u.isUnit
  let U : Aˣ := u ^ 2 * v⁻¹
  have hY : y = z ^ (2 * n) * (U : A) := by
    apply mul_right_cancel₀ v.ne_zero
    calc
      _ = s ^ 2 := hSquare.symm
      _ = z ^ (2 * n) * (U : A) * (v : A) := by
        rw [hsu, mul_pow, ← pow_mul, Nat.mul_comm n 2]
        simp only [U, Units.val_mul, Units.val_pow_eq_pow_val]
        rw [mul_assoc (z ^ (2 * n)), mul_assoc, Units.inv_mul, mul_one]
        exact mul_comm _ _
  have hExp₀ : ((2 * n : ℕ) : ℤ) ≠ 0 := by omega
  obtain ⟨q, hQ⟩ := scaled_transverse_derivation_uniformizer_term D hZ hzM m hRegular hc hTransverse U hExp₀
  have hMapY : f y = Z ^ ((2 * n : ℕ) : ℤ) * f (U : A) := by
    rw [hY, map_mul, map_pow, zpow_natCast]
  have hD : Z ^ (((2 * n : ℕ) : ℤ) - (m + 1 : ℕ)) * f (q : A) = f (d : A) := by
    rw [← hQ, ← hMapY]
    exact hy
  have hExp := local_zpow_order_zero_of_unit_equality f hf hz.ne_zero hzM q d hD
  have hOrder : 2 * n = m + 1 := by omega
  refine ⟨⟨n, hn, hOrder, u, hsu.trans (mul_comm _ _)⟩, ?_⟩
  refine ⟨z ^ n * (↑(u ^ 3)⁻¹ : A), ?_⟩
  change f (z ^ n * (↑(u ^ 3)⁻¹ : A)) = Z ^ (2 * (m + 1)) * (f s ^ 3)⁻¹
  rw [← hOrder, hsu, map_mul, map_mul, map_pow, map_units_inv, Units.val_pow_eq_pow_val, map_pow,
    mul_pow, ← pow_mul, mul_inv_rev, show 2 * (2 * n) = n + n * 3 by omega, pow_add]
  rw [mul_assoc (Z ^ n), ← mul_assoc (Z ^ (n * 3)), mul_inv_cancel₀ (pow_ne_zero (n * 3) hZ), one_mul]

/-- The inverse-cube bound with the local-ring embedding passed
    explicitly, for use with localizations constructed as ring homomorphisms. -/
theorem transverse_simple_root_inverse_cube_regular_of_ringHom {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F]
    (f : A →+* F) (hInj : Function.Injective f)
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, f z ^ m * D (f a) ∈ f.range)
    {c : A} (hc : IsUnit c) (hTransverse : f z ^ m * D (f z) = f c)
    (s y : A) (hs : s ≠ 0) (hsM : ¬IsUnit s) (v d : Aˣ)
    (hSquare : s ^ 2 = y * (v : A)) (hy : D (f y) = f (d : A)) :
    (∃ n : ℕ, n ≠ 0 ∧ 2 * n = m + 1 ∧ ∃ u : Aˣ, s = z ^ n * (u : A)) ∧
    f z ^ (2 * (m + 1)) * (f s ^ 3)⁻¹ ∈ f.range := by
  letI : Algebra A F := f.toAlgebra
  exact transverse_simple_root_inverse_cube_regular hInj D hz m hRegular hc hTransverse s y hs hsM v d hSquare hy

end SaariVerification
