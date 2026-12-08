import SaariVerification.AdjacentTangentialLowerOrder

/-!
An acceleration of positive order in horizontal time makes the
corresponding leading coefficient affine in the residue derivation.
-/
namespace SaariVerification

/-- A regular scaled acceleration with positive residual exponent
    makes the divided coordinate affine on the residue curve. -/
theorem horizontal_scaled_acceleration_residue_affine {k A F : Type*}
    [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hzF : f z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A) (hDz : D z = 0)
    (m : ℕ) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (a p : A) (i s : ℕ) (hExp : i + s < 2 * m)
    (hp : f p = f z ^ s * Dtime (Dtime (f z ^ i * f a))) :
    d (d (IsLocalRing.residue A a)) = 0 := by
  let ρ := IsLocalRing.residue A
  have hδ (x : A) : d (ρ x) = ρ (D x) := hd x
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hEq := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD a p
    i s (2 * m - (i + s)) (by omega) hp
  change d (d (ρ a)) = 0
  rw [hδ, hδ, hEq, map_mul, map_pow, hzρ, zero_pow (by omega : 2 * m - (i + s) ≠ 0), zero_mul]

/-- Above the lower adjacent range, each divided small component has
    affine residue. In particular its product with the corresponding
    large component has degree at most two in affine residue time. -/
theorem adjacent_divided_component_residue_affine {k A F : Type*}
    [Field k] [CommRing A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hzF : f z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A) (hDz : D z = 0)
    (m n : ℕ) (hn : n ≠ 0) (hOrder : 6 * n ≤ 2 * m)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u v : Aˣ) (small large exterior : A)
    (hForce : Dtime (Dtime (f z ^ (2 * n) * f small)) =
      -2 * (f z ^ (2 * n) * f small) / (f z ^ n * f (u : A)) ^ 3 -
      f large / (f z ^ n * f (v : A)) ^ 3 + f exterior) :
    d (d (IsLocalRing.residue A small)) = 0 := by
  apply horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD
    small (adjacentScaledForceCoefficient z n u v small large exterior) (2 * n) (3 * n) (by omega)
  rw [hForce]
  exact (adjacent_scaled_force_coefficient f hzF hzM n hn u v small large exterior).1

end SaariVerification
