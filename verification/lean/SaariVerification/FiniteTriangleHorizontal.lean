import SaariVerification.AdjacentTangentialLowerOrder
import SaariVerification.FiniteTriangleForce

/-!
Order comparison for the two divided circular columns of a horizontal
nontrue triangle. The same argument applies to the internal triangle
at a star of poles once its exterior force terms have positive order.
-/
namespace SaariVerification

open scoped BigOperators

/-- The force coefficients in a local ring after removal of the common
    length power and of the power dividing the small column. -/
def triangleLiftedForce {A : Type*} [CommRing A] (u : Fin 3 → Aˣ) (x : Fin 3 → A) : Fin 3 → A :=
  triangleWeightedForce (fun i => (↑(u i)⁻¹ : A) ^ 3) x

theorem map_triangle_weighted_force {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (w c : Fin 3 → R) (i : Fin 3) :
    f (triangleWeightedForce w c i) = triangleWeightedForce (f ∘ w) (f ∘ c) i := by
  fin_cases i
  · change f ((c 1 - c 0) * w 0 + (c 2 - c 0) * w 2) =
      (f (c 1) - f (c 0)) * f (w 0) + (f (c 2) - f (c 0)) * f (w 2)
    simp only [map_add, map_mul, map_sub]
  · change f ((c 0 - c 1) * w 0 + (c 2 - c 1) * w 1) =
      (f (c 0) - f (c 1)) * f (w 0) + (f (c 2) - f (c 1)) * f (w 1)
    simp only [map_add, map_mul, map_sub]
  · change f ((c 1 - c 2) * w 1 + (c 0 - c 2) * w 2) =
      (f (c 1) - f (c 2)) * f (w 1) + (f (c 0) - f (c 2)) * f (w 2)
    simp only [map_add, map_mul, map_sub]

theorem triangle_lifted_force_residue {A : Type*} [CommRing A] [IsLocalRing A]
    (u : Fin 3 → Aˣ) (x : Fin 3 → A) (i : Fin 3) :
    IsLocalRing.residue A (triangleLiftedForce u x i) =
      triangleNewtonForce (fun j => IsLocalRing.residue A (u j : A)) (IsLocalRing.residue A ∘ x) i := by
  let ρ := IsLocalRing.residue A
  fin_cases i
  · change ρ ((x 1 - x 0) * (↑(u 0)⁻¹ : A) ^ 3 + (x 2 - x 0) * (↑(u 2)⁻¹ : A) ^ 3) =
      triangleNewtonForce (fun j => ρ (u j : A)) (ρ ∘ x) 0
    simp only [triangleNewtonForce_zero, map_add, map_mul, map_sub, map_pow, map_units_inv,
      Function.comp_apply, div_eq_mul_inv, inv_pow]
  · change ρ ((x 0 - x 1) * (↑(u 0)⁻¹ : A) ^ 3 + (x 2 - x 1) * (↑(u 1)⁻¹ : A) ^ 3) =
      triangleNewtonForce (fun j => ρ (u j : A)) (ρ ∘ x) 1
    simp only [triangleNewtonForce_one, map_add, map_mul, map_sub, map_pow, map_units_inv,
      Function.comp_apply, div_eq_mul_inv, inv_pow]
  · change ρ ((x 1 - x 2) * (↑(u 1)⁻¹ : A) ^ 3 + (x 0 - x 2) * (↑(u 2)⁻¹ : A) ^ 3) =
      triangleNewtonForce (fun j => ρ (u j : A)) (ρ ∘ x) 2
    simp only [triangleNewtonForce_two, map_add, map_mul, map_sub, map_pow, map_units_inv,
      Function.comp_apply, div_eq_mul_inv, inv_pow]

/-- The leading reciprocal coefficients cancel when the signed
reciprocal sum is regular and all lengths have positive equal order. -/
theorem horizontal_triangle_reciprocal_residues_sum_zero {A F : Type*}
    [CommRing A] [IsLocalRing A] [Field F] (f : A →+* F) (hf : Function.Injective f)
    {z : A} (hz : f z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (n : ℕ) (hn : n ≠ 0)
    (u : Fin 3 → Aˣ) (hU : (∑ i, (f z ^ n * f (u i : A))⁻¹) ∈ f.range) :
    (∑ i, (IsLocalRing.residue A (u i : A))⁻¹) = 0 := by
  obtain ⟨U, hU⟩ := hU
  have hScale (i : Fin 3) : f (↑(u i)⁻¹ : A) = f z ^ n * (f z ^ n * f (u i : A))⁻¹ := by
    rw [map_units_inv f, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero n hz), mul_one]
  have hSum : (∑ i, (↑(u i)⁻¹ : A)) = z ^ n * U := by
    apply hf
    rw [map_sum f, map_mul f, map_pow f, hU, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hScale i)
  have h := congrArg (IsLocalRing.residue A) hSum
  simpa only [map_sum, map_mul, map_pow, map_units_inv, hzR, zero_pow hn, zero_mul] using h

set_option maxHeartbeats 2200000 in
/-- For a horizontal nontrue triangle the acceleration lifts give
    `3 * n ≤ 2 * m`. They also give zero leading signed potential and
    the two equations in the residue field. At equality they are the
    divided Newtonian equations. Above equality both columns are affine. -/
theorem finite_triangle_horizontal_residue_dynamics {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : f z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (hDz : D z = 0)
    (m n : ℕ) (hn : n ≠ 0) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 3 → Aˣ) (x y p q : Fin 3 → A)
    (hX : ∀ i, f (p i) = f z ^ (3 * n) * Dtime (Dtime (f (x i))))
    (hY : ∀ i, f (q i) = f z ^ n * Dtime (Dtime (f z ^ (2 * n) * f (y i))))
    (hU : (∑ i, (f z ^ n * f (u i : A))⁻¹) ∈ f.toRingHom.range) :
    let ρ := IsLocalRing.residue A
    let β (i : Fin 3) := ρ (u i : A)
    let X := ρ ∘ x
    let Y := ρ ∘ y
    (∀ i, β i ^ 2 = triangleEdgeProduct X Y i) →
    (∀ i, ρ (p i) = triangleNewtonForce β X i) →
    (∀ i, ρ (q i) = triangleNewtonForce β Y i) →
    3 * n ≤ 2 * m ∧ (∑ i, (β i)⁻¹) = 0 ∧
    (∀ i, d (d (X i)) = (ρ z) ^ (2 * m - 3 * n) * triangleNewtonForce β X i) ∧
    (∀ i, d (d (Y i)) = (ρ z) ^ (2 * m - 3 * n) * triangleNewtonForce β Y i) := by
  intro ρ β X Y hSq hForceX hForceY
  letI : CharZero (IsLocalRing.ResidueField A) := Algebra.charZero_of_charZero k _
  have hβ (i : Fin 3) : β i ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  have hOrder : 3 * n ≤ 2 * m := by
    by_contra! hShort
    let t := 3 * n - 2 * m
    have ht : t ≠ 0 := by dsimp only [t]; omega
    have hVanishing (a b : A) (i s : ℕ) (hSum : i + s = 3 * n)
        (hb : f b = f z ^ s * Dtime (Dtime (f z ^ i * f a))) : ρ b = 0 := by
      have he := horizontal_scaled_force_coefficient_divisibility f hf Dtime D hz hDz m hD a b i s t
        (by dsimp only [t]; omega) hb
      rw [he, map_mul ρ, map_pow ρ, hzR, zero_pow ht, zero_mul]
    apply triangle_newton_force_kernel_false β X Y hβ hSq
    · intro i
      rw [← hForceX i]
      exact hVanishing (x i) (p i) 0 (3 * n) (zero_add _) (by simpa only [pow_zero, one_mul] using hX i)
    · intro i
      rw [← hForceY i]
      exact hVanishing (y i) (q i) (2 * n) n (by omega) (hY i)
  have hPotential : (∑ i, (β i)⁻¹) = 0 :=
    horizontal_triangle_reciprocal_residues_sum_zero f.toRingHom hf hz hzR n hn u hU
  have hAcceleration (a b : A) (i s : ℕ) (hSum : i + s = 3 * n)
      (hb : f b = f z ^ s * Dtime (Dtime (f z ^ i * f a))) :
      d (d (ρ a)) = (ρ z) ^ (2 * m - 3 * n) * ρ b := by
    have he := horizontal_scaled_acceleration_coefficient f hf Dtime D hz hDz m hD a b i s
      (2 * m - 3 * n) (by omega) hb
    rw [hd, hd, he, map_mul ρ, map_pow ρ]
  refine ⟨hOrder, hPotential, ?_, ?_⟩
  · intro i
    rw [← hForceX i]
    exact hAcceleration (x i) (p i) 0 (3 * n) (zero_add _) (by simpa only [pow_zero, one_mul] using hX i)
  · intro i
    rw [← hForceY i]
    exact hAcceleration (y i) (q i) (2 * n) n (by omega) (hY i)

/-- Regular exterior forces disappear from the lifted residue equations
    for the large and divided small circular columns. -/
theorem finite_triangle_horizontal_of_regular_exterior_force {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : f z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (hDz : D z = 0)
    (m n : ℕ) (hn : n ≠ 0) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 3 → Aˣ) (x y exteriorX exteriorY : Fin 3 → A)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (hU : (∑ i, (f z ^ n * f (u i : A))⁻¹) ∈ f.toRingHom.range)
    (hX : ∀ i, Dtime (Dtime (f (x i))) =
      (f z ^ (3 * n))⁻¹ * f (triangleLiftedForce u x i) + f (exteriorX i))
    (hY : ∀ i, Dtime (Dtime (f z ^ (2 * n) * f (y i))) =
      (f z ^ n)⁻¹ * f (triangleLiftedForce u y i) + f (exteriorY i)) :
    let ρ := IsLocalRing.residue A
    let β (i : Fin 3) := ρ (u i : A)
    let X := ρ ∘ x
    let Y := ρ ∘ y
    3 * n ≤ 2 * m ∧ (∑ i, (β i)⁻¹) = 0 ∧
    (∀ i, d (d (X i)) = (ρ z) ^ (2 * m - 3 * n) * triangleNewtonForce β X i) ∧
    (∀ i, d (d (Y i)) = (ρ z) ^ (2 * m - 3 * n) * triangleNewtonForce β Y i) := by
  let p (i : Fin 3) := triangleLiftedForce u x i + z ^ (3 * n) * exteriorX i
  let q (i : Fin 3) := triangleLiftedForce u y i + z ^ n * exteriorY i
  have hLift (j : ℕ) (force exterior : A) :
      f (force + z ^ j * exterior) = f z ^ j * ((f z ^ j)⁻¹ * f force + f exterior) := by
    rw [map_add, map_mul, map_pow, mul_add, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hz), one_mul]
  have hp (i : Fin 3) : f (p i) = f z ^ (3 * n) * Dtime (Dtime (f (x i))) := by
    rw [hX i]
    exact hLift (3 * n) _ _
  have hq (i : Fin 3) : f (q i) = f z ^ n * Dtime (Dtime (f z ^ (2 * n) * f (y i))) := by
    rw [hY i]
    exact hLift n _ _
  apply finite_triangle_horizontal_residue_dynamics f hf Dtime D d hd hz hzR hDz m n hn hD
    u x y p q hp hq hU
  · intro i
    let ρ := IsLocalRing.residue A
    simpa only [map_pow, map_triangle_edge_product] using congrArg ρ (hSq i)
  · intro i
    simp only [p, map_add, map_mul, map_pow, hzR, zero_pow (show 3 * n ≠ 0 by omega), zero_mul,
      add_zero, triangle_lifted_force_residue]
  · intro i
    simp only [q, map_add, map_mul, map_pow, hzR, zero_pow hn, zero_mul, add_zero,
      triangle_lifted_force_residue]

end SaariVerification
