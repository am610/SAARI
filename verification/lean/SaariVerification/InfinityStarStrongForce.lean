import SaariVerification.DVRUniformizerOrder
import SaariVerification.FiniteTriangleHorizontal
import SaariVerification.FiniteTriangleCriticalShape

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 4300000 in
/-- At least one circular separation has a nonzero leading relative
internal force. Nonzero edge products make that separation a unit
in the divided column. -/
theorem infinity_star_inner_force_separation {k A : Type*}
    [Field k] [CharZero k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (u : Fin 3 → Aˣ) (x y : Fin 3 → A)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i) :
    let Strong (p : Fin 3 → A) := ∃ i j, IsUnit (p i - p j) ∧
      IsUnit (triangleLiftedForce u p i - triangleLiftedForce u p j)
    Strong x ∨ Strong y := by
  intro Strong
  let ρ := IsLocalRing.residue A
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  let β (i : Fin 3) := ρ (u i : A)
  have hβ (i : Fin 3) : β i ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  have hS (i : Fin 3) : β i ^ 2 = triangleEdgeProduct (ρ ∘ x) (ρ ∘ y) i := by
    simpa only [map_pow, map_triangle_edge_product] using congrArg ρ (hSq i)
  have hSelect (p : Fin 3 → A) (hp : Function.Injective (ρ ∘ p)) :
      (∀ i, triangleNewtonForce β (ρ ∘ p) i = 0) ∨ Strong p := by
    let g := triangleNewtonForce β (ρ ∘ p)
    by_cases h : ∀ i, g i = g 0
    · left
      have hSum : g 0 + g 1 + g 2 = 0 := by
        dsimp only [g]
        simp [triangleNewtonForce]
        ring
      rw [h 1, h 2] at hSum
      have he : 3 * g 0 = 0 := by linear_combination hSum
      have hz := (mul_eq_zero.mp he).resolve_left (by norm_num : (3 : K) ≠ 0)
      exact fun i => (h i).trans hz
    · right
      push_neg at h
      obtain ⟨i, hi⟩ := h
      have hi₀ : i ≠ 0 := fun he => hi (he ▸ rfl)
      refine ⟨i, 0, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_,
        (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
      · rw [map_sub]
        exact sub_ne_zero.mpr (hp.ne hi₀)
      · change ρ (triangleLiftedForce u p i - triangleLiftedForce u p 0) ≠ 0
        rw [map_sub, triangle_lifted_force_residue, triangle_lifted_force_residue]
        exact sub_ne_zero.mpr hi
  have hx := hSelect x (triangle_left_column_injective β _ _ hβ hS)
  have hy := hSelect y (triangle_left_column_injective β _ _ hβ
    (fun i => (hS i).trans (triangle_edge_product_swap _ _ _)))
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact (triangle_newton_force_kernel_false β _ _ hβ hS hx hy).elim
    · exact Or.inr hy
  · exact Or.inl hx

set_option maxHeartbeats 3500000 in
/-- A nonzero internal force difference fixes the exact relative
acceleration order when the crossing force contributes only above it. -/
theorem infinity_star_strong_acceleration_order {k A F : Type*}
    [Field k] [CommRing A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (T : F →ₗ[k] F) {z : A} (hz : f z ≠ 0)
    (hzM : z ∈ IsLocalRing.maximalIdeal A) (a b : ℤ) (s : ℕ) (hab : a - 3 * (s : ℤ) < b)
    (x e : Fin 3 → A) (u : Fin 3 → Aˣ) (i j : Fin 3)
    (hUnit : IsUnit (triangleLiftedForce u x i - triangleLiftedForce u x j)) :
    let Z := f z
    (∀ i, T (T (Z ^ a * f (x i))) =
      Z ^ a * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u x i)) + Z ^ b * f (e i)) →
    HasUniformizerOrder f.toRingHom z (T (T (Z ^ a * f (x i - x j)))) (a - 3 * (s : ℤ)) := by
  intro Z hAccel
  let c := a - 3 * (s : ℤ)
  let g := f.toRingHom
  have hPow : Z ^ a * (Z ^ (3 * s))⁻¹ = Z ^ c := by
    rw [← zpow_natCast Z (3 * s), ← zpow_neg, ← zpow_add₀ hz]
    congr 1
  have hCalc : T (T (Z ^ a * f (x i - x j))) =
      Z ^ c * f (triangleLiftedForce u x i - triangleLiftedForce u x j) + Z ^ b * f (e i - e j) := by
    rw [map_sub f, mul_sub, map_sub T, map_sub T, hAccel, hAccel, ← mul_assoc, hPow]
    rw [← mul_assoc, hPow, map_sub f, map_sub f]
    ring
  have hLead : HasUniformizerOrder g z
      (Z ^ c * f (triangleLiftedForce u x i - triangleLiftedForce u x j)) c :=
    ⟨hUnit.unit, by rw [hUnit.unit_spec]; rfl⟩
  have hPower : HasUniformizerOrder g z (Z ^ b) b := ⟨1, by simp [Z, g]⟩
  rw [hCalc]
  have hReg : f (e i - e j) ∈ g.range := ⟨_, rfl⟩
  simpa only [mul_comm (f (e i - e j)) (Z ^ b)] using
    hLead.add_regular_mul_of_lt hz hzM hPower hab hReg

end SaariVerification
