import SaariVerification.FiniteAttachedTriangleCommonOrder
import SaariVerification.FiniteAttachedTriangleCriticalPlace

/-!
At the critical common order, the exact horizontal Newtonian equations
supply all the hypotheses of the attached-triangle Laurent exclusion.
-/

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 6500000 in
/-- The attached triangle has no horizontal Newtonian chart at the
critical common order over a residue curve of differential constants. -/
theorem finite_attached_triangle_critical_common_order_false {k A B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s : ℕ) (hs : 0 < s) (hTime : 2 * m = 5 * s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 4 → Aˣ) (x y extX extY : Fin 3 → A) (a b c : A)
    (ha : y 0 = z ^ (2 * s) * a) (hb : y 1 = z ^ (2 * s) * b) (hc : x 2 = z ^ (2 * s) * c)
    (hSq₀ : (u 0 : A) ^ 2 = x 0 * a) (hSq₁ : (u 1 : A) ^ 2 = x 1 * b)
    (hSq₂ : (u 2 : A) ^ 2 = (x 1 - x 0) * (b - a)) (hSq₃ : (u 3 : A) ^ 2 = y 2 * c) :
    let r (i : Fin 4) := z ^ s * (u i : A)
    (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range →
    (∀ i, Dtime (Dtime (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extY i)) →
    let ρ := IsLocalRing.residue A
    ρ (y 2) ≠ 0 → d (ρ (y 2)) = 0 →
    d (ρ (x 0)) ≠ 0 → d (ρ (x 1) + ρ (x 0)) = 0 →
    False := by
  intro r hPotential hForceX hForceY ρ hW hConst hMove hShift
  obtain ⟨_, ⟨hRate, _, _⟩, hPot, hForce⟩ :=
    finite_attached_triangle_common_order_residues f hf Dtime D d hd hz hDz m s hs hD
      u x y extX extY a b c ha hb hc hPotential hForceX hForceY hW
  rw [if_pos hTime] at hForce
  let β (i : Fin 4) := ρ (u i : A)
  have hβ (i : Fin 4) : β i ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  have hLeading :
      (β 0)⁻¹ + (β 1)⁻¹ + (β 2)⁻¹ + (β 3)⁻¹ = 0 := by
    simpa only [Fin.sum_univ_four, add_assoc, β] using hPot
  exact critical_attached_triangle_false_over_curve (B := B) d hDim
    (ρ (x 0)) (ρ (x 1)) (ρ (y 2)) (ρ a) (ρ b) (ρ c) (β 0) (β 1) (β 2) (β 3)
    hMove hRate hShift hW hConst (hβ 0) (hβ 1) (hβ 2) (hβ 3)
    (by simpa only [map_mul, map_pow] using congrArg ρ hSq₀)
    (by simpa only [map_mul, map_pow] using congrArg ρ hSq₁)
    (by simpa only [map_mul, map_sub, map_pow] using congrArg ρ hSq₂)
    (by simpa only [map_mul, map_pow] using congrArg ρ hSq₃)
    hLeading hForce.1 hForce.2.1 hForce.2.2

end SaariVerification
