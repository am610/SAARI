import SaariVerification.AdjacentNormalizedForceObstruction
import SaariVerification.AdjacentResidueNormalizedShape

/-!
The affine geometry and normalized force identity rule out the higher
residue equations of a varying finite adjacent collision.
-/
namespace SaariVerification

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 2100000 in
/-- The higher residue equations cannot hold at nonzero inertia. -/
theorem adjacent_higher_residue_false {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    {d : Derivation k F F} {I U : F} (q : AdjacentHigherResidue d I U) (hI : I ≠ 0) : False := by
  let K := derivationConstantSubfield d
  obtain ⟨x, δ, a, b, c, hδ, ha, hb, hc, hDx, hβ, hH, hL, hX, hY⟩ :=
    adjacent_residue_normalized_shape q hI
  have hδF : (δ : F) ≠ 0 := fun h => hδ (Subtype.ext h)
  let D : Derivation k F F := (δ : F) • d
  have hD (u : F) : D u = (δ : F) * d u := rfl
  have hx : D x = 1 := by rw [hD, hDx, mul_inv_cancel₀ hδF]
  have hScale (u : F) : d ((δ : F) * u) = (δ : F) * d u := by
    rw [d.leibniz, show d (δ : F) = 0 from δ.property, smul_zero, add_zero, smul_eq_mul]
  have hD₃ (u : F) : D (D (D u)) = (δ : F) ^ 3 * d (d (d u)) := by
    simp only [hD, hScale]
    ring
  let liftConst (v : K) : derivationConstantSubfield D := ⟨v, by
    change D (v : F) = 0
    rw [hD, v.property, mul_zero]⟩
  have hLift (v : K) (hv : v ≠ 0) : liftConst v ≠ 0 := by
    intro h
    exact hv (Subtype.ext (congrArg (fun y : derivationConstantSubfield D => (y : F)) h))
  let M : K := -(a * b)
  let N : K := a * b
  have hN : N ≠ 0 := mul_ne_zero ha hb
  have hM : M ≠ 0 := neg_ne_zero.mpr hN
  let p := x * (x - 1)
  let r (j : Fin 4) := q.r j
  have hS : r 2 ^ 2 = (M : F) * x := by
    have h := q.squares 2
    change r 2 ^ 2 = (q.x - q.h) * q.y at h
    rw [h, hX, hH, hY]
    change _ = -((a : F) * (b : F)) * x
    ring
  have hT : r 3 ^ 2 = (N : F) * (x - 1) := by
    have h := q.squares 3
    change r 3 ^ 2 = q.x * (q.y - q.l) at h
    rw [h, hX, hY, hL]
    change _ = ((a : F) * (b : F)) * (x - 1)
    ring
  have hR₀ : r 0 ^ 2 = (M : F) * p := by
    have h := q.squares 0
    change r 0 ^ 2 = -(q.h * q.l) at h
    rw [h, hH, hL]
    change _ = -((a : F) * (b : F)) * (x * (x - 1))
    ring
  have hR₁ : r 1 ^ 2 = (N : F) * p := by
    have h := q.squares 1
    change r 1 ^ 2 = q.x * q.y at h
    rw [h, hX, hY]
    change _ = ((a : F) * (b : F)) * (x * (x - 1))
    ring
  let L : (derivationConstantSubfield D)[X] := C (liftConst N) * (X * (X - 1))
  have hLval : aeval x L = q.h * q.l := by
    rw [hH, hL]
    dsimp only [L]
    simp only [aeval_mul, aeval_C, aeval_X, map_sub (aeval x : (derivationConstantSubfield D)[X] →ₐ[_] F),
      aeval_one]
    change (a : F) * (b : F) * (x * (x - 1)) = _
    ring
  let U₀ : derivationConstantSubfield D := liftConst ⟨U, q.potential_constant⟩
  let ε₀ : derivationConstantSubfield D := liftConst (δ ^ 2 * ⟨q.ε, q.ε_constant⟩)
  refine adjacent_normalized_force_false D x hx (liftConst M) (liftConst N) (liftConst c) U₀ ε₀ L q.β
    (r 2) (r 3) (r 0) (r 1) (hLift M hM) (hLift N hN) (hLift c hc) q.β_ne (q.r_ne 0) (q.r_ne 1)
    hβ hS hT ⟨liftConst M, Or.inr hR₀⟩ ⟨liftConst N, Or.inr hR₁⟩ ?_
  have hSum : (r 2)⁻¹ + (r 3)⁻¹ + (r 0)⁻¹ + (r 1)⁻¹ = ∑ j, (q.r j)⁻¹ := by
    rw [Fin.sum_univ_four]
    dsimp only [r]
    ring
  let P := -2 * q.β ^ 3 * (U - ∑ j, (q.r j)⁻¹)
  let T := q.h * q.l
  dsimp only
  rw [hSum, hLval]
  change D (D (D P)) * q.β ^ 5 = (δ : F) ^ 2 * q.ε * (4 * D T * q.β ^ 2 - 3 * T * D (q.β ^ 2))
  have hForce : d (d (d P)) * q.β ^ 5 = q.ε * (4 * d T * q.β ^ 2 - 3 * T * d (q.β ^ 2)) := q.force
  rw [hD₃, hD, hD]
  linear_combination (δ : F) ^ 3 * hForce

end SaariVerification
