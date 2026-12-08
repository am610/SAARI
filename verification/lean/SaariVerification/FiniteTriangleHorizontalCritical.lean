import SaariVerification.FiniteTriangleCriticalZeroEnergyPole
import SaariVerification.FiniteTriangleHorizontal
import SaariVerification.FiniteTriangleHorizontalKinetic

/-!
The critical horizontal force, inertia, and angular identities
produce the exterior reciprocal pole in the residue function field.
-/
namespace SaariVerification

open scoped BigOperators

universe u

set_option maxHeartbeats 1800000 in
/-- At the critical order, the horizontal local identities give the
zero-energy Newtonian system on the residue field. If the residue field
is an affine function field of transcendence degree at most one, the
three exterior signed reciprocals have a pole at a discrete valuation. -/
theorem finite_triangle_horizontal_critical_exterior_pole {k A B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : f z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (hDz : D z = 0)
    (m n : ℕ) (hn : n ≠ 0) (hCritical : 3 * n = 2 * m)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 3 → Aˣ) (x y exteriorX exteriorY : Fin 3 → A)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (hU : (∑ i, (f z ^ n * f (u i : A))⁻¹) ∈ f.toRingHom.range)
    (hX : ∀ i, Dtime (Dtime (f (x i))) =
      (f z ^ (3 * n))⁻¹ * f (triangleLiftedForce u x i) + f (exteriorX i))
    (hY : ∀ i, Dtime (Dtime (f z ^ (2 * n) * f (y i))) =
      (f z ^ n)⁻¹ * f (triangleLiftedForce u y i) + f (exteriorY i))
    (wPlus wMinus : Aˣ) (I : k) (P L J E : A)
    (hInertia : 12 * ((wPlus : A) * (wMinus : A)) + z ^ (2 * n) * P = algebraMap k A I)
    (hAngular : 12 * ((wPlus : A) * D (wMinus : A) - D (wPlus : A) * (wMinus : A)) +
      z ^ (2 * n) * L = z ^ m * J)
    (hKinetic : (∑ i : Fin 4, D (Fin.cons (α := fun _ => A) (3 * (wPlus : A)) (fun j => x j - ↑wPlus) i) *
      D (Fin.cons (α := fun _ => A) (3 * (wMinus : A)) (fun j => z ^ (2 * n) * y j - ↑wMinus) i)) =
      z ^ (2 * m) * E)
    (w : k) (hw : w ≠ 0) (e : Fin 3 → Aˣ)
    (hOuterX : IsLocalRing.residue A (4 * (wPlus : A)) = -algebraMap k (IsLocalRing.ResidueField A) w)
    (hOuterY : IsLocalRing.residue A (4 * (wMinus : A)) = -algebraMap k (IsLocalRing.ResidueField A) w)
    (hExterior : ∀ j, (e j : A) ^ 2 = (4 * (wPlus : A) - x j) * (4 * (wMinus : A) - z ^ (2 * n) * y j)) :
    let K := IsLocalRing.ResidueField A
    let r (j : Fin 3) := IsLocalRing.residue A (e j : A)
    ∃ (R : Subring K), IsDiscreteValuationRing R ∧
      (∑ j, (r j)⁻¹) ∉ R ∧ ∃ (i : Fin 3) (s : Fin 3 → R),
        (∀ j, (s j : K) = r j) ∧ ¬IsUnit (s i) ∧ ∀ j, j ≠ i → IsUnit (s j) := by
  intro K r
  let ρ := IsLocalRing.residue A
  let β (i : Fin 3) := ρ (u i : A)
  let X := ρ ∘ x
  let Y := ρ ∘ y
  have hz₀ : z ≠ 0 := fun h => hz (by rw [h, map_zero])
  obtain ⟨-, hPotential, hForceX, hForceY⟩ :=
    finite_triangle_horizontal_of_regular_exterior_force f hf Dtime D d hd hz hzR hDz
      m n hn hD u x y exteriorX exteriorY hSq hU hX hY
  have hOrder : 2 * m - 3 * n = 0 := by omega
  simp only [hOrder, pow_zero, one_mul] at hForceX hForceY
  obtain ⟨⟨aPlus, hPlus⟩, ⟨aMinus, hMinus⟩⟩ := horizontal_triangle_center_velocity_dvd
    D hDz n m (by omega) wPlus wMinus I P L J hInertia hAngular
  have hInnerKinetic : (∑ i, d (X i) * d (Y i)) = 0 :=
    horizontal_triangle_kinetic_residue_zero D d hd hz₀ hzR hDz n m (by omega) x y hx hy
      wPlus wMinus aPlus aMinus E hPlus hMinus hKinetic
  have hβ (i : Fin 3) : β i ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit
  have hr (i : Fin 3) : r i ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (e i).isUnit
  have hβSq (i : Fin 3) : β i ^ 2 = triangleEdgeProduct X Y i := by
    simpa only [map_pow, map_triangle_edge_product] using congrArg ρ (hSq i)
  have hCenterX : (∑ i, X i) = 0 := by simp only [X, Function.comp_apply, ← map_sum, hx, map_zero]
  have hCenterY : (∑ i, Y i) = 0 := by simp only [Y, Function.comp_apply, ← map_sum, hy, map_zero]
  have hGeom (j : Fin 3) : r j ^ 2 = algebraMap k K w * (algebraMap k K w + X j) := by
    calc
      r j ^ 2 = (ρ (4 * (wPlus : A)) - X j) * (ρ (4 * (wMinus : A)) - ρ z ^ (2 * n) * Y j) := by
        simpa only [map_pow, map_mul, map_sub] using congrArg ρ (hExterior j)
      _ = _ := by
        rw [hOuterX, hOuterY, hzR, zero_pow (show 2 * n ≠ 0 by omega), zero_mul, sub_zero]
        ring
  exact critical_triangle_exterior_pole_of_zero_energy (B := B) d hDim β X Y hβ hβSq
    hCenterX hCenterY hPotential hInnerKinetic hForceX hForceY w hw r hr hGeom

end SaariVerification
