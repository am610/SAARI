import SaariVerification.FiniteTriangleCriticalPlaceExclusion

/-!
Transfer the exterior force and reciprocal potential at the selected
triangle place to the coefficient field of the transported jet.
-/
namespace SaariVerification

open scoped BigOperators

/-- At the selected place, the same derivative order bounds every
ground-weighted exterior force component. -/
theorem CriticalTriangleExteriorPlace.exterior_weighted_force_bound
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    {D : Derivation k F F} {h l β : F} {r : Fin 3 → F}
    (P : CriticalTriangleExteriorPlace D h l β r) (w : Fin 3 → k) :
    (P.z : F) ^ (2 * (P.order + 1)) *
      (∑ j, algebraMap k F (w j) * (r j ^ 3)⁻¹) ∈ P.ring := by
  let w' (j : Fin 3) : P.ring := ⟨algebraMap k F (w j), P.ground _⟩
  obtain ⟨a, b, he⟩ := P.exterior_force_split w'
  change (∑ j, algebraMap k F (w j) * (r j ^ 3)⁻¹) =
    (a : F) + (b : F) * (r P.edge ^ 3)⁻¹ at he
  rw [he, mul_add, mul_left_comm ((P.z : F) ^ (2 * (P.order + 1))) (b : F)]
  exact P.ring.add_mem
    (P.ring.mul_mem (P.ring.pow_mem P.z.property _) a.property)
    (P.ring.mul_mem b.property P.force_bound)

/-- The exterior pole and force bound survive a coefficient-field
embedding that reflects membership in the valuation ring. -/
theorem CriticalTriangleExteriorPlace.transport_potential_and_force_bound
    {k F B L : Type*} [Field k] [Field F] [Algebra k F]
    [CommRing B] [Field L] [Algebra k L] [Algebra B L]
    {D : Derivation k F F} {h l β : F} {r : Fin 3 → F}
    (P : CriticalTriangleExteriorPlace D h l β r)
    (q : F →ₐ[k] L) (p : P.ring →+* B)
    (hp : ∀ a : P.ring, q a = algebraMap B L (p a))
    (hReflect : ∀ a, q a ∈ (algebraMap B L).range → a ∈ P.ring) :
    (∑ j, (q (r j))⁻¹) ∉ (algebraMap B L).range ∧
    ∀ w : Fin 3 → k, (algebraMap B L (p P.z)) ^ (2 * (P.order + 1)) *
      (∑ j, algebraMap k L (w j) * (q (r j) ^ 3)⁻¹) ∈ (algebraMap B L).range := by
  have hReg {a : F} (ha : a ∈ P.ring) : q a ∈ (algebraMap B L).range :=
    ⟨p ⟨a, ha⟩, (hp ⟨a, ha⟩).symm⟩
  constructor
  · intro he
    apply P.potential_pole
    apply hReflect
    simpa only [map_sum, map_inv₀] using he
  · intro w
    have he := hReg (P.exterior_weighted_force_bound w)
    simpa only [map_mul, map_pow, map_sum, q.commutes, map_inv₀, hp P.z] using he

end SaariVerification
