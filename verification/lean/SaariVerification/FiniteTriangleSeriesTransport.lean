import SaariVerification.FiniteTriangleHorizontalSeries
import SaariVerification.HorizontalSeriesTransport

/-!
The transported jet carries the local Newtonian equations into the
formal-series recurrence over the chosen differential coefficient field.
-/
namespace SaariVerification

open scoped BigOperators PowerSeries
open PowerSeries

universe u

set_option maxHeartbeats 3200000 in
/-- The divided Newtonian force and potential identities hold in the
coefficient field obtained from a differential extension of the residue. -/
theorem horizontal_triangle_series_in_coefficient_extension {k A R F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [Field F] [Algebra k F]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hCompat : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (L N : ℕ)
    (c : (Fin 3 ⊕ Fin 3) → A) (b r : Fin 3 → Aˣ)
    (hMoving : IsUnit (D (c (.inl 1) - c (.inl 0))))
    (hSq : ∀ i, (b i : A) ^ 2 = triangleEdgeProduct (c ∘ Sum.inl) (c ∘ Sum.inr) i)
    (a : (Fin 3 ⊕ Fin 3) → A)
    (hForce : let f := Sum.elim (triangleLiftedForce b (c ∘ Sum.inl)) (triangleLiftedForce b (c ∘ Sum.inr))
      ∀ i, D (D (c i)) = z ^ L * f i + z ^ N * a i)
    (U : k)
    (hPotential : (∑ i, (↑(b i)⁻¹ : A)) + z ^ N * (∑ j, (↑(r j)⁻¹ : A)) = z ^ N * algebraMap k A U)
    (E : Derivation k R R) (hE : Function.Surjective E) (ε : Derivation k F F)
    (g : IsLocalRing.ResidueField A →ₐ[k] R) (j : R →ₐ[k] F)
    (hj : ∀ a, ε (j a) = j (E a)) :
    let x := c (.inl 1) - c (.inl 0)
    let δ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A) :=
      (IsLocalRing.residue A (D x))⁻¹ • d
    let ρ := fun a : A => j (g (IsLocalRing.residue A a))
    ∀ (_ : Algebra.trdeg (derivationConstantSubfield δ) (IsLocalRing.ResidueField A) ≤ 1)
      (_ : ∀ a, E (g a) = g (δ a)),
    ∃ (p v : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (ell : Fin 3 → F⟦X⟧),
      let rate := v (.inl 1) - v (.inl 0)
      (∀ i, constantCoeff F (p i) = ρ (c i)) ∧
      (∀ i, constantCoeff F (v i) = ρ (D (c i))) ∧
      (∀ i, constantCoeff F (ell i) = ρ (b i : A)) ∧
      (∀ i, ell i ^ 2 = triangleEdgeProduct (p ∘ Sum.inl) (p ∘ Sum.inr) i) ∧
      (∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * powerSeriesCoefficientDerivation ε (p i) - v i) ∧
      (∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * powerSeriesCoefficientDerivation ε (v i) -
        (X ^ L * trianglePowerSeriesForce ell p i + C F (ρ (a i)) * X ^ N)) ∧
      (X : F⟦X⟧) ^ (N + 1) ∣ (∑ i, (ell i)⁻¹) +
        C F (∑ j, (ρ (r j : A))⁻¹) * X ^ N - C F (algebraMap k F U) * X ^ N := by
  intro x δ ρ hDim hg
  have hPos : 0 < N + 1 := Nat.zero_lt_succ N
  obtain ⟨q, Dq, hZ, -, hRes, hDq, hDeriv⟩ :=
    horizontal_jet_transport_to_coefficient_field D d hCompat hz hDz (N + 1) hPos x hMoving
      E hE ε g j hj hDim hg
  let ρ₀ : A →ₐ[k] IsLocalRing.ResidueField A :=
    { toRingHom := IsLocalRing.residue A, commutes' := fun _ => rfl }
  exact triangle_delayed_divided_series_identities_of_jet_transport D z L N c b r hSq a hForce U hPotential
    (j.comp (g.comp ρ₀)) q (FormalJet.mk (k := k) (N + 1)) (FormalJet.constantCoeff (k := k) hPos)
    Dq ε (FormalJet.mk_surjective (N + 1)) hZ.symm hRes (FormalJet.constantCoeff_mk hPos)
    (FormalJet.mk_eq_zero_iff (N + 1)) hDq hDeriv

end SaariVerification
