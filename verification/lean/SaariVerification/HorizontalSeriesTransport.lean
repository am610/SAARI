import SaariVerification.HorizontalJetChart
import SaariVerification.HorizontalDifferentialJetExpansion
import SaariVerification.FormalJetCoefficientMap

/-!
Normalize the local derivative by the velocity of the moving parameter,
lift the jet through a ring with antiderivatives, and then change to the
coefficient field in which the pole estimates are made.
-/
namespace SaariVerification

open scoped PowerSeries

universe u

private def scale_derivation {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (c : S) (D : Derivation k S S) : Derivation k S S :=
  c • D

set_option maxHeartbeats 2500000 in
/-- A differential embedding of the residue into a coefficient algebra
with antiderivatives transports the local Newtonian jet into a
power-series quotient over the target coefficient field. -/
theorem horizontal_jet_transport_to_coefficient_field {k A R F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [Field F] [Algebra k F]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (N : ℕ) (hN : 0 < N)
    (x : A) (hx : IsUnit (D x))
    (E : Derivation k R R) (hE : Function.Surjective E) (ε : Derivation k F F)
    (g : IsLocalRing.ResidueField A →ₐ[k] R) (j : R →ₐ[k] F)
    (hj : ∀ a, ε (j a) = j (E a)) :
    let δ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A) :=
      (IsLocalRing.residue A (D x))⁻¹ • d
    ∀ (_ : Algebra.trdeg (derivationConstantSubfield δ) (IsLocalRing.ResidueField A) ≤ 1)
      (_ : ∀ a, E (g a) = g (δ a)),
    ∃ (q : A →ₐ[k] FormalJet F N) (Dq : Derivation k (FormalJet F N) (FormalJet F N)),
      q z = FormalJet.mk (k := k) N PowerSeries.X ∧
      q x = FormalJet.mk (k := k) N (PowerSeries.C F (j (g (IsLocalRing.residue A x)))) ∧
      (∀ a, FormalJet.constantCoeff (k := k) hN (q a) = j (g (IsLocalRing.residue A a))) ∧
      (∀ a, Dq (q a) = q (D a)) ∧
      ∀ f : F⟦X⟧, Dq (FormalJet.mk (k := k) N f) =
        q (D x) * FormalJet.mk (k := k) N (powerSeriesCoefficientDerivation ε f) := by
  intro δ hDim hg
  let I := Ideal.span {z ^ N}
  let Q := A ⧸ I
  let q₀ := Ideal.Quotient.mkₐ k I
  obtain ⟨π, Δ, hSurj, hπ, hKer, hPow, hΔZ, hΔX, hπΔ, hPhysical⟩ :=
    horizontal_normalized_jet D d hd hz hDz N hN x hx
  obtain ⟨f, hfZ, hfX, hfC, hfD⟩ := exists_horizontal_differential_jet_expansion
    π hSurj (q₀ z) N hN hPow hKer Δ δ hΔZ hπΔ hDim (q₀ x) hΔX E hE g hg
  let J := FormalJet.map j N
  let q := J.comp (f.comp q₀)
  have hRes (a : A) : FormalJet.constantCoeff (k := k) hN (q a) = j (g (IsLocalRing.residue A a)) := by
    change FormalJet.constantCoeff (k := k) hN (FormalJet.map j N (f (q₀ a))) = _
    rw [FormalJet.constantCoeff_map, hfC, hπ]
  have hZ : q z = FormalJet.mk (k := k) N PowerSeries.X := by
    change J (f (q₀ z)) = _
    rw [hfZ]
    exact FormalJet.map_uniformizer j N
  have hX : q x = FormalJet.mk (k := k) N (PowerSeries.C F (j (g (IsLocalRing.residue A x)))) := by
    change J (f (q₀ x)) = _
    rw [hfX, hπ]
    exact FormalJet.map_constant j N _
  let Dq : Derivation k (FormalJet F N) (FormalJet F N) := scale_derivation (q (D x)) (FormalJet.derivative ε N)
  refine ⟨q, Dq, hZ, hX, hRes, ?_, ?_⟩
  · intro a
    change q (D x) * FormalJet.derivative ε N (FormalJet.map j N (f (q₀ a))) = q (D a)
    rw [FormalJet.derivative_map j E ε hj, hfD]
    have he := congrArg (fun y => J (f y)) (hPhysical a)
    change J (f (q₀ (D x) * Δ (q₀ a))) = J (f (q₀ (D a))) at he
    rw [map_mul f, map_mul J] at he
    exact he
  · intro f
    change q (D x) * FormalJet.derivative ε N (FormalJet.mk (k := k) N f) = _
    exact congrArg (q (D x) * ·) (FormalJet.derivative_mk ε N f)

end SaariVerification
