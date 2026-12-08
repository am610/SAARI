import SaariVerification.FiniteTrueTrianglePairedJetExclusion
import SaariVerification.HorizontalSeriesTransport
import SaariVerification.DifferentialCurveBasis

namespace SaariVerification

open scoped BigOperators PowerSeries
open PowerSeries

universe u

set_option synthInstance.maxHeartbeats 175000 in
set_option maxHeartbeats 8500000 in
/-- A compatible coefficient extension transports the true triangle's
finite jets. It excludes both a leading exterior pole and a pole in
the first paired correction when the exterior lengths cancel. -/
theorem finite_true_triangle_false_of_transported_exterior_pole {k A R B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra k B]
    [Field F] [Algebra k F] [Algebra B F] [IsScalarTower k B F] [IsFractionRing B F]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0)
    (m s t : ℕ) (hst : t < s) (hTime : 3 * s + 2 * (s - t) < 2 * m)
    (c exteriorForce : Fin 4 → A) (center centerForce : Fin 2 → A)
    (b outsideLength : Fin 3 → Aˣ) (U α : k) (hClock : IsUnit (D (c 1)))
    (hSquareP : (b 0 : A) ^ 2 = c 0 * c 2)
    (hSquareH : (b 1 : A) ^ 2 = c 1 * c 3)
    (hSquareR : (b 2 : A) ^ 2 =
      (c 1 - z ^ (2 * (s - t)) * c 0) * (z ^ (2 * (s - t)) * c 3 - c 2))
    (hSquareExterior : (outsideLength 2 : A) ^ 2 =
      (center 0 + algebraMap k A α * (z ^ (2 * (s - t)) * c 0 - c 1 - c 1)) *
      (center 1 + algebraMap k A α * (z ^ (2 * t) * c 2 - z ^ (2 * s) * c 3 - z ^ (2 * s) * c 3)))
    (hForce : let j := 2 * m - (3 * s + 2 * (s - t))
      let δ := 2 * m - 3 * s
      let order : Fin 4 → ℕ := ![2 * (s - t), 0, 2 * t, 2 * s]
      ∀ i, D (D (c i)) = trueTriangleDividedInteriorForce z (s - t) j δ c (fun a => ↑(b a)⁻¹) i +
          z ^ (2 * m - order i) * exteriorForce i)
    (hCenterForce : ∀ i, D (D (center i)) = z ^ (2 * m) * centerForce i)
    (hPotential : let n : Fin 3 → ℕ := ![s, s, t]
      (∑ i, z ^ (s - n i) * (↑(b i)⁻¹ : A)) + z ^ s * (∑ i, (↑(outsideLength i)⁻¹ : A)) =
        z ^ s * algebraMap k A U)
    (E : Derivation k R R) (hE : Function.Surjective E) (P : Derivation k F F)
    (g : IsLocalRing.ResidueField A →ₐ[k] R) (j : R →ₐ[k] F)
    (w : B) (hw : Irreducible w) (ramification : ℕ)
    (hPoleStep : ∀ n : ℤ, n < 0 → ∀ v : Bˣ, ∃ u : Bˣ,
      P ((algebraMap B F w) ^ n * algebraMap B F (v : B)) =
        (algebraMap B F w) ^ (n - (ramification + 1 : ℕ)) * algebraMap B F (u : B))
    (τ : Bˣ) (u : Fin 3 → Bˣ) :
    let f := algebraMap B F
    let ρ := j.comp (g.comp (IsScalarTower.toAlgHom k A (IsLocalRing.ResidueField A)))
    let δ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A) :=
      (IsLocalRing.residue A (D (c 1)))⁻¹ • d
    let ε : Derivation k F F := (f (τ : B))⁻¹ • P
    (∀ a, E (g a) = g (δ a)) → (∀ a, ε (j a) = j (E a)) →
    (∀ a, P (ρ a) = ρ (D a)) →
    ρ (D (c 1)) = f (τ : B) →
    (∀ i, ρ ((Sum.elim c center) i) ∈ f.range) →
    (∀ i, ρ (D ((Sum.elim c center) i)) ∈ f.range) →
    (∀ i, P (ρ (D ((Sum.elim c center) i))) ∈ f.range) →
    (∀ i, ρ (b i : A) = f (u i : B)) →
    ((∑ i, (ρ (outsideLength i : A))⁻¹) ∉ f.range ∨
      ∃ (e : ℕ) (paired : A) (third : Bˣ), e ≤ 2 * (s - t) ∧
        (↑(outsideLength 0)⁻¹ : A) + ↑(outsideLength 1)⁻¹ = z ^ e * paired ∧
        ρ (outsideLength 2 : A) = f (third : B) ∧ ρ paired ∉ f.range) → False := by
  intro f ρ δ ε hg hj hPhysical hRate hPosition hVelocity hAcceleration hUnits hPole
  have hV : IsLocalRing.residue A (D (c 1)) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hClock
  have hDim' : Algebra.trdeg (derivationConstantSubfield δ) (IsLocalRing.ResidueField A) ≤ 1 := by
    change Algebra.trdeg (derivationConstantSubfield
      ((IsLocalRing.residue A (D (c 1)))⁻¹ • d)) _ ≤ 1
    rw [derivationConstantSubfield_smul_of_ne_zero d (inv_ne_zero hV)]
    exact hDim
  have hJet (N : ℕ) (hN : 0 < N) :=
    horizontal_jet_transport_to_coefficient_field D d hd hz hDz N hN (c 1) hClock
      E hE ε g j hj hDim' hg
  have hDPosition (i : Fin 4 ⊕ Fin 2) : P (ρ ((Sum.elim c center) i)) ∈ f.range := by
    rw [hPhysical]
    exact hVelocity i
  rcases hPole with hLeading | ⟨e, paired, third, he, hPaired, hThird, hPairedPole⟩
  · have hN : 0 < s + 1 := Nat.zero_lt_succ s
    obtain ⟨q, Dq, hZ, _, hRes, hDq, hDeriv⟩ := hJet (s + 1) hN
    apply hLeading
    exact finite_true_triangle_leading_jet_exterior_pole_false D z m s t hst hTime
      c exteriorForce b outsideLength U hSquareP hSquareH hSquareR hForce hPotential
      P hw ramification hPoleStep τ u ρ q (FormalJet.mk (k := k) (s + 1))
      (FormalJet.constantCoeff (k := k) hN) Dq
      (FormalJet.mk_surjective (s + 1)) hZ.symm hRes (FormalJet.constantCoeff_mk hN)
      (FormalJet.mk_eq_zero_iff (s + 1)) hDq hDeriv
      (fun i => hPosition (.inl i)) (fun i => hVelocity (.inl i))
      (fun i => hDPosition (.inl i)) (fun i => hAcceleration (.inl i)) hRate hUnits
  · have hN : 0 < s + e + 1 := Nat.zero_lt_succ (s + e)
    obtain ⟨q, Dq, hZ, _, hRes, hDq, hDeriv⟩ := hJet (s + e + 1) hN
    exact finite_true_triangle_paired_jet_exterior_pole_false D z m s t e hst hTime he
      c exteriorForce center centerForce b outsideLength U α hSquareP hSquareH hSquareR hSquareExterior
      hForce hCenterForce hPotential paired hPaired P hw ramification hPoleStep τ third u ρ q
      (FormalJet.mk (k := k) (s + e + 1)) (FormalJet.constantCoeff (k := k) hN) Dq
      (FormalJet.mk_surjective (s + e + 1)) hZ.symm hRes (FormalJet.constantCoeff_mk hN)
      (FormalJet.mk_eq_zero_iff (s + e + 1)) hDq hDeriv hPosition hVelocity hDPosition hAcceleration
      hRate hUnits hThird hPairedPole

end SaariVerification
