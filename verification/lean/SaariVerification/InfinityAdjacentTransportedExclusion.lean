import SaariVerification.InfinityAdjacentTangentJetExclusion
import SaariVerification.HorizontalSeriesTransport
import SaariVerification.DifferentialCurveBasis

namespace SaariVerification

open scoped PowerSeries
open PowerSeries

universe u

set_option synthInstance.maxHeartbeats 225000 in
set_option maxHeartbeats 8700000 in
/-- The formal jets at the original divisor may be transported to a
differential coefficient field before detecting the exterior pole. -/
theorem infinity_adjacent_false_of_transported_exterior_pole {k A R B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra k B]
    [Field F] [Algebra k F] [Algebra B F] [IsScalarTower k B F] [IsFractionRing B F]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (s n : ℕ) (hs : 0 < s)
    (c : Fin 6 → A) (b : Fin 2 → Aˣ) (ext : A) (U : k) (hClock : IsUnit (D (c 0)))
    (hSq₀ : (b 0 : A) ^ 2 = c 0 * c 4) (hSq₁ : (b 1 : A) ^ 2 = c 1 * c 5)
    (E : Derivation k R R) (hE : Function.Surjective E) (P : Derivation k F F)
    (g : IsLocalRing.ResidueField A →ₐ[k] R) (j : R →ₐ[k] F)
    {w : B} (hw : Irreducible w) (m : ℕ) (u τ : Bˣ) :
    let f := algebraMap B F
    let ρ := j.comp (g.comp (IsScalarTower.toAlgHom k A (IsLocalRing.ResidueField A)))
    let δ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A) :=
      (IsLocalRing.residue A (D (c 0)))⁻¹ • d
    let ε : Derivation k F F := (f (τ : B))⁻¹ • P
    let N := s + n + 1
    let force (i : Fin 6) :=
      if i = 4 then z ^ s * (0 - c 1 * (↑(b 1)⁻¹ : A) ^ 3)
      else if i = 5 then z ^ s * (0 - c 0 * (↑(b 0)⁻¹ : A) ^ 3)
      else 0
    (∀ a, E (g a) = g (δ a)) → (∀ a, ε (j a) = j (E a)) → (∀ a, P (ρ a) = ρ (D a)) →
    (∀ e : ℤ, e < 0 → ∀ a : Bˣ, ∃ b : Bˣ,
      P (f w ^ e * f (a : B)) = f w ^ (e - (m + 1 : ℕ)) * f (b : B)) →
    (∀ i, ρ (c i) ∈ f.range) → (∀ i, ρ (D (c i)) ∈ f.range) →
    ρ (D (c 0)) = f (τ : B) → ρ (b 0 : A) = f (u : B) → ρ (b 1 : A) = -f (u : B) →
    (∀ i, z ^ N ∣ D (D (c i)) - force i) →
    z ^ N ∣ c 0 * c 4 - c 1 * c 5 -
      z ^ s * (((b 0 : A) - (b 1 : A)) * (b 0 : A) * (b 1 : A) * (algebraMap k A U - z ^ n * ext)) →
    ρ ext ∉ f.range → False := by
  intro f ρ δ ε N force hg hj hPhysical hStep hP₀ hV₀ hτ hU hV hAcc hPot hExt
  have hClock₀ : IsLocalRing.residue A (D (c 0)) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hClock
  have hDim' : Algebra.trdeg (derivationConstantSubfield δ) (IsLocalRing.ResidueField A) ≤ 1 := by
    change Algebra.trdeg (derivationConstantSubfield
      ((IsLocalRing.residue A (D (c 0)))⁻¹ • d)) _ ≤ 1
    rw [derivationConstantSubfield_smul_of_ne_zero d (inv_ne_zero hClock₀)]
    exact hDim
  have hN : 0 < N := Nat.zero_lt_succ (s + n)
  obtain ⟨q, Dq, hZ, _, hRes, hDq, hDeriv⟩ := horizontal_jet_transport_to_coefficient_field
    D d hd hz hDz N hN (c 0) hClock E hE ε g j hj hDim' hg
  have hzρ : ρ z = 0 := by
    change j (g (IsLocalRing.residue A z)) = 0
    rw [show IsLocalRing.residue A z = 0 from (IsLocalRing.residue_eq_zero_iff _).mpr hz.not_isUnit,
      map_zero, map_zero]
  have hForce₀ (i : Fin 6) : ρ (force i) = 0 := by
    dsimp only [force]
    split_ifs <;> simp only [map_mul, map_pow, hzρ, zero_pow hs.ne', zero_mul, map_zero]
  have hAcc₀ (i : Fin 6) : ρ (D (D (c i))) = 0 := by
    obtain ⟨a, ha⟩ := hAcc i
    simpa only [map_sub, hForce₀, map_mul, map_pow, hzρ, zero_pow hN.ne', zero_mul, sub_zero]
      using congrArg ρ ha
  exact infinity_adjacent_tangent_jet_false D P z hw m s n hs c b ext U u τ ρ q
    (FormalJet.constantCoeff (k := k) hN) (FormalJet.mk (k := k) N) Dq
    (FormalJet.mk_surjective N) hZ.symm hRes (FormalJet.constantCoeff_mk hN) (FormalJet.mk_eq_zero_iff N)
    hDq hDeriv hStep hP₀ hV₀ (fun i => by rw [hPhysical]; exact hV₀ i)
    (fun i => by rw [hPhysical, hAcc₀]; exact f.range.zero_mem) hτ hU hV hSq₀ hSq₁ hAcc hPot hExt

end SaariVerification
