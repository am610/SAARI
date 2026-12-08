import SaariVerification.HorizontalJetChart
import SaariVerification.InfinityAdjacentTangentJetExclusion

namespace SaariVerification

open scoped PowerSeries

universe u

set_option synthInstance.maxHeartbeats 270000 in
set_option maxRecDepth 4400 in
set_option maxHeartbeats 17500000 in
/-- At the critical tangent force delay, the horizontal local equations
cannot hold if the affine exterior coefficient place has the paired pole. -/
theorem infinity_adjacent_horizontal_late_false
    {k A B R : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra R (IsLocalRing.ResidueField A)] [IsFractionRing R (IsLocalRing.ResidueField A)]
    [IsScalarTower k R (IsLocalRing.ResidueField A)]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) {w : B} (hw : Irreducible w)
    (m s n : ℕ) (hs : 0 < s) (c : Fin 6 → A) (b : Fin 2 → Aˣ) (ext : A) (U : k) (u τ : Bˣ)
    (hClock : IsUnit (D (c 0))) :
    let F := IsLocalRing.ResidueField A
    let f := algebraMap B F
    let ρ := IsLocalRing.residue A
    let N := s + n + 1
    let force (i : Fin 6) :=
      if i = 4 then z ^ s * (0 - c 1 * (↑(b 1)⁻¹ : A) ^ 3)
      else if i = 5 then z ^ s * (0 - c 0 * (↑(b 0)⁻¹ : A) ^ 3)
      else 0
    (∀ j : ℤ, j < 0 → ∀ a : Bˣ, ∃ b : Bˣ,
      d (f w ^ j * f (a : B)) = f w ^ (j - (m + 1 : ℕ)) * f (b : B)) →
    (∀ i, ρ (c i) ∈ f.range) → (∀ i, ρ (D (c i)) ∈ f.range) →
    ρ (D (c 0)) = f (τ : B) → ρ (b 0 : A) = f (u : B) → ρ (b 1 : A) = -f (u : B) →
    (b 0 : A) ^ 2 = c 0 * c 4 → (b 1 : A) ^ 2 = c 1 * c 5 →
    (∀ i, z ^ N ∣ D (D (c i)) - force i) →
    z ^ N ∣ c 0 * c 4 - c 1 * c 5 -
      z ^ s * (((b 0 : A) - (b 1 : A)) * (b 0 : A) * (b 1 : A) * (algebraMap k A U - z ^ n * ext)) →
    ρ ext ∉ f.range → False := by
  intro F f ρ N force hStep hP₀ hV₀ hτ hU hV hSq₀ hSq₁ hAcc hPot hExt
  let I := Ideal.span ({z ^ N} : Set A)
  let q := Ideal.Quotient.mkₐ k I
  have hN : 0 < N := Nat.zero_lt_succ (s + n)
  obtain ⟨π, φ, Dq, hSurj, hZ, _, hRes, _, hπ, hZero, hDq, hDeriv⟩ :=
    horizontal_jet_power_series_chart (B := R) D d hd hDim hz hDz N hN (c 0) hClock
  have hzρ : ρ z = 0 := by
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z)
  have hForce₀ (i : Fin 6) : ρ (force i) = 0 := by
    dsimp only [force]
    split_ifs <;> simp only [map_mul, map_pow, hzρ, zero_pow hs.ne', zero_mul, map_zero]
  have hAcc₀ (i : Fin 6) : ρ (D (D (c i))) = 0 := by
    obtain ⟨a, ha⟩ := hAcc i
    have he := congrArg ρ ha
    rw [map_sub, hForce₀, map_mul, map_pow, hzρ, zero_pow hN.ne', zero_mul, sub_zero] at he
    exact he
  refine infinity_adjacent_tangent_jet_false D d z hw m s n hs c b ext U u τ
    (IsScalarTower.toAlgHom k A F) q π φ Dq
    hSurj hZ hRes hπ hZero hDq ?_ hStep hP₀ hV₀ ?_ ?_ hτ hU hV hSq₀ hSq₁ hAcc hPot hExt
  · intro a
    have h := hDeriv a
    change Dq (φ a) = q (D (c 0)) * φ (powerSeriesCoefficientDerivation ((ρ (D (c 0)))⁻¹ • d) a) at h
    rwa [hτ] at h
  · intro i
    change d (ρ (c i)) ∈ f.range
    rw [hd]
    exact hV₀ i
  · intro i
    change d (ρ (D (c i))) ∈ f.range
    rw [hd, hAcc₀]
    exact f.range.zero_mem

end SaariVerification
