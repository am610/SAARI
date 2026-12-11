import SaariVerification.FiniteTrueTriangleJetTransport
import SaariVerification.FiniteTrueTriangleSeries
import SaariVerification.HorizontalJetChart

namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

theorem true_triangle_divided_series_force_eq_interior {F : Type*} [Field F]
    (g j δ : ℕ) (p : Fin 4 → F⟦X⟧) (ell : Fin 3 → F⟦X⟧) :
    trueTriangleDividedSeriesForce g j δ p ell =
      trueTriangleDividedInteriorForce X g j δ p (fun i => (ell i)⁻¹) := by
  funext i
  fin_cases i <;> simp [trueTriangleDividedSeriesForce, trueTriangleDividedInteriorForce,
    true_triangle_scaled_series_force_eq_interior]

set_option maxHeartbeats 7600000 in
/-- At a coefficient place where the divided internal leading lengths
are units, the exact physical potential and Newton equations exclude a
pole of the leading exterior potential. -/
theorem finite_true_triangle_leading_jet_exterior_pole_false {k A B F Q : Type*}
    [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra k B]
    [Field F] [Algebra k F] [Algebra B F] [IsScalarTower k B F] [IsFractionRing B F]
    [CommRing Q] [Algebra k Q]
    (D : Derivation k A A) (z : A) (m s t : ℕ) (hst : t < s)
    (hTime : 3 * s + 2 * (s - t) < 2 * m)
    (c exteriorForce : Fin 4 → A) (b outsideLength : Fin 3 → Aˣ) (U : k)
    (hSquareP : (b 0 : A) ^ 2 = c 0 * c 2)
    (hSquareH : (b 1 : A) ^ 2 = c 1 * c 3)
    (hSquareR : (b 2 : A) ^ 2 =
      (c 1 - z ^ (2 * (s - t)) * c 0) * (z ^ (2 * (s - t)) * c 3 - c 2))
    (hForce : let j := 2 * m - (3 * s + 2 * (s - t))
      let δ := 2 * m - 3 * s
      let d : Fin 4 → ℕ := ![2 * (s - t), 0, 2 * t, 2 * s]
      ∀ i, D (D (c i)) =
        trueTriangleDividedInteriorForce z (s - t) j δ c (fun a => ↑(b a)⁻¹) i +
          z ^ (2 * m - d i) * exteriorForce i)
    (hPotential : let n : Fin 3 → ℕ := ![s, s, t]
      (∑ i, z ^ (s - n i) * (↑(b i)⁻¹ : A)) + z ^ s * (∑ i, (↑(outsideLength i)⁻¹ : A)) =
        z ^ s * algebraMap k A U)
    (Dplace : Derivation k F F) {w : B} (hw : Irreducible w) (ramification : ℕ)
    (hPoleStep : ∀ j : ℤ, j < 0 → ∀ u : Bˣ, ∃ v : Bˣ,
      Dplace ((algebraMap B F w) ^ j * algebraMap B F (u : B)) =
        (algebraMap B F w) ^ (j - (ramification + 1 : ℕ)) * algebraMap B F (v : B))
    (τ : Bˣ) (u : Fin 3 → Bˣ)
    (ρ : A →ₐ[k] F) (q : A →ₐ[k] Q) (φ : F⟦X⟧ →ₐ[k] Q)
    (π : Q →ₐ[k] F) (Dq : Derivation k Q Q)
    (hSurj : Function.Surjective φ) (hφX : φ X = q z)
    (hπ : ∀ a, π (q a) = ρ a)
    (hRes : ∀ p, π (φ p) = constantCoeff F p)
    (hZero : ∀ p, φ p = 0 ↔ (X : F⟦X⟧) ^ (s + 1) ∣ p)
    (hDq : ∀ a, Dq (q a) = q (D a))
    (hDeriv : ∀ p, Dq (φ p) = q (D (c 1)) *
        φ (powerSeriesCoefficientDerivation ((algebraMap B F (τ : B))⁻¹ • Dplace) p))
    (hLeading : ∀ i, ρ (c i) ∈ (algebraMap B F).range)
    (hV₀ : ∀ i, ρ (D (c i)) ∈ (algebraMap B F).range)
    (hDP₀ : ∀ i, Dplace (ρ (c i)) ∈ (algebraMap B F).range)
    (hDV₀ : ∀ i, Dplace (ρ (D (c i))) ∈ (algebraMap B F).range)
    (hτ : ρ (D (c 1)) = algebraMap B F (τ : B))
    (hUnits : ∀ i, ρ (b i : A) = algebraMap B F (u i : B)) :
    (∑ i, (ρ (outsideLength i : A))⁻¹) ∈ (algebraMap B F).range := by
  apply Classical.byContradiction
  intro hPole
  let d : Derivation k F F := (algebraMap B F (τ : B))⁻¹ • Dplace
  obtain ⟨p, v, ell, ext, exterior, _, _, hP₀, hDV, hEll₀, hOuter, hSqP, hSqH, hSqR, hPosition,
      hAcceleration, hCoefficients, hExact⟩ :=
    finite_true_triangle_divided_series_of_jet_transport D z m s t 0 hst hTime (Nat.zero_le _)
      c exteriorForce b outsideLength U hSquareP hSquareH hSquareR hForce hPotential
      ρ q φ π Dq d hSurj hφX hπ hRes
      (by simpa only [Nat.add_zero] using hZero) hDq hDeriv
  have hLead := finite_true_triangle_exterior_constant_coeff_of_jet outsideLength ext exterior
    ρ q φ π hπ hRes hOuter (hCoefficients 0 le_rfl)
  have hP (i : Fin 4) : coeff F 0 (p i) = ρ (c i) := by
    rw [coeff_zero_eq_constantCoeff, hP₀]
  have hV (i : Fin 4) : coeff F 0 (v i) = ρ (D (c i)) := by
    rw [coeff_zero_eq_constantCoeff, hDV]
  have hEll (i : Fin 3) : coeff F 0 (ell i) = algebraMap B F (u i : B) := by
    rw [coeff_zero_eq_constantCoeff, hEll₀, hUnits]
  apply finite_true_triangle_timed_exterior_pole_false Dplace hw ramification hPoleStep m s t 0 hst
    hTime (Nat.zero_le _) τ p v (fun _ => 0) ell u
    (fun i => by rw [hP]; exact hLeading i) (fun i => by rw [hV]; exact hV₀ i)
    (fun i => by rw [hP]; exact hDP₀ i) (fun i => by rw [hV]; exact hDV₀ i)
    hEll hSqP hSqH hSqR ((hV 1).trans hτ) exterior (algebraMap k B U) (by rwa [hLead])
  · exact hPosition
  · intro i
    simpa only [true_triangle_divided_series_force_eq_interior, mul_zero, add_zero] using hAcceleration i
  · rw [← IsScalarTower.algebraMap_apply k B F, hExact, sub_self]
    exact dvd_zero _

universe u

set_option maxHeartbeats 5500000 in
/-- The horizontal quotient chart supplies the jet needed to exclude
a pole of the leading exterior potential at a coefficient place. -/
theorem finite_true_triangle_leading_potential_regular_of_horizontal_chart
    {k A B R : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra R (IsLocalRing.ResidueField A)] [IsFractionRing R (IsLocalRing.ResidueField A)]
    [IsScalarTower k R (IsLocalRing.ResidueField A)]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (hst : t < s)
    (hTime : 3 * s + 2 * (s - t) < 2 * m)
    (c exteriorForce : Fin 4 → A) (b outsideLength : Fin 3 → Aˣ) (U : k)
    (hClock : IsUnit (D (c 1)))
    (hSquareP : (b 0 : A) ^ 2 = c 0 * c 2)
    (hSquareH : (b 1 : A) ^ 2 = c 1 * c 3)
    (hSquareR : (b 2 : A) ^ 2 =
      (c 1 - z ^ (2 * (s - t)) * c 0) * (z ^ (2 * (s - t)) * c 3 - c 2))
    (hForce : let j := 2 * m - (3 * s + 2 * (s - t))
      let δ := 2 * m - 3 * s
      let d : Fin 4 → ℕ := ![2 * (s - t), 0, 2 * t, 2 * s]
      ∀ i, D (D (c i)) =
        trueTriangleDividedInteriorForce z (s - t) j δ c (fun a => ↑(b a)⁻¹) i +
          z ^ (2 * m - d i) * exteriorForce i)
    (hPotential : let n : Fin 3 → ℕ := ![s, s, t]
      (∑ i, z ^ (s - n i) * (↑(b i)⁻¹ : A)) + z ^ s * (∑ i, (↑(outsideLength i)⁻¹ : A)) =
        z ^ s * algebraMap k A U)
    {w : B} (hw : Irreducible w) (ramification : ℕ) (τ : Bˣ) (u : Fin 3 → Bˣ) :
    let K := IsLocalRing.ResidueField A
    let ρ := IsLocalRing.residue A
    let f := algebraMap B K
    (∀ j : ℤ, j < 0 → ∀ u : Bˣ, ∃ v : Bˣ,
      d (f w ^ j * f (u : B)) = f w ^ (j - (ramification + 1 : ℕ)) * f (v : B)) →
    (∀ i, ρ (c i) ∈ f.range) →
    (∀ i, ρ (D (c i)) ∈ f.range) →
    (∀ i, d (ρ (c i)) ∈ f.range) →
    (∀ i, d (ρ (D (c i))) ∈ f.range) →
    ρ (D (c 1)) = f (τ : B) →
    (∀ i, ρ (b i : A) = f (u i : B)) →
    (∑ i, (ρ (outsideLength i : A))⁻¹) ∈ f.range := by
  intro K ρ f hPoleStep hLeading hV₀ hDP₀ hDV₀ hτ hUnits
  let I := Ideal.span {z ^ (s + 1)}
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨π, φ, Dq, hSurj, hφX, _, hπ, _, hRes, hZero, hDq, hDeriv⟩ :=
    horizontal_jet_power_series_chart (B := R) D d hd hDim hz hDz (s + 1) (by omega) (c 1) hClock
  let res : A →ₐ[k] K := {toRingHom := ρ, commutes' := fun _ => rfl}
  exact finite_true_triangle_leading_jet_exterior_pole_false D z m s t hst hTime
    c exteriorForce b outsideLength U hSquareP hSquareH hSquareR hForce hPotential
    d hw ramification hPoleStep τ u res q φ π Dq hSurj hφX hπ hRes hZero hDq
    (fun p => by
      have he := hDeriv p
      rw [show IsLocalRing.residue A (D (c 1)) = algebraMap B (IsLocalRing.ResidueField A) (τ : B) from hτ] at he
      exact he) hLeading hV₀ hDP₀ hDV₀ hτ hUnits

end SaariVerification
