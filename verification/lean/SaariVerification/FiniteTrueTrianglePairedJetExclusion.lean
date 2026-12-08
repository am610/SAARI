import SaariVerification.FiniteTrueTriangleLeadingJetExclusion
import SaariVerification.FiniteTrueTriangleCenterSeries
import SaariVerification.FiniteTrueTriangleHigherExteriorPole

namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

set_option maxHeartbeats 10000000 in
/-- When the true pair cancels at leading order, a pole of its first
paired correction contradicts the exact Newton equations and potential.
The center equations give regularity of the remaining exterior term. -/
theorem finite_true_triangle_paired_jet_exterior_pole_false {k A B F Q : Type*}
    [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra k B]
    [Field F] [Algebra k F] [Algebra B F] [IsScalarTower k B F] [IsFractionRing B F]
    [CommRing Q] [Algebra k Q]
    (D : Derivation k A A) (z : A) (m s t e : ℕ) (hst : t < s)
    (hTime : 3 * s + 2 * (s - t) < 2 * m) (he : e ≤ 2 * (s - t))
    (c exteriorForce : Fin 4 → A) (center centerForce : Fin 2 → A)
    (b outsideLength : Fin 3 → Aˣ) (U α : k)
    (hSquareP : (b 0 : A) ^ 2 = c 0 * c 2)
    (hSquareH : (b 1 : A) ^ 2 = c 1 * c 3)
    (hSquareR : (b 2 : A) ^ 2 =
      (c 1 - z ^ (2 * (s - t)) * c 0) * (z ^ (2 * (s - t)) * c 3 - c 2))
    (hSquareExterior : (outsideLength 2 : A) ^ 2 =
      (center 0 + algebraMap k A α * (z ^ (2 * (s - t)) * c 0 - c 1 - c 1)) *
      (center 1 + algebraMap k A α *
        (z ^ (2 * t) * c 2 - z ^ (2 * s) * c 3 - z ^ (2 * s) * c 3)))
    (hForce : let j := 2 * m - (3 * s + 2 * (s - t))
      let δ := 2 * m - 3 * s
      let d : Fin 4 → ℕ := ![2 * (s - t), 0, 2 * t, 2 * s]
      ∀ i, D (D (c i)) =
        trueTriangleDividedInteriorForce z (s - t) j δ c (fun a => ↑(b a)⁻¹) i +
          z ^ (2 * m - d i) * exteriorForce i)
    (hCenterForce : ∀ i, D (D (center i)) = z ^ (2 * m) * centerForce i)
    (hPotential : let n : Fin 3 → ℕ := ![s, s, t]
      (∑ i, z ^ (s - n i) * (↑(b i)⁻¹ : A)) + z ^ s * (∑ i, (↑(outsideLength i)⁻¹ : A)) =
        z ^ s * algebraMap k A U)
    (paired : A) (hPaired : (↑(outsideLength 0)⁻¹ : A) + ↑(outsideLength 1)⁻¹ = z ^ e * paired)
    (Dplace : Derivation k F F) {w : B} (hw : Irreducible w) (ramification : ℕ)
    (hPoleStep : ∀ j : ℤ, j < 0 → ∀ u : Bˣ, ∃ v : Bˣ,
      Dplace ((algebraMap B F w) ^ j * algebraMap B F (u : B)) =
        (algebraMap B F w) ^ (j - (ramification + 1 : ℕ)) * algebraMap B F (v : B))
    (τ thirdUnit : Bˣ) (u : Fin 3 → Bˣ)
    (ρ : A →ₐ[k] F) (q : A →ₐ[k] Q) (φ : F⟦X⟧ →ₐ[k] Q)
    (π : Q →ₐ[k] F) (Dq : Derivation k Q Q)
    (hSurj : Function.Surjective φ) (hφX : φ X = q z)
    (hπ : ∀ a, π (q a) = ρ a)
    (hRes : ∀ p, π (φ p) = constantCoeff F p)
    (hZero : ∀ p, φ p = 0 ↔ (X : F⟦X⟧) ^ (s + e + 1) ∣ p)
    (hDq : ∀ a, Dq (q a) = q (D a))
    (hDeriv : ∀ p, Dq (φ p) = q (D (c 1)) *
        φ (powerSeriesCoefficientDerivation ((algebraMap B F (τ : B))⁻¹ • Dplace) p))
    (hLeading : ∀ i, ρ ((Sum.elim c center) i) ∈ (algebraMap B F).range)
    (hV₀ : ∀ i, ρ (D ((Sum.elim c center) i)) ∈ (algebraMap B F).range)
    (hDP₀ : ∀ i, Dplace (ρ ((Sum.elim c center) i)) ∈ (algebraMap B F).range)
    (hDV₀ : ∀ i, Dplace (ρ (D ((Sum.elim c center) i))) ∈ (algebraMap B F).range)
    (hτ : ρ (D (c 1)) = algebraMap B F (τ : B))
    (hUnits : ∀ i, ρ (b i : A) = algebraMap B F (u i : B))
    (hThirdUnit : ρ (outsideLength 2 : A) = algebraMap B F (thirdUnit : B))
    (hPairedPole : ρ paired ∉ (algebraMap B F).range) : False := by
  let f := algebraMap B F
  let d : Derivation k F F := (f (τ : B))⁻¹ • Dplace
  let ds := powerSeriesCoefficientDerivation d
  let N := s + e
  have hN : N + 1 ≤ 2 * m := by dsimp [N]; omega
  obtain ⟨p, v, ell, ext, exterior, hp, hv, hP₀, hV', hEll₀, hOuter, hSqP, hSqH, hSqR, hPosition,
      hAcceleration, hCoefficients, hExact⟩ :=
    finite_true_triangle_divided_series_of_jet_transport D z m s t e hst hTime he
      c exteriorForce b outsideLength U hSquareP hSquareH hSquareR hForce hPotential
      ρ q φ π Dq d hSurj hφX hπ hRes hZero hDq hDeriv
  obtain ⟨centerP, centerV, hCenterP, hCenter₀, hCenterV₀, hCenterPosition, hCenterAcceleration⟩ :=
    finite_true_triangle_center_series_of_jet_transport D z (c 1) (N + 1) m hN center centerForce hCenterForce
      ρ q φ π Dq d (v 1) hSurj hφX hπ hRes hZero hDq hDeriv (hv 1)
  let allP := Sum.elim p centerP
  let allV := Sum.elim v centerV
  have hPos (i : Fin 4 ⊕ Fin 2) : coeff F 0 (allP i) = ρ ((Sum.elim c center) i) := by
    rw [coeff_zero_eq_constantCoeff]
    cases i with
    | inl i => exact hP₀ i
    | inr i => exact hCenter₀ i
  have hVel (i : Fin 4 ⊕ Fin 2) : coeff F 0 (allV i) = ρ (D ((Sum.elim c center) i)) := by
    rw [coeff_zero_eq_constantCoeff]
    cases i with
    | inl i => exact hV' i
    | inr i => exact hCenterV₀ i
  have hEll (i : Fin 3) : coeff F 0 (ell i) = f (u i : B) := by
    rw [coeff_zero_eq_constantCoeff, hEll₀, hUnits]
  have hReg : ∀ i, RegularPowerSeriesCoefficients f (allP i) N := by
    apply finite_true_triangle_timed_centers_regular Dplace hw ramification hPoleStep (s - t)
      (2 * m - (3 * s + 2 * (s - t))) (2 * m - 3 * s) N (by omega) (by omega)
      τ allP allV ell u
      (fun i => by rw [hPos]; exact hLeading i) (fun i => by rw [hVel]; exact hV₀ i)
      (fun i => by rw [hPos]; exact hDP₀ i) (fun i => by rw [hVel]; exact hDV₀ i)
      hEll hSqP hSqH hSqR ((hVel (.inl 1)).trans hτ)
    · intro i
      cases i with
      | inl i => exact hPosition i
      | inr i => exact hCenterPosition i
    · intro i
      cases i with
      | inl i =>
        simpa only [allP, allV, Function.comp_def, Sum.elim_inl, true_triangle_divided_series_force_eq_interior]
          using hAcceleration i
      | inr i =>
        simpa only [allV, Sum.elim_inl, Sum.elim_inr, sub_zero] using hCenterAcceleration i
  obtain ⟨third, hThirdSq, hThird₀, hThirdCoeffs⟩ :=
    finite_true_triangle_single_exterior_lift_of_centers z (center 0) (center 1) (s - t) s t (N + 1)
      α c (outsideLength 2) hSquareExterior p (centerP 0) (centerP 1) (ext 2)
      ρ q φ π hSurj hφX hπ hRes hZero hp (hCenterP 0) (hCenterP 1) (hOuter 2)
  have hTwo : IsUnit (2 : B) := by
    rw [← map_ofNat (algebraMap k B) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map _
  have hThird : RegularPowerSeriesCoefficients f third⁻¹ N := by
    apply finite_true_triangle_single_exterior_reciprocal_regular f hTwo (s - t) s t N p
      (centerP 0) (centerP 1) third (algebraMap k B α) thirdUnit
      (fun i => hReg (.inl i)) (hReg (.inr 0)) (hReg (.inr 1)) (hThird₀.trans hThirdUnit)
    rw [← IsScalarTower.algebraMap_apply k B F]
    exact hThirdSq
  have heN : e ≤ N := by dsimp [N]; omega
  have heN' : e < N + 1 := by omega
  have hThirdRegular : coeff F e ((ext 2)⁻¹) ∈ f.range := by
    rw [← hThirdCoeffs e heN']
    exact hThird _ heN
  have hExterior := finite_true_triangle_exterior_coefficient_of_jet z paired (N + 1) e heN'
    outsideLength ext exterior hPaired (hCoefficients e le_rfl) ρ q φ π hSurj hφX hπ hRes hZero hOuter
  have hExteriorPole := finite_true_triangle_exterior_coeff_is_pole f _ _ _ hExterior hPairedPole hThirdRegular
  apply finite_true_triangle_weighted_potential_pole_false f hTwo s t e hst.le
    (p 0) (p 2) (p 1) (p 3) ell u
    (hReg (.inl 0)) (hReg (.inl 2)) (hReg (.inl 1)) (hReg (.inl 3))
    hEll hSqP hSqH hSqR exterior (algebraMap k B U) hExteriorPole
  rw [← IsScalarTower.algebraMap_apply k B F, hExact, sub_self]
  exact dvd_zero _

universe u

set_option maxHeartbeats 6300000 in
/-- The horizontal quotient gives a jet of sufficient length for the
first nonzero paired exterior correction. -/
theorem finite_true_triangle_paired_pole_false_of_horizontal_chart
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
    {z : A} (hz : Irreducible z) (hDz : D z = 0)
    (m s t e : ℕ) (hst : t < s) (hTime : 3 * s + 2 * (s - t) < 2 * m)
    (he : e ≤ 2 * (s - t))
    (c exteriorForce : Fin 4 → A) (center centerForce : Fin 2 → A)
    (b outsideLength : Fin 3 → Aˣ) (U α : k)
    (hClock : IsUnit (D (c 1)))
    (hSquareP : (b 0 : A) ^ 2 = c 0 * c 2)
    (hSquareH : (b 1 : A) ^ 2 = c 1 * c 3)
    (hSquareR : (b 2 : A) ^ 2 =
      (c 1 - z ^ (2 * (s - t)) * c 0) * (z ^ (2 * (s - t)) * c 3 - c 2))
    (hSquareExterior : (outsideLength 2 : A) ^ 2 =
      (center 0 + algebraMap k A α * (z ^ (2 * (s - t)) * c 0 - c 1 - c 1)) *
      (center 1 + algebraMap k A α *
        (z ^ (2 * t) * c 2 - z ^ (2 * s) * c 3 - z ^ (2 * s) * c 3)))
    (hForce : let j := 2 * m - (3 * s + 2 * (s - t))
      let δ := 2 * m - 3 * s
      let d : Fin 4 → ℕ := ![2 * (s - t), 0, 2 * t, 2 * s]
      ∀ i, D (D (c i)) =
        trueTriangleDividedInteriorForce z (s - t) j δ c (fun a => ↑(b a)⁻¹) i +
          z ^ (2 * m - d i) * exteriorForce i)
    (hCenterForce : ∀ i, D (D (center i)) = z ^ (2 * m) * centerForce i)
    (hPotential : let n : Fin 3 → ℕ := ![s, s, t]
      (∑ i, z ^ (s - n i) * (↑(b i)⁻¹ : A)) + z ^ s * (∑ i, (↑(outsideLength i)⁻¹ : A)) =
        z ^ s * algebraMap k A U)
    (paired : A) (hPaired : (↑(outsideLength 0)⁻¹ : A) + ↑(outsideLength 1)⁻¹ = z ^ e * paired)
    {w : B} (hw : Irreducible w) (ramification : ℕ) (τ thirdUnit : Bˣ) (u : Fin 3 → Bˣ) :
    let K := IsLocalRing.ResidueField A
    let ρ := IsLocalRing.residue A
    let f := algebraMap B K
    (∀ j : ℤ, j < 0 → ∀ u : Bˣ, ∃ v : Bˣ,
      d (f w ^ j * f (u : B)) = f w ^ (j - (ramification + 1 : ℕ)) * f (v : B)) →
    (∀ i, ρ ((Sum.elim c center) i) ∈ f.range) →
    (∀ i, ρ (D ((Sum.elim c center) i)) ∈ f.range) →
    (∀ i, d (ρ ((Sum.elim c center) i)) ∈ f.range) →
    (∀ i, d (ρ (D ((Sum.elim c center) i))) ∈ f.range) →
    ρ (D (c 1)) = f (τ : B) →
    (∀ i, ρ (b i : A) = f (u i : B)) →
    ρ (outsideLength 2 : A) = f (thirdUnit : B) →
    ρ paired ∉ f.range → False := by
  intro K ρ f hPoleStep hLeading hV₀ hDP₀ hDV₀ hτ hUnits hThirdUnit hPairedPole
  let I := Ideal.span {z ^ (s + e + 1)}
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨π, φ, Dq, hSurj, hφX, _, hπ, _, hRes, hZero, hDq, hDeriv⟩ :=
    horizontal_jet_power_series_chart (B := R) D d hd hDim hz hDz (s + e + 1) (by omega) (c 1) hClock
  let res : A →ₐ[k] K := {toRingHom := ρ, commutes' := fun _ => rfl}
  exact finite_true_triangle_paired_jet_exterior_pole_false D z m s t e hst hTime he
    c exteriorForce center centerForce b outsideLength U α hSquareP hSquareH hSquareR hSquareExterior
    hForce hCenterForce hPotential paired hPaired d hw ramification hPoleStep τ thirdUnit u
    res q φ π Dq hSurj hφX hπ hRes hZero hDq
    (fun p => by
      have hp := hDeriv p
      rw [show IsLocalRing.residue A (D (c 1)) = algebraMap B (IsLocalRing.ResidueField A) (τ : B) from hτ] at hp
      exact hp) hLeading hV₀ hDP₀ hDV₀ hτ hUnits hThirdUnit hPairedPole

end SaariVerification
