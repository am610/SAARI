import SaariVerification.FiniteTrueTriangleTransportedExclusion
import SaariVerification.TransverseRationalLaurentChart
import SaariVerification.LaurentScalarRestriction

namespace SaariVerification

open scoped LaurentSeries PowerSeries BigOperators

universe u

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 9500000 in
/-- A transverse place of the residue curve supplies the differential
coefficient extension for a true triangle. The leading exterior pole
or the pole of the paired correction contradicts the local equations. -/
theorem finite_true_triangle_false_at_transverse_curve_place {k C A V F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field C] [CharZero C] [IsAlgClosed C] [Algebra k C]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra C V] [Algebra k V] [IsScalarTower k C V]
    [Field F] [Algebra C F] [Algebra k F] [IsScalarTower k C F]
    [Algebra V F] [IsScalarTower C V F] [IsFractionRing V F]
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
    (dC : Derivation C F F) (hCurve : Algebra.trdeg C F ≤ 1)
    (i : IsLocalRing.ResidueField A →ₐ[k] F) (hi : ∀ a, dC (i a) = i (d a))
    (w : V) (hw : Irreducible w) (ramification : ℕ) (speed τ : Vˣ)
    (hTransverse : algebraMap V F w ^ ramification * dC (algebraMap V F w) =
      algebraMap V F (speed : V))
    (u : Fin 3 → Vˣ) :
    let f := algebraMap V F
    let lead := fun a : A => i (IsLocalRing.residue A a)
    lead (D (c 1)) = f (τ : V) →
    (∀ j, lead ((Sum.elim c center) j) ∈ f.range) →
    (∀ j, lead (D ((Sum.elim c center) j)) ∈ f.range) →
    (∀ j, dC (lead (D ((Sum.elim c center) j))) ∈ f.range) →
    (∀ j, lead (b j : A) = f (u j : V)) →
    ((∑ j, (lead (outsideLength j : A))⁻¹) ∉ f.range ∨
      ∃ (e : ℕ) (paired : A) (third : Vˣ), e ≤ 2 * (s - t) ∧
        (↑(outsideLength 0)⁻¹ : A) + ↑(outsideLength 1)⁻¹ = z ^ e * paired ∧
        lead (outsideLength 2 : A) = f (third : V) ∧ lead paired ∉ f.range) → False := by
  intro f lead hRate hPosition hVelocity hAcceleration hUnits hPole
  let K := IsLocalRing.ResidueField V
  let B := (RatFunc K)⟦X⟧
  let Lf := (RatFunc K)⸨X⸩
  let R := (Polynomial K)⸨X⸩
  letI : CharZero K := Algebra.charZero_of_charZero C K
  letI : @IsScalarTower k B Lf Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨p, gC, φ, hp, hpC, hReg, hOrd, hTimeFormula⟩ :=
    exists_transverse_rational_laurent_chart dC hCurve hw ramification speed hTransverse
  let g₀ := restrictLaurentExpansion (k := k) gC
  let l₀ := ordinaryLaurentToLog (k := k) (K := K)
  let j := logLaurentToRational (k := k) (K := K)
  let Q := j.comp (l₀.comp g₀)
  change ∀ a : V, Q (f a) = algebraMap B Lf (p a) at hpC
  change ∀ a, Q a ∈ (algebraMap B Lf).range ↔ a ∈ f.range at hReg
  let g := l₀.comp (g₀.comp i)
  let d₀ : Derivation k F F := dC.restrictScalars k
  have hFormula (y : F) : g₀ (d₀ y) = φ * laurentEulerWithCoefficients (0 : Derivation k K K) (g₀ y) :=
    restrictLaurentExpansion_derivation (k := k) dC gC φ hTimeFormula y
  let v := IsLocalRing.residue A (D (c 1))
  let v₀ := i v
  have hv : v ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hClock
  have hv₀ : v₀ ≠ 0 := (map_ne_zero_iff i i.injective).mpr hv
  have hφ : φ ≠ 0 := by
    intro he
    rw [he, HahnSeries.order_zero] at hOrd
    omega
  let E := logLaurentTime (k := k) ((g₀ v₀)⁻¹ * φ)
  let P := rationalLogLaurentTime (k := k) φ
  obtain ⟨hE, hEg, hEj⟩ := normalized_logLaurent_extension d₀ g₀ φ hφ hFormula v₀ hv₀
  let δ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A) := v⁻¹ • d
  have hEg' (a : IsLocalRing.ResidueField A) : E (g a) = g (δ a) := by
    change E (l₀ (g₀ (i a))) = l₀ (g₀ (i (v⁻¹ * d a)))
    rw [hEg]
    congr 2
    change v₀⁻¹ * dC (i a) = i (v⁻¹ * d a)
    rw [map_mul, map_inv₀, hi]
  let τ' := τ.map p.toMonoidHom
  let u' (a : Fin 3) := (u a).map p.toMonoidHom
  have hτ : algebraMap B Lf (τ' : B) = Q v₀ := by
    change algebraMap B Lf (p (τ : V)) = Q (lead (D (c 1)))
    rw [hRate, hpC]
  have hε (a : R) : ((algebraMap B Lf (τ' : B))⁻¹ • P) (j a) = j (E a) := by
    rw [← hEj]
    change (algebraMap B Lf (τ' : B))⁻¹ * rationalLogLaurentTime (k := k) φ (j a) =
      rationalLogLaurentTime (k := k) ((g₀ v₀)⁻¹ * φ) (j a)
    rw [hτ]
    simp only [rationalLogLaurentTime, scaledLaurentEuler_apply, map_mul, map_inv₀, Q, AlgHom.comp_apply,
      mul_assoc]
    change ((j.comp l₀) (g₀ v₀))⁻¹ * _ = (j.comp l₀) ((g₀ v₀)⁻¹) * _
    rw [map_inv₀ (j.comp l₀)]
  have hMapDeriv (a : F) : P (Q a) = Q (dC a) := by
    change rationalLogLaurentTime (k := k) φ (j (l₀ (g₀ a))) = j (l₀ (g₀ (d₀ a)))
    rw [rationalLogLaurentTime_on_log, logLaurentTime_on_ordinary, ← hFormula]
  have hPhysical (a : A) : P (Q (lead a)) = Q (lead (D a)) := by
    rw [hMapDeriv]
    change Q (dC (i (IsLocalRing.residue A a))) = Q (i (IsLocalRing.residue A (D a)))
    rw [hi, hd]
  have hReg' {a : F} (ha : a ∈ f.range) : Q a ∈ (algebraMap B Lf).range := (hReg a).mpr ha
  refine finite_true_triangle_false_of_transported_exterior_pole D d hd hDim hz hDz m s t hst hTime
    c exteriorForce center centerForce b outsideLength U α hClock hSquareP hSquareH hSquareR
    hSquareExterior hForce hCenterForce hPotential E hE P g j PowerSeries.X
    PowerSeries.X_irreducible ramification (rationalLogLaurentTime_pole_step φ ramification hOrd) τ' u'
    hEg' hε hPhysical hτ.symm (fun j => hReg' (hPosition j)) (fun j => hReg' (hVelocity j))
    ?_ ?_ ?_
  · intro a
    change P (Q (lead (D ((Sum.elim c center) a)))) ∈ (algebraMap B Lf).range
    rw [hMapDeriv]
    exact hReg' (hAcceleration a)
  · intro a
    change Q (lead (b a : A)) = algebraMap B Lf (p (u a : V))
    rw [hUnits, hpC]
  · rcases hPole with hLeading | ⟨e, paired, third, he, hPaired, hThird, hPairedPole⟩
    · left
      intro he
      apply hLeading
      apply (hReg _).mp
      simpa only [map_sum, map_inv₀] using he
    · right
      refine ⟨e, paired, third.map p.toMonoidHom, he, hPaired, ?_, ?_⟩
      · change Q (lead (outsideLength 2 : A)) = algebraMap B Lf (p (third : V))
        rw [hThird, hpC]
      · exact fun he => hPairedPole ((hReg _).mp he)

end SaariVerification
