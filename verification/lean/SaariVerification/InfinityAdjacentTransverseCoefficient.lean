import SaariVerification.InfinityAdjacentTransportedExclusion
import SaariVerification.TransverseRationalLaurentChart
import SaariVerification.LaurentScalarRestriction

namespace SaariVerification

open scoped LaurentSeries PowerSeries

universe u

set_option synthInstance.maxHeartbeats 235000 in
set_option maxHeartbeats 11500000 in
/-- A transverse place at a paired exterior zero gives the differential
coefficient extension used in the tangent four-pole exclusion. -/
theorem infinity_adjacent_false_at_transverse_coefficient_place {k C A V F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field C] [CharZero C] [IsAlgClosed C] [Algebra k C]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra C V] [Algebra k V] [IsScalarTower k C V]
    [Field F] [Algebra C F] [Algebra k F] [IsScalarTower k C F]
    [Algebra V F] [IsScalarTower C V F] [IsFractionRing V F]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (s n : ℕ) (hs : 0 < s)
    (c : Fin 6 → A) (b : Fin 2 → Aˣ) (ext : A) (U : k) (hClock : IsUnit (D (c 0)))
    (hSq₀ : (b 0 : A) ^ 2 = c 0 * c 4) (hSq₁ : (b 1 : A) ^ 2 = c 1 * c 5)
    (dC : Derivation C F F) (hCurve : Algebra.trdeg C F ≤ 1)
    (i : IsLocalRing.ResidueField A →ₐ[k] F) (hi : ∀ a, dC (i a) = i (d a))
    {w : V} (hw : Irreducible w) (m : ℕ) (speed τ u : Vˣ)
    (hTime : algebraMap V F w ^ m * dC (algebraMap V F w) = algebraMap V F (speed : V)) :
    let f := algebraMap V F
    let lead := fun a : A => i (IsLocalRing.residue A a)
    let N := s + n + 1
    let force (j : Fin 6) :=
      if j = 4 then z ^ s * (0 - c 1 * (↑(b 1)⁻¹ : A) ^ 3)
      else if j = 5 then z ^ s * (0 - c 0 * (↑(b 0)⁻¹ : A) ^ 3)
      else 0
    (∀ j, lead (c j) ∈ f.range) → (∀ j, lead (D (c j)) ∈ f.range) →
    lead (D (c 0)) = f (τ : V) → lead (b 0 : A) = f (u : V) → lead (b 1 : A) = -f (u : V) →
    (∀ j, z ^ N ∣ D (D (c j)) - force j) →
    z ^ N ∣ c 0 * c 4 - c 1 * c 5 -
      z ^ s * (((b 0 : A) - (b 1 : A)) * (b 0 : A) * (b 1 : A) * (algebraMap k A U - z ^ n * ext)) →
    lead ext ∉ f.range → False := by
  intro f lead N force hP₀ hV₀ hτ hU hV hAcc hPot hExt
  let K := IsLocalRing.ResidueField V
  let B := (RatFunc K)⟦X⟧
  let L := (RatFunc K)⸨X⸩
  let R := (Polynomial K)⸨X⸩
  letI : CharZero K := Algebra.charZero_of_charZero C K
  letI : @IsScalarTower k B L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨p, gC, φ, _, hpC, hReg, hOrd, hFormula₀⟩ :=
    exists_transverse_rational_laurent_chart dC hCurve hw m speed hTime
  let g₀ := restrictLaurentExpansion (k := k) gC
  let l₀ := ordinaryLaurentToLog (k := k) (K := K)
  let j := logLaurentToRational (k := k) (K := K)
  let Q := j.comp (l₀.comp g₀)
  change ∀ a : V, Q (f a) = algebraMap B L (p a) at hpC
  change ∀ a, Q a ∈ (algebraMap B L).range ↔ a ∈ f.range at hReg
  let g := l₀.comp (g₀.comp i)
  let d₀ : Derivation k F F := dC.restrictScalars k
  have hFormula (y : F) : g₀ (d₀ y) = φ * laurentEulerWithCoefficients (0 : Derivation k K K) (g₀ y) :=
    restrictLaurentExpansion_derivation (k := k) dC gC φ hFormula₀ y
  let v := IsLocalRing.residue A (D (c 0))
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
  let u' := u.map p.toMonoidHom
  have hτ' : algebraMap B L (τ' : B) = Q v₀ := by
    change algebraMap B L (p (τ : V)) = Q (lead (D (c 0)))
    rw [hτ, hpC]
  have hε (a : R) : ((algebraMap B L (τ' : B))⁻¹ • P) (j a) = j (E a) := by
    rw [← hEj]
    change (algebraMap B L (τ' : B))⁻¹ * rationalLogLaurentTime (k := k) φ (j a) =
      rationalLogLaurentTime (k := k) ((g₀ v₀)⁻¹ * φ) (j a)
    rw [hτ']
    simp only [rationalLogLaurentTime, scaledLaurentEuler_apply, map_mul, map_inv₀, Q, AlgHom.comp_apply,
      mul_assoc]
    change ((j.comp l₀) (g₀ v₀))⁻¹ * _ = (j.comp l₀) ((g₀ v₀)⁻¹) * _
    rw [map_inv₀ (j.comp l₀)]
  have hPhysical (a : A) : P (Q (lead a)) = Q (lead (D a)) := by
    change rationalLogLaurentTime (k := k) φ (j (l₀ (g₀ (lead a)))) = Q (lead (D a))
    rw [rationalLogLaurentTime_on_log, logLaurentTime_on_ordinary, ← hFormula]
    change Q (dC (i (IsLocalRing.residue A a))) = Q (i (IsLocalRing.residue A (D a)))
    rw [hi, hd]
  refine infinity_adjacent_false_of_transported_exterior_pole D d hd hDim hz hDz s n hs c b ext U hClock
    hSq₀ hSq₁ E hE P g j PowerSeries.X_irreducible m u' τ' hEg' hε hPhysical
    (rationalLogLaurentTime_pole_step φ m hOrd) (fun a => (hReg _).mpr (hP₀ a))
    (fun a => (hReg _).mpr (hV₀ a)) hτ'.symm ?_ ?_ hAcc hPot (fun he => hExt ((hReg _).mp he))
  · change Q (lead (b 0 : A)) = algebraMap B L (p (u : V))
    rw [hU, hpC]
  · change Q (lead (b 1 : A)) = -algebraMap B L (p (u : V))
    rw [hV, map_neg, hpC]

end SaariVerification
