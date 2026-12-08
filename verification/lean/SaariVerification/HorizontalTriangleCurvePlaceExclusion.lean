import SaariVerification.TransportedTrianglePoleExclusion
import SaariVerification.TransverseRationalLaurentChart
import SaariVerification.LaurentScalarRestriction
import SaariVerification.DifferentialCurveBasis

/-!
Use the selected exterior place of the residue curve as the coefficient
field for the horizontal Newtonian jet.
-/
namespace SaariVerification

open scoped LaurentSeries PowerSeries BigOperators

universe u

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 4900000 in
/-- A selected transverse place on the leading residue curve gives the
coefficient extension and the exact pole bound required by the divided
Newtonian recurrence. -/
theorem horizontal_triangle_false_at_curve_place {k C A V F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field C] [CharZero C] [IsAlgClosed C] [Algebra k C]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra C V] [Algebra k V] [IsScalarTower k C V]
    [Field F] [Algebra C F] [Algebra k F] [IsScalarTower k C F]
    [Algebra V F] [IsScalarTower C V F] [IsFractionRing V F]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (L N : ℕ) (hN : 0 < N)
    (c : (Fin 3 ⊕ Fin 3) → A) (b r : Fin 3 → Aˣ)
    (hMoving : IsUnit (D (c (.inl 1) - c (.inl 0))))
    (hSq : ∀ i, (b i : A) ^ 2 = triangleEdgeProduct (c ∘ Sum.inl) (c ∘ Sum.inr) i)
    (a : (Fin 3 ⊕ Fin 3) → A)
    (hForce : let f := Sum.elim (triangleLiftedForce b (c ∘ Sum.inl)) (triangleLiftedForce b (c ∘ Sum.inr))
      ∀ i, D (D (c i)) = z ^ L * f i + z ^ N * a i)
    (U : k)
    (hPotential : (∑ i, (↑(b i)⁻¹ : A)) + z ^ N * (∑ j, (↑(r j)⁻¹ : A)) = z ^ N * algebraMap k A U)
    (hCurve : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    (dC : Derivation C F F) (hDim : Algebra.trdeg C F ≤ 1)
    (i : IsLocalRing.ResidueField A →ₐ[k] F) (hi : ∀ a, dC (i a) = i (d a))
    (t : V) (ht : Irreducible t) (m : ℕ) (speed τ : Vˣ)
    (hTransverse : algebraMap V F t ^ m * dC (algebraMap V F t) = algebraMap V F (speed : V))
    (u : Fin 3 → Vˣ) :
    let lead := fun a : A => i (IsLocalRing.residue A a)
    let x := c (.inl 1) - c (.inl 0)
    lead (D x) = algebraMap V F (τ : V) →
    (∀ j, lead (c j) ∈ (algebraMap V F).range) →
    (∀ j, lead (D (c j)) ∈ (algebraMap V F).range) →
    (∀ j, lead (b j : A) = algebraMap V F (u j : V)) →
    (∀ j, algebraMap V F t ^ (2 * (m + 1)) * lead (a j) ∈ (algebraMap V F).range) →
    (∑ j, (lead (r j : A))⁻¹) ∉ (algebraMap V F).range → False := by
  intro lead x hRate hPos hVel hUnits hBound hPole
  let K := IsLocalRing.ResidueField V
  let B := (RatFunc K)⟦X⟧
  let Lf := (RatFunc K)⸨X⸩
  let R := (Polynomial K)⸨X⸩
  letI : CharZero K := Algebra.charZero_of_charZero C K
  letI : @IsScalarTower k B Lf Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨p, gC, φ, hp, hpC, hReg, hOrd, hTime⟩ :=
    exists_transverse_rational_laurent_chart dC hDim ht m speed hTransverse
  let g₀ := restrictLaurentExpansion (k := k) gC
  let l₀ := ordinaryLaurentToLog (k := k) (K := K)
  let j := logLaurentToRational (k := k) (K := K)
  let Q := j.comp (l₀.comp g₀)
  change ∀ a : V, Q (algebraMap V F a) = algebraMap B Lf (p a) at hpC
  change ∀ a, Q a ∈ (algebraMap B Lf).range ↔ a ∈ (algebraMap V F).range at hReg
  let g := l₀.comp (g₀.comp i)
  let d₀ : Derivation k F F := dC.restrictScalars k
  have hFormula (y : F) : g₀ (d₀ y) = φ * laurentEulerWithCoefficients (0 : Derivation k K K) (g₀ y) :=
    restrictLaurentExpansion_derivation (k := k) dC gC φ hTime y
  let v := IsLocalRing.residue A (D x)
  let v₀ := i v
  have hv : v ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hMoving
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
    change algebraMap B Lf (p (τ : V)) = Q (lead (D x))
    rw [hRate, hpC]
  have hε (a : R) : ((algebraMap B Lf (τ' : B))⁻¹ • P) (j a) =
      j (E a) := by
    rw [← hEj]
    change (algebraMap B Lf (τ' : B))⁻¹ * rationalLogLaurentTime (k := k) φ (j a) =
      rationalLogLaurentTime (k := k) ((g₀ v₀)⁻¹ * φ) (j a)
    rw [hτ]
    simp only [rationalLogLaurentTime, scaledLaurentEuler_apply, map_mul, map_inv₀, Q, AlgHom.comp_apply,
      mul_assoc]
    change ((j.comp l₀) (g₀ v₀))⁻¹ * _ = (j.comp l₀) ((g₀ v₀)⁻¹) * _
    rw [map_inv₀ (j.comp l₀)]
  have hPhys (a : IsLocalRing.ResidueField A) : P (j (g a)) = j (g (d a)) := by
    change rationalLogLaurentTime (k := k) φ (j (l₀ (g₀ (i a)))) = j (l₀ (g₀ (i (d a))))
    rw [rationalLogLaurentTime_on_log, logLaurentTime_on_ordinary, ← hFormula]
    change j (l₀ (g₀ (dC (i a)))) = _
    rw [hi]
  have hDim' : Algebra.trdeg (derivationConstantSubfield δ) (IsLocalRing.ResidueField A) ≤ 1 := by
    change Algebra.trdeg (derivationConstantSubfield (v⁻¹ • d)) _ ≤ 1
    rw [derivationConstantSubfield_smul_of_ne_zero d (inv_ne_zero hv)]
    exact hCurve
  have hReg' {y : F} (hy : y ∈ (algebraMap V F).range) : Q y ∈ (algebraMap B Lf).range := (hReg y).mpr hy
  have hPole' : (∑ i, (Q (lead (r i : A)))⁻¹) ∉ (algebraMap B Lf).range := by
    intro h
    apply hPole
    apply (hReg _).mp
    simpa only [map_sum, map_inv₀] using h
  have hBound' (j : Fin 3 ⊕ Fin 3) :
      (algebraMap B Lf (PowerSeries.X : B)) ^ (2 * (m + 1)) * Q (lead (a j)) ∈ (algebraMap B Lf).range := by
    have h := hReg' (hBound j)
    simpa only [map_mul, map_pow, hpC t, hp] using h
  refine horizontal_triangle_false_of_transported_pole D d hd hz hDz L N hN c b r
    hMoving hSq a hForce U hPotential E hE P g j PowerSeries.X PowerSeries.X_irreducible m
    (rationalLogLaurentTime_pole_step φ m hOrd) τ' u' hDim' hEg' hε hPhys hτ.symm
    (fun j => hReg' (hPos j)) (fun j => hReg' (hVel j)) ?_ hBound' hPole'
  intro j
  change Q (lead (b j : A)) = algebraMap B Lf (p (u j : V))
  rw [hUnits, hpC]

end SaariVerification
