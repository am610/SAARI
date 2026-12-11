import SaariVerification.FiniteAlternatingPathInfinityPlace
import SaariVerification.FiniteAlternatingPathUnequalPole
import SaariVerification.FiniteAlternatingPathUnequalSquares
import SaariVerification.FiniteCurveConstantExtension

/-!
With two maximal ends, the common square is a constant multiple of the
product of the two affine end separations. At the critical middle delay,
the middle force then gives the reciprocal term in the Laurent obstruction.
-/

namespace SaariVerification

open LaurentTermAt
open scoped LaurentSeries IntermediateField.algebraAdjoinAdjoin

noncomputable section

universe u

/-- The reciprocal of the common end length differentiates to the middle force factor. -/
theorem alternating_path_middle_force_eq_reciprocal_derivative {k F : Type*}
    [Field k] [Field F] [Algebra k F] (D : Derivation k F F)
    (p q β scale : F) (hβ : β ≠ 0) (hScale : D scale = 0)
    (hShift : D (q - p) = 0) (hSquare : β ^ 2 = scale * (p * q)) :
    (2 : F) * D β⁻¹ = -(scale * D p) * ((p + q) * (β⁻¹) ^ 3) := by
  have hDq : D q = D p := sub_eq_zero.mp (by rwa [map_sub] at hShift)
  have hd := congrArg D hSquare
  simp only [D.leibniz_pow, D.leibniz, hScale, hDq, smul_eq_mul, mul_zero, add_zero,
    show (2 : ℕ) - 1 = 1 by decide, pow_one, two_nsmul] at hd
  rw [D.leibniz_inv, smul_eq_mul]
  calc
    2 * (-(β⁻¹ ^ 2) * D β) = -(β⁻¹ ^ 3) * (β * D β + β * D β) := by
      field_simp [hβ]
      ring
    _ = -(scale * D p) * ((p + q) * (β⁻¹) ^ 3) := by rw [hd]; ring

set_option maxHeartbeats 1800000 in
/-- At a pole of the affine end coordinate, the time scale vanishes
to the same order that the common end length has a pole. -/
theorem alternating_path_ends_laurent_terms {k F K : Type*}
    [Field k] [Field F] [Field K] [CharZero K] [Algebra k F] [Algebra k K]
    (D : Derivation k F F) (p q β : F) (shift slope scale : k)
    (hSlope : slope ≠ 0) (hScale : scale ≠ 0) (hβ : β ≠ 0)
    (hRate : D p = algebraMap k F slope) (hShift : q - p = algebraMap k F shift)
    (hSquare : β ^ 2 = algebraMap k F scale * (p * q))
    (g : F →ₐ[k] K⸨X⸩) (G : K⸨X⸩)
    (hgD : ∀ y, pathLaurentDerivative G (g y) = g (D y)) (hPole : (g p).order < 0) :
    ∃ N : ℤ, 0 < N ∧ G.leadingCoeff ≠ 0 ∧ (g β).leadingCoeff ≠ 0 ∧
      LaurentTermAt G N G.leadingCoeff ∧ LaurentTermAt (g β) (-N) (g β).leadingCoeff := by
  have ground (a : k) : g (algebraMap k F a) =
      HahnSeries.single (0 : ℤ) (algebraMap k K a) := by
    rw [g.commutes]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
  have hp : g p ≠ 0 := by
    intro he
    rw [he, HahnSeries.order_zero] at hPole
    omega
  let N := -(g p).order
  let P := (g p).leadingCoeff
  have hN : 0 < N := by omega
  have hP : P ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr hp
  have hSlopeK : algebraMap k K slope ≠ 0 := (map_ne_zero (algebraMap k K)).mpr hSlope
  have hScaleK : algebraMap k K scale ≠ 0 := (map_ne_zero (algebraMap k K)).mpr hScale
  have hPterm : LaurentTermAt (g p) (-N) P := by simpa only [N, neg_neg] using of_series (g p)
  have hq : LaurentTermAt (g q) (-N) P := by
    have he := hPterm.add ((const (algebraMap k K shift)).earlier (show -N < 0 by omega))
    have hShift' : g q - g p = HahnSeries.single (0 : ℤ) (algebraMap k K shift) := by
      rw [← map_sub, hShift, ground]
    rw [add_zero, ← hShift'] at he
    simpa only [add_comm (g p), sub_add_cancel] using he
  have hD : pathLaurentDerivative G (g p) = algebraMap K K⸨X⸩ (algebraMap k K slope) := by
    rw [hgD, hRate, ground, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  have hG : G ≠ 0 := by
    intro he
    rw [he, scaledLaurentEuler_apply, zero_mul] at hD
    exact ((map_ne_zero (algebraMap K K⸨X⸩)).mpr hSlopeK) hD.symm
  have hGlead : G.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr hG
  have hDeriv := hPterm.derivative (of_series G)
  rw [hD, LaurentSeries.algebraMap_apply, HahnSeries.C_apply] at hDeriv
  have hGorder := (hDeriv.compare (const (algebraMap k K slope))
    (mul_ne_zero hGlead (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hP)) hSlopeK).1
  have hGterm : LaurentTermAt G N G.leadingCoeff := by
    convert of_series G using 1
    omega
  have hβlead : (g β).leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr ((map_ne_zero g).mpr hβ)
  have hProduct := (const (algebraMap k K scale)).mul (hPterm.mul hq)
  rw [← ground, ← map_mul, ← map_mul, ← hSquare, map_pow, zero_add] at hProduct
  have hβorder := ((of_series (g β)).sq.compare hProduct (pow_ne_zero 2 hβlead)
    (mul_ne_zero hScaleK (mul_ne_zero hP hP))).1
  have hβterm : LaurentTermAt (g β) (-N) (g β).leadingCoeff := by
    convert of_series (g β) using 1
    omega
  exact ⟨N, hN, hGlead, hβlead, hGterm, hβterm⟩

set_option maxHeartbeats 1800000 in
private theorem critical_middle_force_false_at_parameter_pole {k F K : Type*}
    [Field k] [CharZero k] [Field F] [Field K] [CharZero K] [Algebra k F] [Algebra k K]
    (D : Derivation k F F) (p q β b : F) (shift slope scale : k)
    (hSlope : slope ≠ 0) (hScale : scale ≠ 0)
    (hβ : β ≠ 0) (hRate : D p = algebraMap k F slope)
    (hShift : q - p = algebraMap k F shift)
    (hSquare : β ^ 2 = algebraMap k F scale * (p * q))
    (hForce : D (D b) = -(p + q) * (β⁻¹) ^ 3)
    (g : F →ₐ[k] K⸨X⸩) (G : K⸨X⸩)
    (hgD : ∀ y, pathLaurentDerivative G (g y) = g (D y)) (hPole : (g p).order < 0) : False := by
  have ground (a : k) : g (algebraMap k F a) =
      HahnSeries.single (0 : ℤ) (algebraMap k K a) := by
    rw [g.commutes]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
  obtain ⟨N, _, hGlead, hβlead, hGterm, hβterm⟩ :=
    alternating_path_ends_laurent_terms D p q β shift slope scale hSlope hScale hβ hRate hShift
      hSquare g G hgD hPole
  have hSlopeK : algebraMap k K slope ≠ 0 := (map_ne_zero (algebraMap k K)).mpr hSlope
  have hD : pathLaurentDerivative G (g p) = algebraMap K K⸨X⸩ (algebraMap k K slope) := by
    rw [hgD, hRate, ground, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  have hScaleF : algebraMap k F scale ≠ 0 := (map_ne_zero (algebraMap k F)).mpr hScale
  have hSlopeF : algebraMap k F slope ≠ 0 := (map_ne_zero (algebraMap k F)).mpr hSlope
  have hEquation := alternating_path_middle_force_eq_reciprocal_derivative D p q β (algebraMap k F scale)
    hβ (D.map_algebraMap _) (by rw [hShift, D.map_algebraMap]) hSquare
  have hForce' : D (D b) = algebraMap k F (2 / (scale * slope)) * D β⁻¹ := by
    rw [hRate] at hEquation
    rw [hForce, map_div₀, map_mul, map_ofNat]
    calc
      -(p + q) * β⁻¹ ^ 3 = (2 * D β⁻¹) / (algebraMap k F scale * algebraMap k F slope) :=
        (eq_div_iff (mul_ne_zero hScaleF hSlopeF)).mpr (by linear_combination -hEquation)
      _ = _ := by ring
  have hCoeff : algebraMap k K (2 / (scale * slope)) ≠ 0 :=
    (map_ne_zero (algebraMap k K)).mpr (div_ne_zero (by norm_num) (mul_ne_zero hScale hSlope))
  apply alternating_path_critical_middle_square_false_at_pole
    (p := g p) (R := g b) hGterm hGlead hβterm hβlead hSlopeK hCoeff hD
  rw [hgD, hgD, hForce', map_mul, ground, ← map_inv₀, hgD,
    LaurentSeries.algebraMap_apply, HahnSeries.C_apply]

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 3200000 in
/-- The critical middle-force equation with two maximal ends cannot hold
on a residue curve of dimension at most one over its differential constants. -/
theorem alternating_path_critical_middle_force_false_over_curve {k B F : Type u}
    [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] [Field F] [Algebra k F] [Algebra B F]
    [IsScalarTower k B F] [IsFractionRing B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg (derivationConstantSubfield D) F ≤ 1)
    (p q β b scale : F) (hMove : D p ≠ 0) (hRate : D (D p) = 0)
    (hScale : scale ≠ 0) (hScaleD : D scale = 0) (hShift : D (q - p) = 0)
    (hβ : β ≠ 0) (hSquare : β ^ 2 = scale * (p * q))
    (hForce : D (D b) = -(p + q) * (β⁻¹) ^ 3) : False := by
  obtain ⟨E, hClosed, s, hs, i, δ, _, hiD, hiDim, hiConst⟩ :=
    exists_finite_curve_extension_with_closed_constants (B := B) D hDim
  let C := derivationConstantSubfield E
  letI : IsAlgClosed C := hClosed
  let kC : k →+* C := (algebraMap k (AlgebraicClosure F)).codRestrict C (fun a => E.map_algebraMap a)
  letI : Algebra k C := kC.toAlgebra
  letI : CharZero C := Algebra.charZero_of_charZero k C
  let B' := Algebra.adjoin C s
  letI : Algebra.FiniteType C B' :=
    (Subalgebra.fg_iff_finiteType B').mp (Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩)
  obtain ⟨slope, hr⟩ := hiConst (D p) hRate
  obtain ⟨shift, ht⟩ := hiConst (q - p) hShift
  obtain ⟨a, ha⟩ := hiConst scale hScaleD
  have hSlope' : slope ≠ 0 := fun he => ((map_ne_zero i).mpr hMove) (by simpa only [he, map_zero] using hr.symm)
  have ha' : a ≠ 0 := fun he => ((map_ne_zero i).mpr hScale) (by simpa only [he, map_zero] using ha.symm)
  have hRate' := (hiD p).trans hr.symm
  have hMove' : δ (i p) ≠ 0 := hRate'.trans_ne ((map_ne_zero _).mpr hSlope')
  refine with_laurent_chart_at_parameter_pole (R := B') hiDim δ (i p) hMove' ?_
  intro K _ _ _ g G hgD hPole
  refine critical_middle_force_false_at_parameter_pole δ (i p) (i q) (i β) (i b)
    shift slope a hSlope' ha' ((map_ne_zero i).mpr hβ) hRate' ?_ ?_ ?_ g G hgD hPole
  · rw [← map_sub, ht]
  · rw [← map_pow, hSquare, map_mul, map_mul, ha]
  · rw [hiD, hiD, hForce, map_mul, map_neg, map_add, map_pow, map_inv₀]

set_option maxHeartbeats 1600000 in
private theorem end_divided_residue_affine {k A F : Type*}
    [Field k] [CommRing A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hzF : f z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A)
    (hDz : D z = 0) (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hOrder : 3 * s + 2 * t ≤ 2 * m) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (a self middle ext : A)
    (hAccel : f (z ^ (2 * s) * self + z ^ (3 * (s - t)) * middle + z ^ (3 * s) * ext) =
      f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f a))) :
    d (d (IsLocalRing.residue A a)) = 0 := by
  let l := min (2 * s) (3 * (s - t))
  have h₁ : l ≤ 2 * s := min_le_left _ _
  have h₂ : l ≤ 3 * (s - t) := min_le_right _ _
  let force := z ^ (2 * s - l) * self + z ^ (3 * (s - t) - l) * middle + z ^ (3 * s - l) * ext
  have hSplit (n : ℕ) (hn : l ≤ n) : z ^ n = z ^ l * z ^ (n - l) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hFactor : z ^ (2 * s) * self + z ^ (3 * (s - t)) * middle + z ^ (3 * s) * ext =
      z ^ l * force := by
    rw [hSplit (2 * s) h₁, hSplit (3 * (s - t)) h₂, hSplit (3 * s) (by omega)]
    dsimp only [force]
    ring
  rw [hFactor, map_mul, map_pow] at hAccel
  have hScale : f force = f z ^ (3 * s - l) * Dtime (Dtime (f z ^ (2 * s) * f a)) := by
    apply mul_left_cancel₀ (pow_ne_zero l hzF)
    rw [hAccel, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : l ≤ 3 * s)]
  have hStrict : 2 * s + (3 * s - l) < 2 * m := by
    dsimp only [l]
    omega
  exact horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hDz m hD a
    force (2 * s) (3 * s - l) hStrict hScale

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 8500000 in
/-- On the horizontal Newtonian chart, the middle-force bound for two
maximal ends must be strict when the end residues vary along a curve. -/
theorem finite_alternating_path_end_maximum_strict_time {k A B F : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 3 → Aˣ) (x y extX extY : Fin 3 → A) (a b c : A)
    (ha : x 0 = z ^ (2 * s) * a) (hb : y 1 = z ^ (2 * t) * b) (hc : x 2 = z ^ (2 * s) * c)
    (haSq : y 0 * a = (u 0 : A) ^ 2) (hcSq : y 2 * c = (u 2 : A) ^ 2) :
    let n : Fin 3 → ℕ := ![s, t, s]
    let r (i : Fin 3) := z ^ n i * (u i : A)
    (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range →
    (∀ i, Dtime (Dtime (f (x i))) = alternatingPathRelativeForce (f ∘ x)
      (fun i => (f (r i))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = alternatingPathRelativeForce (f ∘ y)
      (fun i => (f (r i))⁻¹ ^ 3) i + f (extY i)) →
    let ρ := IsLocalRing.residue A
    d (ρ (y 0)) ≠ 0 → d (d (ρ (y 0))) = 0 →
    ρ (y 2) - ρ (y 0) ≠ 0 → d (ρ (y 2) - ρ (y 0)) = 0 →
    3 * s + 2 * t < 2 * m := by
  intro n r hPotential hForceX hForceY ρ hMove hRate hGap hShift
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨hLe, hCritical, hOpp, _⟩ := finite_alternating_path_end_maximum_order f hf Dtime D d hd hz
    hDz m s t ht hst hD u y extY b hb hPotential hForceY hMove hShift
  have hMax (i : Fin 3) : n i ≤ s := by
    fin_cases i
    · exact le_rfl
    · exact hst.le
    · exact le_rfl
  let w (i : Fin 3) : A := (↑(u i)⁻¹ : A) ^ 3
  have hScale := alternating_path_scaled_relative_accelerations f Dtime hzF s n u hMax x extX hForceX
  have hScaled (i : Fin 3) :
      alternatingPathScaledWeight z s n u i = ![w 0, z ^ (3 * (s - t)) * w 1, w 2] i := by
    fin_cases i <;> simp [alternatingPathScaledWeight, n, w]
  have hAffA : d (d (ρ a)) = 0 := by
    apply end_divided_residue_affine f hf Dtime D d hd hzF hzM hDz m s t ht hst hLe hD a
      (-2 * a * w 0) (-x 1 * w 1) (extX 0)
    have he := hScale 0
    simp only [hScaled, alternatingPathRelativeForce, Matrix.cons_val_zero,
      Matrix.cons_val_one, ha, map_mul, map_pow] at he
    rw [← he]
    congr 1
    ring
  have hAffC : d (d (ρ c)) = 0 := by
    apply end_divided_residue_affine f hf Dtime D d hd hzF hzM hDz m s t ht hst hLe hD c
      (-2 * c * w 2) (x 1 * w 1) (extX 2)
    have he := hScale 2
    change f (x 1 * alternatingPathScaledWeight z s n u 1 -
      2 * x 2 * alternatingPathScaledWeight z s n u 2 + z ^ (3 * s) * extX 2) = _ at he
    rw [hScaled 1, hScaled 2] at he
    change f (x 1 * (z ^ (3 * (s - t)) * w 1) - 2 * x 2 * w 2 + z ^ (3 * s) * extX 2) = _ at he
    rw [hc, map_mul, map_pow] at he
    rw [← he]
    congr 1
    ring
  let β := ρ (u 0 : A)
  have hβ : β ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u 0).isUnit
  have hA : ρ (y 0) * ρ a = β ^ 2 := by simpa only [map_mul, map_pow] using congrArg ρ haSq
  have hC : ρ (y 2) * ρ c = β ^ 2 := by
    have he : ρ (y 2 * c) = ρ ((u 2 : A) ^ 2) := congrArg ρ hcSq
    change ρ (u 2 : A) = -β at hOpp
    rwa [map_mul, map_pow, hOpp, neg_sq] at he
  have haNe : ρ a ≠ 0 := (mul_ne_zero_iff.mp (hA.trans_ne (pow_ne_zero 2 hβ))).2
  obtain ⟨scale, hScaleNe, hScaleD, hSquare⟩ := alternating_path_ends_affine_square d
    (ρ (y 0)) (ρ (y 2)) (ρ a) (ρ c) hMove haNe hRate hShift hGap hAffA hAffC (hA.trans hC.symm)
  apply lt_of_le_of_ne hLe
  intro hEqual
  exact alternating_path_critical_middle_force_false_over_curve (B := B) d hDim (ρ (y 0)) (ρ (y 2))
    β (ρ b) scale hMove hRate hScaleNe hScaleD hShift hβ (hA.symm.trans hSquare) (hCritical hEqual.symm)

end

end SaariVerification
