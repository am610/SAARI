import SaariVerification.FiniteCurveConstantExtension
import SaariVerification.FiniteTrueTriangleAffinePlaceExclusion
import SaariVerification.FiniteTrueTriangleGroundSelection

namespace SaariVerification

open Polynomial
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin

universe u

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 11000000 in
/-- The divided true-edge triangle equations are incompatible with an affine
curve of residues and a varying large separation. The exterior zero and
the coefficient transport are constructed from the residue equations. -/
theorem finite_true_triangle_false_over_residue_curve {k A B : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0)
    (m s t : ℕ) (ht : 0 < t) (hst : t < s) (hTime : 3 * s + 2 * (s - t) < 2 * m)
    (c exteriorForce : Fin 4 → A) (center centerForce : Fin 2 → A)
    (b outsideLength : Fin 3 → Aˣ) (U α : k)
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
    (a v : IsLocalRing.ResidueField A) (ha : a ≠ 0) (hv : v ≠ 0)
    (hConstA : d a = 0) (hConstV : d v = 0)
    (x y : A)
    (hSquareX : (outsideLength 0 : A) ^ 2 = x * y)
    (hSquareY : (outsideLength 1 : A) ^ 2 =
      (x - z ^ (2 * (s - t)) * c 0) * (y - z ^ (2 * t) * c 2)) :
    let ρ := IsLocalRing.residue A
    d (ρ (c 1)) ≠ 0 →
    (∀ j, d (d (ρ ((Sum.elim c center) j))) = 0) →
    ρ (b 1 : A) = -ρ (b 0 : A) →
    ρ y = v →
    ρ (outsideLength 0 : A) ^ 2 = v * (a + ρ (c 1) / 3) →
    ρ (outsideLength 2 : A) ^ 2 = v * (a - 2 * ρ (c 1) / 3) →
    d (d (d (2 * ρ (b 0 : A) ^ 3 / ρ (b 2 : A)))) = 0 →
    False := by
  intro ρ hMove hAffine hOpp hy hPair hThird hIdentity
  let K := IsLocalRing.ResidueField A
  obtain ⟨E, hClosed, s₀, hs₀, j₀, dC, hj₀, hD, hJC, hConst⟩ :=
    exists_finite_curve_extension_with_closed_constants (B := B) d hDim
  let H := AlgebraicClosure K
  let C := derivationConstantSubfield E
  let J := IntermediateField.adjoin C s₀
  letI : IsAlgClosed C := hClosed
  letI : Algebra C J := Subalgebra.algebra J.toSubalgebra
  letI : Module J J := Semiring.toModule
  let cMap : k →+* C := (algebraMap k H).codRestrict C (fun a => E.map_algebraMap a)
  letI : Algebra k C := cMap.toAlgebra
  letI : CharZero C := Algebra.charZero_of_charZero k C
  letI : Algebra k J := ((algebraMap C J).comp (algebraMap k C)).toAlgebra
  letI : IsScalarTower k C J := IsScalarTower.of_algebraMap_eq' rfl
  let i : K →ₐ[k] J :=
    { toRingHom := j₀
      commutes' := fun a => by
        apply Subtype.ext
        change (j₀ (algebraMap k K a) : H) = algebraMap k H a
        rw [hj₀, ← IsScalarTower.algebraMap_apply k K H] }
  let B' := Algebra.adjoin C s₀
  letI : Algebra.FiniteType C B' :=
    (Subalgebra.fg_iff_finiteType B').mp (Subalgebra.fg_def.mpr ⟨s₀, hs₀, rfl⟩)
  let lead := fun w : A => i (ρ w)
  let h := lead (c 1)
  let r : Fin 4 → J :=
    ![lead (b 0 : A), lead (b 2 : A), lead (outsideLength 0 : A), lead (outsideLength 2 : A)]
  have hDi (w : K) : dC (i w) = i (d w) := hD w
  have hMove' : dC h ≠ 0 := by
    change dC (i (ρ (c 1))) ≠ 0
    rw [hDi]
    exact (map_ne_zero_iff i i.injective).mpr hMove
  have hAffine' (l : Fin 4 ⊕ Fin 2) : dC (dC (lead ((Sum.elim c center) l))) = 0 := by
    change dC (dC (i (ρ ((Sum.elim c center) l)))) = 0
    rw [hDi, hDi, hAffine, map_zero]
  obtain ⟨aC, haC⟩ := hConst a hConstA
  obtain ⟨vC, hvC⟩ := hConst v hConstV
  change algebraMap C J aC = i a at haC
  change algebraMap C J vC = i v at hvC
  have haC₀ : aC ≠ 0 := fun he => by
    rw [he, map_zero] at haC
    exact (map_ne_zero_iff i i.injective).mpr ha haC.symm
  have hvC₀ : vC ≠ 0 := fun he => by
    rw [he, map_zero] at hvC
    exact (map_ne_zero_iff i i.injective).mpr hv hvC.symm
  have hUnit (w : Aˣ) : lead (w : A) ≠ 0 := (map_ne_zero_iff i i.injective).mpr
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr w.isUnit)
  have hr (j : Fin 4) : r j ≠ 0 := by
    fin_cases j
    · exact hUnit (b 0)
    · exact hUnit (b 2)
    · exact hUnit (outsideLength 0)
    · exact hUnit (outsideLength 2)
  let l : A →ₐ[k] J := i.comp (IsScalarTower.toAlgHom k A K)
  have hZ : l z = 0 := by
    change i (ρ z) = 0
    have hzρ : ρ z = 0 := by
      apply Classical.byContradiction
      intro h
      exact hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)
    rw [hzρ, map_zero]
  have hBig : l (z ^ (2 * (s - t))) = 0 := by
    rw [map_pow, hZ, zero_pow (by omega : 2 * (s - t) ≠ 0)]
  have hInner : r 0 ^ 2 = h * lead (c 3) := by
    have e : l (b 1 : A) = -l (b 0 : A) := by
      change i (ρ (b 1 : A)) = -i (ρ (b 0 : A))
      rw [hOpp, map_neg]
    change l (b 0 : A) ^ 2 = l (c 1) * l (c 3)
    rw [← map_mul, ← hSquareH, map_pow, e, neg_sq]
  have hShort : r 1 ^ 2 = -(h * lead (c 2)) := by
    change l (b 2 : A) ^ 2 = -(l (c 1) * l (c 2))
    rw [← map_pow, hSquareR]
    simp only [map_mul, map_sub, hBig, zero_mul, sub_zero, zero_sub, mul_neg]
  have hPair' : r 2 ^ 2 = algebraMap C J vC * (algebraMap C J aC + h / 3) := by
    change i (ρ (outsideLength 0 : A)) ^ 2 = _
    rw [← map_pow, hPair, hvC, haC]
    simp only [h, lead, map_mul, map_add, map_div₀, map_ofNat]
  have hThird' : r 3 ^ 2 = algebraMap C J vC * (algebraMap C J aC - 2 * h / 3) := by
    change i (ρ (outsideLength 2 : A)) ^ 2 = _
    rw [← map_pow, hThird, hvC, haC]
    simp only [h, lead, map_mul, map_sub, map_div₀, map_ofNat]
  have hIdentity' : dC (dC (dC (2 * (r 0) ^ 3 / r 1))) = 0 := by
    have he := congrArg i hIdentity
    change dC (dC (dC (2 * i (ρ (b 0 : A)) ^ 3 / i (ρ (b 2 : A))))) = 0
    simpa only [← hDi, map_mul, map_pow, map_div₀, map_ofNat, map_zero] using he
  obtain ⟨dParameter, rate, hRate, hPlace⟩ :=
    finite_true_triangle_ground_exterior_place (B := B') dC hJC h (lead (c 2)) (lead (c 3))
      hMove' (hAffine' (.inl 1)) (hAffine' (.inl 2)) (hAffine' (.inl 3))
      (fun he => pow_ne_zero 2 (hr 1) (hShort.trans (by rw [he, mul_zero, neg_zero])))
      aC vC haC₀ hvC₀ r hr hInner hShort hPair' hThird' hIdentity'
  let evalu : C[X] →ₐ[C] J := aeval h
  letI : Algebra C[X] J := evalu.toRingHom.toAlgebra
  letI : IsScalarTower C C[X] J := IsScalarTower.of_algebraMap_eq fun p => by
    change algebraMap C J p = aeval h (algebraMap C C[X] p)
    rw [Polynomial.algebraMap_apply, aeval_C]
    rfl
  have hParam : algebraMap C[X] J X = lead (c 1) := aeval_X _
  let yUnit := (isUnit_iff_ne_zero.mpr hvC₀).unit
  have hy' : lead y = algebraMap C J (yUnit : C) := by
    change i (ρ y) = _
    rw [hy, IsUnit.unit_spec, hvC]
  exact finite_true_triangle_false_at_normalized_exterior_place D d hd hDim hz hDz m s t ht hst hTime
    c exteriorForce center centerForce b outsideLength U α hSquareP hSquareH hSquareR hSquareExterior
    hForce hCenterForce hPotential dC dParameter hJC i hDi rate hRate aC x y yUnit hSquareX hSquareY
    hMove hAffine hOpp hParam hy' hPlace

end SaariVerification
