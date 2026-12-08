import SaariVerification.FiniteAlternatingPathEndResidues
import SaariVerification.DerivationModuloPowers

/-!
At the first divided end-square correction, the smaller middle force
drops out. The two end self forces have opposite signs and give a
multiple of the derivative of the reciprocal of their shared length.
-/

namespace SaariVerification

open scoped BigOperators
universe u

private theorem end_divided_acceleration_expansion {k A F : Type*}
    [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) {z : A} (hzF : f z ≠ 0) (hDz : D z = 0) (m s t : ℕ)
    (hst : t < s) (hOrder : 3 * s + 2 * t < 2 * m)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (a self middle ext : A)
    (hForce : f (z ^ (2 * s) * self + z ^ (3 * (s - t)) * middle + z ^ (3 * s) * ext) =
      f z ^ (3 * s) * Dtime (Dtime (f z ^ (2 * s) * f a))) :
    let U := 2 * m - 3 * s
    let L := 2 * m - (3 * s + 2 * t)
    D (D a) = z ^ U * self + z ^ (L + (s - t)) * middle + z ^ (U + s) * ext := by
  intro U L
  apply hf
  apply mul_left_cancel₀ (pow_ne_zero (5 * s) hzF)
  have he := horizontal_scaled_second_derivative f Dtime D hzF hDz m hD a (2 * s)
  have hPow : f z ^ (5 * s) = f z ^ (3 * s) * f z ^ (2 * s) := by rw [← pow_add]; congr 1; omega
  have hPair (x : A) (i j : ℕ) (hij : 2 * m + i = 5 * s + j) :
      f z ^ (2 * m) * (f z ^ i * f x) = f z ^ (5 * s) * (f z ^ j * f x) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hij]
  calc
    _ = f z ^ (2 * m) *
        f (z ^ (2 * s) * self + z ^ (3 * (s - t)) * middle + z ^ (3 * s) * ext) := by
      rw [hPow, mul_assoc, ← he, hForce]
      ring
    _ = _ := by
      simp only [map_add, map_mul, map_pow, mul_add]
      rw [hPair self (2 * s) U (by dsimp [U]; omega),
        hPair middle (3 * (s - t)) (L + (s - t)) (by dsimp [L]; omega),
        hPair ext (3 * s) (U + s) (by dsimp [U]; omega)]

private theorem path_horizontal_third_product {k A : Type*}
    [CommRing k] [CommRing A] [Algebra k A] (D : Derivation k A A)
    (z : A) (hz : D z = 0) (n : ℕ) (a b A₂ B₂ : A)
    (hA : D (D a) = z ^ n * A₂) (hB : D (D b) = z ^ n * B₂) :
    D (D (D (a * b))) =
      z ^ n * (D A₂ * b + 3 * A₂ * D b + 3 * D a * B₂ + a * D B₂) := by
  rw [derivation_three_apply_mul, hA, hB]
  simp only [derivation_mul_horizontal_pow D hz]
  ring

private theorem path_third_product_residue {k F : Type*}
    [CommRing k] [CommRing F] [Algebra k F] (D : Derivation k F F)
    (a b factor : F) :
    D (a * factor) * b + 3 * (a * factor) * D b + 3 * D a * (b * factor) + a * D (b * factor) =
      2 * D factor * (a * b) + 4 * factor * D (a * b) := by
  simp only [D.leibniz, smul_eq_mul]
  ring

private theorem path_end_correction_force {k F : Type*}
    [Field k] [Field F] [Algebra k F] (D : Derivation k F F)
    (β w : F) (hβ : β ≠ 0) (hw : D w = 0) :
    let left := -2 * w * β⁻¹ ^ 3
    let right := 2 * w * β⁻¹ ^ 3
    2 * D left * β ^ 2 + 4 * left * D (β ^ 2) -
      (2 * D right * β ^ 2 + 4 * right * D (β ^ 2)) = 8 * w * D β⁻¹ := by
  intro left right
  have hTwo : D (2 : F) = 0 := D.map_natCast 2
  dsimp only [left, right]
  simp only [D.leibniz, D.leibniz_pow, D.leibniz_inv, smul_eq_mul, map_neg, hTwo, hw, neg_zero,
    mul_zero, zero_mul, add_zero, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hβ]
  ring

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 14500000 in
/-- On a horizontal moving Newtonian path, two maximal end lengths
and a strictly smaller middle length are impossible on a residue curve. -/
theorem finite_alternating_path_end_maximum_false {k A B F : Type u}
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
    (haSq : y 0 * a = (u 0 : A) ^ 2) (hbSq : x 1 * b = (u 1 : A) ^ 2)
    (hcSq : y 2 * c = (u 2 : A) ^ 2) :
    let n : Fin 3 → ℕ := ![s, t, s]
    let r (i : Fin 3) := z ^ n i * (u i : A)
    (∑ i, (f (r i))⁻¹) ∈ f.toRingHom.range →
    (∀ i, Dtime (Dtime (f (x i))) = alternatingPathRelativeForce (f ∘ x)
      (fun i => (f (r i))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = alternatingPathRelativeForce (f ∘ y)
      (fun i => (f (r i))⁻¹ ^ 3) i + f (extY i)) →
    let ρ := IsLocalRing.residue A
    d (ρ (y 0)) ≠ 0 → d (d (ρ (y 0))) = 0 → d (ρ (x 1)) = 0 →
    ρ (y 2) - ρ (y 0) ≠ 0 → d (ρ (y 2) - ρ (y 0)) = 0 →
    False := by
  intro n r hPotential hForceX hForceY ρ hMove hRate hMiddleConst hGap hShift
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  let p := ρ (y 0)
  let q := ρ (y 2)
  let β := ρ (u 0 : A)
  let γ := ρ (u 1 : A)
  have hβ : β ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u 0).isUnit
  have hγ : γ ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u 1).isUnit
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hZero (i : ℕ) (hi : i ≠ 0) (v : A) : ρ (z ^ i * v) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow hi, zero_mul]
  have hStrict : 3 * s + 2 * t < 2 * m :=
    finite_alternating_path_end_maximum_strict_time (k := k) (A := A) (B := B) (F := F) f hf Dtime D d hDim hd
    hz hDz m s t ht hst hD u x y extX extY a b c ha hb hc haSq hcSq hPotential hForceX hForceY
    hMove hRate hGap hShift
  obtain ⟨_, _, hOpp, corr, hCorr, hCorrRes⟩ :=
    finite_alternating_path_end_maximum_order f hf Dtime D d hd hz hDz m s t ht hst hD
      u y extY b hb hPotential hForceY hMove hShift
  let U := 2 * m - 3 * s
  let L := 2 * m - (3 * s + 2 * t)
  let gap := s - t
  let i := min U gap
  have hiU : i ≤ U := min_le_left _ _
  have hiGap : i ≤ gap := min_le_right _ _
  have hMax (e : Fin 3) : n e ≤ s := by
    fin_cases e
    · exact le_rfl
    · exact hst.le
    · exact le_rfl
  let w (e : Fin 3) : A := (↑(u e)⁻¹ : A) ^ 3
  let v := alternatingPathScaledWeight z s n u
  let force (values ext : Fin 3 → A) (e : Fin 3) :=
    alternatingPathRelativeForce values v e + z ^ (3 * s) * ext e
  have hScaleX := alternating_path_scaled_relative_accelerations f Dtime hzF s n u hMax x extX hForceX
  have hScaleY := alternating_path_scaled_relative_accelerations f Dtime hzF s n u hMax y extY hForceY
  have hV₀ : v 0 = w 0 := by change z ^ (3 * (s - s)) * w 0 = _; simp
  have hV₁ : v 1 = z ^ (3 * gap) * w 1 := rfl
  have hV₂ : v 2 = w 2 := by change z ^ (3 * (s - s)) * w 2 = _; simp
  have hP := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
    (y 0) (force y extY 0) 0 (3 * s) U (by dsimp [U]; omega)
    (by simpa only [pow_zero, one_mul] using hScaleY 0)
  have hQ := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
    (y 2) (force y extY 2) 0 (3 * s) U (by dsimp [U]; omega)
    (by simpa only [pow_zero, one_mul] using hScaleY 2)
  have hB := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
    b (force y extY 1) (2 * t) (3 * s) L (by dsimp [L]; omega) (by
      have he := hScaleY 1
      rw [hb, map_mul, map_pow] at he
      exact he)
  have hA := end_divided_acceleration_expansion f hf Dtime D hzF hDz m s t hst hStrict hD a
    (-2 * a * w 0) (-x 1 * w 1) (extX 0) (by
      have he := hScaleX 0
      change f (-2 * x 0 * v 0 - x 1 * v 1 + z ^ (3 * s) * extX 0) = _ at he
      rw [hV₀, hV₁, ha, map_mul, map_pow] at he
      rw [← he]
      congr 1
      ring)
  have hC := end_divided_acceleration_expansion f hf Dtime D hzF hDz m s t hst hStrict hD c
    (-2 * c * w 2) (x 1 * w 1) (extX 2) (by
      have he := hScaleX 2
      change f (x 1 * v 1 - 2 * x 2 * v 2 + z ^ (3 * s) * extX 2) = _ at he
      rw [hV₁, hV₂, hc, map_mul, map_pow] at he
      rw [← he]
      congr 1
      ring)
  dsimp only at hA hC
  change D (D a) = z ^ U * (-2 * a * w 0) + z ^ (L + gap) * (-x 1 * w 1) +
    z ^ (U + s) * extX 0 at hA
  change D (D c) = z ^ U * (-2 * c * w 2) + z ^ (L + gap) * (x 1 * w 1) +
    z ^ (U + s) * extX 2 at hC
  have hDelay : 0 < L := by dsimp [L]; omega
  have hAffA : d (d (ρ a)) = 0 := by
    rw [hd, hd, hA, map_add, map_add, hZero U (by dsimp [U]; omega), hZero (L + gap) (by omega),
      hZero (U + s) (by omega), add_zero, add_zero]
  have hAffC : d (d (ρ c)) = 0 := by
    rw [hd, hd, hC, map_add, map_add, hZero U (by dsimp [U]; omega), hZero (L + gap) (by omega),
      hZero (U + s) (by omega), add_zero, add_zero]
  have hAffB : d (d (ρ b)) = 0 := by rw [hd, hd, hB, hZero L hDelay.ne']
  have hMiddle : d (d (γ ^ 2)) = 0 := by
    have he : ρ (x 1 * b) = ρ ((u 1 : A) ^ 2) := congrArg ρ hbSq
    rw [map_mul, map_pow] at he
    change ρ (x 1) * ρ b = γ ^ 2 at he
    have hProduct (u : K) : d (ρ (x 1) * u) = ρ (x 1) * d u := by
      rw [d.leibniz, hMiddleConst, smul_zero, add_zero, smul_eq_mul]
    rw [← he, hProduct, hProduct, hAffB, mul_zero]
  have hASquare : p * ρ a = β ^ 2 := by simpa only [map_mul, map_pow] using congrArg ρ haSq
  have hCSquare : q * ρ c = β ^ 2 := by
    have he : ρ (y 2 * c) = ρ ((u 2 : A) ^ 2) := congrArg ρ hcSq
    change ρ (u 2 : A) = -β at hOpp
    rwa [map_mul, map_pow, hOpp, neg_sq] at he
  have haNe : ρ a ≠ 0 := (mul_ne_zero_iff.mp (hASquare.trans_ne (pow_ne_zero 2 hβ))).2
  obtain ⟨scale, hScaleNe, hScaleD, hCommon⟩ := alternating_path_ends_affine_square d p q
    (ρ a) (ρ c) hMove haNe hRate hShift hGap hAffA hAffC (hASquare.trans hCSquare.symm)
  have hSq := hASquare.symm.trans hCommon
  let weight := ρ (z ^ (U - i))
  have hWeight : d weight = 0 := by
    dsimp only [weight]
    rw [hd, D.leibniz_pow, hDz, smul_zero, nsmul_zero, map_zero]
  let left := -2 * weight * β⁻¹ ^ 3
  let right := 2 * weight * β⁻¹ ^ 3
  have hw₀ : ρ (w 0) = β⁻¹ ^ 3 := by simp only [w, map_pow, map_units_inv, β]
  have hw₂ : ρ (w 2) = -(β⁻¹ ^ 3) := by
    simp only [w, map_pow, map_units_inv]
    change ρ (u 2 : A) = -β at hOpp
    rw [hOpp, inv_neg]
    ring
  have hv₁ : ρ (v 1) = 0 := by rw [hV₁, hZero _ (by dsimp [gap]; omega)]
  have hResP : ρ (force y extY 0) = -2 * p * β⁻¹ ^ 3 := by
    change ρ (-2 * y 0 * v 0 - y 1 * v 1 + z ^ (3 * s) * extY 0) = _
    simp only [hV₀, map_add, map_sub, map_mul, map_neg, map_ofNat, hw₀, hv₁, mul_zero, sub_zero,
      hZero _ (by omega : 3 * s ≠ 0), add_zero, p]
  have hResQ : ρ (force y extY 2) = 2 * q * β⁻¹ ^ 3 := by
    change ρ (y 1 * v 1 - 2 * y 2 * v 2 + z ^ (3 * s) * extY 2) = _
    simp only [hV₂, map_add, map_sub, map_mul, map_ofNat, hw₂, hv₁, mul_zero, zero_sub,
      hZero _ (by omega : 3 * s ≠ 0), add_zero, q]
    ring
  have hPow (n : ℕ) (hn : i ≤ n) : z ^ n = z ^ i * z ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  let endCoeff (self mid ext : A) :=
    z ^ (U - i) * self + z ^ (L + gap - i) * mid + z ^ (U + s - i) * ext
  have hFactor (a self mid ext : A)
      (he : D (D a) = z ^ U * self + z ^ (L + gap) * mid + z ^ (U + s) * ext) :
      D (D a) = z ^ i * endCoeff self mid ext := by
    rw [he, hPow U hiU, hPow (L + gap) (by omega), hPow (U + s) (by omega)]
    dsimp only [endCoeff]
    ring
  have hCoeff (self mid ext : A) : ρ (endCoeff self mid ext) = weight * ρ self := by
    simp only [endCoeff, map_add, hZero (L + gap - i) (by omega),
      hZero (U + s - i) (by omega), add_zero, map_mul, weight]
  let leftPos := z ^ (U - i) * force y extY 0
  let rightPos := z ^ (U - i) * force y extY 2
  let leftDiv := endCoeff (-2 * a * w 0) (-x 1 * w 1) (extX 0)
  let rightDiv := endCoeff (-2 * c * w 2) (x 1 * w 1) (extX 2)
  have hLeftPos : D (D (y 0)) = z ^ i * leftPos := by rw [hP, hPow U hiU, mul_assoc]
  have hRightPos : D (D (y 2)) = z ^ i * rightPos := by rw [hQ, hPow U hiU, mul_assoc]
  have hLeftDiv : D (D a) = z ^ i * leftDiv := hFactor _ _ _ _ hA
  have hRightDiv : D (D c) = z ^ i * rightDiv := hFactor _ _ _ _ hC
  have hResLeftPos : ρ leftPos = p * left := by
    rw [show leftPos = z ^ (U - i) * force y extY 0 from rfl, map_mul, hResP]
    change weight * (-2 * p * β⁻¹ ^ 3) = _
    dsimp only [left]
    ring
  have hResRightPos : ρ rightPos = q * right := by
    rw [show rightPos = z ^ (U - i) * force y extY 2 from rfl, map_mul, hResQ]
    change weight * (2 * q * β⁻¹ ^ 3) = _
    dsimp only [right]
    ring
  have hResLeftDiv : ρ leftDiv = ρ a * left := by
    dsimp only [leftDiv, left]
    rw [hCoeff]
    simp only [map_mul, map_neg, map_ofNat, hw₀]
    ring
  have hResRightDiv : ρ rightDiv = ρ c * right := by
    dsimp only [rightDiv, right]
    rw [hCoeff]
    simp only [map_mul, map_neg, map_ofNat, hw₂]
    ring
  have hReduce (a : A) : ρ (D a) = d (ρ a) := (hd a).symm
  let product (a b A₂ B₂ : A) := D A₂ * b + 3 * A₂ * D b + 3 * D a * B₂ + a * D B₂
  have hProduct (a b A₂ B₂ : A) (factor : K)
      (hA₂ : ρ A₂ = ρ a * factor) (hB₂ : ρ B₂ = ρ b * factor) :
      ρ (product a b A₂ B₂) = 2 * d factor * (ρ a * ρ b) + 4 * factor * d (ρ a * ρ b) := by
    simp only [product, map_add, map_mul, map_ofNat, hReduce, hA₂, hB₂]
    exact path_third_product_residue d (ρ a) (ρ b) factor
  have hDiff : y 0 * a - y 2 * c = z ^ i * (z ^ (gap - i) * (corr : A)) := by
    rw [haSq, hcSq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hiGap]
    exact hCorr
  have hDeriv := congrArg (fun u : A => D (D (D u))) hDiff
  simp only [map_sub, derivation_mul_horizontal_pow D hDz] at hDeriv
  rw [path_horizontal_third_product D z hDz i (y 0) a leftPos leftDiv hLeftPos hLeftDiv,
    path_horizontal_third_product D z hDz i (y 2) c rightPos rightDiv hRightPos hRightDiv, ← mul_sub] at hDeriv
  have hCancel := mul_left_cancel₀ (pow_ne_zero i hz.ne_zero) hDeriv
  have hResidue := congrArg ρ hCancel
  change ρ (product (y 0) a leftPos leftDiv - product (y 2) c rightPos rightDiv) =
    ρ (z ^ (gap - i) * D (D (D (corr : A)))) at hResidue
  have hLift : D (D (D (z ^ (gap - i) * (corr : A)))) = z ^ (gap - i) * D (D (D (corr : A))) := by
    simp only [derivation_mul_horizontal_pow D hDz]
  rw [← hLift, map_sub, hProduct _ _ _ _ left hResLeftPos hResLeftDiv,
    hProduct _ _ _ _ right hResRightPos hResRightDiv, hReduce, hReduce, hReduce] at hResidue
  change 2 * d left * (p * ρ a) + 4 * left * d (p * ρ a) -
    (2 * d right * (q * ρ c) + 4 * right * d (q * ρ c)) = _ at hResidue
  rw [hASquare, hCSquare] at hResidue
  have hIdentity : d (d (d (ρ (z ^ (gap - i) * (corr : A))))) = 8 * weight * d β⁻¹ :=
    hResidue.symm.trans (path_end_correction_force d β weight hβ hWeight)
  have hGapLe : gap ≤ U := by
    apply le_of_not_gt
    intro hLt
    have hi : i = U := min_eq_left hLt.le
    have hWeightOne : weight = 1 := by simp [weight, hi]
    rw [hZero _ (by omega), map_zero, map_zero, map_zero, hWeightOne, mul_one] at hIdentity
    have hRateSum : d (p + q) = 2 * d p := by
      have he : d (q - p) = 0 := hShift
      rw [map_sub] at he
      rw [map_add, sub_eq_zero.mp he, two_mul]
    have hSum : p + q ≠ 0 := by
      intro he
      rw [he, map_zero] at hRateSum
      exact (mul_ne_zero (by norm_num) hMove) hRateSum.symm
    have he := alternating_path_middle_force_eq_reciprocal_derivative d p q β scale
      hβ hScaleD hShift hSq
    have hInv : d β⁻¹ = 0 := (mul_eq_zero.mp hIdentity.symm).resolve_left (by norm_num)
    rw [hInv, mul_zero] at he
    exact (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hScaleNe hMove))
      (mul_ne_zero hSum (pow_ne_zero 3 (inv_ne_zero hβ)))) he.symm
  have hi : i = gap := min_eq_right hGapLe
  rw [show gap - i = 0 by omega, pow_zero, one_mul, hCorrRes] at hIdentity
  exact alternating_path_end_correction_false_over_curve (B := B) d hDim p q β γ scale (8 * weight)
    hMove hRate hScaleNe hScaleD hShift hβ hγ hSq hMiddle
    (by
      have hEight : d (8 : K) = 0 := d.map_natCast 8
      rw [d.leibniz, hEight, hWeight, smul_zero, smul_zero, add_zero]) hIdentity

end SaariVerification
