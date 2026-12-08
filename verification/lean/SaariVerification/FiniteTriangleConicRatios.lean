import SaariVerification.FiniteTriangleCoefficientRatios
import SaariVerification.FiniteTriangleProfileParameters
import SaariVerification.TriangleJetScalarPrefix

namespace SaariVerification.TriangleCoefficient

open LocalizedRatio

variable {R : Type*} [CommRing R]

/-- Center a column while retaining the denominators of its first two differences. -/
def centeredColumnRatios (a b : LocalizedRatio R) : Fin 3 → LocalizedRatio R :=
  let x := -(2 * a + b) / 3
  ![x, x + a, x + a + b]

/-- Rational profile data with the second leading reciprocal as parameter. -/
def profileRatios (independent : Bool) (r : LocalizedRatio R) :
    (Fin 3 → LocalizedRatio R) × (Fin 3 → LocalizedRatio R) × (Fin 3 → LocalizedRatio R) :=
  let z : Fin 3 → LocalizedRatio R := ![1, r, -1 - r]
  let w (i : Fin 3) := z i ^ 3
  let W (i : Fin 3) := w i * (w (i + 1) - w (i + 2))
  if independent then
    let v := W 1 / W 0
    (centeredColumnRatios 1 ((z 1)⁻¹ ^ 2 / v), centeredColumnRatios 1 v, z)
  else
    let v := centeredColumnRatios 1 (((z 2)⁻¹ ^ 2 - (z 1)⁻¹ ^ 2 - 1) / 2)
    (v, v, z)

theorem centeredColumnRatios_represents {K : Type*} [Field K] (f : R →+* K)
    (a b : LocalizedRatio R) (A B : K) (ha : Represents f a A) (hb : Represents f b B)
    (h3 : (3 : K) ≠ 0) (i : Fin 3) :
    Represents f (centeredColumnRatios a b i) (triangleColumnFromDifferences A B i) := by
  have h₂ : Represents f (2 : LocalizedRatio R) (2 : K) := by simpa only [Nat.cast_ofNat] using
    (Represents.numeral (f := f) 2)
  have h₃ : Represents f (3 : LocalizedRatio R) (3 : K) := by simpa only [Nat.cast_ofNat] using
    (Represents.numeral (f := f) 3)
  have h := (((h₂.mul ha).add hb).neg).div h₃ h3
  fin_cases i
  · exact h
  · exact h.add ha
  · exact (h.add ha).add hb

set_option maxHeartbeats 11200000 in
/-- All three normalized columns lift from their rational shape formulas. -/
theorem profileRatios_represents {K : Type*} [Field K] (f : R →+* K)
    (independent : Bool) (r : LocalizedRatio R) (r₀ : K) (hr : Represents f r r₀)
    (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) (hr₀ : r₀ ≠ 0) (hr₁ : -1 - r₀ ≠ 0)
    (hW : let z := triangleNormalizedReciprocals r₀
      let w (i : Fin 3) := z i ^ 3
      let W (i : Fin 3) := w i * (w (i + 1) - w (i + 2))
      independent = true → W 0 ≠ 0 ∧ W 1 ≠ 0) :
    let P := profileRatios independent r
    let X := if independent then (triangleIndependentColumns r₀).1 else triangleProportionalColumn r₀
    let Y := if independent then (triangleIndependentColumns r₀).2 else triangleProportionalColumn r₀
    (∀ i, Represents f (P.1 i) (X i)) ∧ (∀ i, Represents f (P.2.1 i) (Y i)) ∧
      ∀ i, Represents f (P.2.2 i) (triangleNormalizedReciprocals r₀ i) := by
  intro P X Y
  let z : Fin 3 → LocalizedRatio R := ![1, r, -1 - r]
  let Z := triangleNormalizedReciprocals r₀
  have hOne : Represents f (1 : LocalizedRatio R) (1 : K) := by simpa only [Nat.cast_one] using
    (Represents.numeral (f := f) 1)
  have hTwo : Represents f (2 : LocalizedRatio R) (2 : K) := by simpa only [Nat.cast_ofNat] using
    (Represents.numeral (f := f) 2)
  have hz (i : Fin 3) : Represents f (z i) (Z i) := by
    fin_cases i
    · exact hOne
    · exact hr
    · exact hOne.neg.sub hr
  have hR₀ : Z 1 ≠ 0 := hr₀
  have hR₁ : Z 2 ≠ 0 := hr₁
  cases independent with
  | false =>
    have v := ((((hz 2).inv hR₁).pow 2).sub (((hz 1).inv hR₀).pow 2)).sub hOne
    have hv := v.div hTwo h₂
    exact ⟨centeredColumnRatios_represents f _ _ _ _ hOne hv h₃,
      centeredColumnRatios_represents f _ _ _ _ hOne hv h₃, hz⟩
  | true =>
    let w (i : Fin 3) := z i ^ 3
    let w' (i : Fin 3) := Z i ^ 3
    let s (i : Fin 3) := w i * (w (i + 1) - w (i + 2))
    let s' (i : Fin 3) := w' i * (w' (i + 1) - w' (i + 2))
    have hS (i : Fin 3) : Represents f (s i) (s' i) :=
      ((hz i).pow 3).mul (((hz (i + 1)).pow 3).sub ((hz (i + 2)).pow 3))
    obtain ⟨hS₀, hS₁⟩ := hW rfl
    have hv := (hS 1).div (hS 0) hS₀
    have hV : s' 1 / s' 0 ≠ 0 := div_ne_zero hS₁ hS₀
    have hx := (((hz 1).inv hR₀).pow 2).div hv hV
    exact ⟨centeredColumnRatios_represents f _ _ _ _ hOne hx h₃,
      centeredColumnRatios_represents f _ _ _ _ hOne hv h₃, hz⟩

private def weightedForceRatios (w x : Fin 3 → LocalizedRatio R) : Fin 3 → LocalizedRatio R :=
  ![(x 1 - x 0) * w 0 + (x 2 - x 0) * w 2,
    (x 0 - x 1) * w 0 + (x 2 - x 1) * w 1,
    (x 1 - x 2) * w 1 + (x 0 - x 2) * w 2]

/-- All coefficient fractions in the conic recurrence, including the
constants used through the seventh jet order. -/
def conicRatios (x y z : Fin 3 → LocalizedRatio R) (q : LocalizedRatio R) :
    TriangleCoefficient → LocalizedRatio R :=
  let c := (x 2 - x 0) / (x 2 - x 1)
  let u := (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2)
  let v := (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2)
  let bs := (u ^ 2 - 1) / (x 2 - x 0)
  let a := x 2 + bs⁻¹
  let F := weightedForceRatios (fun i => z i ^ 3) y
  let det := (y 0 - y 2) * (F 1 - F 2) - (y 1 - y 2) * (F 0 - F 2)
  fun i => match i with
  | .half => ⟨1, 2⟩
  | .third => ⟨1, 3⟩
  | .quarter => ⟨1, 4⟩
  | .threeEighths => ⟨3, 8⟩
  | .plus d =>
      if (d : ℕ) = 0 ∨ (d : ℕ) = 2 then 0
      else ⟨4, ((d : ℕ) : R) * (((d : ℕ) : R) - 2)⟩
  | .minus d => if (d : ℕ) = 0 then 0 else ⟨4, (((d : ℕ) : R) + 2) * ((d : ℕ) : R)⟩
  | .x i => x i
  | .y i => y i
  | .inner i => z i
  | .exterior i => (![u⁻¹, v⁻¹, 1] : Fin 3 → LocalizedRatio R) i
  | .a => a
  | .bScale => bs
  | .aInv => a⁻¹
  | .bScaleInv => bs⁻¹
  | .pairingInv => det⁻¹

/-- Exact exterior parameters in a field, with the angle and scale
reserved for the two elimination variables. -/
def conicFieldData {K : Type*} [Field K] (x y z : Fin 3 → K) (q : K) :
    TriangleExteriorPolynomialData K :=
  let c := (x 2 - x 0) / (x 2 - x 1)
  let u := (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2)
  let v := (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2)
  let bs := (u ^ 2 - 1) / (x 2 - x 0)
  let a := x 2 + bs⁻¹
  { x := x, y := y, innerReciprocal := z, exteriorFactor := ![u⁻¹, v⁻¹, 1],
    a := a, bScale := bs, aInv := a⁻¹, bScaleInv := bs⁻¹,
    pairingInv := (TriangleJetSeed.secondPlusDeterminant y z)⁻¹ }

/-- Denominator conditions of the exterior conic and its second-order solve. -/
def ConicDenominatorsNonzero {K : Type*} [Field K] (x y z : Fin 3 → K) (q : K) : Prop :=
  let c := (x 2 - x 0) / (x 2 - x 1)
  let u := (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2)
  let v := (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2)
  let bs := (u ^ 2 - 1) / (x 2 - x 0)
  let a := x 2 + bs⁻¹
  x 2 - x 0 ≠ 0 ∧ x 2 - x 1 ≠ 0 ∧ 1 - c * q ^ 2 ≠ 0 ∧
    u ≠ 0 ∧ v ≠ 0 ∧ bs ≠ 0 ∧ a ≠ 0 ∧ TriangleJetSeed.secondPlusDeterminant y z ≠ 0

private theorem weightedForceRatios_represents {K : Type*} [Field K] (f : R →+* K)
    (w x : Fin 3 → LocalizedRatio R) (W X : Fin 3 → K)
    (hw : ∀ i, Represents f (w i) (W i)) (hx : ∀ i, Represents f (x i) (X i)) (i : Fin 3) :
    Represents f (weightedForceRatios w x i) (triangleWeightedForce W X i) := by
  fin_cases i
  · exact (((hx 1).sub (hx 0)).mul (hw 0)).add (((hx 2).sub (hx 0)).mul (hw 2))
  · exact (((hx 0).sub (hx 1)).mul (hw 0)).add (((hx 2).sub (hx 1)).mul (hw 1))
  · exact (((hx 1).sub (hx 2)).mul (hw 1)).add (((hx 0).sub (hx 2)).mul (hw 2))

private theorem ratio_numeral_divide_represents {K : Type*} [Field K]
    (f : R →+* K) (m n : ℕ) (hn : (n : K) ≠ 0) :
    Represents f (⟨(m : R), (n : R)⟩ : LocalizedRatio R) ((m : K) / (n : K)) := by
  constructor
  · simpa only [Good, map_natCast] using hn
  · simp only [evaluate, map_natCast]

set_option maxHeartbeats 16800000 in
/-- The lifted conic parameters specialize to the exact field parameters. -/
theorem conicRatios_specialize {K : Type*} [Field K] (f : R →+* K)
    (x y z : Fin 3 → LocalizedRatio R) (q : LocalizedRatio R)
    (X Y Z : Fin 3 → K) (Q : K)
    (hx : ∀ i, Represents f (x i) (X i)) (hy : ∀ i, Represents f (y i) (Y i)) (hz : ∀ i, Represents f (z i) (Z i))
    (hq : Represents f q Q) (hD : ConicDenominatorsNonzero X Y Z Q)
    (hSmall : ∀ a b : ℕ, a ≤ 9 → b ≤ 9 → a ≠ b → (a : K) ≠ (b : K)) :
    let V := conicRatios x y z q
    let v (i : TriangleCoefficient) := evaluate f (V i)
    (∀ i, Good f (V i)) ∧ exteriorData v = conicFieldData X Y Z Q ∧
      TriangleJetScalars.AgreeThrough 7 (scalars v) (TriangleJetScalars.ofField K) := by
  intro V val
  let c := (x 2 - x 0) / (x 2 - x 1)
  let C := (X 2 - X 0) / (X 2 - X 1)
  let u := (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2)
  let U := (2 * C * Q - C * Q ^ 2 - 1) / (1 - C * Q ^ 2)
  let v := (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2)
  let W := (1 + C * Q ^ 2 - 2 * Q) / (1 - C * Q ^ 2)
  let bs := (u ^ 2 - 1) / (x 2 - x 0)
  let BS := (U ^ 2 - 1) / (X 2 - X 0)
  let a := x 2 + bs⁻¹
  let A := X 2 + BS⁻¹
  let F := weightedForceRatios (fun i => z i ^ 3) y
  let FY := triangleWeightedForce (fun i => Z i ^ 3) Y
  let d := (y 0 - y 2) * (F 1 - F 2) - (y 1 - y 2) * (F 0 - F 2)
  let det := (Y 0 - Y 2) * (FY 1 - FY 2) - (Y 1 - Y 2) * (FY 0 - FY 2)
  obtain ⟨hX₀, hX₁, hDen, hU, hW, hBS, hA, hDet⟩ := hD
  have h₁ : Represents f (1 : LocalizedRatio R) (1 : K) := by simpa only [Nat.cast_one] using
    (Represents.numeral (f := f) 1)
  have h₂ : Represents f (2 : LocalizedRatio R) (2 : K) := by simpa only [Nat.cast_ofNat] using
    (Represents.numeral (f := f) 2)
  have hC : Represents f c C := ((hx 2).sub (hx 0)).div ((hx 2).sub (hx 1)) hX₁
  have hD : Represents f (1 - c * q ^ 2) (1 - C * Q ^ 2) := h₁.sub (hC.mul (hq.pow 2))
  have hu : Represents f u U := ((((h₂.mul hC).mul hq).sub (hC.mul (hq.pow 2))).sub h₁).div hD hDen
  have hv : Represents f v W := ((h₁.add (hC.mul (hq.pow 2))).sub (h₂.mul hq)).div hD hDen
  have hbs : Represents f bs BS := ((hu.pow 2).sub h₁).div ((hx 2).sub (hx 0)) hX₀
  have ha : Represents f a A := (hx 2).add (hbs.inv hBS)
  have hF (i : Fin 3) : Represents f (F i) (FY i) :=
    weightedForceRatios_represents f _ _ _ _ (fun i => (hz i).pow 3) hy i
  have hd : Represents f d det := (((hy 0).sub (hy 2)).mul ((hF 1).sub (hF 2))).sub
    (((hy 1).sub (hy 2)).mul ((hF 0).sub (hF 2)))
  have hN (n : ℕ) (hn : n ≤ 9) (hn₀ : n ≠ 0) : (n : K) ≠ 0 :=
    by simpa only [Nat.cast_zero] using hSmall n 0 hn (by decide) hn₀
  have hHalf := ratio_numeral_divide_represents f 1 2 (hN 2 (by decide) (by decide))
  have hThird := ratio_numeral_divide_represents f 1 3 (hN 3 (by decide) (by decide))
  have hQuarter := ratio_numeral_divide_represents f 1 4 (hN 4 (by decide) (by decide))
  have hEighth := ratio_numeral_divide_represents f 3 8 (hN 8 (by decide) (by decide))
  have hPlus (e : Fin 8) : Represents f (V (.plus e)) ((TriangleJetScalars.ofField K).plus e) := by
    change Represents f
      (if (e : ℕ) = 0 ∨ (e : ℕ) = 2 then 0 else
        ⟨4, ((e : ℕ) : R) * (((e : ℕ) : R) - 2)⟩) (4 / (((e : ℕ) : K) * (((e : ℕ) : K) - 2)))
    split_ifs with he
    · rcases he with he | he
      · rw [he, Nat.cast_zero, zero_mul, div_zero]
        simpa only [Nat.cast_zero] using (Represents.numeral (f := f) 0)
      · rw [he, Nat.cast_ofNat, sub_self, mul_zero, div_zero]
        simpa only [Nat.cast_zero] using (Represents.numeral (f := f) 0)
    · push_neg at he
      constructor
      · change f (((e : ℕ) : R) * (((e : ℕ) : R) - 2)) ≠ 0
        rw [map_mul, map_sub, map_natCast, map_ofNat]
        exact mul_ne_zero (hN e (by have h := e.isLt; omega) he.1)
          (sub_ne_zero.mpr (by simpa using hSmall e 2 (by have h := e.isLt; omega) (by decide) he.2))
      · simp only [evaluate, map_mul, map_sub, map_natCast, map_ofNat]
  have hMinus (e : Fin 8) : Represents f (V (.minus e)) ((TriangleJetScalars.ofField K).minus e) := by
    change Represents f
      (if (e : ℕ) = 0 then 0 else ⟨4, (((e : ℕ) : R) + 2) * ((e : ℕ) : R)⟩)
      (4 / ((((e : ℕ) : K) + 2) * ((e : ℕ) : K)))
    split_ifs with he
    · rw [he, Nat.cast_zero, mul_zero, div_zero]
      simpa only [Nat.cast_zero] using (Represents.numeral (f := f) 0)
    · constructor
      · change f ((((e : ℕ) : R) + 2) * ((e : ℕ) : R)) ≠ 0
        rw [map_mul, map_add, map_natCast, map_ofNat]
        have hEq : (((e : ℕ) + 2 : ℕ) : K) = ((e : ℕ) : K) + 2 := by simp
        rw [← hEq]
        exact mul_ne_zero (hN (e + 2) (by have h := e.isLt; omega) (by omega))
          (hN e (by have h := e.isLt; omega) he)
      · simp only [evaluate, map_mul, map_add, map_natCast, map_ofNat]
  have hExt (i : Fin 3) : Represents f (V (.exterior i)) ((![U⁻¹, W⁻¹, 1] : Fin 3 → K) i) := by
    fin_cases i
    · exact hu.inv hU
    · exact hv.inv hW
    · exact h₁
  have hGood (i : TriangleCoefficient) : Good f (V i) := by
    cases i with
    | half => exact hHalf.good
    | third => exact hThird.good
    | quarter => exact hQuarter.good
    | threeEighths => exact hEighth.good
    | plus e => exact (hPlus e).good
    | minus e => exact (hMinus e).good
    | x i => exact (hx i).good
    | y i => exact (hy i).good
    | inner i => exact (hz i).good
    | exterior i => exact (hExt i).good
    | a => exact ha.good
    | bScale => exact hbs.good
    | aInv => exact (ha.inv hA).good
    | bScaleInv => exact (hbs.inv hBS).good
    | pairingInv => exact (hd.inv hDet).good
  refine ⟨hGood, ?_, ?_⟩
  · have hX : (fun i => val (.x i)) = X := funext fun i => (hx i).value
    have hY : (fun i => val (.y i)) = Y := funext fun i => (hy i).value
    have hZ : (fun i => val (.inner i)) = Z := funext fun i => (hz i).value
    have hE : (fun i => val (.exterior i)) = (![U⁻¹, W⁻¹, 1] : Fin 3 → K) :=
      funext fun i => (hExt i).value
    have hA' : val .a = A := ha.value
    have hBS' : val .bScale = BS := hbs.value
    have hAi : val .aInv = A⁻¹ := (ha.inv hA).value
    have hBi : val .bScaleInv = BS⁻¹ := (hbs.inv hBS).value
    have hDi : val .pairingInv = (TriangleJetSeed.secondPlusDeterminant Y Z)⁻¹ :=
      (hd.inv hDet).value
    simp only [exteriorData, conicFieldData, hX, hY, hZ, hE, hA', hBS', hAi, hBi, hDi, C, U, W, BS, A]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.cast_one, Nat.cast_ofNat] using hHalf.value
    · simpa only [Nat.cast_one, Nat.cast_ofNat] using hThird.value
    · simpa only [Nat.cast_one, Nat.cast_ofNat] using hQuarter.value
    · simpa only [Nat.cast_ofNat] using hEighth.value
    · intro e _ he
      have hh : e < 8 := by omega
      simpa only [scalars, dif_pos hh] using (hPlus ⟨e, hh⟩).value
    · intro e _ he
      have hh : e < 8 := by omega
      simpa only [scalars, dif_pos hh] using (hMinus ⟨e, hh⟩).value

/-- A common nonvanishing denominator certifies all of the conic's
field denominator conditions. -/
theorem conicDenominatorsNonzero_of_good {K : Type*} [Field K] (f : R →+* K)
    (x y z : Fin 3 → LocalizedRatio R) (q : LocalizedRatio R)
    (X Y Z : Fin 3 → K) (Q : K)
    (hx : ∀ i, Represents f (x i) (X i)) (hy : ∀ i, Represents f (y i) (Y i))
    (hz : ∀ i, Represents f (z i) (Z i)) (hq : Represents f q Q)
    (h : ∀ i, Good f (conicRatios x y z q i)) :
    ConicDenominatorsNonzero X Y Z Q := by
  let c := (x 2 - x 0) / (x 2 - x 1)
  let C := (X 2 - X 0) / (X 2 - X 1)
  let den := 1 - c * q ^ 2
  let D := 1 - C * Q ^ 2
  let u := (2 * c * q - c * q ^ 2 - 1) / den
  let U := (2 * C * Q - C * Q ^ 2 - 1) / D
  let v := (1 + c * q ^ 2 - 2 * q) / den
  let V := (1 + C * Q ^ 2 - 2 * Q) / D
  let bs := (u ^ 2 - 1) / (x 2 - x 0)
  let B := (U ^ 2 - 1) / (X 2 - X 0)
  let a := x 2 + bs⁻¹
  let A := X 2 + B⁻¹
  let F := weightedForceRatios (fun i => z i ^ 3) y
  let FY := triangleWeightedForce (fun i => Z i ^ 3) Y
  let d := (y 0 - y 2) * (F 1 - F 2) - (y 1 - y 2) * (F 0 - F 2)
  let det := (Y 0 - Y 2) * (FY 1 - FY 2) - (Y 1 - Y 2) * (FY 0 - FY 2)
  have gu := (good_inv f u).mp (h (.exterior 0))
  have gv := (good_inv f v).mp (h (.exterior 1))
  have gb := (good_inv f bs).mp (h .bScaleInv)
  have ga := (good_inv f a).mp (h .aInv)
  have gd := (good_inv f d).mp (h .pairingInv)
  have gU := (good_div f (2 * c * q - c * q ^ 2 - 1) den).mp gu.1
  have gB := (good_div f (u ^ 2 - 1) (x 2 - x 0)).mp gb.1
  have gQ := (good_sub f (1 : LocalizedRatio R) (c * q ^ 2)).mp gU.2.1
  have gC := (good_mul f c (q ^ 2)).mp gQ.2
  have gCx := (good_div f (x 2 - x 0) (x 2 - x 1)).mp gC.1
  have h₁ : Represents f (1 : LocalizedRatio R) (1 : K) := by simpa only [Nat.cast_one] using
    (Represents.numeral (f := f) 1)
  have h₂ : Represents f (2 : LocalizedRatio R) (2 : K) := by simpa only [Nat.cast_ofNat] using
    (Represents.numeral (f := f) 2)
  have hX₀ := (hx 2).sub (hx 0)
  have hX₁ := (hx 2).sub (hx 1)
  have hX₀' : X 2 - X 0 ≠ 0 := hX₀.value.symm.trans_ne gB.2.2
  have hX₁' : X 2 - X 1 ≠ 0 := hX₁.value.symm.trans_ne gCx.2.2
  have hC : Represents f c C := hX₀.div hX₁ hX₁'
  have hD : Represents f den D := h₁.sub (hC.mul (hq.pow 2))
  have hD' : D ≠ 0 := hD.value.symm.trans_ne gU.2.2
  have hU : Represents f u U := ((((h₂.mul hC).mul hq).sub (hC.mul (hq.pow 2))).sub h₁).div hD hD'
  have hV : Represents f v V := ((h₁.add (hC.mul (hq.pow 2))).sub (h₂.mul hq)).div hD hD'
  have hBs : Represents f bs B := ((hU.pow 2).sub h₁).div hX₀ hX₀'
  have hB' : B ≠ 0 := hBs.value.symm.trans_ne gb.2
  have hA : Represents f a A := (hx 2).add (hBs.inv hB')
  have hF (i : Fin 3) : Represents f (F i) (FY i) :=
    weightedForceRatios_represents f _ _ _ _ (fun i => (hz i).pow 3) hy i
  have hd : Represents f d det := (((hy 0).sub (hy 2)).mul ((hF 1).sub (hF 2))).sub
    (((hy 1).sub (hy 2)).mul ((hF 0).sub (hF 2)))
  exact ⟨hX₀', hX₁', hD', hU.value.symm.trans_ne gu.2, hV.value.symm.trans_ne gv.2, hB',
    hA.value.symm.trans_ne ga.2, hd.value.symm.trans_ne gd.2⟩


end SaariVerification.TriangleCoefficient
