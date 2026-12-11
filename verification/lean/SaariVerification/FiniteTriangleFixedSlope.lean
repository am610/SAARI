import SaariVerification.FiniteTriangleLocalizedObstruction
import SaariVerification.FiniteTriangleProfilePolynomials
import SaariVerification.SplitProfileSpecialization

namespace SaariVerification.TriangleCoefficient

open Polynomial LocalizedRatio
open scoped BigOperators

/-- The conic coefficient family on the test slope two. -/
noncomputable def fixedSlopeRatios (independent : Bool) : TriangleCoefficient → LocalizedRatio ℤ[X] :=
  let p := profileRatios independent (ofRing (Polynomial.X : ℤ[X]))
  conicRatios p.1 p.2.1 p.2.2 2

theorem profilePolynomial_eval₂_ne_zero_of_split
    {F K ι : Type*} [Field F] [Field K] [Fintype ι]
    (mode : Bool) (red : ℤ →+* F) (f : ℤ →+* K) (hInj : Function.Injective f)
    (rs : ι → F) (hSplit : (triangleProfilePolynomial mode).map red = ∏ i, (X - C (rs i)))
    (D : ℤ[X]) (hDen : ∀ i, D.eval₂ red (rs i) ≠ 0)
    (r : K) (hr : (triangleProfilePolynomial mode).eval₂ f r = 0) :
    D.eval₂ f r ≠ 0 := by
  let A := Localization.Away (1 : ℤ[X])
  let p := algebraMap ℤ[X] A D
  have h₁ (i : ι) : (1 : ℤ[X]).eval₂ red (rs i) ≠ 0 := by simp
  have h₀ : (1 : ℤ[X]).eval₂ f r ≠ 0 := by simp
  have hDegree : 0 < (triangleProfilePolynomial mode).natDegree := by
    rw [triangleProfilePolynomial_natDegree]
    cases mode <;> decide
  have h := localized_ne_zero_at_root_of_split_reduction red f hInj
    (triangleProfilePolynomial mode) 1 (triangleProfilePolynomial_monic mode) hDegree
    rs hSplit h₁ A p (fun i => by
      simpa only [p, IsLocalization.Away.lift_eq, coe_eval₂RingHom] using hDen i) r hr h₀
  simpa only [p, IsLocalization.Away.lift_eq, coe_eval₂RingHom] using h

set_option maxRecDepth 5000 in
/-- The split residue certificates prove that the exact fixed-slope
obstruction is nonzero at every characteristic-zero root of the profile equation. -/
theorem fixedSlopeObstruction_ne_zero_of_split
    {F K ι : Type*} [Field F] [Field K] [Fintype ι]
    (mode : Bool) (red : ℤ →+* F) (f : ℤ →+* K) (hInj : Function.Injective f)
    (rs : ι → F) (hSplit : (triangleProfilePolynomial mode).map red = ∏ i, (X - C (rs i)))
    (hDen : ∀ i, (denominatorProduct (fixedSlopeRatios mode)).eval₂ red (rs i) ≠ 0)
    (hObs : ∀ i, (IsLocalization.Away.lift (denominatorProduct (fixedSlopeRatios mode))
      (g := eval₂RingHom red (rs i)) (isUnit_iff_ne_zero.mpr (hDen i)) :
      Localization.Away (denominatorProduct (fixedSlopeRatios mode)) →+* F)
        (localizedObstruction (fixedSlopeRatios mode)) ≠ 0)
    (r : K) (hr : (triangleProfilePolynomial mode).eval₂ f r = 0) :
    ∃ hR : (denominatorProduct (fixedSlopeRatios mode)).eval₂ f r ≠ 0,
      (IsLocalization.Away.lift (denominatorProduct (fixedSlopeRatios mode))
        (g := eval₂RingHom f r) (isUnit_iff_ne_zero.mpr hR) :
        Localization.Away (denominatorProduct (fixedSlopeRatios mode)) →+* K)
          (localizedObstruction (fixedSlopeRatios mode)) ≠ 0 := by
  have hR := profilePolynomial_eval₂_ne_zero_of_split mode red f hInj rs hSplit
    (denominatorProduct (fixedSlopeRatios mode)) hDen r hr
  have hDegree : 0 < (triangleProfilePolynomial mode).natDegree := by
    rw [triangleProfilePolynomial_natDegree]
    cases mode <;> decide
  exact ⟨hR, localized_ne_zero_at_root_of_split_reduction red f hInj
    (triangleProfilePolynomial mode) (denominatorProduct (fixedSlopeRatios mode))
    (triangleProfilePolynomial_monic mode) hDegree rs hSplit hDen _ _ hObs r hr hR⟩

/-- The small polynomial factors that must be nonzero in the normalized
profile columns, before introducing the conic slope. -/
noncomputable def profileBasicFactors (mode : Bool) : ℤ[X] :=
  let z := -1 - X
  let w₀ := X ^ 3 - z ^ 3
  let w₁ := X ^ 3 * (z ^ 3 - 1)
  X * z * if mode then w₀ * w₁ else 1

theorem eval₂_profileBasicFactors {K : Type*} [Field K] (f : ℤ →+* K) (mode : Bool) (r : K) :
    let z := -1 - r
    let w₀ := r ^ 3 - z ^ 3
    let w₁ := r ^ 3 * (z ^ 3 - 1)
    (profileBasicFactors mode).eval₂ f r = r * z * if mode then w₀ * w₁ else 1 := by
  cases mode <;> simp [profileBasicFactors, eval₂_mul, eval₂_sub, eval₂_neg, eval₂_pow, eval₂_X, eval₂_one]

theorem profileBasicFactors_ne_zero_of_root {K : Type*} [Field K] [CharZero K]
    (mode : Bool) (r : K) (hr : (triangleProfilePolynomial mode).eval₂ (Int.castRingHom K) r = 0) :
    (profileBasicFactors mode).eval₂ (Int.castRingHom K) r ≠ 0 := by
  cases mode
  · letI : Fact (Nat.Prime 29) := ⟨by decide⟩
    apply profilePolynomial_eval₂_ne_zero_of_split false (Int.castRingHom (ZMod 29))
      (Int.castRingHom K) Int.cast_injective proportionalProfileResidues proportionalProfilePolynomial_split _ _ r hr
    intro i
    rw [eval₂_profileBasicFactors]
    fin_cases i <;> decide +kernel
  · letI : Fact (Nat.Prime 389) := ⟨by norm_num⟩
    apply profilePolynomial_eval₂_ne_zero_of_split true (Int.castRingHom (ZMod 389))
      (Int.castRingHom K) Int.cast_injective independentProfileResidues independentProfilePolynomial_split _ _ r hr
    intro i
    rw [eval₂_profileBasicFactors]
    fin_cases i <;> decide +kernel

theorem profile_numerators_ne_zero_of_factor {K : Type*} [Field K] (f : ℤ →+* K)
    (mode : Bool) (r : K) (h : (profileBasicFactors mode).eval₂ f r ≠ 0) :
    r ≠ 0 ∧ -1 - r ≠ 0 ∧
      let z := triangleNormalizedReciprocals r
      let w (i : Fin 3) := z i ^ 3
      let W (i : Fin 3) := w i * (w (i + 1) - w (i + 2))
      mode = true → W 0 ≠ 0 ∧ W 1 ≠ 0 := by
  rw [eval₂_profileBasicFactors] at h
  refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul (left_ne_zero_of_mul h), ?_⟩
  intro z w W hm
  rw [hm, if_pos rfl] at h
  have he := right_ne_zero_of_mul h
  refine ⟨?_, ?_⟩
  · change (1 : K) ^ 3 * (r ^ 3 - (-1 - r) ^ 3) ≠ 0
    simpa only [one_pow, one_mul] using left_ne_zero_of_mul he
  · change r ^ 3 * ((-1 - r) ^ 3 - (1 : K) ^ 3) ≠ 0
    simpa only [one_pow] using right_ne_zero_of_mul he

theorem profile_numerators_ne_zero_of_root {K : Type*} [Field K] [CharZero K]
    (mode : Bool) (r : K) (hr : (triangleProfilePolynomial mode).eval₂ (Int.castRingHom K) r = 0) :
    r ≠ 0 ∧ -1 - r ≠ 0 ∧
      let z := triangleNormalizedReciprocals r
      let w (i : Fin 3) := z i ^ 3
      let W (i : Fin 3) := w i * (w (i + 1) - w (i + 2))
      mode = true → W 0 ≠ 0 ∧ W 1 ≠ 0 :=
  profile_numerators_ne_zero_of_factor (Int.castRingHom K) mode r (profileBasicFactors_ne_zero_of_root mode r hr)

end SaariVerification.TriangleCoefficient
