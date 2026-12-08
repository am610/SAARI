import SaariVerification.RectangleZeroPCriticalObstruction
import SaariVerification.RectangleZeroPGenericElimination
import SaariVerification.LocalizedModularCoprimality

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

attribute [local irreducible] zeroPCriticalObstructionAt zeroPRatioEvenRemainderAt

variable {R S : Type*} [CommRing R] [CommRing S]

def ratioDiscriminant (a b c : R) : R := b ^ 2 - 4 * a * c

abbrev RatioExtension (a b c : R) := SquareExtension R (ratioDiscriminant a b c)

def criticalRatio (a b c inv : R) : RatioExtension a b c :=
  (SquareExtension.root - SquareExtension.C b) * SquareExtension.C inv

private def squareNorm {R : Type*} [CommRing R] {d : R} (w : SquareExtension R d) : R :=
  w.constant ^ 2 - d * w.linear ^ 2

private theorem squareNorm_map (f : R →+* S) {d : R} {d' : S} (hd : f d = d') (w : SquareExtension R d) :
    f (squareNorm w) = squareNorm (SquareExtension.map f hd w) := by
  cases w
  simp only [squareNorm, SquareExtension.map, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    map_sub, map_mul, map_pow, hd]

private theorem criticalRatio_map (f : R →+* S) (a b c inv : R)
    (hd : f (ratioDiscriminant a b c) = ratioDiscriminant (f a) (f b) (f c)) :
    SquareExtension.map f hd (criticalRatio a b c inv) = criticalRatio (f a) (f b) (f c) (f inv) := by
  simp only [criticalRatio, map_mul, map_sub, SquareExtension.map_root, SquareExtension.map_C]

noncomputable def criticalObstructionNorm (u a b c inv : R) : R :=
  let t : RatioExtension a b c := SquareExtension.C u
  let z : RatioExtension a b c := criticalRatio a b c inv
  let w : RatioExtension a b c := zeroPCriticalObstructionAt t z
  squareNorm (d := ratioDiscriminant a b c) w

theorem criticalObstructionNorm_map (f : R →+* S) (u a b c inv : R) :
    f (criticalObstructionNorm u a b c inv) = criticalObstructionNorm (f u) (f a) (f b) (f c) (f inv) := by
  have hd : f (ratioDiscriminant a b c) = ratioDiscriminant (f a) (f b) (f c) := by
    simp only [ratioDiscriminant, map_sub, map_mul, map_pow, map_ofNat]
  let e : RatioExtension a b c →+* RatioExtension (f a) (f b) (f c) := SquareExtension.map f hd
  let v : RatioExtension a b c := zeroPCriticalObstructionAt (SquareExtension.C u) (criticalRatio a b c inv)
  let v' : RatioExtension (f a) (f b) (f c) :=
    zeroPCriticalObstructionAt (SquareExtension.C (f u)) (criticalRatio (f a) (f b) (f c) (f inv))
  have hw : e v = zeroPCriticalObstructionAt (e (SquareExtension.C u)) (e (criticalRatio a b c inv)) :=
    zeroPCriticalObstructionAt_map e (SquareExtension.C u) (criticalRatio a b c inv)
  have h₁ : e (SquareExtension.C u) = SquareExtension.C (f u) := SquareExtension.map_C f hd u
  have h₂ : e (criticalRatio a b c inv) = criticalRatio (f a) (f b) (f c) (f inv) := criticalRatio_map f a b c inv hd
  have hv : zeroPCriticalObstructionAt (e (SquareExtension.C u)) (e (criticalRatio a b c inv)) = v' :=
    congrArg₂ (fun m n : RatioExtension (f a) (f b) (f c) => zeroPCriticalObstructionAt m n) h₁ h₂
  exact (squareNorm_map f hd v).trans (congrArg squareNorm (hw.trans hv))

theorem criticalObstructionNorm_zero (u a b c inv r x : R) (hi : (2 * a) * inv = 1)
    (hr : a * r ^ 2 + b * r + c = 0)
    (h₆ : zeroPRatioEvenRemainderAt u r x 6 = 0) (h₈ : zeroPRatioEvenRemainderAt u r x 8 = 0) :
    criticalObstructionNorm u a b c inv = 0 := by
  let y := 2 * a * r + b
  have hy : y ^ 2 = ratioDiscriminant a b c := by
    unfold y ratioDiscriminant
    linear_combination (4 * a) * hr
  let e := SquareExtension.lift (RingHom.id R) y (show y ^ 2 = RingHom.id R (ratioDiscriminant a b c) from hy)
  let w := zeroPCriticalObstructionAt (SquareExtension.C u) (criticalRatio a b c inv)
  have hrMap : e (criticalRatio a b c inv) = r := by
    simp only [e, criticalRatio, map_mul, map_sub, SquareExtension.lift_root, SquareExtension.lift_C, RingHom.id_apply]
    change (2 * a * r + b - b) * inv = r
    rw [add_sub_cancel_right, mul_right_comm, hi, one_mul]
  have hw : e w = 0 := by
    rw [show w = zeroPCriticalObstructionAt (SquareExtension.C u) (criticalRatio a b c inv) from rfl,
      zeroPCriticalObstructionAt_map, hrMap]
    simp only [e, SquareExtension.lift_C, RingHom.id_apply]
    exact zeroPCriticalObstructionAt_zero u r x h₆ h₈
  change w.constant ^ 2 - ratioDiscriminant a b c * w.linear ^ 2 = 0
  change w.constant + w.linear * y = 0 at hw
  linear_combination (w.constant - w.linear * y) * hw + w.linear ^ 2 * hy

noncomputable section

def zeroPCriticalParameter : ℤ[X] := polynomialOfCoefficients pZeroCriticalParameterCoefficients

def zeroPCriticalUnit : ℤ[X] := 2 * zeroPRatioFirst

abbrev ZeroPCriticalLocalization := Localization.Away zeroPCriticalUnit

private def zeroPCriticalInverse : ZeroPCriticalLocalization :=
  ↑((IsLocalization.Away.algebraMap_isUnit (S := ZeroPCriticalLocalization) zeroPCriticalUnit).unit⁻¹)

private theorem zeroPCriticalInverse_mul :
    algebraMap ℤ[X] ZeroPCriticalLocalization zeroPCriticalUnit * zeroPCriticalInverse = 1 := by
  let h := IsLocalization.Away.algebraMap_isUnit (S := ZeroPCriticalLocalization) zeroPCriticalUnit
  change algebraMap ℤ[X] ZeroPCriticalLocalization zeroPCriticalUnit * (↑(h.unit⁻¹) : ZeroPCriticalLocalization) = 1
  calc
    _ = (↑h.unit : ZeroPCriticalLocalization) * ↑(h.unit⁻¹) :=
      congrArg (fun z : ZeroPCriticalLocalization => z * ↑(h.unit⁻¹)) h.unit_spec.symm
    _ = 1 := Units.mul_inv h.unit

def zeroPCriticalLocalizedNorm : ZeroPCriticalLocalization :=
  let g := algebraMap ℤ[X] ZeroPCriticalLocalization
  criticalObstructionNorm (g X) (g zeroPRatioFirst) (g zeroPRatioMiddle) (g zeroPRatioLast) zeroPCriticalInverse

theorem zeroPCriticalLocalizedNorm_map {K : Type*} [CommRing K]
    (f : ℤ[X] →+* K) (hU : IsUnit (f zeroPCriticalUnit)) (v : K) (hv : f zeroPCriticalUnit * v = 1) :
    (IsLocalization.Away.lift zeroPCriticalUnit (g := f) hU : ZeroPCriticalLocalization →+* K)
      zeroPCriticalLocalizedNorm = criticalObstructionNorm (f X) (f zeroPRatioFirst) (f zeroPRatioMiddle)
        (f zeroPRatioLast) v := by
  let e : ZeroPCriticalLocalization →+* K := IsLocalization.Away.lift zeroPCriticalUnit (g := f) hU
  have hMap (p : ℤ[X]) : e (algebraMap ℤ[X] ZeroPCriticalLocalization p) = f p :=
    IsLocalization.Away.lift_eq _ _ _
  have hInv := congrArg e zeroPCriticalInverse_mul
  rw [map_mul, hMap, map_one] at hInv
  have he : e zeroPCriticalInverse = v := by
    calc
      e zeroPCriticalInverse = (f zeroPCriticalUnit * v) * e zeroPCriticalInverse := by rw [hv, one_mul]
      _ = (f zeroPCriticalUnit * e zeroPCriticalInverse) * v := by ring
      _ = v := by rw [hInv, one_mul]
  change e zeroPCriticalLocalizedNorm = _
  rw [zeroPCriticalLocalizedNorm, criticalObstructionNorm_map, hMap, hMap, hMap, hMap, he]

theorem zeroPCriticalParameter_leadingCoeff : zeroPCriticalParameter.leadingCoeff = 3 := by
  unfold zeroPCriticalParameter pZeroCriticalParameterCoefficients
  exact leadingCoeff_polynomialOfCoefficients_append _ (by decide : (3 : ℤ) ≠ 0)

private theorem zeroPCriticalUnit_eval (t : ℂ) :
    zeroPCriticalUnit.eval₂ (Int.castRingHom ℂ) t = 2 * zeroPRatioFirst.eval₂ (Int.castRingHom ℂ) t := by
  simp [zeroPCriticalUnit, eval₂_mul]

theorem zeroPCriticalUnit_physical_ne_zero (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    zeroPCriticalUnit.eval₂ (Int.castRingHom ℂ) (t : ℂ) ≠ 0 := by
  rw [zeroPCriticalUnit_eval]
  exact mul_ne_zero (by norm_num) (zeroPRatioFirst_physical_ne_zero t ht ht₁)

theorem zeroPCriticalLocalizedNorm_physical_zero
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ Q : ℂ) (hB : B ≠ 0)
    (hCritical : zeroPCriticalParameter.eval₂ (Int.castRingHom ℂ) (t : ℂ) = 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    (IsLocalization.Away.lift zeroPCriticalUnit (g := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ))
      (isUnit_iff_ne_zero.mpr (zeroPCriticalUnit_physical_ne_zero t ht ht₁)) : ZeroPCriticalLocalization →+* ℂ)
        zeroPCriticalLocalizedNorm = 0 := by
  let u := (t : ℂ)
  let e := eval₂RingHom (Int.castRingHom ℂ) u
  let r := C₀ / B
  let x := (e denominator * B) ^ 2
  have hUeval : e zeroPCriticalUnit = 2 * e zeroPRatioFirst := zeroPCriticalUnit_eval u
  have hUne : e zeroPCriticalUnit ≠ 0 := zeroPCriticalUnit_physical_ne_zero t ht ht₁
  have hr := zeroPRatioQuadratic_vanishes_at_critical t ht ht₁ B C₀ Q hB hCritical
    (fun n hn h₇ => hTests n hn (h₇.trans (by decide)))
  change zeroPRatioQuadratic.eval₂ e r = 0 at hr
  simp only [zeroPRatioQuadratic, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X] at hr
  have hTest (n : ℕ) (hn : 0 < n) (hn₁ : n ≤ 10) : zeroPRatioEvenRemainderAt u r x n = 0 := by
    rw [← zeroPRatioEvenRemainder_evaluate]
    exact zeroPRatioEvenRemainder_vanishes t ht ht₁ B C₀ Q hB hTests n hn hn₁
  change (IsLocalization.Away.lift zeroPCriticalUnit (g := e) (isUnit_iff_ne_zero.mpr hUne) :
    ZeroPCriticalLocalization →+* ℂ) zeroPCriticalLocalizedNorm = 0
  rw [zeroPCriticalLocalizedNorm_map e (isUnit_iff_ne_zero.mpr hUne) (e zeroPCriticalUnit)⁻¹
    (mul_inv_cancel₀ hUne), show e X = u from eval₂_X _ _]
  exact criticalObstructionNorm_zero u _ _ _ _ r x
    (by rw [← hUeval, mul_inv_cancel₀ hUne]) hr (hTest 6 (by decide) (by decide)) (hTest 8 (by decide) (by decide))

/-- An invertible replay in each modular factor rules out the last
zero mode at every physical root of the Cramer numerator. -/
theorem zeroP_critical_false_of_modular_factor_norms {p : ℕ} [Fact p.Prime] (hLead : (3 : ZMod p) ≠ 0)
    (hs : List ℤ[X]) (c : ZMod p) (hc : IsUnit c)
    (hProduct : zeroPCriticalParameter.map (Int.castRingHom (ZMod p)) =
      C c * (hs.map fun h => h.map (Int.castRingHom (ZMod p))).prod)
    (hU : ∀ h ∈ hs, IsUnit (parameterFactorReduction p h zeroPCriticalUnit))
    (hNorm : ∀ h (hh : h ∈ hs), IsUnit ((IsLocalization.Away.lift zeroPCriticalUnit
      (g := parameterFactorReduction p h) (hU h hh) : ZeroPCriticalLocalization →+* _) zeroPCriticalLocalizedNorm))
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ Q : ℂ) (hB : B ≠ 0)
    (hCritical : zeroPCriticalParameter.eval₂ (Int.castRingHom ℂ) (t : ℂ) = 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) : False := by
  have h := localized_nonzero_at_complex_root_of_modular_factor_units zeroPCriticalUnit zeroPCriticalParameter
    (by rw [zeroPCriticalParameter_leadingCoeff, map_ofNat]; exact hLead) hs c hc hProduct hU
    zeroPCriticalLocalizedNorm hNorm (t : ℂ) hCritical (zeroPCriticalUnit_physical_ne_zero t ht ht₁)
  exact h (zeroPCriticalLocalizedNorm_physical_zero t ht ht₁ B C₀ Q hB hCritical hTests)

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
