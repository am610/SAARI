import SaariVerification.LogLaurentDerivation
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic

/-!
In a Laurent field with rational logarithm coefficients, the Euler
operator preserves nonzero leading exponents. This gives an exact
pole order for the physical-time derivative and a compatible embedding
of the Laurent ring where coefficient integration is possible.
-/
namespace SaariVerification

open Polynomial
open scoped nonZeroDivisors

noncomputable section

/-- A rational function killed by differentiation plus a nonzero constant
multiple of the identity is zero. -/
theorem rationalEuler_eq_zero {k : Type*} [Field k] {a : k} (ha : a ≠ 0) {q : RatFunc k}
    (h : algebraMap k (RatFunc k) a * q +
      fractionDerivation (F := RatFunc k) (Polynomial.derivative' (R := k)) q = 0) : q = 0 := by
  let f := algebraMap k[X] (RatFunc k)
  let D := fractionDerivation (F := RatFunc k) (Polynomial.derivative' (R := k))
  have hδ (p : k[X]) : D (f p) = f p.derivative :=
    fractionDerivation_algebraMap (F := RatFunc k) Polynomial.derivative' p
  have ha' : algebraMap k (RatFunc k) a = f (C a) :=
    IsScalarTower.algebraMap_apply k k[X] (RatFunc k) a
  change algebraMap k (RatFunc k) a * q + D q = 0 at h
  rw [ha'] at h
  by_contra hq
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors k[X]) q
  let r : k[X] := s
  change q * f r = f p at hs
  have hr : r ≠ 0 := nonZeroDivisors.ne_zero s.property
  have hf : Function.Injective f := IsFractionRing.injective k[X] (RatFunc k)
  have hp : p ≠ 0 := by
    intro hp
    rw [hp, map_zero] at hs
    exact mul_ne_zero hq ((map_ne_zero_iff f hf).mpr hr) hs
  have hDer := congrArg D hs
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, hδ, hδ] at hDer
  have hPoly : C a * (p * r) = p * r.derivative - p.derivative * r := by
    apply hf
    simp only [map_mul, map_sub]
    linear_combination -(f r) * hDer + (f r)^2 * h + (f r.derivative - f (C a) * f r) * hs
  have hFirst : (p * r.derivative).degree < (p * r).degree := by
    simp only [degree_mul]
    exact WithBot.add_lt_add_left (degree_ne_bot.mpr hp) (degree_derivative_lt hr)
  have hSecond : (p.derivative * r).degree < (p * r).degree := by
    simp only [degree_mul]
    exact WithBot.add_lt_add_right (degree_ne_bot.mpr hr) (degree_derivative_lt hp)
  have hContr := (degree_sub_le (p * r.derivative) (p.derivative * r)).trans_lt
    (max_lt hFirst hSecond)
  rw [← hPoly, degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ha)] at hContr
  exact (lt_irrefl _ hContr)


open scoped LaurentSeries

/-- A Laurent series with rational functions of a formal logarithm as
coefficients retains every nonzero leading exponent under the Euler
derivation. -/
theorem rationalLogLaurentEuler_order {k : Type*} [Field k] [CharZero k]
    (f : (RatFunc k)⸨X⸩) (hOrder : f.order ≠ 0) :
    (laurentEulerWithCoefficients
      (fractionDerivation (F := RatFunc k) (Polynomial.derivative' (R := k))) f).order = f.order := by
  let δ := fractionDerivation (F := RatFunc k) (Polynomial.derivative' (R := k))
  let g := laurentEulerWithCoefficients δ f
  have hf : f ≠ 0 := fun h => hOrder (h ▸ HahnSeries.order_zero)
  have hLead : g.coeff f.order ≠ 0 := by
    rw [laurentEulerWithCoefficients_coeff]
    intro h
    apply HahnSeries.coeff_order_ne_zero hf
    apply rationalEuler_eq_zero (Int.cast_ne_zero.mpr hOrder)
    simpa only [map_intCast, δ] using h
  have hNonzero : g ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hLead
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hLead)
  by_contra! hBelow
  apply HahnSeries.coeff_order_ne_zero hNonzero
  rw [laurentEulerWithCoefficients_coeff, HahnSeries.coeff_eq_zero_of_lt_order hBelow, mul_zero,
    map_zero, add_zero]

/-- After multiplying the Laurent Euler derivation by a nonzero factor,
every negative order changes by the order of that factor. -/
theorem scaled_rationalLogLaurentEuler_pole_order {k : Type*} [Field k] [CharZero k]
    (g f : (RatFunc k)⸨X⸩) (hg : g ≠ 0) (hf : f.order < 0) :
    (g * laurentEulerWithCoefficients
      (fractionDerivation (F := RatFunc k) (Polynomial.derivative' (R := k))) f).order =
      g.order + f.order := by
  have hF := rationalLogLaurentEuler_order f (ne_of_lt hf)
  have h₀ : laurentEulerWithCoefficients
      (fractionDerivation (F := RatFunc k) (Polynomial.derivative' (R := k))) f ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at hF
    exact (ne_of_lt hf) hF.symm
  rw [HahnSeries.order_mul hg h₀, hF]


open scoped PowerSeries in
private theorem powerSeriesUnit_laurent_order {K : Type*} [Field K] (u : K⟦X⟧ˣ) :
    (((u : K⟦X⟧) : K⸨X⸩)).order = 0 := by
  let f : K⸨X⸩ := (u : K⟦X⟧)
  have hCoeff : f.coeff 0 ≠ 0 := by
    change f.coeff (0 : ℕ) ≠ 0
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit).ne_zero
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hCoeff)
  by_contra! hNeg
  apply HahnSeries.coeff_order_ne_zero (HahnSeries.ne_zero_of_coeff_ne_zero hCoeff)
  change (HahnSeries.ofPowerSeries ℤ K (u : K⟦X⟧)).coeff f.order = 0
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_range]
  rintro ⟨i, hi⟩
  exact (not_le_of_gt hNeg) (hi ▸ Int.natCast_nonneg i)

open scoped PowerSeries in
/-- A physical-time factor of pole order `m + 1` gives precisely the
unit-factor derivative rule needed by the transverse recurrence. -/
theorem scaled_rationalLogLaurentEuler_pole_step {k : Type*} [Field k] [CharZero k]
    (g : (RatFunc k)⸨X⸩) (m : ℕ) (hg : g.order = -((m + 1 : ℕ) : ℤ))
    (j : ℤ) (hj : j < 0) (u : ((RatFunc k)⟦X⟧)ˣ) :
    let A := (RatFunc k)⟦X⟧
    let F := (RatFunc k)⸨X⸩
    let t := algebraMap A F (PowerSeries.X : A)
    let D := laurentEulerWithCoefficients
      (fractionDerivation (F := RatFunc k) (Polynomial.derivative' (R := k)))
    ∃ v : Aˣ, g * D (t ^ j * algebraMap A F (u : A)) =
      t ^ (j - (m + 1 : ℕ)) * algebraMap A F (v : A) := by
  intro A F t D
  have hT : t = (HahnSeries.single 1 1 : F) := PowerSeries.coe_X
  have hTj (n : ℤ) : t ^ n = (HahnSeries.single n 1 : F) := by
    rw [hT]
    exact (RatFunc.single_zpow n).symm
  let f := t ^ j * algebraMap A F (u : A)
  have hu : (HahnSeries.ofPowerSeries ℤ (RatFunc k) (u : A) : F) ≠ 0 :=
    (u.map (algebraMap A F).toMonoidHom).ne_zero
  have hOrder : f.order = j := by
    change (t ^ j * HahnSeries.ofPowerSeries ℤ (RatFunc k) (u : A)).order = _
    rw [hTj, HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hu, HahnSeries.order_single one_ne_zero]
    change j + (((u : A) : F)).order = j
    rw [powerSeriesUnit_laurent_order, add_zero]
  have hg₀ : g ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at hg
    omega
  let a := g * D f
  have hAOrder : a.order = j - (m + 1 : ℕ) := by
    have h := scaled_rationalLogLaurentEuler_pole_order g f hg₀ (hOrder ▸ hj)
    change a.order = _ at h
    rw [h, hg, hOrder]
    omega
  have ha : a ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at hAOrder
    omega
  have hUnit : IsUnit a.powerSeriesPart := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact HahnSeries.coeff_order_ne_zero ha
  refine ⟨hUnit.unit, ?_⟩
  change a = t ^ (j - ↑(m + 1)) * ((hUnit.unit : A) : F)
  rw [hUnit.unit_spec, hTj, ← hAOrder]
  exact (LaurentSeries.single_order_mul_powerSeriesPart a).symm


/-- Integration with formal logarithms is still possible after multiplying
the Euler derivation by a Laurent unit. -/
theorem scaled_logLaurentEuler_surjective {k : Type*} [Field k] [CharZero k]
    (g : (Polynomial k)⸨X⸩ˣ) : Function.Surjective
      (fun f => (g : (Polynomial k)⸨X⸩) *
        laurentEulerWithCoefficients (Polynomial.derivative' (R := k)) f) := by
  intro f
  obtain ⟨h, hh⟩ := logLaurentEuler_surjective ((↑g⁻¹ : (Polynomial k)⸨X⸩) * f)
  refine ⟨h, ?_⟩
  change (g : (Polynomial k)⸨X⸩) *
    laurentEulerWithCoefficients (Polynomial.derivative' (R := k)) h = f
  rw [hh, ← mul_assoc, Units.mul_inv, one_mul]


/-- Passing from polynomial to rational logarithm coefficients commutes
with the Laurent Euler derivation. -/
theorem logLaurentEuler_map_rational {k : Type*} [Field k]
    (f : (Polynomial k)⸨X⸩) :
    (laurentEulerWithCoefficients (Polynomial.derivative' (R := k)) f).map
        (algebraMap k[X] (RatFunc k)) =
      laurentEulerWithCoefficients
        (fractionDerivation (F := RatFunc k) (Polynomial.derivative' (R := k)))
        (f.map (algebraMap k[X] (RatFunc k))) := by
  apply HahnSeries.ext
  funext n
  change (algebraMap k[X] (RatFunc k))
    ((laurentEulerWithCoefficients (Polynomial.derivative' (R := k)) f).coeff n) = _
  rw [laurentEulerWithCoefficients_coeff, laurentEulerWithCoefficients_coeff,
    HahnSeries.map_coeff, map_add, map_mul, map_intCast,
    fractionDerivation_algebraMap (F := RatFunc k)]

end
end SaariVerification
