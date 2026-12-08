import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Degree.Units

/-!
Degree-preserving prime specialization can prove characteristic-zero
coprimality. An integral primitive representative of any common
fraction-field factor divides both original polynomials.
-/
namespace SaariVerification

open Polynomial IsLocalization
open scoped nonZeroDivisors

variable {R K F : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Field F]

private theorem primPart_map_associated (p : R[X]) (hp : p ≠ 0) :
    Associated (p.primPart.map (algebraMap R K)) (p.map (algebraMap R K)) := by
  let m := algebraMap R K
  have hc₀ : m p.content ≠ 0 :=
    (map_ne_zero_iff m (IsFractionRing.injective R K)).mpr (content_eq_zero_iff.not.mpr hp)
  have hc : IsUnit (C (m p.content)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc₀)
  refine ⟨hc.unit, ?_⟩
  rw [hc.unit_spec, mul_comm]
  have he := congrArg (Polynomial.map m) p.eq_C_content_mul_primPart
  simpa only [Polynomial.map_mul, Polynomial.map_C] using he.symm

private theorem primitive_representative (g : K[X]) (hg : g ≠ 0) :
    ∃ d : R[X], d.IsPrimitive ∧ Associated (d.map (algebraMap R K)) g := by
  let m := algebraMap R K
  let p : R[X] := integerNormalization (nonZeroDivisors R) g
  have hp : p ≠ 0 := by
    change integerNormalization (nonZeroDivisors R) g ≠ 0
    exact IsFractionRing.integerNormalization_eq_zero_iff.not.mpr hg
  obtain ⟨c, hc⟩ := integerNormalization_map_to_map (nonZeroDivisors R) g
  change p.map m = (c : R) • g at hc
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hc
  have hc₀ : m (c : R) ≠ 0 :=
    (map_ne_zero_iff m (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero c.property)
  have hUnit : IsUnit (C (m (c : R))) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc₀)
  have hAssoc : Associated g (p.map m) := ⟨hUnit.unit, by rw [hUnit.unit_spec, mul_comm, hc]⟩
  exact ⟨p.primPart, isPrimitive_primPart p, (primPart_map_associated p hp).trans hAssoc.symm⟩

/-- Coprimality after specialization lifts to the fraction field when
the leading degree of the first polynomial is preserved. A common
factor must already divide that polynomial, so its degree is preserved. -/
theorem coprime_over_fractionField_of_specialization_left (φ : R →+* F) (p q : R[X])
    (hp : φ p.leadingCoeff ≠ 0)
    (h : IsCoprime (p.map φ) (q.map φ)) :
    IsCoprime (p.map (algebraMap R K)) (q.map (algebraMap R K)) := by
  let m := algebraMap R K
  have hp₀ : p ≠ 0 := by intro he; simp [he] at hp
  have hMap₀ : p.map m ≠ 0 :=
    (map_ne_zero_iff (Polynomial.mapRingHom m) (Polynomial.map_injective m
      (IsFractionRing.injective R K))).mpr hp₀
  apply isCoprime_of_dvd _ _ (fun he => hMap₀ he.1)
  intro g hg hn hp_g hq_g
  obtain ⟨d, hd, hAssoc⟩ := primitive_representative (R := R) g hn
  have hDvd {p : R[X]} (hp : p ≠ 0) (hg : g ∣ p.map m) : d ∣ p := by
    apply (hd.dvd_primPart_iff_dvd hp).mp
    apply (hd.dvd_iff_fraction_map_dvd_fraction_map K (isPrimitive_primPart p)).mpr
    exact hAssoc.dvd.trans (hg.trans (primPart_map_associated p hp).dvd')
  have hp_d := hDvd hp₀ hp_g
  have hq_d : d ∣ q := by
    by_cases hq₀ : q = 0
    · rw [hq₀]
      exact dvd_zero _
    · exact hDvd hq₀ hq_g
  have hUnit : IsUnit (d.map φ) := h.isUnit_of_dvd' ((Polynomial.mapRingHom φ).map_dvd hp_d)
    ((Polynomial.mapRingHom φ).map_dvd hq_d)
  obtain ⟨a, ha⟩ := hp_d
  have hdφ : φ d.leadingCoeff ≠ 0 := by
    intro hz
    apply hp
    rw [ha, leadingCoeff_mul, map_mul, hz, zero_mul]
  have hDeg : d.natDegree = 0 := by
    have he := natDegree_eq_zero_of_isUnit hUnit
    rw [natDegree_eq_of_degree_eq (degree_map_eq_of_leadingCoeff_ne_zero φ hdφ)] at he
    exact he
  have hnMap : d.map m ≠ 0 := by
    intro hz
    have hd_g := hAssoc.dvd
    rw [hz, zero_dvd_iff] at hd_g
    exact hn hd_g
  have hDegMap : (d.map m).natDegree = 0 := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective R K), hDeg]
  have hUnitMap : IsUnit (d.map m) := by
    have he := eq_C_of_natDegree_eq_zero hDegMap
    have hc : (d.map m).coeff 0 ≠ 0 := by
      intro hi
      exact hnMap (by rw [he, hi, C_0])
    rw [he]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  exact hg (hAssoc.isUnit hUnitMap)

/-- A degree-preserving modular coprimality test over the fraction field. -/
theorem coprime_over_fractionField_of_specialization (φ : R →+* F) (p q : R[X])
    (hp : φ p.leadingCoeff ≠ 0) (_hq : φ q.leadingCoeff ≠ 0)
    (h : IsCoprime (p.map φ) (q.map φ)) :
    IsCoprime (p.map (algebraMap R K)) (q.map (algebraMap R K)) :=
  coprime_over_fractionField_of_specialization_left φ p q hp h

end SaariVerification
