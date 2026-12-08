import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import SaariVerification.RectangleCertificateSpecialization

namespace SaariVerification

open Polynomial

private theorem isUnit_mk_iff_isCoprime {R : Type*} [CommRing R] (H a : R) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {H}) a) ↔ IsCoprime H a := by
  let I := Ideal.span {H}
  let e := Ideal.Quotient.mk I
  change IsUnit (e a) ↔ _
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hz : a * v - 1 ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change e (a * v - 1) = 0
      rw [map_sub, map_mul, map_one, hb, sub_self]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hz
    exact ⟨-w, v, by linear_combination -hw⟩
  · rintro ⟨u, v, huv⟩
    have hH : e H = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self H)
    have h := congrArg e huv
    rw [map_add, map_mul, map_mul, map_one, hH, mul_zero, zero_add, mul_comm] at h
    exact isUnit_iff_exists_inv.mpr ⟨e v, h⟩

/-- Reduction of an integer parameter polynomial into the modular
quotient by the selected parameter factor. -/
noncomputable def parameterFactorReduction (p : ℕ) (H : ℤ[X]) :
    ℤ[X] →+* (ZMod p)[X] ⧸ Ideal.span {H.map (Int.castRingHom (ZMod p))} :=
  (Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))

theorem parameterFactorReduction_isUnit_iff (p : ℕ) (H a : ℤ[X]) :
    IsUnit (parameterFactorReduction p H a) ↔
      IsCoprime (H.map (Int.castRingHom (ZMod p))) (a.map (Int.castRingHom (ZMod p))) :=
  isUnit_mk_iff_isCoprime _ _

/-- A localized obstruction that is invertible in the modular parameter
quotient is nonzero at every admissible complex root of the parameter
polynomial, provided the parameter leading coefficient survives. -/
theorem localized_nonzero_at_complex_root_of_modular_unit {p : ℕ} [Fact p.Prime]
    (D H : ℤ[X]) (hLead : (Int.castRingHom (ZMod p)) H.leadingCoeff ≠ 0)
    (hD : IsUnit (parameterFactorReduction p H D)) (w : Localization.Away D)
    (hw : IsUnit ((IsLocalization.Away.lift D (g := parameterFactorReduction p H) hD :
      Localization.Away D →+* _) w))
    (t : ℂ) (hRoot : H.eval₂ (Int.castRingHom ℂ) t = 0) (ht : D.eval₂ (Int.castRingHom ℂ) t ≠ 0) :
    (IsLocalization.Away.lift D (g := eval₂RingHom (Int.castRingHom ℂ) t) (isUnit_iff_ne_zero.mpr ht) :
      Localization.Away D →+* ℂ) w ≠ 0 := by
  let red := parameterFactorReduction p H
  let f : Localization.Away D →+* _ := IsLocalization.Away.lift D (g := red) hD
  let ev : Localization.Away D →+* ℂ :=
    IsLocalization.Away.lift D (g := eval₂RingHom (Int.castRingHom ℂ) t) (isUnit_iff_ne_zero.mpr ht)
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj D w
  have hMod : f w * red D ^ n = red a := by
    simpa only [f, map_mul, map_pow, IsLocalization.Away.lift_eq] using congrArg f ha
  have hUnit : IsUnit (red a) := hMod ▸ hw.mul (hD.pow n)
  have hCoprime := (parameterFactorReduction_isUnit_iff p H a).mp hUnit
  have hComplex : ev w * (D.eval₂ (Int.castRingHom ℂ) t) ^ n = a.eval₂ (Int.castRingHom ℂ) t := by
    simpa only [ev, map_mul, map_pow, IsLocalization.Away.lift_eq, coe_eval₂RingHom] using congrArg ev ha
  intro hZero
  rw [hZero, zero_mul] at hComplex
  exact no_common_complex_root_of_modular_coprime H a hLead hCoprime t hRoot hComplex.symm

/-- A modular unit can be checked separately modulo the factors of
the parameter polynomial. This permits smaller coefficient rings for
the same characteristic-zero obstruction. -/
theorem localized_nonzero_at_complex_root_of_modular_factor_units {p : ℕ} [Fact p.Prime]
    (D H : ℤ[X]) (hLead : (Int.castRingHom (ZMod p)) H.leadingCoeff ≠ 0)
    (hs : List ℤ[X]) (c : ZMod p) (hc : IsUnit c)
    (hProduct : H.map (Int.castRingHom (ZMod p)) = C c * (hs.map fun h => h.map (Int.castRingHom (ZMod p))).prod)
    (hD : ∀ h ∈ hs, IsUnit (parameterFactorReduction p h D)) (w : Localization.Away D)
    (hw : ∀ h (hh : h ∈ hs), IsUnit ((IsLocalization.Away.lift D (g := parameterFactorReduction p h)
      (hD h hh) : Localization.Away D →+* _) w))
    (t : ℂ) (hRoot : H.eval₂ (Int.castRingHom ℂ) t = 0) (ht : D.eval₂ (Int.castRingHom ℂ) t ≠ 0) :
    (IsLocalization.Away.lift D (g := eval₂RingHom (Int.castRingHom ℂ) t) (isUnit_iff_ne_zero.mpr ht) :
      Localization.Away D →+* ℂ) w ≠ 0 := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj D w
  let red := Int.castRingHom (ZMod p)
  have hFactor (h : ℤ[X]) (hh : h ∈ hs) : IsCoprime (h.map red) (a.map red) := by
    let f : Localization.Away D →+* _ := IsLocalization.Away.lift D (g := parameterFactorReduction p h) (hD h hh)
    have he : f w * parameterFactorReduction p h D ^ n = parameterFactorReduction p h a := by
      simpa only [f, map_mul, map_pow, IsLocalization.Away.lift_eq] using congrArg f ha
    exact (parameterFactorReduction_isUnit_iff p h a).mp (he ▸ (hw h hh).mul ((hD h hh).pow n))
  have hFactors (xs : List ℤ[X]) (hx : ∀ h ∈ xs, IsCoprime (h.map red) (a.map red)) :
      IsCoprime (xs.map fun h => h.map red).prod (a.map red) := by
    induction xs with
    | nil => exact ⟨1, 0, by simp⟩
    | cons h hs ih =>
      rw [List.map_cons, List.prod_cons]
      exact (hx h (List.mem_cons_self)).mul_left (ih (fun j hj => hx j (List.mem_cons_of_mem _ hj)))
  have hCoprime : IsCoprime (H.map red) (a.map red) := by
    rw [hProduct]
    exact (isCoprime_mul_unit_left_left (hc.map C) _ _).mpr (hFactors hs hFactor)
  have haNonzero := no_common_complex_root_of_modular_coprime H a hLead hCoprime t hRoot
  let ev : Localization.Away D →+* ℂ :=
    IsLocalization.Away.lift D (g := eval₂RingHom (Int.castRingHom ℂ) t) (isUnit_iff_ne_zero.mpr ht)
  have he : ev w * (D.eval₂ (Int.castRingHom ℂ) t) ^ n = a.eval₂ (Int.castRingHom ℂ) t := by
    simpa only [ev, map_mul, map_pow, IsLocalization.Away.lift_eq, coe_eval₂RingHom] using congrArg ev ha
  change ev w ≠ 0
  intro hz
  rw [hz, zero_mul] at he
  exact haNonzero he.symm

end SaariVerification
