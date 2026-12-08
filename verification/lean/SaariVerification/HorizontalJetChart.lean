import SaariVerification.DerivationModuloPowers
import SaariVerification.LocalDifferentialCoefficientField
import SaariVerification.TruncatedHorizontalPowerSeries
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
A finite jet at a horizontal divisor admits a coefficient section
compatible with differentiation by a moving local parameter.
-/
namespace SaariVerification

open Polynomial

universe u

set_option maxHeartbeats 1700000 in
/-- The quotient at a horizontal place carries the normalized derivation
and has exactly the specified number of coefficients. -/
theorem horizontal_normalized_jet {k A : Type u}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hCompat : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (N : ℕ) (hN : 0 < N)
    (x : A) (hx : IsUnit (D x)) :
    let K := IsLocalRing.ResidueField A
    let I := Ideal.span {z ^ N}
    let Q := A ⧸ I
    let q := Ideal.Quotient.mkₐ k I
    let Z := q z
    let δ : Derivation k K K := (IsLocalRing.residue A (D x))⁻¹ • d
    ∃ (π : Q →ₐ[k] K) (E : Derivation k Q Q),
      Function.Surjective π ∧ (∀ a, π (q a) = IsLocalRing.residue A a) ∧
      RingHom.ker π.toRingHom = Ideal.span {Z} ∧ (∀ j : ℕ, Z ^ j = 0 ↔ N ≤ j) ∧
      E Z = 0 ∧ E (q x) = 1 ∧ (∀ a, π (E a) = δ (π a)) ∧
      ∀ a, q (D x) * E (q a) = q (D a) := by
  intro K I Q q Z δ
  let ρ : A →ₐ[k] K := { toRingHom := IsLocalRing.residue A, commutes' := fun _ => rfl }
  have hMax : IsLocalRing.maximalIdeal A = Ideal.span {z} := hz.maximalIdeal_eq
  have hzρ : ρ z = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    rw [hMax]
    exact Ideal.subset_span (Set.mem_singleton z)
  have hI (a : A) (ha : a ∈ I) : ρ a = 0 := by
    change a ∈ Ideal.span {z ^ N} at ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, map_pow, hzρ, zero_pow hN.ne', zero_mul]
  let π := Ideal.Quotient.liftₐ I ρ hI
  have hπ (a : A) : π (q a) = ρ a := rfl
  have hSurj : Function.Surjective π := by
    intro c
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal A) c
    exact ⟨q a, ha⟩
  have hKer : RingHom.ker π.toRingHom = Ideal.span {Z} := by
    ext b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I b
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change ρ a = 0 ↔ Z ∣ q a
    constructor
    · intro ha
      have hMem := (IsLocalRing.residue_eq_zero_iff a).mp ha
      rw [hMax, Ideal.mem_span_singleton] at hMem
      exact map_dvd q hMem
    · rintro ⟨c, hc⟩
      rw [← hπ a, hc, map_mul, show π Z = 0 from hzρ, zero_mul]
  let u := hx.unit
  have hu : (u : A) = D x := hx.unit_spec
  let E : Derivation k A A := (↑u⁻¹ : A) • D
  have hEx : E x = 1 := by
    change (↑u⁻¹ : A) * D x = 1
    rw [← hu, Units.inv_mul]
  have hEz : E z = 0 := by
    change (↑u⁻¹ : A) * D z = 0
    rw [hDz, mul_zero]
  have hEδ (a : A) : δ (ρ a) = ρ (E a) := by
    change (ρ (D x))⁻¹ * d (ρ a) = ρ ((↑u⁻¹ : A) * D a)
    rw [map_mul, map_units_inv, hu]
    exact congrArg ((ρ (D x))⁻¹ * ·) (hCompat a)
  have hPreserve (a : A) (ha : q a = 0) : q (E a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (derivation_preserves_horizontal_power E hEz N
      (Ideal.Quotient.eq_zero_iff_mem.mp ha))
  let Eq : Derivation k Q Q := Derivation.liftOfSurjective
    (Ideal.Quotient.mkₐ_surjective k I) (d := E) hPreserve
  have hEq (a : A) : Eq (q a) = q (E a) :=
    Derivation.liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective k I) (d := E) hPreserve a
  have hδEq (a : Q) : δ (π a) = π (Eq a) := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I a
    rw [hEq, hπ, hπ, hEδ]
  have hPower (j : ℕ) : Z ^ j = 0 ↔ N ≤ j := by
    rw [← map_pow]
    change Ideal.Quotient.mk I (z ^ j) = 0 ↔ N ≤ j
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change z ^ j ∈ Ideal.span {z ^ N} ↔ N ≤ j
    rw [Ideal.mem_span_singleton, pow_dvd_pow_iff hz.ne_zero hz.not_isUnit]
  refine ⟨π, Eq, hSurj, hπ, hKer, hPower, ?_, ?_, fun a => (hδEq a).symm, ?_⟩
  · rw [hEq, hEz, map_zero]
  · rw [hEq, hEx, map_one]
  · intro a
    rw [hEq, ← map_mul]
    change q (D x * ((↑u⁻¹ : A) * D a)) = q (D a)
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

set_option maxHeartbeats 2100000 in
/-- Reduce the horizontal local equations modulo a positive power of the
uniformizer. The quotient has a coefficient section, and differentiation
of the lifted coefficients retains the full local parameter velocity. -/
theorem horizontal_jet_coefficient_section {k A B : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hCompat : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (N : ℕ) (hN : 0 < N)
    (x : A) (hx : IsUnit (D x)) :
    let K := IsLocalRing.ResidueField A
    let I := Ideal.span {z ^ N}
    let Q := A ⧸ I
    let q := Ideal.Quotient.mkₐ k I
    let Z := q z
    let δ : Derivation k K K := (IsLocalRing.residue A (D x))⁻¹ • d
    ∃ (π : Q →ₐ[k] K) (s : K →ₐ[k] Q) (Dq : Derivation k Q Q),
      (∀ a, π (q a) = IsLocalRing.residue A a) ∧
      RingHom.ker π.toRingHom = Ideal.span {Z} ∧
      (∀ a, π (s a) = a) ∧ s (IsLocalRing.residue A x) = q x ∧
      (∀ a, Dq (q a) = q (D a)) ∧
      (∀ a, Dq (s a) = q (D x) * s (δ a)) := by
  intro K I Q q Z δ
  obtain ⟨π, Eq, hSurj, hπ, hKer, hPower, -, hEx, hCompat', hDq⟩ :=
    horizontal_normalized_jet D d hCompat hz hDz N hN x hx
  have hNil : IsNilpotent (RingHom.ker π.toRingHom) := by
    refine ⟨N, ?_⟩
    rw [hKer, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_bot.mpr ((hPower N).mpr le_rfl)
  have hδx : δ (IsLocalRing.residue A x) = 1 := by
    rw [← hπ x, ← hCompat', hEx, map_one]
  obtain ⟨f, -, hf⟩ := local_rational_parameter_lift x δ (hδx.symm ▸ one_ne_zero)
  have hF (p : k[X]) : q (f (algebraMap k[X] (RatFunc k) p)) = aeval (q x) p := by
    rw [hf, aeval_algHom_apply]
  obtain ⟨s, hs, hsx, hDs⟩ := exists_differential_coefficient_section_of_rational_lift (B := B)
    π hSurj hNil Eq δ (fun a => (hCompat' a).symm) hDim (q x) hEx (q.comp f) hF
  let Dq : Derivation k Q Q := q (D x) • Eq
  refine ⟨π, s, Dq, hπ, hKer, hs, ?_, hDq, ?_⟩
  · rw [← hπ x]
    exact hsx
  · intro a
    change q (D x) * Eq (s a) = q (D x) * s (δ a)
    rw [hDs]

open scoped PowerSeries
open PowerSeries

set_option maxHeartbeats 1700000 in
/-- Every horizontal local jet has a formal-series representative. The
kernel fixes the exact truncation degree and the derivation is the
coefficient derivation multiplied by the lifted parameter velocity. -/
theorem horizontal_jet_power_series_chart {k A B : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hCompat : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (N : ℕ) (hN : 0 < N)
    (x : A) (hx : IsUnit (D x)) :
    let K := IsLocalRing.ResidueField A
    let I := Ideal.span {z ^ N}
    let Q := A ⧸ I
    let q := Ideal.Quotient.mkₐ k I
    let δ : Derivation k K K := (IsLocalRing.residue A (D x))⁻¹ • d
    ∃ (π : Q →ₐ[k] K) (φ : K⟦X⟧ →ₐ[k] Q) (Dq : Derivation k Q Q),
      Function.Surjective φ ∧ φ PowerSeries.X = q z ∧ φ (PowerSeries.C K (IsLocalRing.residue A x)) = q x ∧
      (∀ a, π (q a) = IsLocalRing.residue A a) ∧ RingHom.ker π.toRingHom = Ideal.span {q z} ∧
      (∀ f, π (φ f) = constantCoeff K f) ∧
      (∀ f, φ f = 0 ↔ (PowerSeries.X : K⟦X⟧) ^ N ∣ f) ∧
      (∀ a, Dq (q a) = q (D a)) ∧
      ∀ f, Dq (φ f) = q (D x) * φ (powerSeriesCoefficientDerivation δ f) := by
  intro K I Q q δ
  obtain ⟨π, s, Dq, hπ, hKer, hs, hsx, hDq, hDs⟩ :=
    horizontal_jet_coefficient_section (B := B) D d hCompat hDim hz hDz N hN x hx
  have hPower (j : ℕ) : (q z) ^ j = 0 ↔ N ≤ j := by
    rw [← map_pow]
    change Ideal.Quotient.mk I (z ^ j) = 0 ↔ N ≤ j
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change z ^ j ∈ Ideal.span {z ^ N} ↔ N ≤ j
    rw [Ideal.mem_span_singleton, pow_dvd_pow_iff hz.ne_zero hz.not_isUnit]
  have hDqz : Dq (q z) = 0 := by rw [hDq, hDz, map_zero]
  obtain ⟨φ, hSurj, hφX, hC, hResidue, hZero, hDeriv⟩ :=
    horizontal_power_series_evaluation π s hs (q z) N hPower hKer Dq hDqz δ (q (D x)) hDs
  exact ⟨π, φ, Dq, hSurj, hφX, (hC _).trans hsx, hπ, hKer, hResidue, hZero, hDq, hDeriv⟩

end SaariVerification
