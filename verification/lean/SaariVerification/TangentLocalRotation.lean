import SaariVerification.LogarithmicDerivation
import SaariVerification.TangentResidueDerivation
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic

/-!
Localizing a polynomial ring at the kernel of coefficient reduction
adjoins an invertible rotation variable while keeping the original
uniformizer in the maximal ideal.
-/
namespace SaariVerification

open Polynomial

noncomputable section

variable {k A : Type*} [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A]

/-- The prime of polynomials whose coefficients all vanish in the
    residue field. -/
def polynomialResidueIdeal (A : Type*) [CommRing A] [IsLocalRing A] : Ideal A[X] :=
  RingHom.ker (Polynomial.mapRingHom (IsLocalRing.residue A))

instance polynomialResidueIdeal_isPrime : (polynomialResidueIdeal A).IsPrime :=
  RingHom.ker_isPrime _

private theorem polynomialResidueIdeal_eq_span {z : A}
    (hz : IsLocalRing.maximalIdeal A = Ideal.span {z}) :
    polynomialResidueIdeal A = Ideal.span {C z} := by
  ext p
  change p.map (IsLocalRing.residue A) = 0 ↔ p ∈ Ideal.span {C z}
  rw [Polynomial.ext_iff, Ideal.mem_span_singleton, Polynomial.C_dvd_iff_dvd_coeff]
  simp only [coeff_map, coeff_zero, IsLocalRing.residue_eq_zero_iff, hz, Ideal.mem_span_singleton]

/-- A generator of the original maximal ideal still generates the
    maximal ideal after adjoining the invertible rotation variable. -/
theorem local_polynomial_maximalIdeal_eq_span {z : A}
    (hz : IsLocalRing.maximalIdeal A = Ideal.span {z}) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    IsLocalRing.maximalIdeal B = Ideal.span {algebraMap A[X] B (C z)} := by
  let I := polynomialResidueIdeal A
  let B := Localization.AtPrime I
  have h := Localization.AtPrime.map_eq_maximalIdeal (I := I)
  let m := algebraMap A[X] B
  change IsLocalRing.maximalIdeal B = Ideal.span {m (C z)}
  calc
    _ = Ideal.map m I := h.symm
    _ = Ideal.map m (Ideal.span {C z}) :=
      congrArg (Ideal.map m) (polynomialResidueIdeal_eq_span hz)
    _ = _ := by rw [Ideal.map_span, Set.image_singleton]

/-- The local rotation extension is a discrete valuation ring with the
    original parameter as a uniformizer. -/
theorem local_polynomial_discreteValuationRing [IsDomain A] [IsDiscreteValuationRing A]
    {z : A} (hz : Irreducible z) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    IsDiscreteValuationRing B ∧ Irreducible (algebraMap A[X] B (C z)) := by
  let I := polynomialResidueIdeal A
  let B := Localization.AtPrime I
  letI : IsNoetherianRing B := IsLocalization.isNoetherianRing I.primeCompl B inferInstance
  have hSpan : IsLocalRing.maximalIdeal B = Ideal.span {algebraMap A[X] B (C z)} :=
    local_polynomial_maximalIdeal_eq_span hz.maximalIdeal_eq
  have hInjective : Function.Injective (algebraMap A[X] B) :=
    IsLocalization.injective B I.primeCompl_le_nonZeroDivisors
  have hNonzero : algebraMap A[X] B (C z) ≠ 0 :=
    (map_ne_zero_iff _ hInjective).mpr (C_ne_zero.mpr hz.ne_zero)
  have hMax : IsLocalRing.maximalIdeal B ≠ ⊥ := by
    intro hBot
    exact hNonzero (Ideal.span_singleton_eq_bot.mp (hSpan.symm.trans hBot))
  have hField : ¬IsField B := IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr hMax
  have hPrincipal : (IsLocalRing.maximalIdeal B).IsPrincipal :=
    ⟨algebraMap A[X] B (C z), hSpan⟩
  exact ⟨((IsDiscreteValuationRing.TFAE (R := B) hField).out 4 0).mp hPrincipal,
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hNonzero hSpan⟩

/-- Coefficient reduction gives the condition for a polynomial to be
    invertible in the localization at `polynomialResidueIdeal A`. -/
theorem local_polynomial_isUnit_iff (p : A[X]) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    IsUnit (algebraMap A[X] B p) ↔ p.map (IsLocalRing.residue A) ≠ 0 := by
  let I := polynomialResidueIdeal A
  let B := Localization.AtPrime I
  have hComap : Ideal.comap (algebraMap A[X] B) (IsLocalRing.maximalIdeal B) = I :=
    Localization.AtPrime.comap_maximalIdeal
  change IsUnit (algebraMap A[X] B p) ↔ _
  rw [← IsLocalRing.not_mem_maximalIdeal, ← Ideal.mem_comap, hComap]
  rfl

/-- The local polynomial embedding preserves the vanishing of
    coefficient residues. -/
theorem local_polynomial_residue_C_eq_zero (a : A) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    IsLocalRing.residue B (algebraMap A[X] B (C a)) = 0 ↔
      IsLocalRing.residue A a = 0 := by
  let B := Localization.AtPrime (polynomialResidueIdeal A)
  have hu : IsUnit (algebraMap A[X] B (C a)) ↔
      (C a).map (IsLocalRing.residue A) ≠ 0 := local_polynomial_isUnit_iff (C a)
  have h : IsLocalRing.residue B (algebraMap A[X] B (C a)) ≠ 0 ↔
      IsLocalRing.residue A a ≠ 0 := by
    rw [IsLocalRing.residue_ne_zero_iff_isUnit, hu, map_C, C_ne_zero]
  simpa only [not_not] using not_congr h

/-- The logarithmic polynomial derivation preserves the prime of
    coefficient reduction when the base derivation is tangent. -/
theorem logarithmic_derivation_preserves_residue_prime (D : Derivation k A A) (c : A)
    (hStable : ∀ {a}, a ∈ IsLocalRing.maximalIdeal A → D a ∈ IsLocalRing.maximalIdeal A)
    (p : A[X]) (hp : p ∈ polynomialResidueIdeal A) :
    logarithmicPolynomialDerivation D c p ∈ polynomialResidueIdeal A := by
  obtain ⟨d, hd⟩ := exists_residue_derivation D hStable
  change p.map (IsLocalRing.residue A) = 0 at hp
  change (logarithmicPolynomialDerivation D c p).map (IsLocalRing.residue A) = 0
  rw [← map_logarithmicPolynomialDerivation (IsLocalRing.residue A) D d hd, hp, map_zero]

/-- The local polynomial extension admits a unit satisfying the
    logarithmic equation, with its derivation extending the original
    derivation on all coefficient-ring elements. -/
theorem exists_local_logarithmic_rotation (D : Derivation k A A) (c : A) :
    let I := polynomialResidueIdeal A
    let B := Localization.AtPrime I
    ∃ (E : Derivation k B B) (u : Bˣ),
      (∀ a : A, E (algebraMap A[X] B (C a)) = algebraMap A[X] B (C (D a))) ∧
      E (u : B) = algebraMap A[X] B (C c) * (u : B) := by
  let I := polynomialResidueIdeal A
  let B := Localization.AtPrime I
  have hUnit : IsUnit (algebraMap A[X] B X) := by
    apply (local_polynomial_isUnit_iff (X : A[X])).mpr
    rw [map_X]
    exact X_ne_zero
  let Q := logarithmicPolynomialDerivation D c
  let E : Derivation k B B := localizationDerivation I.primeCompl Q
  refine ⟨E, hUnit.unit, ?_, ?_⟩
  · intro a
    change localizationDerivation (F := B) I.primeCompl Q (algebraMap A[X] B (C a)) = _
    rw [localizationDerivation_algebraMap, logarithmicPolynomialDerivation_C]
  · change E (hUnit.unit : B) = _
    rw [hUnit.unit_spec]
    change localizationDerivation (F := B) I.primeCompl Q (algebraMap A[X] B X) = _
    rw [localizationDerivation_algebraMap, logarithmicPolynomialDerivation_X, map_mul]

/-- A tangent derivation admits a horizontal uniformizer in the local
    polynomial extension, obtained by multiplying the old one by a unit. -/
theorem exists_local_horizontal_uniformizer (D : Derivation k A A) {z : A}
    (hz : IsLocalRing.maximalIdeal A = Ideal.span {z}) (c : A) (hD : D z = z * c) :
    let I := polynomialResidueIdeal A
    let B := Localization.AtPrime I
    let j := (algebraMap A[X] B).comp Polynomial.C
    ∃ (E : Derivation k B B) (u : Bˣ),
      IsLocalRing.maximalIdeal B = Ideal.span {j z * (u : B)} ∧
      E (j z * (u : B)) = 0 ∧ ∀ a, E (j a) = j (D a) := by
  let I := polynomialResidueIdeal A
  let B := Localization.AtPrime I
  let j := (algebraMap A[X] B).comp Polynomial.C
  obtain ⟨E, u, hBase, hU⟩ := exists_local_logarithmic_rotation D (-c)
  have hC (a : A) : E (j a) = j (D a) := hBase a
  have hU' : E (u : B) = -(j c) * (u : B) := by
    change E (u : B) = j (-c) * (u : B) at hU
    simpa only [map_neg] using hU
  refine ⟨E, u, ?_, ?_, hC⟩
  · change IsLocalRing.maximalIdeal B = Ideal.span {j z * (u : B)}
    rw [Ideal.span_singleton_mul_right_unit u.isUnit]
    exact local_polynomial_maximalIdeal_eq_span hz
  · change E (j z * (u : B)) = 0
    rw [E.leibniz, smul_eq_mul, smul_eq_mul, hC, hD, map_mul, hU']
    ring

/-- The localized polynomial ring embeds in the rational function
    field over any field containing the original coefficient ring. -/
theorem exists_local_polynomial_embedding {F : Type*} [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    ∃ g : B →ₐ[k] RatFunc F, Function.Injective g ∧
      ∀ p : A[X], g (algebraMap A[X] B p) = algebraMap F[X] (RatFunc F) (p.map f) := by
  let I := polynomialResidueIdeal A
  let B := Localization.AtPrime I
  let L := RatFunc F
  let e : A[X] →ₐ[k] L := (IsScalarTower.toAlgHom k F[X] L).comp (Polynomial.mapAlgHom f)
  have he : Function.Injective e :=
    (IsFractionRing.injective F[X] L).comp (Polynomial.map_injective f.toRingHom hf)
  have hUnit (p : I.primeCompl) : IsUnit (e (p : A[X])) := by
    apply isUnit_iff_ne_zero.mpr
    apply (map_ne_zero_iff e he).mpr
    intro h
    exact p.property (h.symm ▸ I.zero_mem)
  let g : B →ₐ[k] L := IsLocalization.liftAlgHom hUnit
  have hg (p : A[X]) : g (algebraMap A[X] B p) = e p := IsLocalization.lift_eq hUnit p
  refine ⟨g, (IsLocalization.lift_injective_iff hUnit).mpr ?_, hg⟩
  intro p q
  constructor
  · intro hpq
    change e p = e q
    rw [← hg p, ← hg q, hpq]
  · intro hpq
    rw [he hpq]

/-- The logarithmic derivation of the local extension agrees with the
    corresponding rational function derivation under the embedding. -/
theorem local_logarithmic_derivation_compatible {F : Type*} [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (D : Derivation k A A) (Dfield : Derivation k F F)
    (hD : ∀ a, Dfield (f a) = f (D a)) (c : A) :
    let I := polynomialResidueIdeal A
    let B := Localization.AtPrime I
    ∀ (g : B →ₐ[k] RatFunc F),
      (∀ p : A[X], g (algebraMap A[X] B p) = algebraMap F[X] (RatFunc F) (p.map f)) →
      ∀ x, fractionDerivation (logarithmicPolynomialDerivation Dfield (f c)) (g x) =
        g (localizationDerivation I.primeCompl (logarithmicPolynomialDerivation D c) x) := by
  intro I B g hg x
  apply localizationDerivation_compatible
  intro p
  rw [hg, hg, fractionDerivation_algebraMap]
  exact congrArg (algebraMap F[X] (RatFunc F))
    (map_logarithmicPolynomialDerivation f.toRingHom D Dfield hD c p)

/-- Tangency persists in the localized rotation extension. -/
theorem local_logarithmic_derivation_tangent (D : Derivation k A A) (c : A)
    (hStable : ∀ {a}, a ∈ IsLocalRing.maximalIdeal A → D a ∈ IsLocalRing.maximalIdeal A) :
    let I := polynomialResidueIdeal A
    let B := Localization.AtPrime I
    ∀ x : B, x ∈ IsLocalRing.maximalIdeal B →
      localizationDerivation I.primeCompl (logarithmicPolynomialDerivation D c) x ∈
        IsLocalRing.maximalIdeal B := by
  intro I B x hx
  let M := IsLocalRing.maximalIdeal B
  let Q := logarithmicPolynomialDerivation D c
  let E : Derivation k B B := localizationDerivation I.primeCompl Q
  let m := algebraMap A[X] B
  have hPull (p : A[X]) : m p ∈ M ↔ p ∈ I := by
    change m p ∈ IsLocalRing.maximalIdeal B ↔ p ∈ I
    rw [← Ideal.mem_comap, Localization.AtPrime.comap_maximalIdeal]
  have hMap (p : A[X]) : E (m p) = m (Q p) := localizationDerivation_algebraMap I.primeCompl Q p
  obtain ⟨⟨p, s⟩, hp⟩ := IsLocalization.surj I.primeCompl x
  change x * m (s : A[X]) = m p at hp
  have hpI : p ∈ I := (hPull p).mp (hp ▸ M.mul_mem_right (m (s : A[X])) hx)
  have hDer := congrArg E hp
  rw [E.leibniz, smul_eq_mul, smul_eq_mul, hMap, hMap] at hDer
  have hDiff : E x * m (s : A[X]) = m (Q p) - x * m (Q (s : A[X])) := by
    rw [eq_sub_iff_add_eq, mul_comm (E x), add_comm]
    exact hDer
  have hMem : E x * m (s : A[X]) ∈ M := by
    rw [hDiff]
    apply M.sub_mem
    · exact (hPull _).mpr (logarithmic_derivation_preserves_residue_prime D c hStable p hpI)
    · exact M.mul_mem_right _ hx
  obtain ⟨u, hu⟩ := IsLocalization.map_units B s
  have h := M.mul_mem_right (↑u⁻¹ : B) hMem
  rw [← hu, mul_assoc, Units.mul_inv, mul_one] at h
  exact h

/-- A regular scaled logarithmic rate admits an exact local rotation.
    The physical-time derivation of the ambient field extends across
    the rotation, and the unit is the image of the polynomial variable. -/
theorem exists_exact_local_rotation_with_polynomial_embedding {F : Type*} [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (D : Derivation k A A)
    (Dtime : Derivation k F F) {z : A} (hz : f z ≠ 0) (m : ℤ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (ω : F) (c : A) (hc : f c = f z ^ m * ω) :
    let I := polynomialResidueIdeal A
    let B := Localization.AtPrime I
    let L := RatFunc F
    let i := algebraMap F L
    ∃ (g : B →ₐ[k] L) (δ : Derivation k B B) (Etime : Derivation k L L) (u : Bˣ),
      Function.Injective g ∧
      (∀ p : A[X], g (algebraMap A[X] B p) = algebraMap F[X] L (p.map f)) ∧
      (∀ x : B, g (δ x) = (i (f z)) ^ m * Etime (g x)) ∧
      (∀ x : F, Etime (i x) = i (Dtime x)) ∧
      Etime (g (u : B)) = i ω * g (u : B) ∧
      (u : B) = algebraMap A[X] B X := by
  let I := polynomialResidueIdeal A
  let B := Localization.AtPrime I
  let L := RatFunc F
  let i := algebraMap F L
  let ξ := f z ^ m
  let Dfield : Derivation k F F := ξ • Dtime
  let Q := logarithmicPolynomialDerivation D c
  let δ : Derivation k B B := localizationDerivation I.primeCompl Q
  let E : Derivation k L L := fractionDerivation (logarithmicPolynomialDerivation Dfield (f c))
  let Etime : Derivation k L L := (i ξ)⁻¹ • E
  obtain ⟨g, hg, hMap⟩ := exists_local_polynomial_embedding f hf
  have hNonzero : i ξ ≠ 0 := by
    apply (map_ne_zero_iff i i.injective).mpr
    exact zpow_ne_zero _ hz
  have hU : IsUnit (algebraMap A[X] B X) :=
    (local_polynomial_isUnit_iff (X : A[X])).mpr (by rw [map_X]; exact X_ne_zero)
  have hBase (a : A) : Dfield (f a) = f (D a) := (hD a).symm
  have hCompat (x : B) : E (g x) = g (δ x) :=
    local_logarithmic_derivation_compatible f D Dfield hBase c g hMap x
  refine ⟨g, δ, Etime, hU.unit, hg, hMap, ?_, ?_, ?_, hU.unit_spec⟩
  · intro x
    change g (δ x) = (i (f z)) ^ m * ((i ξ)⁻¹ * E (g x))
    rw [← map_zpow₀, mul_inv_cancel_left₀ hNonzero, hCompat]
  · intro x
    have hE : E (i x) = i (ξ * Dtime x) := by
      change fractionDerivation (logarithmicPolynomialDerivation Dfield (f c))
        (algebraMap F[X] L (C x)) = _
      rw [fractionDerivation_algebraMap, logarithmicPolynomialDerivation_C]
      rfl
    change (i ξ)⁻¹ * E (i x) = i (Dtime x)
    rw [hE, map_mul, inv_mul_cancel_left₀ hNonzero]
  · have hX : g (hU.unit : B) = algebraMap F[X] L X := by
      rw [hU.unit_spec, hMap, map_X]
    rw [hX]
    change (i ξ)⁻¹ * fractionDerivation (logarithmicPolynomialDerivation Dfield (f c))
      (algebraMap F[X] L X) = i ω * algebraMap F[X] L X
    rw [fractionDerivation_algebraMap, logarithmicPolynomialDerivation_X, map_mul]
    change (i ξ)⁻¹ * (i (f c) * algebraMap F[X] L X) = _
    rw [hc, map_mul]
    change (i ξ)⁻¹ * (i ξ * i ω * algebraMap F[X] L X) = _
    rw [mul_assoc (i ξ), inv_mul_cancel_left₀ hNonzero]

/-- The logarithmic rotation with its coefficient map and unit generator. -/
theorem exists_exact_tangent_rotation_with_generator {F : Type*} [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (D : Derivation k A A)
    (Dtime : Derivation k F F) {z : A} (hz : f z ≠ 0) (m : ℤ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (ω : F) (c : A) (hc : f c = f z ^ m * ω) :
    let I := polynomialResidueIdeal A
    let B := Localization.AtPrime I
    let L := RatFunc F
    let i := algebraMap F L
    ∃ (g : B →ₐ[k] L) (δ : Derivation k B B) (Etime : Derivation k L L) (u : Bˣ),
      Function.Injective g ∧
      (∀ a : A, g (algebraMap A[X] B (C a)) = i (f a)) ∧
      (∀ x : B, g (δ x) = (i (f z)) ^ m * Etime (g x)) ∧
      (∀ x : F, Etime (i x) = i (Dtime x)) ∧
      Etime (g (u : B)) = i ω * g (u : B) ∧
      (u : B) = algebraMap A[X] B X := by
  obtain ⟨g, δ, Etime, u, hg, hP, hScale, hE, hU, hGen⟩ :=
    exists_exact_local_rotation_with_polynomial_embedding f hf D Dtime hz m hD ω c hc
  refine ⟨g, δ, Etime, u, hg, ?_, hScale, hE, hU, hGen⟩
  intro a
  rw [hP, map_C]
  rfl

/-- A regular scaled logarithmic rate admits an exact local rotation.
    The physical-time derivation of the ambient field extends across
    the rotation, and its scaled form is regular on the local ring. -/
theorem exists_exact_tangent_rotation {F : Type*} [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (D : Derivation k A A)
    (Dtime : Derivation k F F) {z : A} (hz : f z ≠ 0) (m : ℤ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (ω : F) (c : A) (hc : f c = f z ^ m * ω) :
    let I := polynomialResidueIdeal A
    let B := Localization.AtPrime I
    let L := RatFunc F
    let i := algebraMap F L
    ∃ (g : B →ₐ[k] L) (δ : Derivation k B B) (Etime : Derivation k L L) (u : Bˣ),
      Function.Injective g ∧
      (∀ a : A, g (algebraMap A[X] B (C a)) = i (f a)) ∧
      (∀ x : B, g (δ x) = (i (f z)) ^ m * Etime (g x)) ∧
      (∀ x : F, Etime (i x) = i (Dtime x)) ∧
      Etime (g (u : B)) = i ω * g (u : B) := by
  obtain ⟨g, δ, Etime, u, hg, hMap, hScale, hE, hU, -⟩ :=
    exists_exact_tangent_rotation_with_generator f hf D Dtime hz m hD ω c hc
  exact ⟨g, δ, Etime, u, hg, hMap, hScale, hE, hU⟩

end

end SaariVerification
