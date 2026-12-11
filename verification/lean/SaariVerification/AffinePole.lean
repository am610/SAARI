import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
On a normal Noetherian affine domain, a rational function which does not
belong to the coordinate ring fails to belong to a discrete valuation
local ring. We find a prime by maximizing the denominator ideal.
-/
namespace SaariVerification

noncomputable section

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

private def denominatorIdeal (x : K) : Ideal R where
  carrier := {a | ∃ b : R, algebraMap R K b = algebraMap R K a * x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y + z, by rw [map_add, map_add, hy, hz, add_mul]⟩
  smul_mem' := by
    rintro c a ⟨b, hb⟩
    exact ⟨c * b, by
      change algebraMap R K (c * b) = algebraMap R K (c * a) * x
      rw [map_mul, map_mul, hb, mul_assoc]⟩

private theorem denominatorIdeal_ne_bot (x : K) : denominatorIdeal (R := R) x ≠ ⊥ := by
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective (A := R) x
  have hb₀ := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hmem : b ∈ denominatorIdeal (R := R) x := ⟨a, by
    rw [← he, mul_comm, div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb₀)]⟩
  intro h
  exact hb₀ (by simpa only [h, Ideal.mem_bot] using hmem)

omit [IsDomain R] [IsFractionRing R K] in
private theorem denominatorIdeal_eq_top_iff (x : K) :
    denominatorIdeal (R := R) x = ⊤ ↔ x ∈ Set.range (algebraMap R K) := by
  rw [Ideal.eq_top_iff_one]
  change (∃ a, algebraMap R K a = algebraMap R K 1 * x) ↔ _
  simp

omit [IsDomain R] [IsFractionRing R K] in
private theorem exists_prime_denominator [IsNoetherianRing R] {x : K}
    (hx : x ∉ Set.range (algebraMap R K)) :
    ∃ a : R, (denominatorIdeal (R := R) (algebraMap R K a * x)).IsPrime := by
  let D := fun a : R => denominatorIdeal (R := R) (algebraMap R K a * x)
  let S : Set (Ideal R) := {J | ∃ a, D a = J ∧ J ≠ ⊤}
  have hS : S.Nonempty := by
    refine ⟨D 1, 1, rfl, ?_⟩
    simpa [D, denominatorIdeal_eq_top_iff] using hx
  obtain ⟨_, ⟨a, rfl, hp⟩, hMax⟩ := (IsNoetherian.wf (inferInstance : IsNoetherian R R)).has_min S hS
  refine ⟨a, ⟨hp, ?_⟩⟩
  intro b c hbc
  by_cases hc : c ∈ D a
  · exact Or.inr hc
  · left
    have hProper : D (c * a) ≠ ⊤ := by
      intro ht
      obtain ⟨v, hv⟩ :=
        (denominatorIdeal_eq_top_iff (R := R) (algebraMap R K (c * a) * x)).mp ht
      exact hc ⟨v, by simpa [map_mul, mul_assoc] using hv⟩
    have hle : D a ≤ D (c * a) := by
      rintro r ⟨s, hs⟩
      refine ⟨c * s, ?_⟩
      simp only [map_mul, hs]
      ring
    have hEq : D a = D (c * a) :=
      (eq_or_lt_of_le hle).resolve_right (hMax _ ⟨c * a, rfl, hProper⟩)
    change b ∈ D a
    rw [hEq]
    obtain ⟨v, hv⟩ := hbc
    exact ⟨v, by simpa only [map_mul, mul_assoc] using hv⟩

private theorem exists_denominator_numerator_outside_prime [IsNoetherianRing R]
    [IsIntegrallyClosed R] {z : K} (hProper : denominatorIdeal (R := R) z ≠ ⊤) :
    ∃ b ∈ denominatorIdeal (R := R) z, ∃ a ∉ denominatorIdeal (R := R) z,
      algebraMap R K a = algebraMap R K b * z := by
  by_contra! h
  let p := denominatorIdeal (R := R) z
  let M := Submodule.map (Algebra.linearMap R K) p
  have hM : M ≠ ⊥ := by
    obtain ⟨b, hb, hb₀⟩ := (Submodule.ne_bot_iff p).mp (denominatorIdeal_ne_bot (R := R) z)
    exact (Submodule.ne_bot_iff M).mpr ⟨algebraMap R K b, ⟨b, hb, rfl⟩,
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb₀⟩
  have hStable : ∀ y ∈ M, z • y ∈ M := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := (show ∃ a, algebraMap R K a = algebraMap R K b * z from hb)
    have hp : a ∈ p := by
      by_contra hna
      exact h b hb a hna ha
    exact ⟨a, hp, by simpa [smul_eq_mul, mul_comm] using ha⟩
  have hi : IsIntegral R z :=
    isIntegral_of_smul_mem_submodule M hM ((IsNoetherian.noetherian p).map _) z hStable
  exact hProper ((denominatorIdeal_eq_top_iff z).mpr
    (IsIntegrallyClosed.algebraMap_eq_of_integral hi))

omit [IsDomain R] in
private theorem localized_denominator_isPrincipal {z : K}
    (hp : (denominatorIdeal (R := R) z).IsPrime)
    {a b : R} (ha : a ∉ denominatorIdeal (R := R) z) (hb : b ∈ denominatorIdeal (R := R) z)
    (hab : algebraMap R K a = algebraMap R K b * z) :
    letI := hp
    (IsLocalRing.maximalIdeal (Localization.AtPrime (denominatorIdeal (R := R) z))).IsPrincipal := by
  let p := denominatorIdeal (R := R) z
  letI : p.IsPrime := hp
  let L := Localization.AtPrime p
  let m := algebraMap R L
  let B := Ideal.span ({m b} : Set L)
  refine ⟨m b, le_antisymm ?_ ?_⟩
  · intro w hw
    obtain ⟨⟨r, s⟩, hFrac⟩ := IsLocalization.surj p.primeCompl w
    change w * m s = m r at hFrac
    have hr : r ∈ p := by
      have h : m r ∈ IsLocalRing.maximalIdeal L := hFrac ▸
        (IsLocalRing.maximalIdeal L).mul_mem_right (m s) hw
      rw [← Localization.AtPrime.comap_maximalIdeal (I := p)]
      exact h
    obtain ⟨y, hy⟩ := hr
    have hrb : a * r = b * y := by
      apply IsFractionRing.injective R K
      simp only [map_mul, hab, hy]
      ring
    have har : m r * m a ∈ B := by
      rw [mul_comm, ← map_mul, hrb, map_mul]
      exact B.mul_mem_right (m y) (Ideal.subset_span (Set.mem_singleton _))
    have hua : IsUnit (m a) := (IsLocalization.AtPrime.isUnit_to_map_iff L p a).mpr ha
    have hws : w * m s ∈ B := hFrac.symm ▸ (B.mul_unit_mem_iff_mem hua).mp har
    exact (B.mul_unit_mem_iff_mem (IsLocalization.map_units L s)).mp hws
  · refine Ideal.span_le.mpr ?_
    rintro _ rfl
    exact (show b ∈ (IsLocalRing.maximalIdeal L).comap m by
      rw [Localization.AtPrime.comap_maximalIdeal (I := p)]
      exact hb)

/-- A rational function outside a normal Noetherian affine domain
    has a pole at a prime with a discrete valuation local ring. -/
theorem normal_affine_exists_discrete_pole [IsNoetherianRing R] [IsIntegrallyClosed R]
    {x : K} (hx : x ∉ Set.range (algebraMap R K)) :
    ∃ (p : Ideal R) (hp : p.IsPrime), letI := hp
      p ≠ ⊥ ∧ IsDiscreteValuationRing (Localization.AtPrime p) ∧
      ∃ f : Localization.AtPrime p →+* K,
        (∀ a : R, f (algebraMap R (Localization.AtPrime p) a) = algebraMap R K a) ∧
        x ∉ Set.range f := by
  obtain ⟨c, hp⟩ := exists_prime_denominator hx
  let z := algebraMap R K c * x
  let p := denominatorIdeal (R := R) z
  letI : p.IsPrime := hp
  let L := Localization.AtPrime p
  letI : IsNoetherianRing L := IsLocalization.isNoetherianRing p.primeCompl L inferInstance
  have hSub : p.primeCompl ≤ nonZeroDivisors R := by
    intro a ha
    change a ∉ p at ha
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun e => ha (e ▸ p.zero_mem))
  have hInj : Function.Injective (algebraMap R L) := IsLocalization.injective L hSub
  have hn : IsLocalRing.maximalIdeal L ≠ ⊥ := by
    intro he
    apply denominatorIdeal_ne_bot (R := R) z
    change p = ⊥
    rw [← Localization.AtPrime.comap_maximalIdeal (I := p), he]
    exact (RingHom.injective_iff_ker_eq_bot (algebraMap R L)).mp hInj
  obtain ⟨b, hb, a, ha, hab⟩ := exists_denominator_numerator_outside_prime hp.ne_top
  have hPrincipal := localized_denominator_isPrincipal hp ha hb hab
  have hdvr : IsDiscreteValuationRing L :=
    ((IsDiscreteValuationRing.TFAE (R := L)
      (IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr hn)).out 4 0).mp hPrincipal
  have hUnits (s : p.primeCompl) : IsUnit (algebraMap R K s) := by
    rw [isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (fun e => s.property (e ▸ p.zero_mem))
  let f : L →+* K := IsLocalization.lift (M := p.primeCompl) hUnits
  have hf (a : R) : f (algebraMap R L a) = algebraMap R K a := IsLocalization.lift_eq hUnits a
  refine ⟨p, hp, denominatorIdeal_ne_bot z, hdvr, f, hf, ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨⟨r, s⟩, hFrac⟩ := IsLocalization.surj p.primeCompl w
  have hh := congrArg f hFrac
  change f (w * algebraMap R L s) = f (algebraMap R L r) at hh
  simp only [map_mul, hf] at hh
  have hs : (s : R) ∈ p := ⟨c * r, by
    change algebraMap R K (c * r) = algebraMap R K s * (algebraMap R K c * x)
    rw [← hw, map_mul, ← hh]
    ring⟩
  exact s.property hs

/-- A map from the prime localization into the original fraction field,
    compatible with the coordinate ring inclusion, makes that same
    field the fraction field of the local ring. -/
theorem fractionField_of_prime_localization (p : Ideal R) [p.IsPrime]
    (f : Localization.AtPrime p →+* K)
    (hf : ∀ a : R, f (algebraMap R (Localization.AtPrime p) a) = algebraMap R K a) :
    letI : Algebra (Localization.AtPrime p) K := f.toAlgebra
    IsFractionRing (Localization.AtPrime p) K := by
  let A := Localization.AtPrime p
  letI : Algebra A K := f.toAlgebra
  have hfA (a : R) : f (algebraMap R A a) = algebraMap R K a := hf a
  have hInj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj p.primeCompl a
    change a * algebraMap R A s = algebraMap R A r at h
    have hr := congrArg f h
    change f (a * algebraMap R A s) = f (algebraMap R A r) at hr
    rw [map_mul, ha, zero_mul, hfA r] at hr
    have hr₀ : r = 0 := (map_eq_zero_iff _ (IsFractionRing.injective R K)).mp hr.symm
    rw [hr₀, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (IsLocalization.map_units A s).ne_zero
  letI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr hInj
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a, b, _, h⟩ := IsFractionRing.div_surjective (A := R) x
  refine ⟨algebraMap R A a, algebraMap R A b, ?_⟩
  change x = f (algebraMap R A a) / f (algebraMap R A b)
  rw [hfA, hfA, h]

end
end SaariVerification
