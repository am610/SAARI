import Saari.EqualMassDimTwo.TangentCountDvr
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Equal-Mass (`no_dim_two`): divisorial places centred on a curve of an affine chart
(`0 sorry`)

* `exists_chart_not_isIntegral`: valuative projectivity: a transcendental element fails to be
  integral over some affine chart `K[w k / w i]` of a finite family of homogeneous coordinates;
* `isIntegral_of_isRelPrime_smul`: over an integrally closed UFD, `a x` and `b x` integral with
  `a, b` coprime implies `x` integral;
* `exists_divisorialPlace_of_not_isIntegral`: if `L / K` has transcendence degree two and `C` is
  not integral over a finitely generated subalgebra `A` (with `L` algebraic over `A`), there is a
  divisorial place with `g = C⁻¹`, valuation ring containing `A`, and `T = {τ}` with `τ ∈ A`.
-/

open scoped BigOperators Polynomial

namespace Saari.EqualMass

namespace DimTwoDivisor

/-- A valuation ring containing the integral closure and missing a non-integral element. -/
theorem exists_valuationSubring_of_not_isIntegral {L S : Type*} [Field L] [CommRing S]
    [Algebra S L] {C : L} (hC : ¬ IsIntegral S C) :
    ∃ V : ValuationSubring L, (∀ x : L, IsIntegral S x → x ∈ V) ∧ C ∉ V := by
  have hC' : C ∉ (integralClosure S L).toSubring := hC
  obtain ⟨V, hV1, hV2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hC'
  exact ⟨V, fun x hx => hV1 hx, hV2⟩

/-- **Valuative projectivity.** -/
theorem exists_chart_not_isIntegral {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Finite ι] [Nonempty ι] (w : ι → L) (hw : ∀ i, w i ≠ 0) {C : L} (hC : ¬ IsIntegral K C) :
    ∃ i, ¬ IsIntegral (Algebra.adjoin K (Set.range fun k => w k / w i)) C := by
  obtain ⟨V, hV1, hV2⟩ := exists_valuationSubring_of_not_isIntegral hC
  obtain ⟨i, hi⟩ := Finite.exists_max fun k => V.valuation (w k)
  refine ⟨i, fun hint => hV2 ?_⟩
  have hpos : 0 < V.valuation (w i) := zero_lt_iff.mpr ((map_ne_zero _).mpr (hw i))
  have hS : ∀ s : Algebra.adjoin K (Set.range fun k => w k / w i),
      V.valuation (algebraMap (Algebra.adjoin K (Set.range fun k => w k / w i)) L s) ≤ 1 := by
    rintro ⟨s, hs⟩
    change V.valuation s ≤ 1
    induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [map_div₀]
      exact (div_le_one₀ hpos).mpr (hi k)
    | algebraMap c => exact (V.valuation_le_one_iff _).mpr (hV1 _ isIntegral_algebraMap)
    | add x y _ _ hx hy => exact le_trans (V.valuation.map_add _ _) (max_le hx hy)
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy
  exact (V.valuation_le_one_iff _).mp (valuation_le_one_of_isIntegral V.valuation hS hint)

/-- minimal polynomial of a nonzero multiple over a field. -/
theorem minpoly_algebraMap_mul {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L}
    (hx : IsIntegral K x) {α : K} (hα : α ≠ 0) :
    minpoly K (algebraMap K L α * x) = (minpoly K x).scaleRoots α := by
  symm
  refine minpoly.unique K _ ((Polynomial.monic_scaleRoots_iff α).mpr (minpoly.monic hx))
    (Polynomial.scaleRoots_aeval_eq_zero (minpoly.aeval K x)) fun q hq hq0 => ?_
  have h1 : Polynomial.aeval x (q.scaleRoots α⁻¹) = 0 := by
    have h2 := Polynomial.scaleRoots_aeval_eq_zero (r := α⁻¹) hq0
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hα, map_one, one_mul] at h2
  have h3 := minpoly.min K x ((Polynomial.monic_scaleRoots_iff α⁻¹).mpr hq) h1
  rw [Polynomial.degree_scaleRoots] at h3 ⊢
  exact h3

/-- **Coprime multiples.** Over an integrally closed domain with primal elements, if `a x` and
`b x` are integral with `a, b` relatively prime, then `x` is integral. -/
theorem isIntegral_of_isRelPrime_smul {R L : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [DecompositionMonoid R] [Field L] [Algebra R L] [FaithfulSMul R L]
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsRelPrime a b) {x : L}
    (hax : IsIntegral R (a • x)) (hbx : IsIntegral R (b • x)) : IsIntegral R x := by
  let K := FractionRing R
  letI : Algebra K L := FractionRing.liftAlgebra R L
  haveI : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have hα : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha
  have hβ : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb
  have hsm : ∀ c : R, c • x = algebraMap K L (algebraMap R K c) * x := fun c => by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R K L]
  have hxK : IsIntegral K x := by
    have h1 : IsIntegral K (algebraMap K L (algebraMap R K a)⁻¹ * (a • x)) :=
      isIntegral_algebraMap.mul hax.tower_top
    rwa [hsm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hα, map_one, one_mul] at h1
  have key : ∀ c : R, c ≠ 0 → IsIntegral R (c • x) → ∀ k : ℕ,
      (minpoly K x).coeff k * algebraMap R K c ^ ((minpoly K x).natDegree - k) =
        algebraMap R K ((minpoly R (c • x)).coeff k) := by
    intro c hc hcx k
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' K hcx
    rw [hsm, minpoly_algebraMap_mul hxK
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hc)] at h1
    have h2 := congrArg (fun p => p.coeff k) h1
    simp only [Polynomial.coeff_scaleRoots, Polynomial.coeff_map] at h2
    rw [h2, hsm]
  have hcoef : ∀ k : ℕ, (minpoly K x).coeff k ∈ Set.range (algebraMap R K) := by
    intro k
    have h1 := key a ha hax k
    have h2 := key b hb hbx k
    set m := (minpoly K x).natDegree - k
    set r := (minpoly R (a • x)).coeff k
    set s := (minpoly R (b • x)).coeff k
    have h3 : r * b ^ m = s * a ^ m := by
      apply IsFractionRing.injective R K
      rw [map_mul, map_mul, map_pow, map_pow, ← h1, ← h2]; ring
    have h4 : a ^ m ∣ r := (hab.pow (m := m) (n := m)).dvd_of_dvd_mul_right ⟨s, by rw [h3]; ring⟩
    obtain ⟨u, hu⟩ := h4
    refine ⟨u, ?_⟩
    have h5 : (minpoly K x).coeff k * algebraMap R K a ^ m =
        algebraMap R K u * algebraMap R K a ^ m := by
      rw [h1, hu, map_mul, map_pow]; ring
    exact (mul_right_cancel₀ (pow_ne_zero m hα) h5).symm
  obtain ⟨p, hpmap, -, hpmonic⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).mpr hcoef) (minpoly.monic hxK)
  refine ⟨p, hpmonic, ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap K, hpmap]
  exact minpoly.aeval K x

section MvPoly

variable {K : Type*} [Field K] {σ : Type*}

/-- elements of `K[X i]` have no other variables. -/
theorem degreeOf_eq_zero_of_mem_adjoin_X [DecidableEq σ] {i j : σ} (hij : j ≠ i)
    {m : MvPolynomial σ K} (hm : m ∈ Algebra.adjoin K ({MvPolynomial.X i} : Set (MvPolynomial σ K))) :
    MvPolynomial.degreeOf j m = 0 := by
  induction hm using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    rw [hx, MvPolynomial.degreeOf_X, ite_eq_right hij]
  | algebraMap c => exact MvPolynomial.degreeOf_C c j
  | add x y _ _ hx hy =>
    exact Nat.le_zero.mp (le_trans (MvPolynomial.degreeOf_add_le j x y) (by rw [hx, hy]; simp))
  | mul x y _ _ hx hy =>
    exact Nat.le_zero.mp (le_trans (MvPolynomial.degreeOf_mul_le j x y) (by rw [hx, hy]))

/-- nonzero polynomials in two different single variables are relatively prime. -/
theorem isRelPrime_of_mem_adjoin_X [DecidableEq σ] {i j : σ} (hij : i ≠ j)
    {a b : MvPolynomial σ K} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : a ∈ Algebra.adjoin K ({MvPolynomial.X i} : Set (MvPolynomial σ K)))
    (hb : b ∈ Algebra.adjoin K ({MvPolynomial.X j} : Set (MvPolynomial σ K))) :
    IsRelPrime a b := by
  rintro d ⟨e, hda⟩ ⟨f, hdb⟩
  have hd0 : d ≠ 0 := fun h => ha0 (by rw [hda, h, zero_mul])
  have he0 : e ≠ 0 := fun h => ha0 (by rw [hda, h, mul_zero])
  have hf0 : f ≠ 0 := fun h => hb0 (by rw [hdb, h, mul_zero])
  have hvars : d.vars = ∅ := by
    ext k
    simp only [Finset.notMem_empty, iff_false, MvPolynomial.mem_vars_iff_degreeOf_ne_zero,
      not_not]
    by_cases hk : k = i
    · have h1 := degreeOf_eq_zero_of_mem_adjoin_X (j := k) (by rw [hk]; exact hij) hb
      rw [hdb, MvPolynomial.degreeOf_mul_eq hd0 hf0] at h1
      omega
    · have h1 := degreeOf_eq_zero_of_mem_adjoin_X (j := k) hk ha
      rw [hda, MvPolynomial.degreeOf_mul_eq hd0 he0] at h1
      omega
  rw [MvPolynomial.vars_eq_empty_iff_eq_C] at hvars
  rw [hvars]
  have hc : d.coeff 0 ≠ 0 := fun h => hd0 (by rw [hvars, h, map_zero])
  exact (IsUnit.mk0 _ hc).map MvPolynomial.C

end MvPoly

section Main

variable {K L : Type} [Field K] [Field L] [Algebra K L]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1600000 in
/-- **A divisorial place centred on a curve of an affine chart (`0 sorry`).** -/
theorem exists_divisorialPlace_of_not_isIntegral [CharZero K] (S : Set L) (hSfin : S.Finite)
    (hS : IntermediateField.adjoin K S = ⊤) (h2 : Algebra.trdeg K L = 2)
    (A : Subalgebra K L) (hA : A.FG) (hAalg : ∀ y : L, IsAlgebraic A y)
    (C : L) (hC : ¬ IsIntegral A C) :
    ∃ P : DivisorialPlace K L, P.g = C⁻¹ ∧
      (∀ a ∈ A, ∃ o : P.O, algebraMap P.O L o = a) ∧ ∃ τ ∈ P.T, τ ∈ A := by
  classical
  haveI : Algebra.FiniteType K A := (Subalgebra.fg_iff_finiteType A).mp hA
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg K A
  let φ : MvPolynomial (Fin s) K →ₐ[K] L := A.val.comp g
  have hφinj : Function.Injective φ := Subtype.val_injective.comp hginj
  letI : Algebra (MvPolynomial (Fin s) K) L := (φ : MvPolynomial (Fin s) K →+* L).toAlgebra
  haveI : IsScalarTower K (MvPolynomial (Fin s) K) L :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  haveI : FaithfulSMul (MvPolynomial (Fin s) K) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hφinj
  letI : Algebra (MvPolynomial (Fin s) K) A := (g : MvPolynomial (Fin s) K →+* A).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin s) K) A L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) K) A := ⟨hgint⟩
  haveI : Algebra.IsAlgebraic A L := ⟨hAalg⟩
  haveI : Algebra.IsAlgebraic (MvPolynomial (Fin s) K) L :=
    Algebra.IsIntegral.trans_isAlgebraic (MvPolynomial (Fin s) K) A L
  have hAint : ∀ a ∈ A, IsIntegral (MvPolynomial (Fin s) K) a := fun a ha =>
    (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) K) (⟨a, ha⟩ : A)).map
      (IsScalarTower.toAlgHom (MvPolynomial (Fin s) K) A L)
  have hCR : ¬ IsIntegral (MvPolynomial (Fin s) K) C := fun h => hC h.tower_top
  have hs2 : s = 2 := by
    have h1 := trdeg_add_eq (R := K) (S := MvPolynomial (Fin s) K) (A := L)
    have h0 : Algebra.trdeg (MvPolynomial (Fin s) K) L = 0 := trdeg_eq_zero
    rw [h0, add_zero, MvPolynomial.trdeg_of_isDomain, h2] at h1
    simp only [Cardinal.mk_fin, Cardinal.lift_natCast] at h1
    exact_mod_cast h1
  subst hs2
  -- the two candidate curves
  have hcand : ∃ i : Fin 2, ∃ V : ValuationSubring L, (∀ a ∈ A, a ∈ V) ∧
      (∀ x ∈ IntermediateField.adjoin K ({φ (MvPolynomial.X i)} : Set L), x ∈ V) ∧ C ∉ V := by
    by_contra hnot
    have hmul : ∀ i : Fin 2, ∃ m : MvPolynomial (Fin 2) K, m ≠ 0 ∧
        m ∈ Algebra.adjoin K ({MvPolynomial.X i} : Set (MvPolynomial (Fin 2) K)) ∧
        IsIntegral (MvPolynomial (Fin 2) K) (m • C) := by
      intro i
      let Mi : Submonoid (MvPolynomial (Fin 2) K) :=
        { carrier := {m | m ≠ 0 ∧
            m ∈ Algebra.adjoin K ({MvPolynomial.X i} : Set (MvPolynomial (Fin 2) K))}
          mul_mem' := fun ha hb => ⟨mul_ne_zero ha.1 hb.1, mul_mem ha.2 hb.2⟩
          one_mem' := ⟨one_ne_zero, one_mem _⟩ }
      have hunits : ∀ m : Mi, IsUnit (algebraMap (MvPolynomial (Fin 2) K) L m) := fun m =>
        IsUnit.mk0 _ ((map_ne_zero_iff _ hφinj).mpr m.2.1)
      letI : Algebra (Localization Mi) L := (IsLocalization.lift hunits).toAlgebra
      haveI : IsScalarTower (MvPolynomial (Fin 2) K) (Localization Mi) L :=
        IsScalarTower.of_algebraMap_smul (R := MvPolynomial (Fin 2) K) (A := Localization Mi)
          (M := L) fun r x => by
          change algebraMap (Localization Mi) L (algebraMap (MvPolynomial (Fin 2) K)
            (Localization Mi) r) * x = algebraMap (MvPolynomial (Fin 2) K) L r * x
          exact congrArg (· * x) (IsLocalization.lift_eq hunits r)
      by_cases hCm : IsIntegral (Localization Mi) C
      · obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization Mi
          C hCm
        exact ⟨m.1, m.2.1, m.2.2, hm⟩
      · exfalso
        obtain ⟨V, hV1, hV2⟩ := exists_valuationSubring_of_not_isIntegral hCm
        have hRV : ∀ r : MvPolynomial (Fin 2) K, φ r ∈ V := fun r =>
          hV1 _ (isIntegral_algebraMap (R := MvPolynomial (Fin 2) K) (x := r)).tower_top
        refine hnot ⟨i, V, fun a ha => hV1 a (hAint a ha).tower_top, fun x hx => ?_, hV2⟩
        rw [IntermediateField.mem_adjoin_simple_iff] at hx
        obtain ⟨r, q, rfl⟩ := hx
        by_cases hq0 : Polynomial.aeval (φ (MvPolynomial.X i)) q = 0
        · rw [hq0, div_zero]; exact V.zero_mem
        rw [Polynomial.aeval_algHom_apply] at hq0
        rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply]
        rw [div_eq_mul_inv]
        refine V.mul_mem _ _ (hRV _) ?_
        have hqM : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) K) q ∈ Mi :=
          ⟨fun h => hq0 (by rw [h, map_zero]), Polynomial.aeval_mem_adjoin_singleton K _⟩
        have h1 : algebraMap (Localization Mi) L
              (IsLocalization.mk' (Localization Mi) 1 ⟨_, hqM⟩) *
            φ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) K) q) = 1 := by
          change _ * algebraMap (MvPolynomial (Fin 2) K) L _ = 1
          rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin 2) K) (Localization Mi) L,
            ← map_mul]
          have := IsLocalization.mk'_spec (Localization Mi) (1 : MvPolynomial (Fin 2) K)
            ⟨_, hqM⟩
          rw [this, map_one, map_one]
        rw [← eq_inv_of_mul_eq_one_left h1]
        exact hV1 _ isIntegral_algebraMap
    obtain ⟨m0, hm0, hm0a, hm0C⟩ := hmul 0
    obtain ⟨m1, hm1, hm1a, hm1C⟩ := hmul 1
    exact hCR (isIntegral_of_isRelPrime_smul hm0 hm1
      (isRelPrime_of_mem_adjoin_X (by decide) hm0 hm1 hm0a hm1a) hm0C hm1C)
  obtain ⟨i, V, hVA, hVF, hCV⟩ := hcand
  have hvC : 1 < V.valuation C := not_le.mp fun h => hCV ((V.valuation_le_one_iff _).mp h)
  have hC0 : C ≠ 0 := fun h => hCV (h ▸ V.zero_mem)
  have hvg : V.valuation C⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (lt_trans zero_lt_one hvC)).mpr hvC
  have hτ : Transcendental K (φ (MvPolynomial.X i)) :=
    ((MvPolynomial.algebraicIndependent_X (Fin 2) K).map' hφinj).transcendental i
  obtain ⟨P, hPg, hPT, hPV⟩ := exists_divisorialPlace_val S hSfin hS h2
    (φ (MvPolynomial.X i)) C⁻¹ hτ (inv_ne_zero hC0) V.valuation
    (fun x hx => (V.valuation_le_one_iff _).mpr (hVF x hx)) hvg
  exact ⟨P, hPg, fun a ha => hPV a ((V.valuation_le_one_iff _).mpr (hVA a ha)),
    φ (MvPolynomial.X i), by rw [hPT]; rfl, (g (MvPolynomial.X i)).2⟩

end Main

end DimTwoDivisor

end Saari.EqualMass
