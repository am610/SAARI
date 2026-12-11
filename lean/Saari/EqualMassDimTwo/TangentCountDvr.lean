import Saari.EqualMassDimTwo.DivisorExists
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Equal-Mass (`no_dim_two`, D2.3 variant): divisorial places inside a valuation ring
(`0 sorry`)

Variants of `exists_dvr_over_X` and `exists_divisorialPlace` of `Saari.EqualMassDimTwo.DivisorExists`
(whose proofs are copied, with the maximal ideal chosen as the centre of a given valuation):

* `exists_dvr_over_X_val`: the DVR can be chosen to contain the valuation ring of any valuation
  `v` of `L` with `v ≤ 1` on `F[X]` and `v X < 1`;
* `exists_divisorialPlace_val`: for `L / K` of transcendence degree two, `τ` transcendental and a
  valuation `v` with `v ≤ 1` on `K(τ)` and `v g < 1`, a `DivisorialPlace` with `T = {τ}`, the
  given `g`, and valuation ring containing that of `v`.
-/

open scoped BigOperators Polynomial nonZeroDivisors

namespace Saari.EqualMass

namespace DimTwoDivisor

universe u v

/-- integral elements over a ring of `v`-integers are `v`-integers. -/
theorem valuation_le_one_of_isIntegral {L S Γ : Type*} [Field L] [CommRing S] [Algebra S L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
    (hS : ∀ s : S, v (algebraMap S L s) ≤ 1) {x : L} (hx : IsIntegral S x) : v x ≤ 1 := by
  obtain ⟨p, hp, hpx⟩ := hx
  let ψ : S →+* v.integer := (algebraMap S L).codRestrict v.integer hS
  have hψ : (algebraMap v.integer L).comp ψ = algebraMap S L := RingHom.ext fun _ => rfl
  have h1 : IsIntegral v.integer x :=
    ⟨p.map ψ, hp.map ψ, by rw [Polynomial.eval₂_map, hψ]; exact hpx⟩
  exact (Valuation.integer.integers v).mem_of_integral h1

section CurveOverField

variable {F : Type v} {L : Type u} [Field F] [CharZero F] [Field L] [Algebra F L]
  [Algebra F[X] L] [Algebra (FractionRing F[X]) L]
  [IsScalarTower F F[X] L] [IsScalarTower F[X] (FractionRing F[X]) L]
  [FiniteDimensional (FractionRing F[X]) L]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1600000 in
/-- `exists_dvr_over_X` with the DVR containing the valuation ring of a given valuation `v`
(`v ≤ 1` on `F[X]`, `v X < 1`). -/
theorem exists_dvr_over_X_val {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
    (hv : ∀ p : F[X], v (algebraMap F[X] L p) ≤ 1)
    (hvX : v (algebraMap F[X] L Polynomial.X) < 1) :
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O)
      (_ : Algebra F O) (_ : Algebra O L) (_ : IsScalarTower F O L) (_ : IsFractionRing O L),
      (∃ y ∈ IsLocalRing.maximalIdeal O, algebraMap O L y = algebraMap F[X] L Polynomial.X) ∧
      (∀ x : O, ∃ p : F[X], p.Monic ∧ Polynomial.aeval x p ∈ IsLocalRing.maximalIdeal O) ∧
      (∀ D : L → L, (∀ x y, D (x + y) = D x + D y) → (∀ x y, D (x * y) = x * D y + y * D x) →
        (∃ d : O, d ≠ 0 ∧ ∀ c : F, ∃ g : O,
          algebraMap O L d * D (algebraMap F L c) = algebraMap O L g) →
        ∃ d : O, d ≠ 0 ∧ ∀ f : O, ∃ g : O,
          algebraMap O L d * D (algebraMap O L f) = algebraMap O L g) ∧
      ∀ x : L, v x ≤ 1 → ∃ o : O, algebraMap O L o = x := by
  classical
  let K0 := FractionRing F[X]
  let B := integralClosure F[X] L
  haveI : CharZero K0 := charZero_of_injective_algebraMap (algebraMap F K0).injective
  haveI : Algebra.IsIntegral K0 L := Algebra.IsIntegral.of_finite K0 L
  haveI : Algebra.IsSeparable K0 L := Algebra.IsSeparable.of_integral K0 L
  haveI : IsDedekindDomain B := inferInstance
  haveI : IsFractionRing B L :=
    integralClosure.isFractionRing_of_finite_extension (A := F[X]) K0 L
  haveI : Module.Finite F[X] B := IsIntegralClosure.finite F[X] K0 L B
  haveI : Algebra.IsIntegral F[X] B := IsIntegralClosure.isIntegral_algebra F[X] L
  have hPB_inj : Function.Injective (algebraMap F[X] B) := fun p q hpq => by
    have h1 := congrArg (algebraMap B L) hpq
    rw [← IsScalarTower.algebraMap_apply F[X] B L, ← IsScalarTower.algebraMap_apply F[X] B L,
      IsScalarTower.algebraMap_apply F[X] K0 L, IsScalarTower.algebraMap_apply F[X] K0 L] at h1
    exact (IsFractionRing.injective F[X] K0) ((algebraMap K0 L).injective h1)
  have hBL_inj : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have hBv : ∀ b : B, v (algebraMap B L b) ≤ 1 := fun b =>
    valuation_le_one_of_isIntegral v hv b.2
  let Q : Ideal B :=
    { carrier := {b | v (algebraMap B L b) < 1}
      add_mem' := fun {a b} ha hb => by
        change v (algebraMap B L (a + b)) < 1
        rw [map_add]; exact v.map_add_lt ha hb
      zero_mem' := by
        change v (algebraMap B L 0) < 1
        rw [map_zero, map_zero]; exact zero_lt_one
      smul_mem' := fun c {b} hb => by
        change v (algebraMap B L (c • b)) < 1
        rw [smul_eq_mul, map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_mul' (hBv c) le_rfl) (by rwa [one_mul]) }
  haveI : Q.IsPrime := by
    refine ⟨?_, fun {a b} hab => ?_⟩
    · intro h
      have h1 : (1 : B) ∈ Q := h ▸ Submodule.mem_top
      have h2 : v (algebraMap B L 1) < 1 := h1
      rw [map_one, map_one] at h2
      exact lt_irrefl _ h2
    · by_contra hcon
      rw [not_or] at hcon
      have ha : v (algebraMap B L a) = 1 :=
        le_antisymm (hBv a) (not_lt.mp (show ¬ v (algebraMap B L a) < 1 from hcon.1))
      have hb : v (algebraMap B L b) = 1 :=
        le_antisymm (hBv b) (not_lt.mp (show ¬ v (algebraMap B L b) < 1 from hcon.2))
      have h2 : v (algebraMap B L (a * b)) < 1 := hab
      rw [map_mul, map_mul, ha, hb, one_mul] at h2
      exact lt_irrefl _ h2
  let XB : B := algebraMap F[X] B Polynomial.X
  have hXB_mem : XB ∈ Q := by
    change v (algebraMap B L (algebraMap F[X] B Polynomial.X)) < 1
    rw [← IsScalarTower.algebraMap_apply F[X] B L]; exact hvX
  have hQ_ne : Q ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hXB_mem
    exact Polynomial.X_ne_zero (hPB_inj (hXB_mem.trans (map_zero (algebraMap F[X] B)).symm))
  obtain ⟨O, _, _, _, -⟩ : ∃ (O : Type u) (_ : CommRing O) (_ : Algebra B O)
      (_ : IsLocalization.AtPrime O Q), True :=
    ⟨Localization.AtPrime Q, inferInstance, inferInstance, inferInstance, trivial⟩
  haveI : IsDomain O :=
    IsLocalization.isDomain_of_atPrime O Q
  letI : Algebra F O := ((algebraMap B O).comp (algebraMap F B)).toAlgebra
  haveI : IsScalarTower F B O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsDiscreteValuationRing O :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hQ_ne O
  let hunit_L : ∀ y : Q.primeCompl, IsUnit (algebraMap B L y.1) := fun y =>
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap B L) hBL_inj).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp (Q.primeCompl_le_nonZeroDivisors y.2)))
  let ιOL : O →+* L := IsLocalization.lift hunit_L
  letI : Algebra O L := ιOL.toAlgebra
  have htower : ∀ x : B, algebraMap O L (algebraMap B O x) = algebraMap B L x :=
    fun x => IsLocalization.lift_eq hunit_L x
  haveI : IsScalarTower B O L := IsScalarTower.of_algebraMap_eq fun x => (htower x).symm
  haveI : IsFractionRing O L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.primeCompl O L
  haveI : IsScalarTower F O L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F B O, htower, ← IsScalarTower.algebraMap_apply F B L]
  have hOL_inj : Function.Injective (algebraMap O L) := IsFractionRing.injective O L
  have hXO_mem : algebraMap B O XB ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff O Q XB).mpr hXB_mem
  have hFB : ∀ c : F, algebraMap F B c = algebraMap F[X] B (Polynomial.C c) := fun c =>
    hBL_inj (by
      rw [← IsScalarTower.algebraMap_apply F B L, ← IsScalarTower.algebraMap_apply F[X] B L,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] L])
  refine ⟨O, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨algebraMap B O XB, hXO_mem, ?_⟩, ?_, ?_, ?_⟩
  · rw [htower]; exact (IsScalarTower.algebraMap_apply F[X] B L Polynomial.X).symm
  · -- residue field algebraic over `F`
    let m := IsLocalRing.maximalIdeal O
    letI : Field (O ⧸ m) := Ideal.Quotient.field m
    let res : O →ₐ[F] (O ⧸ m) := Ideal.Quotient.mkₐ F m
    have hres_ker : ∀ y : O, res y = 0 ↔ y ∈ m := fun y => Ideal.Quotient.eq_zero_iff_mem
    let ε : F[X] →+* F := Polynomial.evalRingHom 0
    have hcomp : ((res : O →+* (O ⧸ m)).comp ((algebraMap B O).comp (algebraMap F[X] B))) =
        (algebraMap F (O ⧸ m)).comp ε := by
      apply Polynomial.ringHom_ext
      · intro c
        change res (algebraMap B O (algebraMap F[X] B (Polynomial.C c))) =
          algebraMap F (O ⧸ m) (Polynomial.eval 0 (Polynomial.C c))
        rw [← hFB, ← IsScalarTower.algebraMap_apply F B O, AlgHom.commutes, Polynomial.eval_C]
      · change res (algebraMap B O XB) = algebraMap F (O ⧸ m) (Polynomial.eval 0 Polynomial.X)
        rw [Polynomial.eval_X, map_zero]
        exact (hres_ker _).mpr hXO_mem
    have hintB : ∀ b : B, IsIntegral F (res (algebraMap B O b)) := by
      intro b
      obtain ⟨q, hq_monic, hq⟩ := Algebra.IsIntegral.isIntegral (R := F[X]) b
      refine ⟨q.map ε, hq_monic.map ε, ?_⟩
      rw [Polynomial.eval₂_map, ← hcomp]
      have h2 := Polynomial.hom_eval₂ q (algebraMap F[X] B)
        ((res : O →+* (O ⧸ m)).comp (algebraMap B O)) b
      rw [hq, map_zero] at h2
      rw [RingHom.comp_assoc] at h2
      exact h2.symm
    intro x
    obtain ⟨⟨b, s⟩, hx⟩ := IsLocalization.surj Q.primeCompl x
    dsimp only at hx
    have hs_unit : IsUnit (algebraMap B O s.1) := IsLocalization.map_units O s
    have hres_s : res (algebraMap B O s.1) ≠ 0 := (hs_unit.map res).ne_zero
    have hresx : res x = res (algebraMap B O b) * (res (algebraMap B O s.1))⁻¹ := by
      rw [← hx, map_mul, mul_assoc, mul_inv_cancel₀ hres_s, mul_one]
    have hint : IsIntegral F (res x) := by
      rw [hresx]
      exact (hintB b).mul (hintB s.1).inv
    obtain ⟨p, hp_monic, hp⟩ := hint
    refine ⟨p, hp_monic, (hres_ker _).mp ?_⟩
    rw [← Polynomial.aeval_algHom_apply]
    exact hp
  · -- bounded poles
    intro D hadd hmul ⟨d₁, hd₁, hF⟩
    have hD0 : D 0 = 0 := by
      have := hadd 0 0
      rw [add_zero] at this
      exact left_eq_add.mp this
    have hD1 : D 1 = 0 := by
      have := hmul 1 1
      simp only [mul_one, one_mul] at this
      exact left_eq_add.mp this
    have hDneg : ∀ x, D (-x) = -D x := fun x => by
      have := hadd x (-x)
      rw [add_neg_cancel, hD0] at this
      exact eq_neg_of_add_eq_zero_right this.symm
    let R : Subring L := (algebraMap O L).range
    obtain ⟨s_mod, hs_mod⟩ := Module.Finite.fg_top (R := F[X]) (M := B)
    let s_gen : Finset B := insert XB s_mod
    have hsurj_gen : ∀ g : s_gen,
        ∃ r s : O, s ≠ 0 ∧ D (algebraMap B L g.1) * algebraMap O L s = algebraMap O L r := by
      intro g
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors O) (D (algebraMap B L g.1))
      exact ⟨r, s.1, mem_nonZeroDivisors_iff_ne_zero.mp s.2, hrs⟩
    choose r_fn s_fn hs_ne hrs_eq using hsurj_gen
    let d₂ : O := ∏ g : s_gen, s_fn g
    let d : O := d₁ * d₂
    have hd₂_ne : d₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hs_ne g
    have hd_ne : d ≠ 0 := mul_ne_zero hd₁ hd₂_ne
    let S : Subring L :=
      { carrier := {x | x ∈ R ∧ algebraMap O L d * D x ∈ R}
        mul_mem' := fun {x y} hx hy => ⟨R.mul_mem hx.1 hy.1, by
          have : algebraMap O L d * D (x * y) =
              x * (algebraMap O L d * D y) + y * (algebraMap O L d * D x) := by
            rw [hmul]; ring
          rw [this]
          exact R.add_mem (R.mul_mem hx.1 hy.2) (R.mul_mem hy.1 hx.2)⟩
        one_mem' := ⟨R.one_mem, by rw [hD1, mul_zero]; exact R.zero_mem⟩
        add_mem' := fun {x y} hx hy => ⟨R.add_mem hx.1 hy.1, by
          rw [hadd, mul_add]; exact R.add_mem hx.2 hy.2⟩
        zero_mem' := ⟨R.zero_mem, by rw [hD0, mul_zero]; exact R.zero_mem⟩
        neg_mem' := fun {x} hx => ⟨R.neg_mem hx.1, by
          rw [hDneg, mul_neg]; exact R.neg_mem hx.2⟩ }
    have hS_inv : ∀ y : L, y ∈ S → y⁻¹ ∈ R → y⁻¹ ∈ S := by
      intro y hy hyR
      refine ⟨hyR, ?_⟩
      by_cases hy0 : y = 0
      · rw [hy0, inv_zero, hD0, mul_zero]; exact R.zero_mem
      · have h1 := hmul y y⁻¹
        rw [mul_inv_cancel₀ hy0, hD1] at h1
        have h3 : y * D y⁻¹ = -(y⁻¹ * D y) := by linear_combination -h1
        have h2 : D y⁻¹ = -(y⁻¹ * y⁻¹ * D y) := by
          calc D y⁻¹ = y⁻¹ * (y * D y⁻¹) := by
                rw [← mul_assoc, inv_mul_cancel₀ hy0, one_mul]
            _ = y⁻¹ * (-(y⁻¹ * D y)) := by rw [h3]
            _ = -(y⁻¹ * y⁻¹ * D y) := by ring
        rw [h2]
        have : algebraMap O L d * -(y⁻¹ * y⁻¹ * D y) =
            -(y⁻¹ * y⁻¹ * (algebraMap O L d * D y)) := by ring
        rw [this]
        exact R.neg_mem (R.mul_mem (R.mul_mem hyR hyR) hy.2)
    have hB_R : ∀ b : B, algebraMap B L b ∈ R := fun b => ⟨algebraMap B O b, htower b⟩
    have hgen_S : ∀ g : s_gen, algebraMap B L g.1 ∈ S := by
      intro g
      refine ⟨hB_R g.1, ?_⟩
      obtain ⟨e, he⟩ : s_fn g ∣ d₂ := Finset.dvd_prod_of_mem _ (Finset.mem_univ g)
      have hde : d = d₁ * e * s_fn g := by
        change d₁ * d₂ = _
        rw [he]; ring
      have : algebraMap O L d * D (algebraMap B L g.1) =
          algebraMap O L (d₁ * e * r_fn g) := by
        rw [hde]
        simp only [map_mul]
        rw [← hrs_eq g]
        ring
      rw [this]
      exact ⟨_, rfl⟩
    have hF_S : ∀ c : F, algebraMap F L c ∈ S := by
      intro c
      refine ⟨⟨algebraMap F O c, (IsScalarTower.algebraMap_apply F O L c).symm⟩, ?_⟩
      obtain ⟨g, hg⟩ := hF c
      have hde : d = d₂ * d₁ := mul_comm _ _
      have : algebraMap O L d * D (algebraMap F L c) = algebraMap O L (d₂ * g) := by
        rw [hde]
        simp only [map_mul]
        rw [← hg]
        ring
      rw [this]
      exact ⟨_, rfl⟩
    have hXL : algebraMap F[X] L Polynomial.X ∈ S := by
      have := hgen_S ⟨XB, Finset.mem_insert_self _ _⟩
      rwa [← IsScalarTower.algebraMap_apply F[X] B L] at this
    have hP_S : ∀ p : F[X], algebraMap F[X] L p ∈ S := by
      intro p
      induction p using Polynomial.induction_on with
      | C a =>
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] L]
        exact hF_S a
      | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
      | monomial n a ih =>
        rw [pow_succ, ← mul_assoc, map_mul]
        exact S.mul_mem ih hXL
    have hB_S : ∀ b : B, algebraMap B L b ∈ S := by
      intro b
      have hb : b ∈ Submodule.span F[X] (s_mod : Set B) := by rw [hs_mod]; trivial
      induction hb using Submodule.span_induction with
      | mem x hx => exact hgen_S ⟨x, Finset.mem_insert_of_mem hx⟩
      | zero => rw [map_zero]; exact S.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
      | smul a x _ hx =>
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F[X] B L]
        exact S.mul_mem (hP_S a) hx
    have hO_S : ∀ x : O, algebraMap O L x ∈ S := by
      intro x
      obtain ⟨⟨b, s⟩, hx⟩ := IsLocalization.surj Q.primeCompl x
      dsimp only at hx
      obtain ⟨us, hus⟩ : IsUnit (algebraMap B O s.1) := IsLocalization.map_units O s
      have hsL : algebraMap B L s.1 ≠ 0 := (hunit_L s).ne_zero
      have hinv : algebraMap O L ((us⁻¹ : Oˣ) : O) = (algebraMap B L s.1)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          rw [← htower, ← hus, ← map_mul, Units.inv_mul, map_one])
      have hxL : algebraMap O L x = algebraMap B L b * (algebraMap B L s.1)⁻¹ := by
        rw [← htower b, ← hx, map_mul, htower, mul_assoc, mul_inv_cancel₀ hsL, mul_one]
      rw [hxL]
      exact S.mul_mem (hB_S b) (hS_inv _ (hB_S s.1) ⟨_, hinv⟩)
    exact ⟨d, hd_ne, fun f => by
      obtain ⟨g, hg⟩ := (hO_S f).2
      exact ⟨g, hg.symm⟩⟩
  · -- the valuation ring of `v`
    intro x hx
    by_cases hx0 : x = 0
    · exact ⟨0, by rw [hx0, map_zero]⟩
    rcases ValuationRing.isInteger_or_isInteger O x with ⟨o, ho⟩ | ⟨o, ho⟩
    · exact ⟨o, ho⟩
    · by_cases hu : IsUnit o
      · obtain ⟨w, rfl⟩ := hu
        refine ⟨((w⁻¹ : Oˣ) : O), ?_⟩
        have h1 : algebraMap O L (w : O) * algebraMap O L ((w⁻¹ : Oˣ) : O) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        rw [ho] at h1
        have := eq_inv_of_mul_eq_one_right h1
        rwa [inv_inv] at this
      · exfalso
        have hom : o ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal o).mpr hu
        obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj Q.primeCompl o
        dsimp only at hbs
        have hbQ : b ∈ Q := (IsLocalization.AtPrime.to_map_mem_maximal_iff O Q b).mp
          (hbs ▸ Ideal.mul_mem_right _ _ hom)
        have hs1 : v (algebraMap B L s.1) = 1 :=
          le_antisymm (hBv s.1) (not_lt.mp (show ¬ v (algebraMap B L s.1) < 1 from s.2))
        have h2 : algebraMap O L o * algebraMap B L s.1 = algebraMap B L b := by
          rw [← htower, ← htower, ← map_mul, hbs]
        have h3 : v x⁻¹ < 1 := by
          have h4 := congrArg v h2
          rw [map_mul, hs1, mul_one, ho] at h4
          rw [h4]; exact hbQ
        have hvx0 : 0 < v x := zero_lt_iff.mpr ((map_ne_zero v).mpr hx0)
        rw [map_inv₀] at h3
        exact absurd ((one_le_inv₀ hvx0).mpr hx) (not_le.mpr h3)

end CurveOverField

section Main

variable {K : Type v} {L : Type u} [Field K] [Field L] [Algebra K L]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1600000 in
/-- **Divisorial place inside a valuation ring (`0 sorry`).** Let `L = K(S)` be finitely generated
of transcendence degree two in characteristic zero, `τ` transcendental over `K`, `g ≠ 0`, and `v` a
valuation of `L` with `v ≤ 1` on `K(τ)` and `v g < 1`. Then there is a divisorial place with
`T = {τ}`, the given `g`, whose valuation ring contains that of `v`. -/
theorem exists_divisorialPlace_val [CharZero K] (S : Set L) (hSfin : S.Finite)
    (hS : IntermediateField.adjoin K S = ⊤) (h2 : Algebra.trdeg K L = 2)
    (τ g : L) (hτ : Transcendental K τ) (hg0 : g ≠ 0)
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
    (hvF : ∀ x ∈ IntermediateField.adjoin K ({τ} : Set L), v x ≤ 1) (hvg : v g < 1) :
    ∃ P : DivisorialPlace K L, P.g = g ∧ P.T = {τ} ∧
      ∀ x : L, v x ≤ 1 → ∃ o : P.O, algebraMap P.O L o = x := by
  classical
  have key : ∃ T : Set L, T = {τ} ∧ T.Finite ∧ g ∉ T ∧
      IsTranscendenceBasis K ((↑) : ↥(insert g T) → L) ∧
      Transcendental (IntermediateField.adjoin K T) g ∧
      ∀ y : L, IsAlgebraic (Algebra.adjoin K (insert g T)) y := by
    have hv1 : ∀ x ∈ IntermediateField.adjoin K ({τ} : Set L), x ≠ 0 → v x = 1 := by
      intro x hx hx0
      refine le_antisymm (hvF x hx) ?_
      have h1 := hvF x⁻¹ (inv_mem hx)
      rw [map_inv₀] at h1
      exact (inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hx0))).mp h1
    have htr : Transcendental (IntermediateField.adjoin K ({τ} : Set L)) g := by
      intro halgF
      have hint : IsIntegral (IntermediateField.adjoin K ({τ} : Set L)) g := halgF.isIntegral
      have hc0 := minpoly.coeff_zero_ne_zero hint hg0
      have hz := minpoly.aeval (IntermediateField.adjoin K ({τ} : Set L)) g
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', pow_zero] at hz
      have hlt : v (∑ i ∈ Finset.range (minpoly (IntermediateField.adjoin K ({τ} : Set L)) g).natDegree,
          (minpoly (IntermediateField.adjoin K ({τ} : Set L)) g).coeff (i + 1) • g ^ (i + 1)) < 1 := by
        refine v.map_sum_lt one_ne_zero fun i _ => ?_
        rw [Algebra.smul_def, map_mul, map_pow]
        have h1 : v (algebraMap (IntermediateField.adjoin K ({τ} : Set L)) L
            ((minpoly (IntermediateField.adjoin K ({τ} : Set L)) g).coeff (i + 1))) ≤ 1 :=
          hvF _ (SetLike.coe_mem _)
        have h3 : v g ^ (i + 1) < 1 := pow_lt_one₀ zero_le hvg (Nat.succ_ne_zero i)
        exact lt_of_le_of_lt (mul_le_mul' h1 le_rfl) (by rwa [one_mul])
      have h5 : v (algebraMap (IntermediateField.adjoin K ({τ} : Set L)) L
          ((minpoly (IntermediateField.adjoin K ({τ} : Set L)) g).coeff 0)) = 1 :=
        hv1 _ (SetLike.coe_mem _) (fun h => hc0 (Subtype.ext h))
      rw [Algebra.smul_def, mul_one] at hz
      have h6 := eq_neg_of_add_eq_zero_right hz
      rw [h6, Valuation.map_neg] at h5
      exact absurd h5 (ne_of_lt hlt)
    have hgτ : g ∉ ({τ} : Set L) := by
      intro h
      rw [Set.mem_singleton_iff] at h
      exact htr (h ▸ isAlgebraic_algebraMap
        (⟨τ, IntermediateField.subset_adjoin K _ rfl⟩ : IntermediateField.adjoin K ({τ} : Set L)))
    have hτi : AlgebraicIndepOn K id ({τ} : Set L) :=
      (algebraicIndependent_singleton_iff (⟨τ, rfl⟩ : ({τ} : Set L))).mpr hτ
    have hins : AlgebraicIndepOn K id (insert g ({τ} : Set L)) := by
      refine hτi.insert ?_
      rw [Set.image_id]
      intro h
      exact htr (h.tower_top_of_subalgebra_le
        (B := (IntermediateField.adjoin K ({τ} : Set L)).toSubalgebra)
        (IntermediateField.algebra_adjoin_le_adjoin K _))
    have hcard : Cardinal.mk ↥(insert g ({τ} : Set L)) = 2 := by
      rw [Cardinal.mk_insert hgτ, Cardinal.mk_singleton]; exact one_add_one_eq_two
    have hbasis : IsTranscendenceBasis K ((↑) : ↥(insert g ({τ} : Set L)) → L) :=
      AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le hins
        (by rw [h2]; exact Cardinal.ofNat_lt_aleph0) (by rw [h2, hcard])
    refine ⟨{τ}, rfl, Set.finite_singleton τ, hgτ, hbasis, htr, fun y => ?_⟩
    have h1 : IsAlgebraic (Algebra.adjoin K (Set.range ((↑) : ↥(insert g ({τ} : Set L)) → L))) y :=
      hbasis.isAlgebraic.isAlgebraic y
    rwa [Subtype.range_coe] at h1
  obtain ⟨T, hTdef, hTfin, hgT, hbasis, htr, halg⟩ := key
  let F := IntermediateField.adjoin K T
  let φ : F[X] →ₐ[F] L := Polynomial.aeval g
  letI : Algebra F[X] L := φ.toRingHom.toAlgebra
  haveI : IsScalarTower F F[X] L := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hφ_inj : Function.Injective (algebraMap F[X] L) := transcendental_iff_injective.mp htr
  let K0 := FractionRing F[X]
  let ιK0 : K0 →+* L := IsFractionRing.lift hφ_inj
  letI : Algebra K0 L := ιK0.toAlgebra
  haveI : IsScalarTower F[X] K0 L := IsScalarTower.of_algebraMap_eq fun p =>
    (IsFractionRing.lift_algebraMap hφ_inj p).symm
  have hφX : algebraMap F[X] L Polynomial.X = g := Polynomial.aeval_X _
  have hφC : ∀ c : F, algebraMap F[X] L (Polynomial.C c) = (c : L) := fun c =>
    Polynomial.aeval_C _ c
  haveI : FiniteDimensional K0 L := by
    have halgFX : ∀ y : L, IsAlgebraic F[X] y := by
      intro y
      let φK : F[X] →ₐ[K] L := φ.restrictScalars K
      have hle : Algebra.adjoin K (insert g T) ≤ φK.range := by
        refine Algebra.adjoin_le ?_
        rintro x (rfl | hx)
        · exact ⟨Polynomial.X, hφX⟩
        · exact ⟨Polynomial.C ⟨x, IntermediateField.subset_adjoin K T hx⟩, hφC _⟩
      have h2 : IsAlgebraic φK.range y := (halg y).tower_top_of_subalgebra_le hle
      exact IsAlgebraic.of_ringHom_of_comp_eq (f := φK.rangeRestrict) (g := RingHom.id L)
        (a := y) h2 φK.rangeRestrict_surjective Function.injective_id (by ext <;> rfl)
    have hint : ∀ y : L, IsIntegral K0 y := fun y =>
      isAlgebraic_iff_isIntegral.mp ((IsFractionRing.isAlgebraic_iff F[X] K0 L).mp (halgFX y))
    haveI : Finite S := hSfin.to_subtype
    haveI : FiniteDimensional K0 (IntermediateField.adjoin K0 S) :=
      IntermediateField.finiteDimensional_adjoin fun y _ => hint y
    have hall : ∀ y ∈ IntermediateField.adjoin K S, y ∈ IntermediateField.adjoin K0 S := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem x hx => exact IntermediateField.subset_adjoin _ _ hx
      | algebraMap c =>
        have hc : algebraMap K L c =
            algebraMap K0 L (algebraMap F[X] K0 (Polynomial.C (algebraMap K F c))) := by
          rw [← IsScalarTower.algebraMap_apply F[X] K0 L, hφC]
          rfl
        rw [hc]
        exact IntermediateField.algebraMap_mem _ _
      | add x y _ _ hx hy => exact add_mem hx hy
      | inv x _ hx => exact inv_mem hx
      | mul x y _ _ hx hy => exact mul_mem hx hy
    have htop : IntermediateField.adjoin K0 S = ⊤ :=
      eq_top_iff.mpr fun y _ => hall y (hS ▸ IntermediateField.mem_top)
    haveI : FiniteDimensional K0 ↥(⊤ : IntermediateField K0 L) := htop ▸ inferInstance
    exact LinearEquiv.finiteDimensional
      (IntermediateField.topEquiv (F := K0) (E := L)).toLinearEquiv
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hvFT : ∀ x ∈ IntermediateField.adjoin K T, v x ≤ 1 := by rw [hTdef]; exact hvF
  have hvP : ∀ p : F[X], v (algebraMap F[X] L p) ≤ 1 := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => rw [hφC]; exact hvFT _ a.2
    | add p q hp hq => rw [map_add]; exact (v.map_add_le hp hq)
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, hφX]
      exact le_trans (mul_le_mul' ih (le_of_lt hvg)) (by rw [one_mul])
  obtain ⟨O, _, _, _, _, _, _, _, hgO, hres, hbddO, hVO⟩ :=
    exists_dvr_over_X_val (F := F) (L := L) v hvP (by rw [hφX]; exact hvg)
  letI : Algebra K O := ((algebraMap F O).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K O L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K F O, ← IsScalarTower.algebraMap_apply F O L,
      ← IsScalarTower.algebraMap_apply K F L]
  have hF_R : ∀ x ∈ F, ∃ w : O, algebraMap O L w = x := fun x hx =>
    ⟨algebraMap F O ⟨x, hx⟩, (IsScalarTower.algebraMap_apply F O L _).symm⟩
  refine ⟨{ O := O, T := T, g := g, hT_fin := hTfin, hg_notMem := hgT, hbasis := hbasis,
            hg_mem := ?_, hT_units := ?_, hres_alg := ?_, hbdd := ?_ }, rfl, hTdef, hVO⟩
  · obtain ⟨y, hy, hyX⟩ := hgO
    exact ⟨y, hy, hyX.trans hφX⟩
  · intro x hx hx0
    refine ⟨algebraMap F O ⟨x, hx⟩, ?_, (IsScalarTower.algebraMap_apply F O L _).symm⟩
    have hne : (⟨x, hx⟩ : F) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    exact (IsUnit.mk0 _ hne).map (algebraMap F O)
  · intro x
    obtain ⟨p, hp, hmem⟩ := hres x
    exact ⟨p, hp, Polynomial.aeval x p, hmem, (Polynomial.aeval_algebraMap_apply L x p).symm⟩
  · intro D
    refine hbddO D D.map_add (fun x y => by rw [D.leibniz, smul_eq_mul, smul_eq_mul]) ?_
    -- bounded poles on `F = K(T)`
    let R : Subring L := (algebraMap O L).range
    have hsurj : ∀ t : hTfin.toFinset,
        ∃ r s : O, s ≠ 0 ∧ D t.1 * algebraMap O L s = algebraMap O L r := by
      intro t
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors O) (D t.1)
      exact ⟨r, s.1, mem_nonZeroDivisors_iff_ne_zero.mp s.2, hrs⟩
    choose r_fn s_fn hs_ne hrs_eq using hsurj
    let d : O := ∏ t : hTfin.toFinset, s_fn t
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => hs_ne t
    have key : ∀ x ∈ F, algebraMap O L d * D x ∈ R := by
      intro x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem t ht =>
        let t' : hTfin.toFinset := ⟨t, hTfin.mem_toFinset.mpr ht⟩
        obtain ⟨e, he⟩ : s_fn t' ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ t')
        refine ⟨e * r_fn t', ?_⟩
        rw [he, map_mul, map_mul, ← hrs_eq t']
        ring
      | algebraMap c => rw [D.map_algebraMap, mul_zero]; exact R.zero_mem
      | add x y _ _ hx hy => rw [map_add, mul_add]; exact R.add_mem hx hy
      | inv x hxF hx =>
        obtain ⟨w, hw⟩ := hF_R x⁻¹ (inv_mem hxF)
        have : algebraMap O L d * D x⁻¹ = -(x⁻¹ ^ 2 * (algebraMap O L d * D x)) := by
          rw [D.leibniz_inv, smul_eq_mul]; ring
        rw [this, ← hw]
        exact R.neg_mem (R.mul_mem (R.pow_mem ⟨w, rfl⟩ 2) hx)
      | mul x y hxF hyF hx hy =>
        obtain ⟨wx, hwx⟩ := hF_R x hxF
        obtain ⟨wy, hwy⟩ := hF_R y hyF
        have : algebraMap O L d * D (x * y) =
            x * (algebraMap O L d * D y) + y * (algebraMap O L d * D x) := by
          rw [D.leibniz, smul_eq_mul, smul_eq_mul]; ring
        rw [this]
        exact R.add_mem (R.mul_mem ⟨wx, hwx⟩ hy) (R.mul_mem ⟨wy, hwy⟩ hx)
    refine ⟨d, hd_ne, fun c => ?_⟩
    obtain ⟨w, hw⟩ := key (algebraMap F L c) c.2
    exact ⟨w, hw.symm⟩

end Main

end DimTwoDivisor

end Saari.EqualMass
