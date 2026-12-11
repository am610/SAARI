import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
A nonconstant rational function is not integral over at least one chart
in projective coordinates. A valuation ring which excludes the function
contains the ratios on any chart with maximal coordinate valuation.
-/
namespace SaariVerification

noncomputable section

open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private theorem transcendental_of_outside_constants [IsAlgClosed k] {x : K}
    (hx : x ∉ Set.range (algebraMap k K)) : Transcendental k x := by
  intro ha
  let F := IntermediateField.adjoin k {x}
  letI : Algebra.IsAlgebraic k F := IntermediateField.isAlgebraic_adjoin_simple ha.isIntegral
  have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic F
  have hm : x ∈ F := IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
  rw [h] at hm
  exact hx hm

private theorem exists_valuationSubring_excluding {x : K} (hx : Transcendental k x)
    (hx₀ : x ≠ 0) :
    ∃ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) ∧ x ∉ V := by
  let p := RingHom.ker (Polynomial.evalRingHom (0 : k))
  letI : p.IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime p
  let a : k[X] →ₐ[k] K := aeval x⁻¹
  have ha : Function.Injective a :=
    transcendental_iff_injective.mp (fun h => hx (IsAlgebraic.inv_iff.mp h))
  have hUnits (s : p.primeCompl) : IsUnit (a s) := by
    rw [isUnit_iff_ne_zero]
    exact (map_ne_zero_iff a ha).mpr (fun e => s.property (e ▸ p.zero_mem))
  let g : R →+* K := IsLocalization.lift (M := p.primeCompl) hUnits
  have hg (v : k[X]) : g (algebraMap k[X] R v) = a v := IsLocalization.lift_eq hUnits v
  obtain ⟨V, hV, hLocal⟩ := IsLocalRing.exists_factor_valuationRing g
  refine ⟨V, ?_, ?_⟩
  · intro c
    simpa only [hg, a, aeval_C] using hV (algebraMap k[X] R (Polynomial.C c))
  · intro hxV
    let w := algebraMap k[X] R X
    have hw : ¬ IsUnit w := by
      intro hu
      have h := (IsLocalization.AtPrime.isUnit_to_map_iff R p X).mp hu
      exact h (by simp [p, RingHom.mem_ker])
    let f : R →+* V := g.codRestrict V.toSubring hV
    letI : IsLocalHom f := hLocal
    apply hw (isUnit_of_map_unit f w ?_)
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨x, hxV⟩, ?_⟩
    apply Subtype.ext
    change g w * x = 1
    rw [hg, show a X = x⁻¹ from aeval_X _, inv_mul_cancel₀ hx₀]

/-- The affine coordinate ring of one of the given projective coordinate
    charts fails to contain the nonconstant rational function in its
    integral closure. -/
theorem exists_chart_where_not_integral [IsAlgClosed k] {ι : Type*} [Fintype ι]
    (coords : ι → K) (hCoords : ∃ e, coords e ≠ 0) {x : K}
    (hx : x ∉ Set.range (algebraMap k K)) :
    ∃ j, coords j ≠ 0 ∧
      ¬ IsIntegral (Algebra.adjoin k (Set.range (fun i => coords i / coords j))) x := by
  have hx₀ : x ≠ 0 := fun e => hx ⟨0, by simpa using e.symm⟩
  obtain ⟨V, hV, hNot⟩ := exists_valuationSubring_excluding (transcendental_of_outside_constants hx) hx₀
  obtain ⟨e, he⟩ := hCoords
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (coords i))
    ⟨e, Finset.mem_univ e⟩
  have hne : coords j ≠ 0 := by
    intro h
    have he' := hj e (Finset.mem_univ e)
    rw [h, map_zero] at he'
    exact he ((map_eq_zero V.valuation).mp (le_antisymm he' zero_le'))
  let R := Algebra.adjoin k (Set.range (fun i => coords i / coords j))
  have hR (z : R) : z.val ∈ V := by
    apply Algebra.adjoin_induction (p := fun a _ => a ∈ V) _ _ _ _ z.property
    · rintro _ ⟨i, rfl⟩
      obtain ⟨a, ha⟩ := (V.valuation_le_iff (coords i) (coords j)).mp
        (hj i (Finset.mem_univ i))
      change coords i / coords j ∈ V
      rw [div_eq_of_eq_mul hne ha.symm]
      exact a.property
    · exact hV
    · exact fun _ _ _ _ ha hb => V.add_mem _ _ ha hb
    · exact fun _ _ _ _ ha hb => V.mul_mem _ _ ha hb
  refine ⟨j, hne, ?_⟩
  intro hi
  letI : Algebra R V := (R.val.toRingHom.codRestrict V.toSubring hR).toAlgebra
  letI : IsScalarTower R V K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hInt : Valuation.Integers V.valuation V :=
    ⟨Subtype.val_injective, V.valuation_le_one,
      fun {r} h => ⟨⟨r, V.mem_of_valuation_le_one _ h⟩, rfl⟩⟩
  exact hNot (V.mem_of_valuation_le_one x (hInt.mem_of_integral hi.tower_top))

end
end SaariVerification
