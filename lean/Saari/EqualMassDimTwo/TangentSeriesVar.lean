import Saari.EqualMassDimTwo.TangentCount
import Saari.EqualMassDimTwo.TangentSeriesAdjacent

/-!
# Equal-Mass (`no_dim_two`): the variation hypotheses `hvar` (`0 sorry`)

The series-level local exclusions of the tangential flow box need "the limiting configuration is
not constant along the divisor" (`hvar` of TeX Sections 4.5, 4.12, 4.13). The common source is

* `TangentInertialModel.VarZ`: not all limiting squared distances
  `(P_i - P_j)(M_i - M_j)` are `d`-constant.

It is invariant under relabelling and under the exchange of the circular components, it implies
the `hvar` of `TangentInertialModel.hAdjacent`, and it is PROVED for the real model at a place whose
distance image is a curve (`DimTwoCount.HasDistanceCurve`): `varZ_of_distanceCurve`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

section Var

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

/-- **Nonconstant limiting distance image**: not all limiting squared distances are constant. -/
def VarZ : Prop := ¬ ∀ i j : Fin 4, P.d ((T.Pc i - T.Pc j) * (T.Mc i - T.Mc j)) = 0

omit [CharZero C] in
theorem varZ_relabel (σ : Equiv.Perm (Fin 4)) : (T.relabel σ).VarZ ↔ T.VarZ := by
  unfold VarZ
  refine not_congr ⟨fun h i j => ?_, fun h i j => h (σ i) (σ j)⟩
  have := h (σ.symm i) (σ.symm j)
  simpa only [relabel_Pc, relabel_Mc, Equiv.apply_symm_apply] using this

omit [CharZero C] in
theorem varZ_swap : T.swap.VarZ ↔ T.VarZ := by
  unfold VarZ
  refine not_congr ⟨fun h i j => ?_, fun h i j => ?_⟩
  · have := h i j
    simp only [swap_Pc, swap_Mc] at this
    rwa [mul_comm]
  · simp only [swap_Pc, swap_Mc]
    rw [mul_comm]; exact h i j

omit [CharZero C] in
/-- `VarZ` gives the `hvar` of Section 4.5 (`TangentInertialModel.hAdjacent`). -/
theorem VarZ.hvar_adjacent {T : TangentInertialModel P m} (h : T.VarZ) :
    ¬ ∀ i j : Fin 4, P.d (T.Pc i - T.Pc j) = 0 ∧ P.d (T.Mc i - T.Mc j) = 0 := by
  intro hc
  refine h fun i j => ?_
  rw [Derivation.leibniz, (hc i j).1, (hc i j).2, smul_zero, smul_zero, add_zero]

omit [CharZero C] in
/-- `VarZ` excludes constant limiting coordinates. -/
theorem VarZ.not_const {T : TangentInertialModel P m} (h : T.VarZ) :
    ¬ ((∀ i, P.d (T.Pc i) = 0) ∧ ∀ i, P.d (T.Mc i) = 0) := by
  rintro ⟨hP, hM⟩
  refine h.hvar_adjacent fun i j => ?_
  rw [map_sub, map_sub, hP, hP, hM, hM, sub_zero]
  exact ⟨rfl, rfl⟩

/-- **`hAdjacent` of `no_complementary_pole`** from `VarZ`. -/
theorem hAdjacent_of_varZ [DecidableEq F] (h : T.VarZ) :
    maskCount (fun e => eqMask T.Pc e || eqMask T.Mc e) = 2 →
      (∃ e f : Fin 6, f ≠ e ∧ f ≠ compEdge e ∧ (eqMask T.Pc e || eqMask T.Mc e) = true ∧
        (eqMask T.Pc f || eqMask T.Mc f) = true) → False :=
  T.hAdjacent h.hvar_adjacent

end TangentInertialModel

end Var

end DimTwoTangent

namespace DimTwoCount

open Finset DimTwoTangent DimTwoGraphs DimTwoDivisor

variable {M : DimTwoSurfaceModel} {F : Type*} [Field F] [Algebra ℂ F]

/-- **`VarZ` for the real model**: at a place whose projective signed-distance image is a curve,
the limiting squared distances of the inertial flow-box model are not all constant
(TeX Section `sec:d2-forced-tangency` "at finite shape its distance image is a curve"). -/
theorem varZ_of_distanceCurve {P : DivisorialPlace ℂ M.L} (hcurve : HasDistanceCurve M P)
    (FB : TangentFlowBox ℂ F M.D) (hord : OrderClause P FB)
    (T : TangentInertialModel FB.toFlowCoeff FB.m) (hT : ∀ e, T.rr e = FB.emb (M.r e)) :
    T.VarZ := by
  intro hall
  have hZ : ∀ e, FB.emb (M.Z e) = T.Zs e := by
    intro e
    have h1 : FB.emb (M.Z e) * T.rr e ^ 2 = 1 := by
      rw [hT, ← map_pow, ← map_mul, M.hZr_inv, map_one]
    have h2 : T.rr e ^ 2 * T.Zs e = 1 := T.hZr e
    linear_combination (T.Zs e) * h1 - (FB.emb (M.Z e)) * h2
  have hZc : ∀ e, ∃ c : ℂ, (FB.emb (M.Z e)).coeff 0 = algebraMap ℂ F c := by
    intro e
    rw [hZ, T.coeff_Zs]
    obtain ⟨c, hc⟩ := FB.toFlowCoeff.const _ (hall (sqDistPair e).2 (sqDistPair e).1)
    exact ⟨c, hc.symm⟩
  have hdreg : ∀ e, 0 ≤ (FB.emb (M.r e)⁻¹).orderTop := fun e =>
    orderTop_nonneg_of_sq (by rw [← map_pow, dist_sq, hZ]; exact T.Zs_reg e)
  have hdc : ∀ e, ∃ c : ℂ, (FB.emb (M.r e)⁻¹).coeff 0 = algebraMap ℂ F c := by
    intro e
    obtain ⟨c, hc⟩ := hZc e
    refine const_of_sq FB.toFlowCoeff (a := c) ?_
    rw [pow_two, ← coeff_zero_mul_of_reg (hdreg e) (hdreg e), ← map_mul, ← pow_two, dist_sq, hc]
  have hwreg : ∀ k, 0 ≤ (FB.emb (projCoord M k)).orderTop ∧
      ∃ c : ℂ, (FB.emb (projCoord M k)).coeff 0 = algebraMap ℂ F c := by
    intro k
    cases k with
    | none =>
      have h1 : FB.emb (projCoord M none) = HahnSeries.C (algebraMap ℂ F 1) := by
        rw [← FB.emb_const, map_one]; rfl
      rw [h1]
      exact ⟨orderTop_C_nonneg _, 1, by rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]⟩
    | some e => exact ⟨hdreg e, hdc e⟩
  obtain ⟨i₀, hreg, τ, hτT, hτ⟩ := hcurve
  have hW0 := projCoord_ne_zero M i₀
  have hinvreg : 0 ≤ (FB.emb (projCoord M i₀)⁻¹).orderTop := by
    obtain ⟨y, hy⟩ := hreg none
    have := hord.reg y
    rw [hy] at this
    have h1 : projCoord M none / projCoord M i₀ = (projCoord M i₀)⁻¹ := by
      rw [div_eq_mul_inv]; exact one_mul _
    rwa [h1] at this
  obtain ⟨cW, hcW⟩ := (hwreg i₀).2
  have hmul : (FB.emb (projCoord M i₀)).coeff 0 * (FB.emb (projCoord M i₀)⁻¹).coeff 0 = 1 := by
    rw [← coeff_zero_mul_of_reg (hwreg i₀).1 hinvreg, ← map_mul, mul_inv_cancel₀ hW0, map_one]
    simp
  have hinvc : (FB.emb (projCoord M i₀)⁻¹).coeff 0 = algebraMap ℂ F cW⁻¹ := by
    rw [map_inv₀ (algebraMap ℂ F), ← hcW]; exact eq_inv_of_mul_eq_one_right hmul
  refine chart_not_all_const hord hreg hτT hτ fun k => ?_
  obtain ⟨ck, hck⟩ := (hwreg k).2
  refine ⟨ck * cW⁻¹, ?_⟩
  rw [div_eq_mul_inv, map_mul, coeff_zero_mul_of_reg (hwreg k).1 hinvreg, hck, hinvc, map_mul]

end DimTwoCount
end Saari.EqualMass
