import Saari.EqualMassDimTwo.Closure
import Saari.EqualMassDimTwo.TangentCriticalFinalAttached
import Saari.EqualMassDimTwo.TangentCriticalStar

/-!
# Equal-Mass (`no_dim_two`): pattern `C` in closure form (`0 sorry`)

`FinitePatternExclusion PatternC` (TeX Sections 4.16-4.17, attached nontrue triangle) from NAMED
open statements, each with the quantifier prefix of `FinitePatternExclusion` followed by the
canonical relabelling `T'` of the model (`AttachedCanonicalClause`):

* `AttachedAlgHyp`    : the two algebraicity clauses of the critical system (all four orders `s`,
  `2 m = 5 s`);
* `AttachedOneMaxHyp` : the series-level reduction for the order patterns "attached edge and
  exactly one triangle edge maximal" (TeX Section `sec:d2-tangent-attached`).

Derived here: `hvar` (`p/q` nonconstant) from `VarZ` in the canonical labelling
(`TangentInertialModel.hvar_attached`, pure algebra of the centre of mass and the unit inertia), and
`hstar` from `criticalStarExclusion`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

section VarAttached

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

set_option linter.unusedSimpArgs false in
omit [CharZero C] in
/-- With the triangle `{0,1,2}` degenerate in `Y` and the edge `{0,3}` degenerate in `X`, all
limiting squared distances are constant as soon as the two exterior ones are. -/
theorem attached_varZ_algebra (d : Derivation C F F) (X Y : Fin 4 → F) (E1 : Y 1 = Y 0)
    (E2 : Y 2 = Y 0) (E3 : X 3 = X 0) (hp : d ((X 1 - X 0) * (Y 3 - Y 0)) = 0)
    (hq : d ((X 2 - X 0) * (Y 3 - Y 0)) = 0) :
    ∀ i j : Fin 4, d ((X i - X j) * (Y i - Y j)) = 0 := by
  have h00 : d ((X 0 - X 0) * (Y 0 - Y 0)) = 0 := by rw [sub_self, zero_mul, map_zero]
  have h01 : d ((X 0 - X 1) * (Y 0 - Y 1)) = 0 := by
    have e : Y 0 - Y 1 = 0 := by simp only [E1, E2, sub_self]
    rw [e, mul_zero, map_zero]
  have h02 : d ((X 0 - X 2) * (Y 0 - Y 2)) = 0 := by
    have e : Y 0 - Y 2 = 0 := by simp only [E1, E2, sub_self]
    rw [e, mul_zero, map_zero]
  have h03 : d ((X 0 - X 3) * (Y 0 - Y 3)) = 0 := by
    have e : X 0 - X 3 = 0 := by rw [E3, sub_self]
    rw [e, zero_mul, map_zero]
  have h10 : d ((X 1 - X 0) * (Y 1 - Y 0)) = 0 := by
    have e : Y 1 - Y 0 = 0 := by simp only [E1, E2, sub_self]
    rw [e, mul_zero, map_zero]
  have h11 : d ((X 1 - X 1) * (Y 1 - Y 1)) = 0 := by rw [sub_self, zero_mul, map_zero]
  have h12 : d ((X 1 - X 2) * (Y 1 - Y 2)) = 0 := by
    have e : Y 1 - Y 2 = 0 := by simp only [E1, E2, sub_self]
    rw [e, mul_zero, map_zero]
  have h13 : d ((X 1 - X 3) * (Y 1 - Y 3)) = 0 := by
    have e : (X 1 - X 3) * (Y 1 - Y 3) = -((X 1 - X 0) * (Y 3 - Y 0)) := by
      rw [E3, E1]; ring
    rw [e, map_neg, hp, neg_zero]
  have h20 : d ((X 2 - X 0) * (Y 2 - Y 0)) = 0 := by
    have e : Y 2 - Y 0 = 0 := by simp only [E1, E2, sub_self]
    rw [e, mul_zero, map_zero]
  have h21 : d ((X 2 - X 1) * (Y 2 - Y 1)) = 0 := by
    have e : Y 2 - Y 1 = 0 := by simp only [E1, E2, sub_self]
    rw [e, mul_zero, map_zero]
  have h22 : d ((X 2 - X 2) * (Y 2 - Y 2)) = 0 := by rw [sub_self, zero_mul, map_zero]
  have h23 : d ((X 2 - X 3) * (Y 2 - Y 3)) = 0 := by
    have e : (X 2 - X 3) * (Y 2 - Y 3) = -((X 2 - X 0) * (Y 3 - Y 0)) := by
      rw [E3, E2]; ring
    rw [e, map_neg, hq, neg_zero]
  have h30 : d ((X 3 - X 0) * (Y 3 - Y 0)) = 0 := by
    have e : X 3 - X 0 = 0 := by rw [E3, sub_self]
    rw [e, zero_mul, map_zero]
  have h31 : d ((X 3 - X 1) * (Y 3 - Y 1)) = 0 := by
    have e : (X 3 - X 1) * (Y 3 - Y 1) = -((X 1 - X 0) * (Y 3 - Y 0)) := by
      rw [E3, E1]; ring
    rw [e, map_neg, hp, neg_zero]
  have h32 : d ((X 3 - X 2) * (Y 3 - Y 2)) = 0 := by
    have e : (X 3 - X 2) * (Y 3 - Y 2) = -((X 2 - X 0) * (Y 3 - Y 0)) := by
      rw [E3, E2]; ring
    rw [e, map_neg, hq, neg_zero]
  have h33 : d ((X 3 - X 3) * (Y 3 - Y 3)) = 0 := by rw [sub_self, zero_mul, map_zero]
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h02 | exact h03 | exact h10 | exact h11 | exact h12 | exact h13 | exact h20 | exact h21 | exact h22 | exact h23 | exact h30 | exact h31 | exact h32 | exact h33

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

/-- the canonical labelling of pattern `C`: triangle `{0,1,2}` (equal limiting minus coordinates),
attached edge `{0,3}` (equal limiting plus coordinates). -/
def AttachedCanonical : Prop :=
  T.Mc 1 = T.Mc 0 ∧ T.Mc 2 = T.Mc 0 ∧ T.Pc 3 = T.Pc 0 ∧ T.Pc 1 ≠ T.Pc 0 ∧ T.Pc 2 ≠ T.Pc 0 ∧
    T.Pc 2 ≠ T.Pc 1 ∧ T.Mc 3 ≠ T.Mc 0

omit [CharZero C] in
/-- algebra of the canonical labelling: `P₃ w = 1` and `p + q = -4 P₃`. -/
theorem attached_frame_algebra (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0)
    (hP3 : T.Pc 3 = T.Pc 0) :
    T.Pc 3 * (T.Mc 3 - T.Mc 0) = 1 ∧ (T.Pc 1 - T.Pc 0) + (T.Pc 2 - T.Pc 0) = -4 * T.Pc 3 := by
  have hx := T.sum_Pc
  have hy := T.sum_Mc
  have hI := T.sum_Pc_mul_Mc
  rw [Fin.sum_univ_four] at hx hy hI
  constructor
  · linear_combination hI - T.Mc 0 * hx - T.Pc 1 * hM1 - T.Pc 2 * hM2
  · linear_combination hx + 3 * hP3

/-- **`hvar` of Section 4.16 from `VarZ`** (canonical labelling): if `p/q` were constant, then
`p w = -4 (p/q)/(p/q + 1)` and `q w = -4/(p/q + 1)` would be constant, hence all limiting squared
distances. No dynamics is used. -/
theorem hvar_attached (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0) (hP3 : T.Pc 3 = T.Pc 0)
    (hp2 : T.Pc 2 ≠ T.Pc 0) (h : T.VarZ) :
    P.d ((T.Pc 1 - T.Pc 0) / (T.Pc 2 - T.Pc 0)) ≠ 0 := by
  intro hd
  obtain ⟨hxw, hpq⟩ := T.attached_frame_algebra hM1 hM2 hP3
  obtain ⟨c, hc⟩ := P.const _ hd
  have hq0 : T.Pc 2 - T.Pc 0 ≠ 0 := sub_ne_zero.mpr hp2
  have hx0 : T.Pc 3 ≠ 0 := left_ne_zero_of_mul_eq_one hxw
  have hp : T.Pc 1 - T.Pc 0 = algebraMap C F c * (T.Pc 2 - T.Pc 0) := by
    rw [hc]; field_simp
  have hc1 : algebraMap C F c + 1 ≠ 0 := by
    intro h0
    apply hx0
    have : (algebraMap C F c + 1) * (T.Pc 2 - T.Pc 0) = -4 * T.Pc 3 := by
      linear_combination hpq - hp
    rw [h0, zero_mul] at this
    have h4 : (4 : F) ≠ 0 := four_ne_zero' C
    apply mul_left_cancel₀ h4
    linear_combination this
  have hqw : (T.Pc 2 - T.Pc 0) * (T.Mc 3 - T.Mc 0) = algebraMap C F (-4 / (c + 1)) := by
    rw [map_div₀, map_neg, map_add, map_one, map_ofNat, eq_div_iff hc1]
    linear_combination (T.Mc 3 - T.Mc 0) * (hpq - hp) - 4 * hxw
  have hpw : (T.Pc 1 - T.Pc 0) * (T.Mc 3 - T.Mc 0) = algebraMap C F (c * (-4 / (c + 1))) := by
    rw [map_mul, ← hqw, hp]; ring
  refine h (attached_varZ_algebra P.d T.Pc T.Mc hM1 hM2 hP3 ?_ ?_)
  · rw [hpw]; exact P.d.map_algebraMap _
  · rw [hqw]; exact P.d.map_algebraMap _

end TangentInertialModel

end VarAttached

end DimTwoTangent

namespace DimTwoClosure

open Finset DimTwoTangent DimTwoGraphs DimTwoDivisor DimTwoCount DimTwoIndep

open scoped Classical in
/-- A statement `Q` about the canonical relabelling `T'` of the inertial model, with the quantifier
prefix of `FinitePatternExclusion` (all its hypotheses on the flow box and on `T` are available). -/
def AttachedCanonicalClause
    (Q : ∀ (P : FlowCoeff ℂ (LaurentSeries ℂ)) (m : ℤ), TangentInertialModel P m → Prop) : Prop :=
  ∀ (M : DimTwoSurfaceModel) (P : DivisorialPlace ℂ M.core.L),
    IsTangential P.O M.core.D → HasDistanceCurve M.core P →
    (∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e) →
    ∀ FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D,
      (∀ g, FB.d g = DimTwoFlowBox.laurentDeriv ℂ g) → FB.ξ = HahnSeries.single 1 1 →
      OrderClause P FB → 0 ≤ FB.m →
      ∀ T : TangentInertialModel FB.toFlowCoeff FB.m,
        (∀ e, T.rr e = FB.emb (M.core.r e)) → T.U = (M.U0 : ℂ) → T.VarZ →
        5 ≤ (univ.image T.Pc).card + (univ.image T.Mc).card →
        ∀ T' : TangentInertialModel FB.toFlowCoeff FB.m,
          (∃ σ : Equiv.Perm (Fin 4), T' = T.relabel σ ∨ T' = T.swap.relabel σ) →
          T'.AttachedCanonical → Q FB.toFlowCoeff FB.m T'

/-- **Named statement (not proved in this file) (TeX 4.17, `sec:d2-critical-attached`)**: the algebraicity clauses of the critical
attached system, for the canonical relabelling (all four orders `s`, `2 m = 5 s`). -/
def AttachedAlgHyp : Prop :=
  AttachedCanonicalClause fun _ m T' =>
    ∀ s : ℕ, 0 < s → T'.OrdIs 0 s → T'.OrdIs 1 s → T'.OrdIs 3 s → T'.OrdIs 2 s →
      2 * m = 5 * (s : ℤ) →
      IsAlgebraic (IntermediateField.adjoin ℂ {T'.Pc 1 - T'.Pc 0})
          (T'.attA s / (T'.attB s - T'.attA s)) ∧
        IsAlgebraic (IntermediateField.adjoin ℂ {T'.Pc 1 - T'.Pc 0})
          (T'.attB s / (T'.attB s - T'.attA s))

/-- the target disjunction of the series-level reduction of Section 4.16. -/
def AttachedTarget (P : FlowCoeff ℂ (LaurentSeries ℂ)) : Prop :=
  AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
    AttachedOther P

/-- **Named statement (not proved in this file) (TeX Section `sec:d2-tangent-attached`)**: series-level reduction for the order patterns in
which the attached edge `2` and exactly one triangle edge (`0`, `1`: incident; `3`: complementary)
have the maximal order `s`, the two other triangle edges a common order `t < s`. -/
def AttachedOneMaxHyp : Prop :=
  AttachedCanonicalClause fun P _ T' =>
    (∀ s t : ℕ, 0 < t → t < s → T'.OrdIs 0 s → T'.OrdIs 2 s → T'.OrdIs 1 t → T'.OrdIs 3 t →
      AttachedTarget P) ∧
    (∀ s t : ℕ, 0 < t → t < s → T'.OrdIs 1 s → T'.OrdIs 2 s → T'.OrdIs 0 t → T'.OrdIs 3 t →
      AttachedTarget P) ∧
    (∀ s t : ℕ, 0 < t → t < s → T'.OrdIs 3 s → T'.OrdIs 2 s → T'.OrdIs 0 t → T'.OrdIs 1 t →
      AttachedTarget P)

/-- **Pattern `C` (TeX 4.16-4.17)** in closure form, from the two named statements. -/
theorem finitePatternExclusion_C (halg : AttachedAlgHyp) (hone : AttachedOneMaxHyp) :
    FinitePatternExclusion PatternC := by
  classical
  intro M P hX hcurve hfin FB hd hξ hord hm T hT hTU hvar h5 hpat
  obtain ⟨T', hrel, hcan⟩ := T.exists_attached_canonical hpat
  have hvar' : T'.VarZ := by
    obtain ⟨σ, rfl | rfl⟩ := hrel
    · exact (T.varZ_relabel σ).mpr hvar
    · exact (T.swap.varZ_relabel σ).mpr (T.varZ_swap.mpr hvar)
  have hA := halg M P hX hcurve hfin FB hd hξ hord hm T hT hTU hvar h5 T' hrel hcan
  obtain ⟨i1, i2, i3⟩ := hone M P hX hcurve hfin FB hd hξ hord hm T hT hTU hvar h5 T' hrel hcan
  obtain ⟨hM1, hM2, hP3, hp1, hp2, hp12, hw⟩ := hcan
  exact T'.attached_false_closed hM1 hM2 hP3 hp1 hp2 hp12 hw
    (T'.hvar_attached hM1 hM2 hP3 hp2 hvar')
    (fun s hs o0 o1 o3 o2 h => (hA s hs o0 o1 o3 o2 h).1)
    (fun s hs o0 o1 o3 o2 h => (hA s hs o0 o1 o3 o2 h).2)
    i1 i2 i3 (criticalStarExclusion FB.toFlowCoeff)

end DimTwoClosure
end Saari.EqualMass
