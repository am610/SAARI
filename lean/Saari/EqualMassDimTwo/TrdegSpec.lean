import Saari.EqualMassDimTwo.DivisorModel

/-!
# Equal-Mass (`no_dim_two`): interface statements for the transcendence-degree argument

Shared definitions for `Saari.EqualMassDimTwo.TrdegAlg` (line-potential rigidity), `Saari.EqualMassDimTwo.TrdegVel`
(velocities are algebraic over the shape field) and `Saari.EqualMassDimTwo.Trdeg` (`trdeg ℂ(x) = 2`).
TeX: `saari_equal_mass.tex` Sections "Setup and dimension reduction", `sec:generic-shape-exclusion` (projective velocity fibre is finite).
-/

open scoped BigOperators

namespace Saari.EqualMass

namespace DimTwoTrdeg

/-- **Line-potential rigidity.** Six reciprocal distances `r e` (power series in the time `t` of a
reparametrised free motion) with `r e ^ 2 * P e = 1`, where the squared distances `P e` satisfy
`P' = β`, `β' = 2 γ + μ β`, `γ' = 2 μ γ` (so `P e` is a quadratic polynomial in the free time
`θ = ∫ exp ∫ μ`), with positive real initial values, cannot have constant sum unless every `P e` is
constant to second order: `β e (0) = 0` and `γ e (0) = 0`. -/
def LinePotentialRigid (κ : Type) [Field κ] [Algebra ℝ κ] : Prop :=
  ∀ (P β γ r : Fin 6 → PowerSeries κ) (μ : PowerSeries κ) (c0 : κ),
    (∀ e, derivPS (P e) = β e) →
    (∀ e, derivPS (β e) = 2 * γ e + μ * β e) →
    (∀ e, derivPS (γ e) = 2 * μ * γ e) →
    (∀ e, r e ^ 2 * P e = 1) →
    (∀ e, ∃ ρ : ℝ, 0 < ρ ∧ PowerSeries.constantCoeff (r e) = algebraMap ℝ κ ρ) →
    (∑ e, r e = PowerSeries.C c0) →
    ∀ e, PowerSeries.constantCoeff (β e) = 0 ∧ PowerSeries.constantCoeff (γ e) = 0

/-- Indices of the 11 shape coordinates (frame positions `0..4`, reciprocal distances `11..16`);
the velocity coordinates are `5..10`. -/
def shapeIdx (k : Fin 17) : Prop := k.val < 5 ∨ 11 ≤ k.val

/-- The shape field `ℂ(x_k : k shape index)` of a surface model. -/
noncomputable def shapeField (M : DimTwoSurfaceModel) : IntermediateField ℂ M.L :=
  IntermediateField.adjoin ℂ (M.x '' {k | shapeIdx k})

/-- The squared-distance field `ℂ(Z)`. -/
noncomputable def sqDistField (M : DimTwoSurfaceModel) : IntermediateField ℂ M.L :=
  IntermediateField.adjoin ℂ (Set.range M.Z)

end DimTwoTrdeg

end Saari.EqualMass
