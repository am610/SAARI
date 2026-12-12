import Saari.EqualMassDimTwo.TrdegAlg
import Saari.EqualMassDimTwo.TrdegVel
import Saari.EqualMassDimTwo.TrdegCore

/-!
# Equal-Mass (`no_dim_two`): the phase field of a surface model has transcendence degree 2

Generic finiteness of the phase lift (`saari_equal_mass.tex` Sections "Setup and dimension reduction", `sec:generic-shape-exclusion`), unconditional on
a `DimTwoSurfaceModel`: the velocity coordinates are algebraic over the shape field, hence
`trdeg_ℂ ℂ(x) = 2`, and every divisorial place of `ℂ(x)` has residue field of transcendence degree 1
(`P.T` is a singleton `{τ}` and every residue class is algebraic over `ℂ(τ̄)`).
-/

namespace Saari.EqualMass

namespace DimTwoSurfaceModel

open DimTwoTrdeg

variable (M : DimTwoSurfaceModel)

/-- Velocity coordinates are algebraic over the shape field `ℂ(x_k : k shape index)`. -/
theorem velocity_isAlgebraic_shapeField (j : Fin 17) (hj5 : 5 ≤ j.val) (hj11 : j.val < 11) :
    IsAlgebraic (shapeField M) (M.x j) :=
  velocity_isAlgebraic_of_linePotentialRigid M (fun κ _ _ => linePotentialRigid κ) j hj5 hj11

/-- **`trdeg_ℂ ℂ(x) = 2`** (as an intermediate field of `M.L`). -/
theorem trdeg_coreField : Algebra.trdeg ℂ M.coreField = 2 :=
  trdeg_coreField_of_velocity M M.velocity_isAlgebraic_shapeField

/-- **`trdeg_ℂ ℂ(x) = 2`** for the core model. -/
theorem trdeg_core : Algebra.trdeg ℂ M.core.L = 2 :=
  trdeg_core_of_velocity M M.velocity_isAlgebraic_shapeField

/-- Every divisorial place of the core field is a prime divisor of a surface: `P.T = {τ}`. -/
theorem divisorialPlace_T_singleton (P : DimTwoDivisor.DivisorialPlace ℂ M.core.L) :
    ∃ τ : M.core.L, P.T = {τ} :=
  DivisorialPlace_T_singleton_of_trdeg M.trdeg_core P

/-- **Residue fields of divisorial places of the core field have transcendence degree one**: there is
a unit `t` of `P.O` such that every residue class is algebraic over `ℂ(t̄)`. -/
theorem divisorialPlace_residue_isAlgebraic (P : DimTwoDivisor.DivisorialPlace ℂ M.core.L) :
    ∃ t : P.O, IsUnit t ∧ P.T = {algebraMap P.O M.core.L t} ∧
      ∀ x : P.O, ∃ p : Polynomial (Polynomial ℂ), p ≠ 0 ∧
        (∃ n, p.coeff n ≠ 0 ∧ 0 < n) ∧
        Polynomial.aeval x (p.map (Polynomial.aeval t).toRingHom) ∈
          IsLocalRing.maximalIdeal P.O := by
  obtain ⟨τ, hT⟩ := M.divisorialPlace_T_singleton P
  obtain ⟨t, ht, hu, h⟩ := DivisorialPlace_residue_isAlgebraic P hT
  exact ⟨t, hu, by rw [ht]; exact hT, h⟩

end DimTwoSurfaceModel

end Saari.EqualMass
