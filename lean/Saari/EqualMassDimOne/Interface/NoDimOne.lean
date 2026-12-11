import Saari.EqualMassDimOne.Interface.Triangles
import Saari.EqualMassDimOne.NoThreeOrMoreZeros

/-!
# Equal-Mass Exclusion of Dimension One (`equal_mass_no_dim_one`, `0 sorry`)

Unconditional proof of the field `no_dim_one` of `EqualMassExclusions` /
`EqualMassPositiveDimClosure`: a planar four-body Newtonian solution with `G = 1`, unit masses,
center of mass `0`, moment of inertia `1` (and hence `54 ≤ U²`) cannot have a squared-distance
orbit closure of Krull dimension one.

- `Saari/EqualMassDimOne/Interface/{Field,Curve,Laurent,Infinity,Triangles}.lean` (trajectory
  interface): the trajectory gives a complete differential phase curve `DimOneCurveModel`
  (`exists_dimOneCurveModel`), which has a finite-shape place with at least three vanishing signed
  distances, hence a normalized nontrue triangle over `ℂ` (`exists_nontrue_triangle_of_dim_one`).
- `Saari/EqualMassDimOne/*.lean` (algebraic core): no normalized nontrue triangle exists over any
  algebraically closed field `K ⊇ ℂ` (`FiniteInertialLaurentModel.IsNontrueTriangle.false`).
-/

open Set

namespace Saari

/-- **Unconditional equal-mass exclusion of dimension one.** Verbatim the field `no_dim_one` of
`EqualMassExclusions` and of `EqualMassPositiveDimClosure`. -/
theorem equal_mass_no_dim_one :
    ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    (∀ t ∈ Ioo a b, 54 ≤ potentialEnergyC 1 (fun _ => (1 : ℝ)) (z t) ^ 2) →
    sqDistZariskiDim a b z = 1 → False := by
  intro a b z w hSol hcent hI hU hdim
  obtain ⟨N, hN⟩ := EqualMass.exists_nontrue_triangle_of_dim_one hSol hcent hI hU hdim
  exact hN.false

end Saari
