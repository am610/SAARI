import Saari.EqualMassDimTwo.TangentSeriesTriangleCritGlue
import Saari.EqualMassDimTwo.TangentSeriesTriangleFarGlue
import Saari.EqualMassDimTwo.TangentSeriesAttachedOneGlue
import Saari.EqualMassDimTwo.TangentSeriesFourAdj

/-!
# Equal-Mass `d = 2`: the exclusion from its two dimension-one inputs (`0 sorry`)

Dimension two uses dimension one twice:

* `hno1`: the exclusion of dimension one for trajectories (input of the surface model
  `exists_dimTwoSurfaceModel`);
* `H3`: `NoThreeOrMoreZeros κ` over every algebraically closed field `κ ⊇ ℂ` (at the transverse
  divisorial places of the surface, where `κ` is the algebraic closure of a residue field).

Everything else is proved in `Saari/EqualMassDimTwo/*.lean`: the finite-shape local exclusions
(`finiteShapeLocalExclusions`, TeX 4.12-4.17) and the infinite-shape local exclusions
(`DimTwoFourAdj.infiniteShapeLocalExclusions`, TeX 4.8-4.10) at the forced tangential pole place.
-/

namespace Saari.EqualMass

namespace DimTwoClosure

/-- The finite-shape local exclusions (TeX 4.12-4.17), unconditional. -/
theorem finiteShapeLocalExclusions : FiniteShapeLocalExclusions :=
  finiteShapeLocalExclusions_of_AB finitePatternExclusion_A_unconditional
    finitePatternExclusion_B'

/-- **Dimension two from its two dimension-one inputs.** -/
theorem no_dim_two_of_dim_one
    (hno1 : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 m4 a b z w →
      (∀ t, centerOfMassC m4 (z t) = 0) →
      (∀ t ∈ Set.Ioo a b, momentOfInertiaC m4 (z t) = 1) →
      (∀ t ∈ Set.Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2) →
      sqDistZariskiDim a b z = 1 → False)
    (H3 : ∀ (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ],
      NoThreeOrMoreZeros κ) :
    ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 m4 a b z w →
      (∀ t, centerOfMassC m4 (z t) = 0) →
      (∀ t ∈ Set.Ioo a b, momentOfInertiaC m4 (z t) = 1) →
      (∀ t ∈ Set.Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2) →
      sqDistZariskiDim a b z = 2 → False :=
  no_dim_two_of_hyps hno1 H3 finiteShapeLocalExclusions
    DimTwoFourAdj.infiniteShapeLocalExclusions

end DimTwoClosure

end Saari.EqualMass
