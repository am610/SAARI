import Saari.EqualMassDimThree
import Saari.EqualMassDimTwo

/-!
# The Equal-Mass Planar Four-Body Saari Conjecture (`saari_planar_four_equal_mass`, `0 sorry`)

Final assembly. The three positive-dimension exclusions of `EqualMassExclusions` are

- `equal_mass_no_dim_one` (`Saari/EqualMassDimOne/Interface/NoDimOne.lean`),
- `equal_mass_no_dim_two` (`Saari/EqualMassDimTwo.lean`),
- `equal_mass_no_dim_three` (`Saari/EqualMassDimThree.lean`),

and the bound `d ≤ 3` is `equal_mass_sqDistZariskiDim_le_three` (`Saari/EqualMassDimBound.lean`).
Hence `EqualMassPositiveDimClosure` holds and `saari_planar_four_equal_mass_of_exclusions` gives
`SaariPlanarFourEqualMass` with no hypothesis.
-/

namespace Saari

/-- The three equal-mass exclusions `d ∈ {1, 2, 3}`, unconditionally. -/
theorem equalMassExclusions : EqualMassExclusions :=
  ⟨equal_mass_no_dim_one, equal_mass_no_dim_two, equal_mass_no_dim_three⟩

/-- The equal-mass positive-dimension closure, unconditionally. -/
theorem equalMassPositiveDimClosure : EqualMassPositiveDimClosure :=
  equalMassExclusions.toEqualMassPositiveDimClosure

/-- **Saari's conjecture for four equal masses in the plane**, unconditionally. -/
theorem saari_planar_four_equal_mass : SaariPlanarFourEqualMass :=
  saari_planar_four_equal_mass_of_exclusions equalMassExclusions

end Saari
