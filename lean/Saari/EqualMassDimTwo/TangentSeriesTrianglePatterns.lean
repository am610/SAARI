import Saari.EqualMassDimTwo.Closure
import Saari.EqualMassDimTwo.TangentSeriesTriangleTrue2

/-!
# Equal-Mass (`no_dim_two`, D2.7): patterns `A`, `B` in closure form (`0 sorry`)

`FinitePatternExclusion PatternA` and `FinitePatternExclusion PatternB` (the universal per-pattern
forms consumed by `DimTwoClosure.no_dim_two_of_split`) from the two NAMED open statements

* `TriangleHigh P`    : TeX Section 4.12, `δ ≥ 0` (`...SeriesTriangle2`);
* `TrueTriangleFar P` : TeX Section 4.13, `j > ℓ` (`...SeriesTriangleTrue2`);

for every flow coefficient structure `P` on `ℂ((ξ))`.
-/

namespace Saari.EqualMass
namespace DimTwoClosure

open DimTwoTangent DimTwoGraphs

/-- **Pattern `A` (TeX 4.12)** in closure form, from the named case `δ ≥ 0`. -/
theorem finitePatternExclusion_A
    (hhigh : ∀ P : FlowCoeff ℂ (LaurentSeries ℂ), TriangleHigh P) :
    FinitePatternExclusion PatternA := by
  classical
  exact finitePatternExclusion_of_abstract fun P _ T hvar hpat => T.hA hvar (hhigh P) hpat

/-- **Pattern `B` (TeX 4.13)** in closure form, from the named case `j > ℓ`. -/
theorem finitePatternExclusion_B
    (hfar : ∀ P : FlowCoeff ℂ (LaurentSeries ℂ), TrueTriangleFar P) :
    FinitePatternExclusion PatternB := by
  classical
  exact finitePatternExclusion_of_abstract fun P _ T hvar hpat => T.hB hvar (hfar P) hpat

end DimTwoClosure
end Saari.EqualMass
