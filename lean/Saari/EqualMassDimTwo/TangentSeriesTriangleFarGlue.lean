import Saari.EqualMassDimTwo.TangentSeriesTrianglePatterns
import Saari.EqualMassDimTwo.TangentSeriesTriangleFar

/-!
# Equal-Mass (`no_dim_two`, D2.7): pattern `B` in closure form, unconditional (`0 sorry`)

`FinitePatternExclusion PatternB` (TeX Section 4.13, all cases) with no hypotheses: the last named
case `TrueTriangleFar` (`j > ℓ`) is `trueTriangleFar` of `...SeriesTriangleFar`.
-/

namespace Saari.EqualMass
namespace DimTwoClosure

open DimTwoTangent DimTwoGraphs

/-- **Pattern `B` (TeX 4.13)** in closure form, unconditional. -/
theorem finitePatternExclusion_B' : FinitePatternExclusion PatternB :=
  finitePatternExclusion_B fun P => trueTriangleFar P

end DimTwoClosure
end Saari.EqualMass
