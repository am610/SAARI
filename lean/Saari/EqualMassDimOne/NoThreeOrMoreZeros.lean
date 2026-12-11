import Saari.EqualMassDimOne.TriangleMarchGoldenElimY
import Saari.EqualMassDimOne.TriangleMarchIndepProvedLean

/-!
# Equal-Mass `d = 1`: no finite place with three or more vanishing distances (`0 sorry`)

The algebraic statement the dimension-one exclusion rests on, over every algebraically closed
field `K ⊇ ℂ`: a finite inertial Laurent model whose six signed distances are all holomorphic
cannot have three or more of them vanishing. It is `no_three_or_more_zeros_of_links` applied to the
two elimination links, which are proved by the node marches of the golden profile
(`NodeRun.goldenElimLink`) and of the independent profile (`LeanRun.indepElimLink`).
-/

namespace Saari.EqualMass

namespace FiniteInertialLaurentModel

/-- **No finite place with three or more zeros**, unconditionally. -/
theorem no_three_or_more_zeros
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Algebra ℂ K]
    (M : FiniteInertialLaurentModel K) (hfin : ∀ e, 0 ≤ (M.d e).order)
    (hc : 3 ≤ maskCount (fun e => decide (1 ≤ (M.d e).order))) : False :=
  no_three_or_more_zeros_of_links NodeRun.goldenElimLink LeanRun.indepElimLink M hfin hc

/-- **No normalized nontrue triangle**, unconditionally. -/
theorem IsNontrueTriangle.false
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Algebra ℂ K]
    {M : FiniteInertialLaurentModel K} (hM : M.IsNontrueTriangle) : False :=
  hM.false_of_triJet_exclusions NodeRun.golden_triJet_false LeanRun.indep_triJet_false

end FiniteInertialLaurentModel

end Saari.EqualMass
