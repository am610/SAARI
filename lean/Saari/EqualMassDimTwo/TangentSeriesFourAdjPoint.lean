import Saari.EqualMassDimTwo.TangentCriticalStarAlg
import Saari.EqualMassDimTwo.TangentSeriesTriangleHighBranch

/-!
# Equal-Mass (`no_dim_two`, D2.6): good points of the flow box (`0 sorry`)

`FlowCoeff.exists_goodPoint`: at every point `ξ = x₀` of an abstract flow-box coefficient field
(`C` algebraically closed of characteristic zero) there are a `FlowPoint` and a subring `H` of
elements holomorphic there, stable under `d`, closed under inverses of units, primitives and
square roots of units (TeX Section 4.2, coefficient continuation).  This is a repackaging of
`exists_regRing` (`Saari.EqualMassDimTwo.TangentSeriesTriangleHighBranch`, maximal formal branch).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

theorem FlowCoeff.exists_goodPoint {C F : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field F]
    [Algebra C F] (P : FlowCoeff C F) (x₀ : C) :
    ∃ (pt : FlowPoint P x₀) (H : Subring F),
      (∀ c : C, algebraMap C F c ∈ H) ∧ P.ξ ∈ H ∧
      (∀ x ∈ H, pt.v x ≤ 1) ∧ (∀ x ∈ H, P.d x ∈ H) ∧
      (∀ x ∈ H, ¬ pt.v x < 1 → x⁻¹ ∈ H) ∧
      (∀ f : F, P.d f ∈ H → f ∈ H) ∧
      (∀ b : F, b ^ 2 ∈ H → ¬ pt.v (b ^ 2) < 1 → b ∈ H) := by
  obtain ⟨R⟩ := exists_regRing P x₀
  have hinv : ∀ x ∈ R.O, ¬ R.pt.v x < 1 → x⁻¹ ∈ R.O := fun x hx hv =>
    R.inv x hx (le_antisymm (R.le_one x hx) (not_lt.mp hv))
  exact ⟨R.pt, R.O, R.const, R.xi, R.le_one, R.deriv, hinv, R.integ,
    fun b hb hv => R.sqrt b hb (hinv _ hb hv)⟩

end DimTwoTangent
end Saari.EqualMass
