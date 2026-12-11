import Saari.EqualMassDimTwo.TangentPath
import Saari.EqualMassDimTwo.TangentAttached
import Saari.EqualMassDimTwo.FlowBoxTaylor

/-!
# Equal-Mass (`no_dim_two`, D2.6): interface for the critical systems 4.15 / 4.17 (`0 sorry`)

Shared specification between

* the place layer (`Saari.EqualMassDimTwo.TangentCriticalPlace`): a Puiseux place at `ξ = ∞` of a
  differential subfield `K ⊆ F` finite over `C(ξ)`, as a ring embedding `K → C((T))` that
  intertwines `d = ∂_ξ` with `∂_T / ∂_T(ξ)`;
* the exclusions of the critical path system (Section 4.15) and of the critical attached
  triangle (Section 4.17), which replace Puiseux/Frobenius asymptotics by order and
  leading-coefficient arguments in `C((T))`.

`PathCriticalAlg` is the corrected form of `PathCritical`: the divided small component `a` itself
is algebraic over `C(p)` (also when `a + c = 0`). In the flow box this holds because the fast-time
derivation on leading coefficients is `θ • Ḡ` with `θ = u₀^m • (algebraic)`; a nonconstant affine
algebraic leading coefficient `p` makes `θ`, hence `u₀`, hence every divided leading coefficient
algebraic over `C(p)`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

section Spec

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-- A Puiseux place over `ξ = ∞` of the differential subfield `K` of the coefficient field:
`ι : K → C((T))` with `ord_T (ι ξ) = -e < 0` and `ι (d x) * ∂_T (ι ξ) = ∂_T (ι x)`. -/
structure PuiseuxInfty (P : FlowCoeff C F) (K : IntermediateField C F) where
  e : ℕ
  he : 0 < e
  ι : K →+* LaurentSeries C
  ι_C : ∀ c : C, ι (algebraMap C K c) = HahnSeries.C c
  ξ_mem : P.ξ ∈ K
  d_mem : ∀ x ∈ K, P.d x ∈ K
  ord_ξ : (ι ⟨P.ξ, ξ_mem⟩).orderTop = ((-(e : ℤ) : ℤ) : WithTop ℤ)
  ι_d : ∀ x : K, ι ⟨P.d x, d_mem x x.2⟩ * DimTwoFlowBox.laurentDeriv C (ι ⟨P.ξ, ξ_mem⟩) =
    DimTwoFlowBox.laurentDeriv C (ι x)

/-- Existence of Puiseux places at infinity for every finite set of elements algebraic over
`C(ξ)` (proved in `Saari.EqualMassDimTwo.TangentCriticalPlace` for algebraically closed `C`). -/
def PuiseuxSupply (P : FlowCoeff C F) : Prop :=
  ∀ S : Finset F, (∀ s ∈ S, IsAlgebraic (IntermediateField.adjoin C {P.ξ}) s) →
    ∃ K : IntermediateField C F, (∀ s ∈ S, s ∈ K) ∧ Nonempty (PuiseuxInfty P K)

/-- Corrected critical path system (Section 4.15): as `PathCritical`, with the algebraicity
clause replaced by algebraicity of `a` over `C(p)` in all cases. -/
def PathCriticalAlg (P : FlowCoeff C F) : Prop :=
  ∃ (p k a c d β₁ β₂ β₃ : F) (h b : C), h ≠ 0 ∧ b ≠ 0 ∧ P.d p ≠ 0 ∧ P.d (P.d p) = 0 ∧
    k = p + algebraMap C F b ∧
    P.d (P.d a) = -(algebraMap C F h * β₃⁻¹ ^ 3) ∧ P.d (P.d c) = algebraMap C F h * β₃⁻¹ ^ 3 ∧
    P.d (P.d d) = k * β₂⁻¹ ^ 3 - p * β₁⁻¹ ^ 3 ∧
    β₁ ^ 2 = p * a ∧ β₂ ^ 2 = k * c ∧ β₃ ^ 2 = algebraMap C F h * d ∧
    β₁ ≠ 0 ∧ β₂ ≠ 0 ∧ β₃ ≠ 0 ∧ β₁⁻¹ + β₂⁻¹ + β₃⁻¹ = 0 ∧
    IsAlgebraic (IntermediateField.adjoin C {p}) a

end Spec

end DimTwoTangent
end Saari.EqualMass
