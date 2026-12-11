import Saari.EqualMassDimTwo.Exclusion
import Saari.EqualMassDimTwo.TransverseLinks
import Saari.EqualMassDimOne.Interface.NoDimOne

/-!
# Equal-Mass Exclusion of Dimension Two (`equal_mass_no_dim_two`, `0 sorry`)

Unconditional proof of the field `no_dim_two` of `EqualMassExclusions` /
`EqualMassPositiveDimClosure` (`saari_equal_mass.tex`, `manuscript/main.tex` Section
`sec:no-equal-mass-orbit-surface`): a planar four-body Newtonian solution with `G = 1`, unit
masses, center of mass `0` and moment of inertia `1` cannot have a squared-distance orbit closure
of Krull dimension two.

The proof lives in `namespace Saari.EqualMass`, in the modules `Saari/EqualMassDimTwo/*.lean`
(`DimTwoClosure.no_dim_two_of_dim_one` in `Exclusion`). Its two dimension-one inputs are
`equal_mass_no_dim_one` (`Saari/EqualMassDimOne/Interface/NoDimOne.lean`) and
`FiniteInertialLaurentModel.no_three_or_more_zeros`
(`Saari/EqualMassDimOne/NoThreeOrMoreZeros.lean`). The bound `54 ≤ U²` used inside is
`equal_mass_K_ge_54` at `I = 1`.
-/

open Set

namespace Saari

/-- `NoThreeOrMoreZeros κ` over every algebraically closed field `κ ⊇ ℂ`, unconditionally. -/
theorem EqualMass.noThreeOrMoreZeros
    (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ] :
    EqualMass.NoThreeOrMoreZeros κ :=
  fun M hfin hc => M.no_three_or_more_zeros hfin hc

/-- **Unconditional equal-mass exclusion of dimension two.** Verbatim the field `no_dim_two` of
`EqualMassExclusions` and of `EqualMassPositiveDimClosure`. -/
theorem equal_mass_no_dim_two :
    ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
    IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a b z w →
    (∀ t, centerOfMassC (fun _ => (1 : ℝ)) (z t) = 0) →
    (∀ t ∈ Ioo a b, momentOfInertiaC (fun _ => (1 : ℝ)) (z t) = 1) →
    sqDistZariskiDim a b z = 2 → False := by
  intro a b z w hSol hcent hI hdim
  refine EqualMass.DimTwoClosure.no_dim_two_of_dim_one equal_mass_no_dim_one
    (fun κ _ _ _ _ => EqualMass.noThreeOrMoreZeros κ) a b z w hSol hcent hI ?_ hdim
  intro t ht
  have hK := equal_mass_K_ge_54 (z t) (hSol.collisionFree t ht)
  rw [hI t ht, one_mul] at hK
  exact hK

end Saari
