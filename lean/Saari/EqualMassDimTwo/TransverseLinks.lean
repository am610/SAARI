import Saari.EqualMassDimTwo.Transverse
import Saari.EqualMassDimOne.TriangleNoDimOneCondCore

/-!
# D2.4 wiring: `NoThreeOrMoreZeros κ` from the two dim-one elimination links

`NoThreeOrMoreZeros κ` (hypothesis of `Saari.EqualMassDimTwo.Transverse`) is exactly the conclusion of
`FiniteInertialLaurentModel.no_three_or_more_zeros_of_links`. This module records that, so the
transverse theorems hold from `GoldenElimLink κ` and `IndepElimLink κ` over the divisor's
algebraically closed coefficient field.
-/

open scoped LaurentSeries

namespace Saari.EqualMass

open FiniteInertialLaurentModel

theorem noThreeOrMoreZeros_of_links
    {κ : Type*} [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ]
    (Hg : GoldenElimLink κ) (Hi : IndepElimLink κ) : NoThreeOrMoreZeros κ :=
  fun M hfin hc => no_three_or_more_zeros_of_links Hg Hi M hfin hc

theorem noThreeOrMoreZeros_of_triJet_exclusions
    {κ : Type*} [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ]
    (Hg : ∀ (T : TriJet κ) (α : κ), α^2 - α - 1 = 0 → T.I = goldenInit α → False)
    (Hi : ∀ (T : TriJet κ) (a : κ),
      ((1+a+a^2)^3 - 4*a^2*(1+a)^2)^2 - 7*a^4*(1+a)^4 = 0 → T.I = indepInit a → False) :
    NoThreeOrMoreZeros κ :=
  fun M hfin hc => no_three_or_more_zeros_of_triJet_exclusions Hg Hi M hfin hc

/-- D2.4 from the two elimination links: every complementary potential is regular on the Laurent
arc of a transverse divisor. -/
theorem LaurentPhaseArc.transverse_complementary_potentials_regular_of_links
    {κ : Type*} [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ]
    (Hg : GoldenElimLink κ) (Hi : IndepElimLink κ) (A : LaurentPhaseArc κ) :
    (((0 : ℤ) : WithTop ℤ) ≤ (A.r 0 + A.r 5).orderTop) ∧
    (((0 : ℤ) : WithTop ℤ) ≤ (A.r 1 + A.r 4).orderTop) ∧
    (((0 : ℤ) : WithTop ℤ) ≤ (A.r 2 + A.r 3).orderTop) :=
  A.transverse_complementary_potentials_regular (noThreeOrMoreZeros_of_links Hg Hi)

end Saari.EqualMass
