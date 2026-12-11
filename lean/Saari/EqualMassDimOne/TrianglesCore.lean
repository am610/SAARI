import Saari.EqualMassDimOne.TrueTriple
import Saari.EqualMassDimOne.TriangleSeeds

open Set

namespace Saari.EqualMass

/-- Three or more vanishing signed distances at a finite place force a normalized
nontrue triangle, with the potential preserved and the angular momentum preserved up to sign. -/
theorem FiniteInertialLaurentModel.exists_nontrue_triangle_of_three_zeros
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Algebra ℂ K]
    (M : FiniteInertialLaurentModel K) (hfin : ∀ e, 0 ≤ (M.d e).order)
    (hc : 3 ≤ maskCount (fun e => decide (1 ≤ (M.d e).order))) :
    ∃ N : FiniteInertialLaurentModel K, N.IsNontrueTriangle ∧
      N.U0 = M.U0 ∧ (N.L0 = M.L0 ∨ N.L0 = -M.L0) := by
  rcases M.three_or_more_zeros_classification hfin hc with
    ⟨N, hn, _, _, ht, hd0, hd1, hd3, hd2, hd4, hd5, hp0, hp1, hp3, hm0, hm1, hm3,
      hr0, hr1, hr3, hs⟩ |
    ⟨N, hn, hU, hL, ht, hd0, hd1, hd3, hd2, hd4, hd5, hp0, hp1, hp3, hm0, hm1, hm3⟩
  · exact (N.no_normalized_true_triple hn ht hd0 hd1 hd3 hd2 hd4 hd5 hp0 hp1 hp3
      hm0 hm1 hm3 hr0 hr1 hr3 hs).elim
  · exact ⟨N, ⟨hn, ht, hd0, hd1, hd3, hd2, hd4, hd5, hp0, hp1, hp3, hm0, hm1, hm3⟩, hU, hL⟩

end Saari.EqualMass
