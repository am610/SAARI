import Saari.EqualMassDimOne.Interface.Infinity
import Saari.EqualMassDimOne.TrianglesCore

/-!
# Equal-Mass `d = 1`: a one-dimensional trajectory gives a nontrue triangle (`0 sorry`)
-/

open Set

namespace Saari.EqualMass

/-- A one-dimensional trajectory produces an actual nontrue triangle over the complex numbers. -/
theorem exists_nontrue_triangle_of_dim_one
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1)
    (hU : ∀ t ∈ Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t)^2)
    (hdim : sqDistZariskiDim a b z = 1) :
    ∃ N : FiniteInertialLaurentModel ℂ, N.IsNontrueTriangle := by
  obtain ⟨C⟩ := exists_dimOneCurveModel hSol hcent hI hU hdim
  obtain ⟨M, hfin, hc⟩ := C.exists_finiteInertialModel_with_three_zeros
  obtain ⟨N, hN, _⟩ := M.exists_nontrue_triangle_of_three_zeros hfin hc
  exact ⟨N, hN⟩

end Saari.EqualMass
