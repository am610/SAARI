import SaariVerification.FiniteTriangleIndependentPotentialPrefix
import SaariVerification.FiniteTriangleIndependentScale3Angle0JetRow0
import SaariVerification.FiniteTriangleIndependentScale3Angle0JetLocal1
import SaariVerification.FiniteTriangleIndependentScale3Angle0JetLocal2Certified
import SaariVerification.FiniteTriangleIndependentScale3Angle0JetLocal3DensePositions
import SaariVerification.FiniteTriangleIndependentScale3Angle0JetLocal3Inner
import SaariVerification.FiniteTriangleIndependentScale3Angle0JetPotential2Assembly

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
open TriangleJetCoefficients Scale3Angle0
theorem dense_prefix_order2_scale3_angle0 : lhs 0 2 0 = rhs 0 2 0 := by
  apply cell_of_inner_prefix 0 2 0 table
  · apply replay_of_rows 2 0 table 2 row0_check
    intro m hm
    interval_cases m
    · exact local1_row
    · exact certified2_row
  · exact staged3_x
  · exact staged3_y
  · exact local3_r
  · exact potential2_assembled
end SaariVerification.IndependentPhysicalShape.IntegerGrid
