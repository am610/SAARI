import SaariVerification.FiniteTriangleIndependentPotentialPrefix
import SaariVerification.FiniteTriangleIndependentScale4Angle0JetRow0
import SaariVerification.FiniteTriangleIndependentScale4Angle0JetLocal1
import SaariVerification.FiniteTriangleIndependentScale4Angle0JetLocal2Certified
import SaariVerification.FiniteTriangleIndependentScale4Angle0JetLocal3DensePositions
import SaariVerification.FiniteTriangleIndependentScale4Angle0JetLocal3Inner
import SaariVerification.FiniteTriangleIndependentScale4Angle0JetPotential2Assembly

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
open TriangleJetCoefficients Scale4Angle0
theorem dense_prefix_order2_scale4_angle0 : lhs 0 3 0 = rhs 0 3 0 := by
  apply cell_of_inner_prefix 0 3 0 table
  · apply replay_of_rows 3 0 table 2 row0_check
    intro m hm
    interval_cases m
    · exact local1_row
    · exact certified2_row
  · exact staged3_x
  · exact staged3_y
  · exact local3_r
  · exact potential2_assembled
end SaariVerification.IndependentPhysicalShape.IntegerGrid
