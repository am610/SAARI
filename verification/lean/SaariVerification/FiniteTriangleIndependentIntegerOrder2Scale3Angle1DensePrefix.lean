import SaariVerification.FiniteTriangleIndependentPotentialPrefix
import SaariVerification.FiniteTriangleIndependentScale3Angle1JetRow0
import SaariVerification.FiniteTriangleIndependentScale3Angle1JetLocal1
import SaariVerification.FiniteTriangleIndependentScale3Angle1JetLocal2Certified
import SaariVerification.FiniteTriangleIndependentScale3Angle1JetLocal3DensePositions
import SaariVerification.FiniteTriangleIndependentScale3Angle1JetLocal3Inner
import SaariVerification.FiniteTriangleIndependentScale3Angle1JetPotential2Assembly

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
open TriangleJetCoefficients Scale3Angle1
theorem dense_prefix_order2_scale3_angle1 : lhs 0 2 1 = rhs 0 2 1 := by
  apply cell_of_inner_prefix 0 2 1 table
  · apply replay_of_rows 2 1 table 2 row0_check
    intro m hm
    interval_cases m
    · exact local1_row
    · exact certified2_row
  · exact staged3_x
  · exact staged3_y
  · exact local3_r
  · exact potential2_assembled
end SaariVerification.IndependentPhysicalShape.IntegerGrid
