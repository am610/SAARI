import SaariVerification.FiniteTriangleIndependentPotentialPrefix
import SaariVerification.FiniteTriangleIndependentScale2Angle1JetRow0
import SaariVerification.FiniteTriangleIndependentScale2Angle1JetLocal1
import SaariVerification.FiniteTriangleIndependentScale2Angle1JetLocal2Certified
import SaariVerification.FiniteTriangleIndependentScale2Angle1JetLocal3DensePositions
import SaariVerification.FiniteTriangleIndependentScale2Angle1JetLocal3Inner
import SaariVerification.FiniteTriangleIndependentScale2Angle1JetPotential2Assembly

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
open TriangleJetCoefficients Scale2Angle1
theorem dense_prefix_order2_scale2_angle1 : lhs 0 1 1 = rhs 0 1 1 := by
  apply cell_of_inner_prefix 0 1 1 table
  · apply replay_of_rows 1 1 table 2 row0_check
    intro m hm
    interval_cases m
    · exact local1_row
    · exact certified2_row
  · exact staged3_x
  · exact staged3_y
  · exact local3_r
  · exact potential2_assembled
end SaariVerification.IndependentPhysicalShape.IntegerGrid
