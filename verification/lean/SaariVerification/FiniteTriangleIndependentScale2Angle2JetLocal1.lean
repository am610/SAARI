import SaariVerification.FiniteTriangleIndependentScale2Angle2JetRow0
import SaariVerification.FiniteTriangleIndependentScale2Angle0JetRow0
import SaariVerification.FiniteTriangleIndependentScale2Angle0JetLocal1
import SaariVerification.FiniteTriangleIndependentFirstRow

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle2
open TriangleJetCoefficients
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem local1_row : (ofReplayTable table).rowAt 1 =
    (stepWith scalars (seedAt 1 2) (ofReplayTable table) 0).rowAt 1 := by
  have same : row1 = Scale2Angle0.row1 := by unfold row1 Scale2Angle0.row1; rfl
  have here : (ofReplayTable table).rowAt 1 = row1 := by rw [rowAt_ofReplayTable]; rfl
  have there : (ofReplayTable Scale2Angle0.table).rowAt 1 = Scale2Angle0.row1 := by rw [rowAt_ofReplayTable]; rfl
  apply reuse_first_row 1 2 0 table Scale2Angle0.table row0_check (here.trans (same.trans there.symm))
  apply replay_of_rows 1 0 Scale2Angle0.table 1 Scale2Angle0.row0_check
  intro m hm
  interval_cases m
  exact Scale2Angle0.local1_row
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle2
