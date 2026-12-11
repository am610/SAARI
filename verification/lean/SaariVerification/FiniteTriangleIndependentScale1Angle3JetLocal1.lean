import SaariVerification.FiniteTriangleIndependentScale1Angle3JetRow0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetRow0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetRow1
import SaariVerification.FiniteTriangleIndependentFirstRow

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle3
open TriangleJetCoefficients
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem local1_row : (ofReplayTable table).rowAt 1 =
    (stepWith scalars (seedAt 0 3) (ofReplayTable table) 0).rowAt 1 := by
  have same : row1 = Scale1Angle0.row1 := by unfold row1 Scale1Angle0.row1; rfl
  have here : (ofReplayTable table).rowAt 1 = row1 := by rw [rowAt_ofReplayTable]; rfl
  have there : (ofReplayTable Scale1Angle0.table).rowAt 1 = Scale1Angle0.row1 := by rw [rowAt_ofReplayTable]; rfl
  apply reuse_first_row 0 3 0 table Scale1Angle0.table row0_check (here.trans (same.trans there.symm))
  apply replay_of_rows 0 0 Scale1Angle0.table 1 Scale1Angle0.row0_check
  intro m hm
  interval_cases m
  exact Scale1Angle0.row1_check
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle3
