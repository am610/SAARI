import SaariVerification.TrueTripleSymbolicArithmetic

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

open SaariVerification.NewtonianTrajectory.RectangleCertificate

noncomputable section

def signs : Fin 3 → ℤ := ![1, 1, 1]
noncomputable def initial : CartesianSeed Ring := zeroFirstSolvedSeed signs
noncomputable def calculation (n : ℕ) := replay (initial.scalars rational) (initial.resonance rational) (initial.row rational) n

def polyX : List ℚ → Offset := ComputablePolynomial.ofList
def polyP : List Offset → FirstMode := ComputablePolynomial.ofList
def polyQ : List FirstMode → SecondMode := ComputablePolynomial.ofList
def polySpin : List SecondMode → Base := ComputablePolynomial.ofList
def fromBasis (a b c d e f g h : Base) : Ring :=
  ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨e, f⟩, ⟨g, h⟩⟩⟩

noncomputable def row0 : Row Ring :=
  ⟨((fromBasis (baseRat (-1 / 2)) 0 0 0 (baseRat (-1 / 6)) 0 0 0),
    (fromBasis (baseRat (1 / 2)) 0 0 0 (baseRat (-1 / 6)) 0 0 0),
    (fromBasis 0 0 0 0 (baseRat (1 / 3)) 0 0 0)),
   ((fromBasis (baseRat (-1 / 2)) 0 0 0 (baseRat (-1 / 6)) 0 0 0),
    (fromBasis (baseRat (1 / 2)) 0 0 0 (baseRat (-1 / 6)) 0 0 0),
    (fromBasis 0 0 0 0 (baseRat (1 / 3)) 0 0 0)),
   (fromBasis (polySpin [polyQ [polyP [polyX [0, (1 / 4 : ℚ)]]]]) 0 0 (baseRat (1 / 4)) 0 0 0 0),
   (fromBasis (polySpin [polyQ [polyP [polyX [0, (1 / 4 : ℚ)]]]]) 0 0 (baseRat (-1 / 4)) 0 0 0 0),
   ((fromBasis (baseRat (1 / 1)) 0 0 0 0 0 0 0),
    (fromBasis (baseRat (1 / 1)) 0 0 0 0 0 0 0),
    (fromBasis (baseRat (1 / 1)) 0 0 0 0 0 0 0)),
   ((fromBasis (baseRat (1 / 1)) 0 0 0 0 0 0 0),
    (fromBasis (baseRat (1 / 1)) 0 0 0 0 0 0 0),
    (fromBasis (baseRat (1 / 1)) 0 0 0 0 0 0 0))⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies0 : calculation 0 = #[row0] := by
  decide +kernel


noncomputable def row1 : Row Ring :=
  ⟨(0,
    0,
    0),
   (0,
    0,
    0),
   0,
   0,
   (0,
    0,
    0),
   (0,
    0,
    0)⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies1 : calculation 1 = #[row0, row1] := by
  rw [calculation, replay, ← calculation, verifies0]
  decide +kernel


noncomputable def row2 : Row Ring :=
  ⟨((fromBasis (polySpin [polyQ [polyP [polyX [(-1 / 18 : ℚ)]]], 0, polyQ [polyP [polyX [(3 / 16 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [(1 / 54 : ℚ)]]], 0, polyQ [polyP [polyX [(-1 / 16 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [(1 / 18 : ℚ)]]], 0, polyQ [polyP [polyX [(-3 / 16 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [(1 / 54 : ℚ)]]], 0, polyQ [polyP [polyX [(-1 / 16 : ℚ)]]]]) 0 0 0),
    (fromBasis 0 0 0 0 (polySpin [polyQ [polyP [polyX [(-1 / 27 : ℚ)]]], 0, polyQ [polyP [polyX [(1 / 8 : ℚ)]]]]) 0 0 0)),
   ((fromBasis (polySpin [polyQ [polyP [polyX [(-1 / 18 : ℚ)]]], 0, polyQ [polyP [polyX [(3 / 16 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [(1 / 54 : ℚ)]]], 0, polyQ [polyP [polyX [(-1 / 16 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [(1 / 18 : ℚ)]]], 0, polyQ [polyP [polyX [(-3 / 16 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [(1 / 54 : ℚ)]]], 0, polyQ [polyP [polyX [(-1 / 16 : ℚ)]]]]) 0 0 0),
    (fromBasis 0 0 0 0 (polySpin [polyQ [polyP [polyX [(-1 / 27 : ℚ)]]], 0, polyQ [polyP [polyX [(1 / 8 : ℚ)]]]]) 0 0 0)),
   0,
   0,
   ((fromBasis (polySpin [polyQ [polyP [polyX [(-1 / 3 : ℚ)]]], 0, polyQ [polyP [polyX [(9 / 8 : ℚ)]]]]) 0 0 0 0 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [(1 / 6 : ℚ)]]], 0, polyQ [polyP [polyX [(-9 / 16 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [(-1 / 6 : ℚ)]]], 0, polyQ [polyP [polyX [(9 / 16 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [(1 / 6 : ℚ)]]], 0, polyQ [polyP [polyX [(-9 / 16 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [(1 / 6 : ℚ)]]], 0, polyQ [polyP [polyX [(-9 / 16 : ℚ)]]]]) 0 0 0)),
   ((fromBasis (polySpin [polyQ [polyP [polyX [0, (-3 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [0, (-1 / 2 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [0, (3 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [0, (-1 / 2 : ℚ)]]]]) 0 0 0),
    (fromBasis 0 0 0 0 (polySpin [polyQ [polyP [polyX [0, (1 / 1 : ℚ)]]]]) 0 0 0))⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies2 : calculation 2 = #[row0, row1, row2] := by
  rw [calculation, replay, ← calculation, verifies1]
  decide +kernel


end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
