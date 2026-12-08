import SaariVerification.TrueTripleSymbolicArithmetic

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative

open SaariVerification.NewtonianTrajectory.RectangleCertificate

noncomputable section

def signs : Fin 3 → ℤ := ![1, 1, -1]
noncomputable def initial : CartesianSeed Ring := seed signs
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
    (fromBasis (baseRat (-1 / 1)) 0 0 0 0 0 0 0))⟩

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
  ⟨((fromBasis (polySpin [polyQ [polyP [0, polyX [(1 / 1 : ℚ)]], polyP [polyX [(1 / 1 : ℚ)]]]]) 0 0 0 0 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [0, polyX [(-1 / 2 : ℚ)]], polyP [polyX [(-1 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [0, polyX [(1 / 2 : ℚ)]], polyP [polyX [(-1 / 2 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [0, polyX [(-1 / 2 : ℚ)]], polyP [polyX [(-1 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [0, polyX [(-1 / 2 : ℚ)]], polyP [polyX [(1 / 2 : ℚ)]]]]) 0 0 0)),
   ((fromBasis (polySpin [polyQ [polyP [0, polyX [(1 / 1 : ℚ)]], polyP [polyX [(1 / 1 : ℚ)]]]]) 0 0 0 0 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [0, polyX [(-1 / 2 : ℚ)]], polyP [polyX [(-1 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [0, polyX [(1 / 2 : ℚ)]], polyP [polyX [(-1 / 2 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [0, polyX [(-1 / 2 : ℚ)]], polyP [polyX [(-1 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [0, polyX [(-1 / 2 : ℚ)]], polyP [polyX [(1 / 2 : ℚ)]]]]) 0 0 0)),
   0,
   0,
   ((fromBasis (polySpin [polyQ [polyP [0, polyX [(9 / 2 : ℚ)]], polyP [polyX [(9 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [0, polyX [(-3 / 2 : ℚ)]], polyP [polyX [(3 / 2 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [0, polyX [(9 / 2 : ℚ)]], polyP [polyX [(-9 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [0, polyX [(-3 / 2 : ℚ)]], polyP [polyX [(3 / 2 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [0, polyX [(9 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [0, polyX [(-3 / 2 : ℚ)]], polyP [polyX [(-3 / 1 : ℚ)]]]]) 0 0 0)),
   ((fromBasis (polySpin [polyQ [polyP [polyX [0, (-3 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [0, (-1 / 2 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [0, (3 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [0, (-1 / 2 : ℚ)]]]]) 0 0 0),
    (fromBasis 0 0 0 0 (polySpin [polyQ [polyP [polyX [0, (-1 / 1 : ℚ)]]]]) 0 0 0))⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies2 : calculation 2 = #[row0, row1, row2] := by
  rw [calculation, replay, ← calculation, verifies1]
  decide +kernel


end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative
