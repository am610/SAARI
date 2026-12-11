import SaariVerification.TrueTripleSymbolicRings

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open SaariVerification.NewtonianTrajectory.RectangleCertificate

noncomputable section

def baseRat : ℚ →+* Base :=
  liftSecond.comp (liftFirst.comp (liftOffset.comp (ComputablePolynomial.C (R := ℚ))))

def lowerRat : ℚ →+* WithI := liftY.comp (liftBase.comp baseRat)

def rational : ℚ →+* Ring := liftI.comp lowerRat

def x : Ring := baseEmbedding baseX
def y : Ring := liftI (liftY (SparseSquareExtension.root (d := ySquare)))
def p : Ring := baseEmbedding baseP
def q : Ring := baseEmbedding baseQ
def spin : Ring := baseEmbedding baseSpin
def imaginary : Ring := liftI (SparseSquareExtension.root (d := iSquare))
def root : Ring := SparseSquareExtension.root (d := rootSquare)
def omega : Ring := SparseSquareExtension.mk (d := rootSquare) (lowerRat (-1 / 2)) (lowerRat (1 / 2))

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic
