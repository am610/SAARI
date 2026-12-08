import SaariVerification.TrueTripleReplaySeed
import SaariVerification.ComputablePolynomial
import SaariVerification.SparseSquareExtension

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open SaariVerification.NewtonianTrajectory.RectangleCertificate
open scoped BigOperators

def Offset := ComputablePolynomial ℚ
instance : CommRing Offset := inferInstanceAs (CommRing (ComputablePolynomial ℚ))
instance : DecidableEq Offset := inferInstanceAs (DecidableEq (ComputablePolynomial ℚ))

def FirstMode := ComputablePolynomial Offset
instance : CommRing FirstMode := inferInstanceAs (CommRing (ComputablePolynomial Offset))
instance : DecidableEq FirstMode := inferInstanceAs (DecidableEq (ComputablePolynomial Offset))

def SecondMode := ComputablePolynomial FirstMode
instance : CommRing SecondMode := inferInstanceAs (CommRing (ComputablePolynomial FirstMode))
instance : DecidableEq SecondMode := inferInstanceAs (DecidableEq (ComputablePolynomial FirstMode))

def Base := ComputablePolynomial SecondMode
instance : CommRing Base := inferInstanceAs (CommRing (ComputablePolynomial SecondMode))
instance : DecidableEq Base := inferInstanceAs (DecidableEq (ComputablePolynomial SecondMode))

def liftOffset : Offset →+* FirstMode := ComputablePolynomial.C (R := Offset)
def liftFirst : FirstMode →+* SecondMode := ComputablePolynomial.C (R := FirstMode)
def liftSecond : SecondMode →+* Base := ComputablePolynomial.C (R := SecondMode)

def baseX : Base := liftSecond (liftFirst (liftOffset (ComputablePolynomial.X (R := ℚ))))
def baseP : Base := liftSecond (liftFirst (ComputablePolynomial.X (R := Offset)))
def baseQ : Base := liftSecond (ComputablePolynomial.X (R := FirstMode))
def baseSpin : Base := ComputablePolynomial.X (R := SecondMode)

def ySquare : Base := 1 - baseX ^ 2
def WithY := SparseSquareExtension Base ySquare
instance : CommRing WithY := inferInstanceAs (CommRing (SparseSquareExtension Base ySquare))
instance : DecidableEq WithY := inferInstanceAs (DecidableEq (SparseSquareExtension Base ySquare))

def iSquare : WithY := -1
def WithI := SparseSquareExtension WithY iSquare
instance : CommRing WithI := inferInstanceAs (CommRing (SparseSquareExtension WithY iSquare))
instance : DecidableEq WithI := inferInstanceAs (DecidableEq (SparseSquareExtension WithY iSquare))

def rootSquare : WithI := -3
def Ring := SparseSquareExtension WithI rootSquare
instance : CommRing Ring := inferInstanceAs (CommRing (SparseSquareExtension WithI rootSquare))
instance : DecidableEq Ring := inferInstanceAs (DecidableEq (SparseSquareExtension WithI rootSquare))

def liftBase : Base →+* WithY := SparseSquareExtension.C (d := ySquare)
def liftY : WithY →+* WithI := SparseSquareExtension.C (d := iSquare)
def liftI : WithI →+* Ring := SparseSquareExtension.C (d := rootSquare)

def baseEmbedding : Base →+* Ring := liftI.comp (liftY.comp liftBase)

end SaariVerification.TrueTripleCoefficientTable.Symbolic
