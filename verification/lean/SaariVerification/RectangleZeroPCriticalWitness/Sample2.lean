import SaariVerification.RectangleZeroPSparseReplay
import SaariVerification.DenseMonicQuotient
import SaariVerification.RectangleClearedTableReplay
import SaariVerification.RectangleClearedSymmetry

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 26000000


private instance : Fact (1 < 229) := ⟨by decide⟩
def modulusTail : Fin 1 → ZMod 229 := ![214]
abbrev K := ZMod 229
def u : K := 15
def disc : K := 86
abbrev Ratio := SparseSquareExtension K disc
def r : Ratio := ⟨121, 205⟩
noncomputable def param : Ratio := SparseSquareExtension.C u
def qSquare : Ratio := ⟨37, 28⟩
abbrev E := SparseTwoSquare (2 : Ratio) qSquare
noncomputable def inputs : ZeroPRatioSparseInputs (2 : Ratio) qSquare :=
  zeroPRatioSparseInputs param r (2 : Ratio) qSquare
noncomputable def D : E := inputs.denominator
def den : K := 206
def den5 : K := 160
noncomputable def embed : K →+* E := (sparseTwoSquareEmbed _ _).comp SparseSquareExtension.C
noncomputable def D0 : E := embed den
noncomputable def D5 : E := embed den5
private theorem evalBaseDenominator : zeroPRatioDenominatorAt u = den := by decide +kernel
private theorem evalBaseDenominatorFifth : den ^ 5 = den5 := by decide +kernel
theorem evalDenominator : D = D0 := by
  let C₁ : K →+* Ratio := SparseSquareExtension.C
  let C₂ : Ratio →+* E := sparseTwoSquareEmbed _ _
  change C₂ (zeroPRatioDenominatorAt (C₁ u)) = C₂ (C₁ den)
  have h : C₁ (zeroPRatioDenominatorAt u) = zeroPRatioDenominatorAt (C₁ u) := by
    simp only [zeroPRatioDenominatorAt, map_mul, map_pow, map_natCast, map_ofNat, map_sub, map_add, map_one]
  rw [← h, evalBaseDenominator]
theorem evalDenominatorFifth : D0 ^ 5 = D5 := by
  simpa only [D0, D5, map_pow] using congrArg embed evalBaseDenominatorFifth
theorem evalOtherSquare : zeroPRatioQSquareAt param r 2 = qSquare := by
  simp only [zeroPRatioQSquareAt, mul_zero, sub_zero]
  decide +kernel
noncomputable def pos : RectanglePositionLayer E := inputs.position
noncomputable def vel : RectanglePositionLayer E := inputs.velocity
noncomputable def scalars : RectangleCoefficientScalars E := inputs.scalars
abbrev Pos := Vector (Vector E 4) 2
abbrev Cub := Vector (Vector E 4) 4
def expected6 : Ratio := ⟨89, 193⟩
def expected8 : Ratio := ⟨120, 90⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 26000000

def P1 : Pos := #v[
  #v[⟨⟨0, ⟨30, 0⟩⟩, 0⟩,
    ⟨⟨0, ⟨30, 0⟩⟩, 0⟩,
    ⟨⟨0, ⟨199, 0⟩⟩, 0⟩,
    ⟨⟨0, ⟨199, 0⟩⟩, 0⟩],
  #v[⟨⟨0, ⟨147, 109⟩⟩, ⟨⟨1, 0⟩, 0⟩⟩,
    ⟨⟨0, ⟨82, 120⟩⟩, ⟨⟨228, 0⟩, 0⟩⟩,
    ⟨⟨0, ⟨82, 120⟩⟩, ⟨⟨1, 0⟩, 0⟩⟩,
    ⟨⟨0, ⟨147, 109⟩⟩, ⟨⟨228, 0⟩, 0⟩⟩]]
def P0 : Pos := #v[
  #v[⟨⟨⟨5, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨224, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨224, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨5, 0⟩, 0⟩, 0⟩],
  #v[⟨⟨⟨30, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨30, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨199, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨199, 0⟩, 0⟩, 0⟩]]
def W0 : Cub := #v[
  #v[0,
    ⟨⟨⟨220, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨118, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨124, 0⟩, 0⟩, 0⟩],
  #v[⟨⟨⟨220, 0⟩, 0⟩, 0⟩,
    0,
    ⟨⟨⟨124, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨118, 0⟩, 0⟩, 0⟩],
  #v[⟨⟨⟨118, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨124, 0⟩, 0⟩, 0⟩,
    0,
    ⟨⟨⟨220, 0⟩, 0⟩, 0⟩],
  #v[⟨⟨⟨124, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨118, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨220, 0⟩, 0⟩, 0⟩,
    0]]
def T0 : Table E := ⟨#[P0, P1], #[W0]⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 26000000


theorem table0 : computeClearedTable D pos vel scalars 0 = T0 := by
  have h₀ : Vector.ofFn (fun j => Vector.ofFn (pos j)) = P0 := by decide +kernel
  have h₁ : Vector.ofFn (fun j => Vector.ofFn (vel j)) = P1 := by decide +kernel
  have hW : Vector.ofFn (fun i => Vector.ofFn (scalars.initialInverseCube i)) = W0 := by decide +kernel
  have hRows : (Vector.ofFn (fun j => Vector.ofFn (pos j)), Vector.ofFn (fun j => Vector.ofFn (vel j)),
      Vector.ofFn (fun i => Vector.ofFn (scalars.initialInverseCube i))) = (P0, P1, W0) :=
    Prod.ext h₀ (Prod.ext h₁ hW)
  exact congrArg (fun (rs : Pos × Pos × Cub) => Table.mk #[rs.1, rs.2.1] #[rs.2.2]) hRows

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedHalf : E := embed 103
theorem storedHalf_eq : scalars.half = storedHalf := by decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 26000000

def P2 : Pos := #v[
  #v[⟨⟨⟨6, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨223, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨223, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨6, 0⟩, 0⟩, 0⟩],
  #v[⟨⟨⟨19, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨19, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨210, 0⟩, 0⟩, 0⟩,
    ⟨⟨⟨210, 0⟩, 0⟩, 0⟩]]
def W1 : Cub := #v[
  #v[0,
    0,
    ⟨⟨0, ⟨222, 114⟩⟩, 0⟩,
    ⟨0, ⟨⟨77, 0⟩, 0⟩⟩],
  #v[0,
    0,
    ⟨0, ⟨⟨152, 0⟩, 0⟩⟩,
    ⟨⟨0, ⟨7, 115⟩⟩, 0⟩],
  #v[⟨⟨0, ⟨222, 114⟩⟩, 0⟩,
    ⟨0, ⟨⟨152, 0⟩, 0⟩⟩,
    0,
    0],
  #v[⟨0, ⟨⟨77, 0⟩, 0⟩⟩,
    ⟨⟨0, ⟨7, 115⟩⟩, 0⟩,
    0,
    0]]
def T1 : Table E := ⟨T0.positions.push P2, T0.inverseCubes.push W1⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedPositionStep1 : E := embed 150
theorem storedPositionStep1_eq : scalars.positionStep 0 = storedPositionStep1 := by decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position1_00 : T0.toState.clearedNextPosition D scalars 0 0 0 = (P2.get 0).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep1_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position1_01 : T0.toState.clearedNextPosition D scalars 0 0 1 = (P2.get 0).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep1_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position1_02 : T0.toState.clearedNextPosition D scalars 0 0 2 = (P2.get 0).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep1_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position1_03 : T0.toState.clearedNextPosition D scalars 0 0 3 = (P2.get 0).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep1_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position1_10 : T0.toState.clearedNextPosition D scalars 0 1 0 = (P2.get 1).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep1_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position1_11 : T0.toState.clearedNextPosition D scalars 0 1 1 = (P2.get 1).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep1_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position1_12 : T0.toState.clearedNextPosition D scalars 0 1 2 = (P2.get 1).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep1_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position1_13 : T0.toState.clearedNextPosition D scalars 0 1 3 = (P2.get 1).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep1_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem positionEntries1 (a : Fin 2) (i : Fin 4) : T0.toState.clearedNextPosition D scalars 0 a i = (P2.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position1_00
  · exact position1_01
  · exact position1_02
  · exact position1_03
  · exact position1_10
  · exact position1_11
  · exact position1_12
  · exact position1_13

theorem nextPosition1 :
    Vector.ofFn (fun a => Vector.ofFn ((T0.toState.clearedNextPosition D scalars 0) a)) = P2 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries1 ⟨a, ha⟩ ⟨i, hi⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances1_01 : Array E := #[
    0,]

theorem storedDistances1_01_eq (j : ℕ) (hj : j ≤ 0) :
    T0.toState.clearedDistanceSquare D (j + 1) 0 1 = (storedDistances1_01).getD j 0 := by
  interval_cases j
  all_goals
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep1_01 : E := embed 160
theorem storedCubeStep1_01_eq : scalars.inverseCubeStep 0 0 1 = storedCubeStep1_01 := by
  decide +kernel
theorem cube1_01 : T0.toState.clearedNextInverseCube D scalars 0 0 1 = (W1.get 0).get 1 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T0.toState 0 0 1
    (fun j => (storedDistances1_01).getD j 0) storedDistances1_01_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep1_01_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances1_02 : Array E := #[
    ⟨⟨0, ⟨69, 54⟩⟩, 0⟩,]

theorem storedDistances1_02_eq (j : ℕ) (hj : j ≤ 0) :
    T0.toState.clearedDistanceSquare D (j + 1) 0 2 = (storedDistances1_02).getD j 0 := by
  interval_cases j
  all_goals
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep1_02 : E := embed 190
theorem storedCubeStep1_02_eq : scalars.inverseCubeStep 0 0 2 = storedCubeStep1_02 := by
  decide +kernel
theorem cube1_02 : T0.toState.clearedNextInverseCube D scalars 0 0 2 = (W1.get 0).get 2 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T0.toState 0 0 2
    (fun j => (storedDistances1_02).getD j 0) storedDistances1_02_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep1_02_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances1_03 : Array E := #[
    ⟨0, ⟨⟨11, 0⟩, 0⟩⟩,]

theorem storedDistances1_03_eq (j : ℕ) (hj : j ≤ 0) :
    T0.toState.clearedDistanceSquare D (j + 1) 0 3 = (storedDistances1_03).getD j 0 := by
  interval_cases j
  all_goals
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep1_03 : E := embed 208
theorem storedCubeStep1_03_eq : scalars.inverseCubeStep 0 0 3 = storedCubeStep1_03 := by
  decide +kernel
theorem cube1_03 : T0.toState.clearedNextInverseCube D scalars 0 0 3 = (W1.get 0).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T0.toState 0 0 3
    (fun j => (storedDistances1_03).getD j 0) storedDistances1_03_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep1_03_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances1_12 : Array E := #[
    ⟨0, ⟨⟨218, 0⟩, 0⟩⟩,]

theorem storedDistances1_12_eq (j : ℕ) (hj : j ≤ 0) :
    T0.toState.clearedDistanceSquare D (j + 1) 1 2 = (storedDistances1_12).getD j 0 := by
  interval_cases j
  all_goals
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep1_12 : E := embed 208
theorem storedCubeStep1_12_eq : scalars.inverseCubeStep 0 1 2 = storedCubeStep1_12 := by
  decide +kernel
theorem cube1_12 : T0.toState.clearedNextInverseCube D scalars 0 1 2 = (W1.get 1).get 2 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T0.toState 0 1 2
    (fun j => (storedDistances1_12).getD j 0) storedDistances1_12_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep1_12_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances1_13 : Array E := #[
    ⟨⟨0, ⟨160, 175⟩⟩, 0⟩,]

theorem storedDistances1_13_eq (j : ℕ) (hj : j ≤ 0) :
    T0.toState.clearedDistanceSquare D (j + 1) 1 3 = (storedDistances1_13).getD j 0 := by
  interval_cases j
  all_goals
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep1_13 : E := embed 190
theorem storedCubeStep1_13_eq : scalars.inverseCubeStep 0 1 3 = storedCubeStep1_13 := by
  decide +kernel
theorem cube1_13 : T0.toState.clearedNextInverseCube D scalars 0 1 3 = (W1.get 1).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T0.toState 0 1 3
    (fun j => (storedDistances1_13).getD j 0) storedDistances1_13_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep1_13_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances1_23 : Array E := #[
    0,]

theorem storedDistances1_23_eq (j : ℕ) (hj : j ≤ 0) :
    T0.toState.clearedDistanceSquare D (j + 1) 2 3 = (storedDistances1_23).getD j 0 := by
  interval_cases j
  all_goals
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep1_23 : E := embed 160
theorem storedCubeStep1_23_eq : scalars.inverseCubeStep 0 2 3 = storedCubeStep1_23 := by
  decide +kernel
theorem cube1_23 : T0.toState.clearedNextInverseCube D scalars 0 2 3 = (W1.get 2).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T0.toState 0 2 3
    (fun j => (storedDistances1_23).getD j 0) storedDistances1_23_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep1_23_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem pastCubeSymmetry1 (m : ℕ) (hm : m ≤ 0) (i l : Fin 4) :
    T0.toState.inverseCube m i l = T0.toState.inverseCube m l i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases l <;> rfl

private theorem cubeSymmetry1 (i l : Fin 4) : T0.toState.clearedNextInverseCube D scalars 0 i l = T0.toState.clearedNextInverseCube D scalars 0 l i := by
  apply clearedNextInverseCube_comm
  · exact zeroPRatioSparseInputs_cubeStep_comm param r 2 qSquare 0 i l
  · exact fun m hm => pastCubeSymmetry1 m hm i l

private theorem literalCubeSymmetry1 (i l : Fin 4) : (W1.get i).get l = (W1.get l).get i := by
  fin_cases i <;> fin_cases l <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries1 (i l : Fin 4) : T0.toState.clearedNextInverseCube D scalars 0 i l = (W1.get i).get l := by
  fin_cases i <;> fin_cases l
  · exact clearedNextInverseCube_diag D scalars T0.toState 0 0
  · exact cube1_01
  · exact cube1_02
  · exact cube1_03
  · exact (cubeSymmetry1 1 0).trans (cube1_01.trans (literalCubeSymmetry1 0 1))
  · exact clearedNextInverseCube_diag D scalars T0.toState 0 1
  · exact cube1_12
  · exact cube1_13
  · exact (cubeSymmetry1 2 0).trans (cube1_02.trans (literalCubeSymmetry1 0 2))
  · exact (cubeSymmetry1 2 1).trans (cube1_12.trans (literalCubeSymmetry1 1 2))
  · exact clearedNextInverseCube_diag D scalars T0.toState 0 2
  · exact cube1_23
  · exact (cubeSymmetry1 3 0).trans (cube1_03.trans (literalCubeSymmetry1 0 3))
  · exact (cubeSymmetry1 3 1).trans (cube1_13.trans (literalCubeSymmetry1 1 3))
  · exact (cubeSymmetry1 3 2).trans (cube1_23.trans (literalCubeSymmetry1 2 3))
  · exact clearedNextInverseCube_diag D scalars T0.toState 0 3

theorem nextCube1 :
    Vector.ofFn (fun i => Vector.ofFn ((T0.toState.clearedNextInverseCube D scalars 0) i)) = W1 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro l hl
  rw [Vector.getElem_ofFn]
  exact cubeEntries1 ⟨i, hi⟩ ⟨l, hl⟩

theorem table1 : computeClearedTable D pos vel scalars 1 = T1 := by
  rw [computeClearedTable, table0]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T0.toState.clearedNextPosition D scalars 0) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T0.toState.clearedNextInverseCube D scalars 0) i))) =
        (P2, W1) := Prod.ext nextPosition1 nextCube1
  exact congrArg (fun (rs : Pos × Cub) =>
    Table.mk (T0.positions.push rs.1) (T0.inverseCubes.push rs.2)) hRows

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 26000000

def P3 : Pos := #v[
  #v[⟨⟨0, ⟨86, 21⟩⟩, 0⟩,
    ⟨⟨0, ⟨86, 21⟩⟩, 0⟩,
    ⟨⟨0, ⟨143, 208⟩⟩, 0⟩,
    ⟨⟨0, ⟨143, 208⟩⟩, 0⟩],
  #v[⟨⟨0, ⟨180, 3⟩⟩, ⟨⟨76, 0⟩, 0⟩⟩,
    ⟨⟨0, ⟨49, 226⟩⟩, ⟨⟨153, 0⟩, 0⟩⟩,
    ⟨⟨0, ⟨49, 226⟩⟩, ⟨⟨76, 0⟩, 0⟩⟩,
    ⟨⟨0, ⟨180, 3⟩⟩, ⟨⟨153, 0⟩, 0⟩⟩]]
def W2 : Cub := #v[
  #v[0,
    ⟨⟨⟨143, 0⟩, 0⟩, ⟨0, ⟨193, 221⟩⟩⟩,
    ⟨⟨⟨208, 59⟩, 0⟩, 0⟩,
    ⟨⟨⟨227, 208⟩, 0⟩, 0⟩],
  #v[⟨⟨⟨143, 0⟩, 0⟩, ⟨0, ⟨193, 221⟩⟩⟩,
    0,
    ⟨⟨⟨227, 208⟩, 0⟩, 0⟩,
    ⟨⟨⟨208, 59⟩, 0⟩, 0⟩],
  #v[⟨⟨⟨208, 59⟩, 0⟩, 0⟩,
    ⟨⟨⟨227, 208⟩, 0⟩, 0⟩,
    0,
    ⟨⟨⟨143, 0⟩, 0⟩, ⟨0, ⟨36, 8⟩⟩⟩],
  #v[⟨⟨⟨227, 208⟩, 0⟩, 0⟩,
    ⟨⟨⟨208, 59⟩, 0⟩, 0⟩,
    ⟨⟨⟨143, 0⟩, 0⟩, ⟨0, ⟨36, 8⟩⟩⟩,
    0]]
def T2 : Table E := ⟨T1.positions.push P3, T1.inverseCubes.push W2⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedPositionStep2 : E := embed 50
theorem storedPositionStep2_eq : scalars.positionStep 1 = storedPositionStep2 := by decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position2_00 : T1.toState.clearedNextPosition D scalars 1 0 0 = (P3.get 0).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep2_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position2_01 : T1.toState.clearedNextPosition D scalars 1 0 1 = (P3.get 0).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep2_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position2_02 : T1.toState.clearedNextPosition D scalars 1 0 2 = (P3.get 0).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep2_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position2_03 : T1.toState.clearedNextPosition D scalars 1 0 3 = (P3.get 0).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep2_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position2_10 : T1.toState.clearedNextPosition D scalars 1 1 0 = (P3.get 1).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep2_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position2_11 : T1.toState.clearedNextPosition D scalars 1 1 1 = (P3.get 1).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep2_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position2_12 : T1.toState.clearedNextPosition D scalars 1 1 2 = (P3.get 1).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep2_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position2_13 : T1.toState.clearedNextPosition D scalars 1 1 3 = (P3.get 1).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep2_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem positionEntries2 (a : Fin 2) (i : Fin 4) : T1.toState.clearedNextPosition D scalars 1 a i = (P3.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position2_00
  · exact position2_01
  · exact position2_02
  · exact position2_03
  · exact position2_10
  · exact position2_11
  · exact position2_12
  · exact position2_13

theorem nextPosition2 :
    Vector.ofFn (fun a => Vector.ofFn ((T1.toState.clearedNextPosition D scalars 1) a)) = P3 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries2 ⟨a, ha⟩ ⟨i, hi⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances2_01 : Array E := #[
    0,
    ⟨⟨⟨119, 0⟩, 0⟩, ⟨0, ⟨151, 59⟩⟩⟩,]

theorem storedDistances2_01_eq (j : ℕ) (hj : j ≤ 1) :
    T1.toState.clearedDistanceSquare D (j + 1) 0 1 = (storedDistances2_01).getD j 0 := by
  by_cases hj' : j ≤ 0
  · have hKeep : T1.toState.clearedDistanceSquare D (j + 1) 0 1 =
        T0.toState.clearedDistanceSquare D (j + 1) 0 1 :=
      clearedDistanceSquare_of_pushed_rows D T0 P2 W1 (j + 1) (by change j + 1 < 2; omega) 0 1
    have hStored : (storedDistances1_01).getD j 0 = (storedDistances2_01).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances1_01_eq j hj').trans hStored)
  · have hLast : j = 1 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep2_01 : E := embed 80
theorem storedCubeStep2_01_eq : scalars.inverseCubeStep 1 0 1 = storedCubeStep2_01 := by
  decide +kernel
theorem cube2_01 : T1.toState.clearedNextInverseCube D scalars 1 0 1 = (W2.get 0).get 1 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T1.toState 1 0 1
    (fun j => (storedDistances2_01).getD j 0) storedDistances2_01_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep2_01_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances2_02 : Array E := #[
    ⟨⟨0, ⟨69, 54⟩⟩, 0⟩,
    ⟨⟨⟨136, 171⟩, 0⟩, 0⟩,]

theorem storedDistances2_02_eq (j : ℕ) (hj : j ≤ 1) :
    T1.toState.clearedDistanceSquare D (j + 1) 0 2 = (storedDistances2_02).getD j 0 := by
  by_cases hj' : j ≤ 0
  · have hKeep : T1.toState.clearedDistanceSquare D (j + 1) 0 2 =
        T0.toState.clearedDistanceSquare D (j + 1) 0 2 :=
      clearedDistanceSquare_of_pushed_rows D T0 P2 W1 (j + 1) (by change j + 1 < 2; omega) 0 2
    have hStored : (storedDistances1_02).getD j 0 = (storedDistances2_02).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances1_02_eq j hj').trans hStored)
  · have hLast : j = 1 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep2_02 : E := embed 95
theorem storedCubeStep2_02_eq : scalars.inverseCubeStep 1 0 2 = storedCubeStep2_02 := by
  decide +kernel
theorem cube2_02 : T1.toState.clearedNextInverseCube D scalars 1 0 2 = (W2.get 0).get 2 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T1.toState 1 0 2
    (fun j => (storedDistances2_02).getD j 0) storedDistances2_02_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep2_02_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances2_03 : Array E := #[
    ⟨0, ⟨⟨11, 0⟩, 0⟩⟩,
    ⟨⟨⟨203, 58⟩, 0⟩, 0⟩,]

theorem storedDistances2_03_eq (j : ℕ) (hj : j ≤ 1) :
    T1.toState.clearedDistanceSquare D (j + 1) 0 3 = (storedDistances2_03).getD j 0 := by
  by_cases hj' : j ≤ 0
  · have hKeep : T1.toState.clearedDistanceSquare D (j + 1) 0 3 =
        T0.toState.clearedDistanceSquare D (j + 1) 0 3 :=
      clearedDistanceSquare_of_pushed_rows D T0 P2 W1 (j + 1) (by change j + 1 < 2; omega) 0 3
    have hStored : (storedDistances1_03).getD j 0 = (storedDistances2_03).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances1_03_eq j hj').trans hStored)
  · have hLast : j = 1 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep2_03 : E := embed 104
theorem storedCubeStep2_03_eq : scalars.inverseCubeStep 1 0 3 = storedCubeStep2_03 := by
  decide +kernel
theorem cube2_03 : T1.toState.clearedNextInverseCube D scalars 1 0 3 = (W2.get 0).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T1.toState 1 0 3
    (fun j => (storedDistances2_03).getD j 0) storedDistances2_03_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep2_03_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances2_12 : Array E := #[
    ⟨0, ⟨⟨218, 0⟩, 0⟩⟩,
    ⟨⟨⟨203, 58⟩, 0⟩, 0⟩,]

theorem storedDistances2_12_eq (j : ℕ) (hj : j ≤ 1) :
    T1.toState.clearedDistanceSquare D (j + 1) 1 2 = (storedDistances2_12).getD j 0 := by
  by_cases hj' : j ≤ 0
  · have hKeep : T1.toState.clearedDistanceSquare D (j + 1) 1 2 =
        T0.toState.clearedDistanceSquare D (j + 1) 1 2 :=
      clearedDistanceSquare_of_pushed_rows D T0 P2 W1 (j + 1) (by change j + 1 < 2; omega) 1 2
    have hStored : (storedDistances1_12).getD j 0 = (storedDistances2_12).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances1_12_eq j hj').trans hStored)
  · have hLast : j = 1 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep2_12 : E := embed 104
theorem storedCubeStep2_12_eq : scalars.inverseCubeStep 1 1 2 = storedCubeStep2_12 := by
  decide +kernel
theorem cube2_12 : T1.toState.clearedNextInverseCube D scalars 1 1 2 = (W2.get 1).get 2 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T1.toState 1 1 2
    (fun j => (storedDistances2_12).getD j 0) storedDistances2_12_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep2_12_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances2_13 : Array E := #[
    ⟨⟨0, ⟨160, 175⟩⟩, 0⟩,
    ⟨⟨⟨136, 171⟩, 0⟩, 0⟩,]

theorem storedDistances2_13_eq (j : ℕ) (hj : j ≤ 1) :
    T1.toState.clearedDistanceSquare D (j + 1) 1 3 = (storedDistances2_13).getD j 0 := by
  by_cases hj' : j ≤ 0
  · have hKeep : T1.toState.clearedDistanceSquare D (j + 1) 1 3 =
        T0.toState.clearedDistanceSquare D (j + 1) 1 3 :=
      clearedDistanceSquare_of_pushed_rows D T0 P2 W1 (j + 1) (by change j + 1 < 2; omega) 1 3
    have hStored : (storedDistances1_13).getD j 0 = (storedDistances2_13).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances1_13_eq j hj').trans hStored)
  · have hLast : j = 1 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep2_13 : E := embed 95
theorem storedCubeStep2_13_eq : scalars.inverseCubeStep 1 1 3 = storedCubeStep2_13 := by
  decide +kernel
theorem cube2_13 : T1.toState.clearedNextInverseCube D scalars 1 1 3 = (W2.get 1).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T1.toState 1 1 3
    (fun j => (storedDistances2_13).getD j 0) storedDistances2_13_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep2_13_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances2_23 : Array E := #[
    0,
    ⟨⟨⟨119, 0⟩, 0⟩, ⟨0, ⟨78, 170⟩⟩⟩,]

theorem storedDistances2_23_eq (j : ℕ) (hj : j ≤ 1) :
    T1.toState.clearedDistanceSquare D (j + 1) 2 3 = (storedDistances2_23).getD j 0 := by
  by_cases hj' : j ≤ 0
  · have hKeep : T1.toState.clearedDistanceSquare D (j + 1) 2 3 =
        T0.toState.clearedDistanceSquare D (j + 1) 2 3 :=
      clearedDistanceSquare_of_pushed_rows D T0 P2 W1 (j + 1) (by change j + 1 < 2; omega) 2 3
    have hStored : (storedDistances1_23).getD j 0 = (storedDistances2_23).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances1_23_eq j hj').trans hStored)
  · have hLast : j = 1 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep2_23 : E := embed 80
theorem storedCubeStep2_23_eq : scalars.inverseCubeStep 1 2 3 = storedCubeStep2_23 := by
  decide +kernel
theorem cube2_23 : T1.toState.clearedNextInverseCube D scalars 1 2 3 = (W2.get 2).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T1.toState 1 2 3
    (fun j => (storedDistances2_23).getD j 0) storedDistances2_23_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep2_23_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem pastCubeSymmetry2 (m : ℕ) (hm : m ≤ 1) (i l : Fin 4) :
    T1.toState.inverseCube m i l = T1.toState.inverseCube m l i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases l <;> rfl

private theorem cubeSymmetry2 (i l : Fin 4) : T1.toState.clearedNextInverseCube D scalars 1 i l = T1.toState.clearedNextInverseCube D scalars 1 l i := by
  apply clearedNextInverseCube_comm
  · exact zeroPRatioSparseInputs_cubeStep_comm param r 2 qSquare 1 i l
  · exact fun m hm => pastCubeSymmetry2 m hm i l

private theorem literalCubeSymmetry2 (i l : Fin 4) : (W2.get i).get l = (W2.get l).get i := by
  fin_cases i <;> fin_cases l <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries2 (i l : Fin 4) : T1.toState.clearedNextInverseCube D scalars 1 i l = (W2.get i).get l := by
  fin_cases i <;> fin_cases l
  · exact clearedNextInverseCube_diag D scalars T1.toState 1 0
  · exact cube2_01
  · exact cube2_02
  · exact cube2_03
  · exact (cubeSymmetry2 1 0).trans (cube2_01.trans (literalCubeSymmetry2 0 1))
  · exact clearedNextInverseCube_diag D scalars T1.toState 1 1
  · exact cube2_12
  · exact cube2_13
  · exact (cubeSymmetry2 2 0).trans (cube2_02.trans (literalCubeSymmetry2 0 2))
  · exact (cubeSymmetry2 2 1).trans (cube2_12.trans (literalCubeSymmetry2 1 2))
  · exact clearedNextInverseCube_diag D scalars T1.toState 1 2
  · exact cube2_23
  · exact (cubeSymmetry2 3 0).trans (cube2_03.trans (literalCubeSymmetry2 0 3))
  · exact (cubeSymmetry2 3 1).trans (cube2_13.trans (literalCubeSymmetry2 1 3))
  · exact (cubeSymmetry2 3 2).trans (cube2_23.trans (literalCubeSymmetry2 2 3))
  · exact clearedNextInverseCube_diag D scalars T1.toState 1 3

theorem nextCube2 :
    Vector.ofFn (fun i => Vector.ofFn ((T1.toState.clearedNextInverseCube D scalars 1) i)) = W2 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro l hl
  rw [Vector.getElem_ofFn]
  exact cubeEntries2 ⟨i, hi⟩ ⟨l, hl⟩

theorem table2 : computeClearedTable D pos vel scalars 2 = T2 := by
  rw [computeClearedTable, table1]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T1.toState.clearedNextPosition D scalars 1) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T1.toState.clearedNextInverseCube D scalars 1) i))) =
        (P3, W2) := Prod.ext nextPosition2 nextCube2
  exact congrArg (fun (rs : Pos × Cub) =>
    Table.mk (T1.positions.push rs.1) (T1.inverseCubes.push rs.2)) hRows

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 26000000

def P4 : Pos := #v[
  #v[⟨⟨⟨32, 143⟩, 0⟩, ⟨0, ⟨140, 168⟩⟩⟩,
    ⟨⟨⟨197, 86⟩, 0⟩, ⟨0, ⟨89, 61⟩⟩⟩,
    ⟨⟨⟨197, 86⟩, 0⟩, ⟨0, ⟨140, 168⟩⟩⟩,
    ⟨⟨⟨32, 143⟩, 0⟩, ⟨0, ⟨89, 61⟩⟩⟩],
  #v[⟨⟨⟨144, 167⟩, 0⟩, 0⟩,
    ⟨⟨⟨144, 167⟩, 0⟩, 0⟩,
    ⟨⟨⟨85, 62⟩, 0⟩, 0⟩,
    ⟨⟨⟨85, 62⟩, 0⟩, 0⟩]]
def W3 : Cub := #v[
  #v[0,
    0,
    ⟨⟨0, ⟨99, 124⟩⟩, 0⟩,
    ⟨0, ⟨⟨9, 34⟩, 0⟩⟩],
  #v[0,
    0,
    ⟨0, ⟨⟨220, 195⟩, 0⟩⟩,
    ⟨⟨0, ⟨130, 105⟩⟩, 0⟩],
  #v[⟨⟨0, ⟨99, 124⟩⟩, 0⟩,
    ⟨0, ⟨⟨220, 195⟩, 0⟩⟩,
    0,
    0],
  #v[⟨0, ⟨⟨9, 34⟩, 0⟩⟩,
    ⟨⟨0, ⟨130, 105⟩⟩, 0⟩,
    0,
    0]]
def T3 : Table E := ⟨T2.positions.push P4, T2.inverseCubes.push W3⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedPositionStep3 : E := embed 25
theorem storedPositionStep3_eq : scalars.positionStep 2 = storedPositionStep3 := by decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position3_00 : T2.toState.clearedNextPosition D scalars 2 0 0 = (P4.get 0).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep3_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position3_01 : T2.toState.clearedNextPosition D scalars 2 0 1 = (P4.get 0).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep3_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position3_02 : T2.toState.clearedNextPosition D scalars 2 0 2 = (P4.get 0).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep3_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position3_03 : T2.toState.clearedNextPosition D scalars 2 0 3 = (P4.get 0).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep3_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position3_10 : T2.toState.clearedNextPosition D scalars 2 1 0 = (P4.get 1).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep3_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position3_11 : T2.toState.clearedNextPosition D scalars 2 1 1 = (P4.get 1).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep3_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position3_12 : T2.toState.clearedNextPosition D scalars 2 1 2 = (P4.get 1).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep3_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position3_13 : T2.toState.clearedNextPosition D scalars 2 1 3 = (P4.get 1).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep3_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem positionEntries3 (a : Fin 2) (i : Fin 4) : T2.toState.clearedNextPosition D scalars 2 a i = (P4.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position3_00
  · exact position3_01
  · exact position3_02
  · exact position3_03
  · exact position3_10
  · exact position3_11
  · exact position3_12
  · exact position3_13

theorem nextPosition3 :
    Vector.ofFn (fun a => Vector.ofFn ((T2.toState.clearedNextPosition D scalars 2) a)) = P4 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries3 ⟨a, ha⟩ ⟨i, hi⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances3_01 : Array E := #[
    0,
    ⟨⟨⟨119, 0⟩, 0⟩, ⟨0, ⟨151, 59⟩⟩⟩,
    0,]

theorem storedDistances3_01_eq (j : ℕ) (hj : j ≤ 2) :
    T2.toState.clearedDistanceSquare D (j + 1) 0 1 = (storedDistances3_01).getD j 0 := by
  by_cases hj' : j ≤ 1
  · have hKeep : T2.toState.clearedDistanceSquare D (j + 1) 0 1 =
        T1.toState.clearedDistanceSquare D (j + 1) 0 1 :=
      clearedDistanceSquare_of_pushed_rows D T1 P3 W2 (j + 1) (by change j + 1 < 3; omega) 0 1
    have hStored : (storedDistances2_01).getD j 0 = (storedDistances3_01).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances2_01_eq j hj').trans hStored)
  · have hLast : j = 2 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep3_01 : E := embed 206
theorem storedCubeStep3_01_eq : scalars.inverseCubeStep 2 0 1 = storedCubeStep3_01 := by
  decide +kernel
theorem cube3_01 : T2.toState.clearedNextInverseCube D scalars 2 0 1 = (W3.get 0).get 1 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T2.toState 2 0 1
    (fun j => (storedDistances3_01).getD j 0) storedDistances3_01_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep3_01_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances3_02 : Array E := #[
    ⟨⟨0, ⟨69, 54⟩⟩, 0⟩,
    ⟨⟨⟨136, 171⟩, 0⟩, 0⟩,
    ⟨⟨0, ⟨71, 162⟩⟩, 0⟩,]

theorem storedDistances3_02_eq (j : ℕ) (hj : j ≤ 2) :
    T2.toState.clearedDistanceSquare D (j + 1) 0 2 = (storedDistances3_02).getD j 0 := by
  by_cases hj' : j ≤ 1
  · have hKeep : T2.toState.clearedDistanceSquare D (j + 1) 0 2 =
        T1.toState.clearedDistanceSquare D (j + 1) 0 2 :=
      clearedDistanceSquare_of_pushed_rows D T1 P3 W2 (j + 1) (by change j + 1 < 3; omega) 0 2
    have hStored : (storedDistances2_02).getD j 0 = (storedDistances3_02).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances2_02_eq j hj').trans hStored)
  · have hLast : j = 2 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep3_02 : E := embed 216
theorem storedCubeStep3_02_eq : scalars.inverseCubeStep 2 0 2 = storedCubeStep3_02 := by
  decide +kernel
theorem cube3_02 : T2.toState.clearedNextInverseCube D scalars 2 0 2 = (W3.get 0).get 2 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T2.toState 2 0 2
    (fun j => (storedDistances3_02).getD j 0) storedDistances3_02_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep3_02_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances3_03 : Array E := #[
    ⟨0, ⟨⟨11, 0⟩, 0⟩⟩,
    ⟨⟨⟨203, 58⟩, 0⟩, 0⟩,
    ⟨0, ⟨⟨195, 0⟩, 0⟩⟩,]

theorem storedDistances3_03_eq (j : ℕ) (hj : j ≤ 2) :
    T2.toState.clearedDistanceSquare D (j + 1) 0 3 = (storedDistances3_03).getD j 0 := by
  by_cases hj' : j ≤ 1
  · have hKeep : T2.toState.clearedDistanceSquare D (j + 1) 0 3 =
        T1.toState.clearedDistanceSquare D (j + 1) 0 3 :=
      clearedDistanceSquare_of_pushed_rows D T1 P3 W2 (j + 1) (by change j + 1 < 3; omega) 0 3
    have hStored : (storedDistances2_03).getD j 0 = (storedDistances3_03).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances2_03_eq j hj').trans hStored)
  · have hLast : j = 2 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep3_03 : E := embed 222
theorem storedCubeStep3_03_eq : scalars.inverseCubeStep 2 0 3 = storedCubeStep3_03 := by
  decide +kernel
theorem cube3_03 : T2.toState.clearedNextInverseCube D scalars 2 0 3 = (W3.get 0).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T2.toState 2 0 3
    (fun j => (storedDistances3_03).getD j 0) storedDistances3_03_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep3_03_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances3_12 : Array E := #[
    ⟨0, ⟨⟨218, 0⟩, 0⟩⟩,
    ⟨⟨⟨203, 58⟩, 0⟩, 0⟩,
    ⟨0, ⟨⟨34, 0⟩, 0⟩⟩,]

theorem storedDistances3_12_eq (j : ℕ) (hj : j ≤ 2) :
    T2.toState.clearedDistanceSquare D (j + 1) 1 2 = (storedDistances3_12).getD j 0 := by
  by_cases hj' : j ≤ 1
  · have hKeep : T2.toState.clearedDistanceSquare D (j + 1) 1 2 =
        T1.toState.clearedDistanceSquare D (j + 1) 1 2 :=
      clearedDistanceSquare_of_pushed_rows D T1 P3 W2 (j + 1) (by change j + 1 < 3; omega) 1 2
    have hStored : (storedDistances2_12).getD j 0 = (storedDistances3_12).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances2_12_eq j hj').trans hStored)
  · have hLast : j = 2 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep3_12 : E := embed 222
theorem storedCubeStep3_12_eq : scalars.inverseCubeStep 2 1 2 = storedCubeStep3_12 := by
  decide +kernel
theorem cube3_12 : T2.toState.clearedNextInverseCube D scalars 2 1 2 = (W3.get 1).get 2 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T2.toState 2 1 2
    (fun j => (storedDistances3_12).getD j 0) storedDistances3_12_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep3_12_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances3_13 : Array E := #[
    ⟨⟨0, ⟨160, 175⟩⟩, 0⟩,
    ⟨⟨⟨136, 171⟩, 0⟩, 0⟩,
    ⟨⟨0, ⟨158, 67⟩⟩, 0⟩,]

theorem storedDistances3_13_eq (j : ℕ) (hj : j ≤ 2) :
    T2.toState.clearedDistanceSquare D (j + 1) 1 3 = (storedDistances3_13).getD j 0 := by
  by_cases hj' : j ≤ 1
  · have hKeep : T2.toState.clearedDistanceSquare D (j + 1) 1 3 =
        T1.toState.clearedDistanceSquare D (j + 1) 1 3 :=
      clearedDistanceSquare_of_pushed_rows D T1 P3 W2 (j + 1) (by change j + 1 < 3; omega) 1 3
    have hStored : (storedDistances2_13).getD j 0 = (storedDistances3_13).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances2_13_eq j hj').trans hStored)
  · have hLast : j = 2 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep3_13 : E := embed 216
theorem storedCubeStep3_13_eq : scalars.inverseCubeStep 2 1 3 = storedCubeStep3_13 := by
  decide +kernel
theorem cube3_13 : T2.toState.clearedNextInverseCube D scalars 2 1 3 = (W3.get 1).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T2.toState 2 1 3
    (fun j => (storedDistances3_13).getD j 0) storedDistances3_13_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep3_13_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances3_23 : Array E := #[
    0,
    ⟨⟨⟨119, 0⟩, 0⟩, ⟨0, ⟨78, 170⟩⟩⟩,
    0,]

theorem storedDistances3_23_eq (j : ℕ) (hj : j ≤ 2) :
    T2.toState.clearedDistanceSquare D (j + 1) 2 3 = (storedDistances3_23).getD j 0 := by
  by_cases hj' : j ≤ 1
  · have hKeep : T2.toState.clearedDistanceSquare D (j + 1) 2 3 =
        T1.toState.clearedDistanceSquare D (j + 1) 2 3 :=
      clearedDistanceSquare_of_pushed_rows D T1 P3 W2 (j + 1) (by change j + 1 < 3; omega) 2 3
    have hStored : (storedDistances2_23).getD j 0 = (storedDistances3_23).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances2_23_eq j hj').trans hStored)
  · have hLast : j = 2 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep3_23 : E := embed 206
theorem storedCubeStep3_23_eq : scalars.inverseCubeStep 2 2 3 = storedCubeStep3_23 := by
  decide +kernel
theorem cube3_23 : T2.toState.clearedNextInverseCube D scalars 2 2 3 = (W3.get 2).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T2.toState 2 2 3
    (fun j => (storedDistances3_23).getD j 0) storedDistances3_23_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep3_23_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem pastCubeSymmetry3 (m : ℕ) (hm : m ≤ 2) (i l : Fin 4) :
    T2.toState.inverseCube m i l = T2.toState.inverseCube m l i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases l <;> rfl

private theorem cubeSymmetry3 (i l : Fin 4) : T2.toState.clearedNextInverseCube D scalars 2 i l = T2.toState.clearedNextInverseCube D scalars 2 l i := by
  apply clearedNextInverseCube_comm
  · exact zeroPRatioSparseInputs_cubeStep_comm param r 2 qSquare 2 i l
  · exact fun m hm => pastCubeSymmetry3 m hm i l

private theorem literalCubeSymmetry3 (i l : Fin 4) : (W3.get i).get l = (W3.get l).get i := by
  fin_cases i <;> fin_cases l <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries3 (i l : Fin 4) : T2.toState.clearedNextInverseCube D scalars 2 i l = (W3.get i).get l := by
  fin_cases i <;> fin_cases l
  · exact clearedNextInverseCube_diag D scalars T2.toState 2 0
  · exact cube3_01
  · exact cube3_02
  · exact cube3_03
  · exact (cubeSymmetry3 1 0).trans (cube3_01.trans (literalCubeSymmetry3 0 1))
  · exact clearedNextInverseCube_diag D scalars T2.toState 2 1
  · exact cube3_12
  · exact cube3_13
  · exact (cubeSymmetry3 2 0).trans (cube3_02.trans (literalCubeSymmetry3 0 2))
  · exact (cubeSymmetry3 2 1).trans (cube3_12.trans (literalCubeSymmetry3 1 2))
  · exact clearedNextInverseCube_diag D scalars T2.toState 2 2
  · exact cube3_23
  · exact (cubeSymmetry3 3 0).trans (cube3_03.trans (literalCubeSymmetry3 0 3))
  · exact (cubeSymmetry3 3 1).trans (cube3_13.trans (literalCubeSymmetry3 1 3))
  · exact (cubeSymmetry3 3 2).trans (cube3_23.trans (literalCubeSymmetry3 2 3))
  · exact clearedNextInverseCube_diag D scalars T2.toState 2 3

theorem nextCube3 :
    Vector.ofFn (fun i => Vector.ofFn ((T2.toState.clearedNextInverseCube D scalars 2) i)) = W3 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro l hl
  rw [Vector.getElem_ofFn]
  exact cubeEntries3 ⟨i, hi⟩ ⟨l, hl⟩

theorem table3 : computeClearedTable D pos vel scalars 3 = T3 := by
  rw [computeClearedTable, table2]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T2.toState.clearedNextPosition D scalars 2) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T2.toState.clearedNextInverseCube D scalars 2) i))) =
        (P4, W3) := Prod.ext nextPosition3 nextCube3
  exact congrArg (fun (rs : Pos × Cub) =>
    Table.mk (T2.positions.push rs.1) (T2.inverseCubes.push rs.2)) hRows

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 26000000

def P5 : Pos := #v[
  #v[⟨⟨0, ⟨74, 44⟩⟩, 0⟩,
    ⟨⟨0, ⟨74, 44⟩⟩, 0⟩,
    ⟨⟨0, ⟨155, 185⟩⟩, 0⟩,
    ⟨⟨0, ⟨155, 185⟩⟩, 0⟩],
  #v[⟨⟨0, ⟨87, 202⟩⟩, ⟨⟨144, 155⟩, 0⟩⟩,
    ⟨⟨0, ⟨142, 27⟩⟩, ⟨⟨85, 74⟩, 0⟩⟩,
    ⟨⟨0, ⟨142, 27⟩⟩, ⟨⟨144, 155⟩, 0⟩⟩,
    ⟨⟨0, ⟨87, 202⟩⟩, ⟨⟨85, 74⟩, 0⟩⟩]]
def W4 : Cub := #v[
  #v[0,
    ⟨⟨⟨162, 24⟩, 0⟩, ⟨0, ⟨33, 6⟩⟩⟩,
    ⟨⟨⟨225, 146⟩, 0⟩, 0⟩,
    ⟨⟨⟨60, 76⟩, 0⟩, 0⟩],
  #v[⟨⟨⟨162, 24⟩, 0⟩, ⟨0, ⟨33, 6⟩⟩⟩,
    0,
    ⟨⟨⟨60, 76⟩, 0⟩, 0⟩,
    ⟨⟨⟨225, 146⟩, 0⟩, 0⟩],
  #v[⟨⟨⟨225, 146⟩, 0⟩, 0⟩,
    ⟨⟨⟨60, 76⟩, 0⟩, 0⟩,
    0,
    ⟨⟨⟨162, 24⟩, 0⟩, ⟨0, ⟨196, 223⟩⟩⟩],
  #v[⟨⟨⟨60, 76⟩, 0⟩, 0⟩,
    ⟨⟨⟨225, 146⟩, 0⟩, 0⟩,
    ⟨⟨⟨162, 24⟩, 0⟩, ⟨0, ⟨196, 223⟩⟩⟩,
    0]]
def T4 : Table E := ⟨T3.positions.push P5, T3.inverseCubes.push W4⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedPositionStep4 : E := embed 15
theorem storedPositionStep4_eq : scalars.positionStep 3 = storedPositionStep4 := by decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position4_00 : T3.toState.clearedNextPosition D scalars 3 0 0 = (P5.get 0).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep4_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position4_01 : T3.toState.clearedNextPosition D scalars 3 0 1 = (P5.get 0).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep4_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position4_02 : T3.toState.clearedNextPosition D scalars 3 0 2 = (P5.get 0).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep4_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position4_03 : T3.toState.clearedNextPosition D scalars 3 0 3 = (P5.get 0).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep4_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position4_10 : T3.toState.clearedNextPosition D scalars 3 1 0 = (P5.get 1).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep4_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position4_11 : T3.toState.clearedNextPosition D scalars 3 1 1 = (P5.get 1).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep4_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position4_12 : T3.toState.clearedNextPosition D scalars 3 1 2 = (P5.get 1).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep4_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position4_13 : T3.toState.clearedNextPosition D scalars 3 1 3 = (P5.get 1).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep4_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem positionEntries4 (a : Fin 2) (i : Fin 4) : T3.toState.clearedNextPosition D scalars 3 a i = (P5.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position4_00
  · exact position4_01
  · exact position4_02
  · exact position4_03
  · exact position4_10
  · exact position4_11
  · exact position4_12
  · exact position4_13

theorem nextPosition4 :
    Vector.ofFn (fun a => Vector.ofFn ((T3.toState.clearedNextPosition D scalars 3) a)) = P5 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries4 ⟨a, ha⟩ ⟨i, hi⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances4_01 : Array E := #[
    0,
    ⟨⟨⟨119, 0⟩, 0⟩, ⟨0, ⟨151, 59⟩⟩⟩,
    0,
    ⟨⟨⟨58, 42⟩, 0⟩, ⟨0, ⟨156, 159⟩⟩⟩,]

theorem storedDistances4_01_eq (j : ℕ) (hj : j ≤ 3) :
    T3.toState.clearedDistanceSquare D (j + 1) 0 1 = (storedDistances4_01).getD j 0 := by
  by_cases hj' : j ≤ 2
  · have hKeep : T3.toState.clearedDistanceSquare D (j + 1) 0 1 =
        T2.toState.clearedDistanceSquare D (j + 1) 0 1 :=
      clearedDistanceSquare_of_pushed_rows D T2 P4 W3 (j + 1) (by change j + 1 < 4; omega) 0 1
    have hStored : (storedDistances3_01).getD j 0 = (storedDistances4_01).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances3_01_eq j hj').trans hStored)
  · have hLast : j = 3 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep4_01 : E := embed 40
theorem storedCubeStep4_01_eq : scalars.inverseCubeStep 3 0 1 = storedCubeStep4_01 := by
  decide +kernel
theorem cube4_01 : T3.toState.clearedNextInverseCube D scalars 3 0 1 = (W4.get 0).get 1 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T3.toState 3 0 1
    (fun j => (storedDistances4_01).getD j 0) storedDistances4_01_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep4_01_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances4_02 : Array E := #[
    ⟨⟨0, ⟨69, 54⟩⟩, 0⟩,
    ⟨⟨⟨136, 171⟩, 0⟩, 0⟩,
    ⟨⟨0, ⟨71, 162⟩⟩, 0⟩,
    ⟨⟨⟨62, 115⟩, 0⟩, 0⟩,]

theorem storedDistances4_02_eq (j : ℕ) (hj : j ≤ 3) :
    T3.toState.clearedDistanceSquare D (j + 1) 0 2 = (storedDistances4_02).getD j 0 := by
  by_cases hj' : j ≤ 2
  · have hKeep : T3.toState.clearedDistanceSquare D (j + 1) 0 2 =
        T2.toState.clearedDistanceSquare D (j + 1) 0 2 :=
      clearedDistanceSquare_of_pushed_rows D T2 P4 W3 (j + 1) (by change j + 1 < 4; omega) 0 2
    have hStored : (storedDistances3_02).getD j 0 = (storedDistances4_02).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances3_02_eq j hj').trans hStored)
  · have hLast : j = 3 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep4_02 : E := embed 162
theorem storedCubeStep4_02_eq : scalars.inverseCubeStep 3 0 2 = storedCubeStep4_02 := by
  decide +kernel
theorem cube4_02 : T3.toState.clearedNextInverseCube D scalars 3 0 2 = (W4.get 0).get 2 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T3.toState 3 0 2
    (fun j => (storedDistances4_02).getD j 0) storedDistances4_02_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep4_02_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances4_03 : Array E := #[
    ⟨0, ⟨⟨11, 0⟩, 0⟩⟩,
    ⟨⟨⟨203, 58⟩, 0⟩, 0⟩,
    ⟨0, ⟨⟨195, 0⟩, 0⟩⟩,
    ⟨⟨⟨109, 72⟩, 0⟩, 0⟩,]

theorem storedDistances4_03_eq (j : ℕ) (hj : j ≤ 3) :
    T3.toState.clearedDistanceSquare D (j + 1) 0 3 = (storedDistances4_03).getD j 0 := by
  by_cases hj' : j ≤ 2
  · have hKeep : T3.toState.clearedDistanceSquare D (j + 1) 0 3 =
        T2.toState.clearedDistanceSquare D (j + 1) 0 3 :=
      clearedDistanceSquare_of_pushed_rows D T2 P4 W3 (j + 1) (by change j + 1 < 4; omega) 0 3
    have hStored : (storedDistances3_03).getD j 0 = (storedDistances4_03).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances3_03_eq j hj').trans hStored)
  · have hLast : j = 3 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep4_03 : E := embed 52
theorem storedCubeStep4_03_eq : scalars.inverseCubeStep 3 0 3 = storedCubeStep4_03 := by
  decide +kernel
theorem cube4_03 : T3.toState.clearedNextInverseCube D scalars 3 0 3 = (W4.get 0).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T3.toState 3 0 3
    (fun j => (storedDistances4_03).getD j 0) storedDistances4_03_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep4_03_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances4_12 : Array E := #[
    ⟨0, ⟨⟨218, 0⟩, 0⟩⟩,
    ⟨⟨⟨203, 58⟩, 0⟩, 0⟩,
    ⟨0, ⟨⟨34, 0⟩, 0⟩⟩,
    ⟨⟨⟨109, 72⟩, 0⟩, 0⟩,]

theorem storedDistances4_12_eq (j : ℕ) (hj : j ≤ 3) :
    T3.toState.clearedDistanceSquare D (j + 1) 1 2 = (storedDistances4_12).getD j 0 := by
  by_cases hj' : j ≤ 2
  · have hKeep : T3.toState.clearedDistanceSquare D (j + 1) 1 2 =
        T2.toState.clearedDistanceSquare D (j + 1) 1 2 :=
      clearedDistanceSquare_of_pushed_rows D T2 P4 W3 (j + 1) (by change j + 1 < 4; omega) 1 2
    have hStored : (storedDistances3_12).getD j 0 = (storedDistances4_12).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances3_12_eq j hj').trans hStored)
  · have hLast : j = 3 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep4_12 : E := embed 52
theorem storedCubeStep4_12_eq : scalars.inverseCubeStep 3 1 2 = storedCubeStep4_12 := by
  decide +kernel
theorem cube4_12 : T3.toState.clearedNextInverseCube D scalars 3 1 2 = (W4.get 1).get 2 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T3.toState 3 1 2
    (fun j => (storedDistances4_12).getD j 0) storedDistances4_12_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep4_12_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances4_13 : Array E := #[
    ⟨⟨0, ⟨160, 175⟩⟩, 0⟩,
    ⟨⟨⟨136, 171⟩, 0⟩, 0⟩,
    ⟨⟨0, ⟨158, 67⟩⟩, 0⟩,
    ⟨⟨⟨62, 115⟩, 0⟩, 0⟩,]

theorem storedDistances4_13_eq (j : ℕ) (hj : j ≤ 3) :
    T3.toState.clearedDistanceSquare D (j + 1) 1 3 = (storedDistances4_13).getD j 0 := by
  by_cases hj' : j ≤ 2
  · have hKeep : T3.toState.clearedDistanceSquare D (j + 1) 1 3 =
        T2.toState.clearedDistanceSquare D (j + 1) 1 3 :=
      clearedDistanceSquare_of_pushed_rows D T2 P4 W3 (j + 1) (by change j + 1 < 4; omega) 1 3
    have hStored : (storedDistances3_13).getD j 0 = (storedDistances4_13).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances3_13_eq j hj').trans hStored)
  · have hLast : j = 3 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep4_13 : E := embed 162
theorem storedCubeStep4_13_eq : scalars.inverseCubeStep 3 1 3 = storedCubeStep4_13 := by
  decide +kernel
theorem cube4_13 : T3.toState.clearedNextInverseCube D scalars 3 1 3 = (W4.get 1).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T3.toState 3 1 3
    (fun j => (storedDistances4_13).getD j 0) storedDistances4_13_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep4_13_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances4_23 : Array E := #[
    0,
    ⟨⟨⟨119, 0⟩, 0⟩, ⟨0, ⟨78, 170⟩⟩⟩,
    0,
    ⟨⟨⟨58, 42⟩, 0⟩, ⟨0, ⟨73, 70⟩⟩⟩,]

theorem storedDistances4_23_eq (j : ℕ) (hj : j ≤ 3) :
    T3.toState.clearedDistanceSquare D (j + 1) 2 3 = (storedDistances4_23).getD j 0 := by
  by_cases hj' : j ≤ 2
  · have hKeep : T3.toState.clearedDistanceSquare D (j + 1) 2 3 =
        T2.toState.clearedDistanceSquare D (j + 1) 2 3 :=
      clearedDistanceSquare_of_pushed_rows D T2 P4 W3 (j + 1) (by change j + 1 < 4; omega) 2 3
    have hStored : (storedDistances3_23).getD j 0 = (storedDistances4_23).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances3_23_eq j hj').trans hStored)
  · have hLast : j = 3 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep4_23 : E := embed 40
theorem storedCubeStep4_23_eq : scalars.inverseCubeStep 3 2 3 = storedCubeStep4_23 := by
  decide +kernel
theorem cube4_23 : T3.toState.clearedNextInverseCube D scalars 3 2 3 = (W4.get 2).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T3.toState 3 2 3
    (fun j => (storedDistances4_23).getD j 0) storedDistances4_23_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep4_23_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem pastCubeSymmetry4 (m : ℕ) (hm : m ≤ 3) (i l : Fin 4) :
    T3.toState.inverseCube m i l = T3.toState.inverseCube m l i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases l <;> rfl

private theorem cubeSymmetry4 (i l : Fin 4) : T3.toState.clearedNextInverseCube D scalars 3 i l = T3.toState.clearedNextInverseCube D scalars 3 l i := by
  apply clearedNextInverseCube_comm
  · exact zeroPRatioSparseInputs_cubeStep_comm param r 2 qSquare 3 i l
  · exact fun m hm => pastCubeSymmetry4 m hm i l

private theorem literalCubeSymmetry4 (i l : Fin 4) : (W4.get i).get l = (W4.get l).get i := by
  fin_cases i <;> fin_cases l <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries4 (i l : Fin 4) : T3.toState.clearedNextInverseCube D scalars 3 i l = (W4.get i).get l := by
  fin_cases i <;> fin_cases l
  · exact clearedNextInverseCube_diag D scalars T3.toState 3 0
  · exact cube4_01
  · exact cube4_02
  · exact cube4_03
  · exact (cubeSymmetry4 1 0).trans (cube4_01.trans (literalCubeSymmetry4 0 1))
  · exact clearedNextInverseCube_diag D scalars T3.toState 3 1
  · exact cube4_12
  · exact cube4_13
  · exact (cubeSymmetry4 2 0).trans (cube4_02.trans (literalCubeSymmetry4 0 2))
  · exact (cubeSymmetry4 2 1).trans (cube4_12.trans (literalCubeSymmetry4 1 2))
  · exact clearedNextInverseCube_diag D scalars T3.toState 3 2
  · exact cube4_23
  · exact (cubeSymmetry4 3 0).trans (cube4_03.trans (literalCubeSymmetry4 0 3))
  · exact (cubeSymmetry4 3 1).trans (cube4_13.trans (literalCubeSymmetry4 1 3))
  · exact (cubeSymmetry4 3 2).trans (cube4_23.trans (literalCubeSymmetry4 2 3))
  · exact clearedNextInverseCube_diag D scalars T3.toState 3 3

theorem nextCube4 :
    Vector.ofFn (fun i => Vector.ofFn ((T3.toState.clearedNextInverseCube D scalars 3) i)) = W4 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro l hl
  rw [Vector.getElem_ofFn]
  exact cubeEntries4 ⟨i, hi⟩ ⟨l, hl⟩

theorem table4 : computeClearedTable D pos vel scalars 4 = T4 := by
  rw [computeClearedTable, table3]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T3.toState.clearedNextPosition D scalars 3) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T3.toState.clearedNextInverseCube D scalars 3) i))) =
        (P5, W4) := Prod.ext nextPosition4 nextCube4
  exact congrArg (fun (rs : Pos × Cub) =>
    Table.mk (T3.positions.push rs.1) (T3.inverseCubes.push rs.2)) hRows

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 26000000

def P6 : Pos := #v[
  #v[⟨⟨⟨78, 94⟩, 0⟩, ⟨0, ⟨78, 95⟩⟩⟩,
    ⟨⟨⟨151, 135⟩, 0⟩, ⟨0, ⟨151, 134⟩⟩⟩,
    ⟨⟨⟨151, 135⟩, 0⟩, ⟨0, ⟨78, 95⟩⟩⟩,
    ⟨⟨⟨78, 94⟩, 0⟩, ⟨0, ⟨151, 134⟩⟩⟩],
  #v[⟨⟨⟨42, 161⟩, 0⟩, 0⟩,
    ⟨⟨⟨42, 161⟩, 0⟩, 0⟩,
    ⟨⟨⟨187, 68⟩, 0⟩, 0⟩,
    ⟨⟨⟨187, 68⟩, 0⟩, 0⟩]]
def W5 : Cub := #v[
  #v[0,
    0,
    ⟨⟨0, ⟨127, 163⟩⟩, 0⟩,
    ⟨0, ⟨⟨139, 100⟩, 0⟩⟩],
  #v[0,
    0,
    ⟨0, ⟨⟨90, 129⟩, 0⟩⟩,
    ⟨⟨0, ⟨102, 66⟩⟩, 0⟩],
  #v[⟨⟨0, ⟨127, 163⟩⟩, 0⟩,
    ⟨0, ⟨⟨90, 129⟩, 0⟩⟩,
    0,
    0],
  #v[⟨0, ⟨⟨139, 100⟩, 0⟩⟩,
    ⟨⟨0, ⟨102, 66⟩⟩, 0⟩,
    0,
    0]]
def T5 : Table E := ⟨T4.positions.push P6, T4.inverseCubes.push W5⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedPositionStep5 : E := embed 10
theorem storedPositionStep5_eq : scalars.positionStep 4 = storedPositionStep5 := by decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position5_00 : T4.toState.clearedNextPosition D scalars 4 0 0 = (P6.get 0).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep5_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position5_01 : T4.toState.clearedNextPosition D scalars 4 0 1 = (P6.get 0).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep5_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position5_02 : T4.toState.clearedNextPosition D scalars 4 0 2 = (P6.get 0).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep5_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position5_03 : T4.toState.clearedNextPosition D scalars 4 0 3 = (P6.get 0).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep5_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position5_10 : T4.toState.clearedNextPosition D scalars 4 1 0 = (P6.get 1).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep5_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position5_11 : T4.toState.clearedNextPosition D scalars 4 1 1 = (P6.get 1).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep5_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position5_12 : T4.toState.clearedNextPosition D scalars 4 1 2 = (P6.get 1).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep5_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position5_13 : T4.toState.clearedNextPosition D scalars 4 1 3 = (P6.get 1).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep5_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem positionEntries5 (a : Fin 2) (i : Fin 4) : T4.toState.clearedNextPosition D scalars 4 a i = (P6.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position5_00
  · exact position5_01
  · exact position5_02
  · exact position5_03
  · exact position5_10
  · exact position5_11
  · exact position5_12
  · exact position5_13

theorem nextPosition5 :
    Vector.ofFn (fun a => Vector.ofFn ((T4.toState.clearedNextPosition D scalars 4) a)) = P6 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries5 ⟨a, ha⟩ ⟨i, hi⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances5_01 : Array E := #[
    0,
    ⟨⟨⟨119, 0⟩, 0⟩, ⟨0, ⟨151, 59⟩⟩⟩,
    0,
    ⟨⟨⟨58, 42⟩, 0⟩, ⟨0, ⟨156, 159⟩⟩⟩,
    0,]

theorem storedDistances5_01_eq (j : ℕ) (hj : j ≤ 4) :
    T4.toState.clearedDistanceSquare D (j + 1) 0 1 = (storedDistances5_01).getD j 0 := by
  by_cases hj' : j ≤ 3
  · have hKeep : T4.toState.clearedDistanceSquare D (j + 1) 0 1 =
        T3.toState.clearedDistanceSquare D (j + 1) 0 1 :=
      clearedDistanceSquare_of_pushed_rows D T3 P5 W4 (j + 1) (by change j + 1 < 5; omega) 0 1
    have hStored : (storedDistances4_01).getD j 0 = (storedDistances5_01).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances4_01_eq j hj').trans hStored)
  · have hLast : j = 4 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep5_01 : E := embed 32
theorem storedCubeStep5_01_eq : scalars.inverseCubeStep 4 0 1 = storedCubeStep5_01 := by
  decide +kernel
theorem cube5_01 : T4.toState.clearedNextInverseCube D scalars 4 0 1 = (W5.get 0).get 1 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T4.toState 4 0 1
    (fun j => (storedDistances5_01).getD j 0) storedDistances5_01_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep5_01_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances5_02 : Array E := #[
    ⟨⟨0, ⟨69, 54⟩⟩, 0⟩,
    ⟨⟨⟨136, 171⟩, 0⟩, 0⟩,
    ⟨⟨0, ⟨71, 162⟩⟩, 0⟩,
    ⟨⟨⟨62, 115⟩, 0⟩, 0⟩,
    ⟨⟨0, ⟨137, 121⟩⟩, 0⟩,]

theorem storedDistances5_02_eq (j : ℕ) (hj : j ≤ 4) :
    T4.toState.clearedDistanceSquare D (j + 1) 0 2 = (storedDistances5_02).getD j 0 := by
  by_cases hj' : j ≤ 3
  · have hKeep : T4.toState.clearedDistanceSquare D (j + 1) 0 2 =
        T3.toState.clearedDistanceSquare D (j + 1) 0 2 :=
      clearedDistanceSquare_of_pushed_rows D T3 P5 W4 (j + 1) (by change j + 1 < 5; omega) 0 2
    have hStored : (storedDistances4_02).getD j 0 = (storedDistances5_02).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances4_02_eq j hj').trans hStored)
  · have hLast : j = 4 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep5_02 : E := embed 38
theorem storedCubeStep5_02_eq : scalars.inverseCubeStep 4 0 2 = storedCubeStep5_02 := by
  decide +kernel
theorem cube5_02 : T4.toState.clearedNextInverseCube D scalars 4 0 2 = (W5.get 0).get 2 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T4.toState 4 0 2
    (fun j => (storedDistances5_02).getD j 0) storedDistances5_02_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep5_02_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances5_03 : Array E := #[
    ⟨0, ⟨⟨11, 0⟩, 0⟩⟩,
    ⟨⟨⟨203, 58⟩, 0⟩, 0⟩,
    ⟨0, ⟨⟨195, 0⟩, 0⟩⟩,
    ⟨⟨⟨109, 72⟩, 0⟩, 0⟩,
    ⟨0, ⟨⟨9, 58⟩, 0⟩⟩,]

theorem storedDistances5_03_eq (j : ℕ) (hj : j ≤ 4) :
    T4.toState.clearedDistanceSquare D (j + 1) 0 3 = (storedDistances5_03).getD j 0 := by
  by_cases hj' : j ≤ 3
  · have hKeep : T4.toState.clearedDistanceSquare D (j + 1) 0 3 =
        T3.toState.clearedDistanceSquare D (j + 1) 0 3 :=
      clearedDistanceSquare_of_pushed_rows D T3 P5 W4 (j + 1) (by change j + 1 < 5; omega) 0 3
    have hStored : (storedDistances4_03).getD j 0 = (storedDistances5_03).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances4_03_eq j hj').trans hStored)
  · have hLast : j = 4 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep5_03 : E := embed 179
theorem storedCubeStep5_03_eq : scalars.inverseCubeStep 4 0 3 = storedCubeStep5_03 := by
  decide +kernel
theorem cube5_03 : T4.toState.clearedNextInverseCube D scalars 4 0 3 = (W5.get 0).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T4.toState 4 0 3
    (fun j => (storedDistances5_03).getD j 0) storedDistances5_03_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep5_03_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances5_12 : Array E := #[
    ⟨0, ⟨⟨218, 0⟩, 0⟩⟩,
    ⟨⟨⟨203, 58⟩, 0⟩, 0⟩,
    ⟨0, ⟨⟨34, 0⟩, 0⟩⟩,
    ⟨⟨⟨109, 72⟩, 0⟩, 0⟩,
    ⟨0, ⟨⟨220, 171⟩, 0⟩⟩,]

theorem storedDistances5_12_eq (j : ℕ) (hj : j ≤ 4) :
    T4.toState.clearedDistanceSquare D (j + 1) 1 2 = (storedDistances5_12).getD j 0 := by
  by_cases hj' : j ≤ 3
  · have hKeep : T4.toState.clearedDistanceSquare D (j + 1) 1 2 =
        T3.toState.clearedDistanceSquare D (j + 1) 1 2 :=
      clearedDistanceSquare_of_pushed_rows D T3 P5 W4 (j + 1) (by change j + 1 < 5; omega) 1 2
    have hStored : (storedDistances4_12).getD j 0 = (storedDistances5_12).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances4_12_eq j hj').trans hStored)
  · have hLast : j = 4 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep5_12 : E := embed 179
theorem storedCubeStep5_12_eq : scalars.inverseCubeStep 4 1 2 = storedCubeStep5_12 := by
  decide +kernel
theorem cube5_12 : T4.toState.clearedNextInverseCube D scalars 4 1 2 = (W5.get 1).get 2 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T4.toState 4 1 2
    (fun j => (storedDistances5_12).getD j 0) storedDistances5_12_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep5_12_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances5_13 : Array E := #[
    ⟨⟨0, ⟨160, 175⟩⟩, 0⟩,
    ⟨⟨⟨136, 171⟩, 0⟩, 0⟩,
    ⟨⟨0, ⟨158, 67⟩⟩, 0⟩,
    ⟨⟨⟨62, 115⟩, 0⟩, 0⟩,
    ⟨⟨0, ⟨92, 108⟩⟩, 0⟩,]

theorem storedDistances5_13_eq (j : ℕ) (hj : j ≤ 4) :
    T4.toState.clearedDistanceSquare D (j + 1) 1 3 = (storedDistances5_13).getD j 0 := by
  by_cases hj' : j ≤ 3
  · have hKeep : T4.toState.clearedDistanceSquare D (j + 1) 1 3 =
        T3.toState.clearedDistanceSquare D (j + 1) 1 3 :=
      clearedDistanceSquare_of_pushed_rows D T3 P5 W4 (j + 1) (by change j + 1 < 5; omega) 1 3
    have hStored : (storedDistances4_13).getD j 0 = (storedDistances5_13).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances4_13_eq j hj').trans hStored)
  · have hLast : j = 4 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep5_13 : E := embed 38
theorem storedCubeStep5_13_eq : scalars.inverseCubeStep 4 1 3 = storedCubeStep5_13 := by
  decide +kernel
theorem cube5_13 : T4.toState.clearedNextInverseCube D scalars 4 1 3 = (W5.get 1).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T4.toState 4 1 3
    (fun j => (storedDistances5_13).getD j 0) storedDistances5_13_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep5_13_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances5_23 : Array E := #[
    0,
    ⟨⟨⟨119, 0⟩, 0⟩, ⟨0, ⟨78, 170⟩⟩⟩,
    0,
    ⟨⟨⟨58, 42⟩, 0⟩, ⟨0, ⟨73, 70⟩⟩⟩,
    0,]

theorem storedDistances5_23_eq (j : ℕ) (hj : j ≤ 4) :
    T4.toState.clearedDistanceSquare D (j + 1) 2 3 = (storedDistances5_23).getD j 0 := by
  by_cases hj' : j ≤ 3
  · have hKeep : T4.toState.clearedDistanceSquare D (j + 1) 2 3 =
        T3.toState.clearedDistanceSquare D (j + 1) 2 3 :=
      clearedDistanceSquare_of_pushed_rows D T3 P5 W4 (j + 1) (by change j + 1 < 5; omega) 2 3
    have hStored : (storedDistances4_23).getD j 0 = (storedDistances5_23).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances4_23_eq j hj').trans hStored)
  · have hLast : j = 4 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep5_23 : E := embed 32
theorem storedCubeStep5_23_eq : scalars.inverseCubeStep 4 2 3 = storedCubeStep5_23 := by
  decide +kernel
theorem cube5_23 : T4.toState.clearedNextInverseCube D scalars 4 2 3 = (W5.get 2).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T4.toState 4 2 3
    (fun j => (storedDistances5_23).getD j 0) storedDistances5_23_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep5_23_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem pastCubeSymmetry5 (m : ℕ) (hm : m ≤ 4) (i l : Fin 4) :
    T4.toState.inverseCube m i l = T4.toState.inverseCube m l i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases l <;> rfl

private theorem cubeSymmetry5 (i l : Fin 4) : T4.toState.clearedNextInverseCube D scalars 4 i l = T4.toState.clearedNextInverseCube D scalars 4 l i := by
  apply clearedNextInverseCube_comm
  · exact zeroPRatioSparseInputs_cubeStep_comm param r 2 qSquare 4 i l
  · exact fun m hm => pastCubeSymmetry5 m hm i l

private theorem literalCubeSymmetry5 (i l : Fin 4) : (W5.get i).get l = (W5.get l).get i := by
  fin_cases i <;> fin_cases l <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries5 (i l : Fin 4) : T4.toState.clearedNextInverseCube D scalars 4 i l = (W5.get i).get l := by
  fin_cases i <;> fin_cases l
  · exact clearedNextInverseCube_diag D scalars T4.toState 4 0
  · exact cube5_01
  · exact cube5_02
  · exact cube5_03
  · exact (cubeSymmetry5 1 0).trans (cube5_01.trans (literalCubeSymmetry5 0 1))
  · exact clearedNextInverseCube_diag D scalars T4.toState 4 1
  · exact cube5_12
  · exact cube5_13
  · exact (cubeSymmetry5 2 0).trans (cube5_02.trans (literalCubeSymmetry5 0 2))
  · exact (cubeSymmetry5 2 1).trans (cube5_12.trans (literalCubeSymmetry5 1 2))
  · exact clearedNextInverseCube_diag D scalars T4.toState 4 2
  · exact cube5_23
  · exact (cubeSymmetry5 3 0).trans (cube5_03.trans (literalCubeSymmetry5 0 3))
  · exact (cubeSymmetry5 3 1).trans (cube5_13.trans (literalCubeSymmetry5 1 3))
  · exact (cubeSymmetry5 3 2).trans (cube5_23.trans (literalCubeSymmetry5 2 3))
  · exact clearedNextInverseCube_diag D scalars T4.toState 4 3

theorem nextCube5 :
    Vector.ofFn (fun i => Vector.ofFn ((T4.toState.clearedNextInverseCube D scalars 4) i)) = W5 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro l hl
  rw [Vector.getElem_ofFn]
  exact cubeEntries5 ⟨i, hi⟩ ⟨l, hl⟩

theorem table5 : computeClearedTable D pos vel scalars 5 = T5 := by
  rw [computeClearedTable, table4]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T4.toState.clearedNextPosition D scalars 4) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T4.toState.clearedNextInverseCube D scalars 4) i))) =
        (P6, W5) := Prod.ext nextPosition5 nextCube5
  exact congrArg (fun (rs : Pos × Cub) =>
    Table.mk (T4.positions.push rs.1) (T4.inverseCubes.push rs.2)) hRows

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def inertiaState6 : RectangleCoefficientState E :=
  (Table.mk (T4.positions.push P6) (T4.inverseCubes.push (zeroInverseCubeRow E))).toState
def inertiaCells6 : Vector (Vector E 2) 4 := #v[
  #v[⟨⟨⟨28, 109⟩, 0⟩, ⟨0, ⟨47, 162⟩⟩⟩, ⟨⟨⟨166, 111⟩, 0⟩, ⟨0, ⟨128, 103⟩⟩⟩],
  #v[⟨⟨⟨28, 109⟩, 0⟩, ⟨0, ⟨47, 162⟩⟩⟩, ⟨⟨⟨166, 111⟩, 0⟩, ⟨0, ⟨128, 103⟩⟩⟩],
  #v[⟨⟨⟨28, 109⟩, 0⟩, ⟨0, ⟨182, 67⟩⟩⟩, ⟨⟨⟨166, 111⟩, 0⟩, ⟨0, ⟨101, 126⟩⟩⟩],
  #v[⟨⟨⟨28, 109⟩, 0⟩, ⟨0, ⟨182, 67⟩⟩⟩, ⟨⟨⟨166, 111⟩, 0⟩, ⟨0, ⟨101, 126⟩⟩⟩]]

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem inertiaCell6_00 :
    clearedInertiaCell D inertiaState6 6 0 0 = (inertiaCells6.get 0).get 0 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

theorem inertiaCell6_01 :
    clearedInertiaCell D inertiaState6 6 0 1 = (inertiaCells6.get 0).get 1 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem inertiaCell6_10 :
    clearedInertiaCell D inertiaState6 6 1 0 = (inertiaCells6.get 1).get 0 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

theorem inertiaCell6_11 :
    clearedInertiaCell D inertiaState6 6 1 1 = (inertiaCells6.get 1).get 1 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem inertiaCell6_20 :
    clearedInertiaCell D inertiaState6 6 2 0 = (inertiaCells6.get 2).get 0 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

theorem inertiaCell6_21 :
    clearedInertiaCell D inertiaState6 6 2 1 = (inertiaCells6.get 2).get 1 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem inertiaCell6_30 :
    clearedInertiaCell D inertiaState6 6 3 0 = (inertiaCells6.get 3).get 0 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

theorem inertiaCell6_31 :
    clearedInertiaCell D inertiaState6 6 3 1 = (inertiaCells6.get 3).get 1 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem ofInertiaCellChecks6 (P : Fin 4 → Fin 2 → Prop)
    (h00 : P 0 0) (h01 : P 0 1) (h10 : P 1 0) (h11 : P 1 1)
    (h20 : P 2 0) (h21 : P 2 1) (h30 : P 3 0) (h31 : P 3 1) (i : Fin 4) (a : Fin 2) : P i a := by
  fin_cases i <;> fin_cases a <;> assumption

private theorem inertiaCellEquality6 (i : Fin 4) (a : Fin 2) :
    clearedInertiaCell D inertiaState6 6 i a = (inertiaCells6.get i).get a :=
  ofInertiaCellChecks6 (fun i a => clearedInertiaCell D inertiaState6 6 i a =
    (inertiaCells6.get i).get a) inertiaCell6_00 inertiaCell6_01 inertiaCell6_10 inertiaCell6_11 inertiaCell6_20 inertiaCell6_21 inertiaCell6_30 inertiaCell6_31 i a

private theorem inertiaSum6 : clearedInertiaFromFinalRow D T4 P6 6 =
    ∑ i : Fin 4, ∑ a : Fin 2, (inertiaCells6.get i).get a :=
  @clearedInertiaFromFinalRow_of_cells E _ D T4 P6 6 inertiaState6
    (fun i a => (inertiaCells6.get i).get a) rfl inertiaCellEquality6

private theorem inertiaProjection6 :
    (∑ i : Fin 4, ∑ a : Fin 2, (inertiaCells6.get i).get a).constant.constant = expected6 := by
  decide +kernel

attribute [local irreducible] computeClearedInertia clearedInertiaFromFinalRow

theorem replay6 : zeroPRatioSparseRemainderAt param r 2 6 = expected6 := by
  have hRaw := @computeClearedInertia_of_lastRow E _ D pos vel scalars 4 T4 P6 table4 nextPosition5
  have h : computeClearedInertia D pos vel scalars 6 = clearedInertiaFromFinalRow D T4 P6 6 := by
    simpa only [Nat.reduceAdd] using hRaw
  have hp : (computeClearedInertia D pos vel scalars 6).constant.constant = expected6 := by
    exact (congrArg (fun z : E => z.constant.constant) (h.trans inertiaSum6)).trans inertiaProjection6
  exact (zeroPRatioSparseRemainderAt_eq_of_qSquare param r 2 qSquare 6 evalOtherSquare).trans hp

#print axioms replay6

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 26000000

def P7 : Pos := #v[
  #v[⟨⟨0, ⟨129, 126⟩⟩, 0⟩,
    ⟨⟨0, ⟨129, 126⟩⟩, 0⟩,
    ⟨⟨0, ⟨100, 103⟩⟩, 0⟩,
    ⟨⟨0, ⟨100, 103⟩⟩, 0⟩],
  #v[⟨⟨0, ⟨194, 13⟩⟩, ⟨⟨170, 173⟩, 0⟩⟩,
    ⟨⟨0, ⟨35, 216⟩⟩, ⟨⟨59, 56⟩, 0⟩⟩,
    ⟨⟨0, ⟨35, 216⟩⟩, ⟨⟨170, 173⟩, 0⟩⟩,
    ⟨⟨0, ⟨194, 13⟩⟩, ⟨⟨59, 56⟩, 0⟩⟩]]
def W6 : Cub := #v[
  #v[0,
    ⟨⟨⟨93, 188⟩, 0⟩, ⟨0, ⟨137, 146⟩⟩⟩,
    ⟨⟨⟨121, 33⟩, 0⟩, 0⟩,
    ⟨⟨⟨106, 95⟩, 0⟩, 0⟩],
  #v[⟨⟨⟨93, 188⟩, 0⟩, ⟨0, ⟨137, 146⟩⟩⟩,
    0,
    ⟨⟨⟨106, 95⟩, 0⟩, 0⟩,
    ⟨⟨⟨121, 33⟩, 0⟩, 0⟩],
  #v[⟨⟨⟨121, 33⟩, 0⟩, 0⟩,
    ⟨⟨⟨106, 95⟩, 0⟩, 0⟩,
    0,
    ⟨⟨⟨93, 188⟩, 0⟩, ⟨0, ⟨92, 83⟩⟩⟩],
  #v[⟨⟨⟨106, 95⟩, 0⟩, 0⟩,
    ⟨⟨⟨121, 33⟩, 0⟩, 0⟩,
    ⟨⟨⟨93, 188⟩, 0⟩, ⟨0, ⟨92, 83⟩⟩⟩,
    0]]
def T6 : Table E := ⟨T5.positions.push P7, T5.inverseCubes.push W6⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedPositionStep6 : E := embed 138
theorem storedPositionStep6_eq : scalars.positionStep 5 = storedPositionStep6 := by decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position6_00 : T5.toState.clearedNextPosition D scalars 5 0 0 = (P7.get 0).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep6_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position6_01 : T5.toState.clearedNextPosition D scalars 5 0 1 = (P7.get 0).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep6_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position6_02 : T5.toState.clearedNextPosition D scalars 5 0 2 = (P7.get 0).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep6_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position6_03 : T5.toState.clearedNextPosition D scalars 5 0 3 = (P7.get 0).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep6_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position6_10 : T5.toState.clearedNextPosition D scalars 5 1 0 = (P7.get 1).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep6_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position6_11 : T5.toState.clearedNextPosition D scalars 5 1 1 = (P7.get 1).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep6_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position6_12 : T5.toState.clearedNextPosition D scalars 5 1 2 = (P7.get 1).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep6_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position6_13 : T5.toState.clearedNextPosition D scalars 5 1 3 = (P7.get 1).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep6_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem positionEntries6 (a : Fin 2) (i : Fin 4) : T5.toState.clearedNextPosition D scalars 5 a i = (P7.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position6_00
  · exact position6_01
  · exact position6_02
  · exact position6_03
  · exact position6_10
  · exact position6_11
  · exact position6_12
  · exact position6_13

theorem nextPosition6 :
    Vector.ofFn (fun a => Vector.ofFn ((T5.toState.clearedNextPosition D scalars 5) a)) = P7 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries6 ⟨a, ha⟩ ⟨i, hi⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances6_01 : Array E := #[
    0,
    ⟨⟨⟨119, 0⟩, 0⟩, ⟨0, ⟨151, 59⟩⟩⟩,
    0,
    ⟨⟨⟨58, 42⟩, 0⟩, ⟨0, ⟨156, 159⟩⟩⟩,
    0,
    ⟨⟨⟨176, 203⟩, 0⟩, ⟨0, ⟨13, 144⟩⟩⟩,]

theorem storedDistances6_01_eq (j : ℕ) (hj : j ≤ 5) :
    T5.toState.clearedDistanceSquare D (j + 1) 0 1 = (storedDistances6_01).getD j 0 := by
  by_cases hj' : j ≤ 4
  · have hKeep : T5.toState.clearedDistanceSquare D (j + 1) 0 1 =
        T4.toState.clearedDistanceSquare D (j + 1) 0 1 :=
      clearedDistanceSquare_of_pushed_rows D T4 P6 W5 (j + 1) (by change j + 1 < 6; omega) 0 1
    have hStored : (storedDistances5_01).getD j 0 = (storedDistances6_01).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances5_01_eq j hj').trans hStored)
  · have hLast : j = 5 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep6_01 : E := embed 103
theorem storedCubeStep6_01_eq : scalars.inverseCubeStep 5 0 1 = storedCubeStep6_01 := by
  decide +kernel
theorem cube6_01 : T5.toState.clearedNextInverseCube D scalars 5 0 1 = (W6.get 0).get 1 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T5.toState 5 0 1
    (fun j => (storedDistances6_01).getD j 0) storedDistances6_01_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep6_01_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances6_02 : Array E := #[
    ⟨⟨0, ⟨69, 54⟩⟩, 0⟩,
    ⟨⟨⟨136, 171⟩, 0⟩, 0⟩,
    ⟨⟨0, ⟨71, 162⟩⟩, 0⟩,
    ⟨⟨⟨62, 115⟩, 0⟩, 0⟩,
    ⟨⟨0, ⟨137, 121⟩⟩, 0⟩,
    ⟨⟨⟨92, 20⟩, 0⟩, 0⟩,]

theorem storedDistances6_02_eq (j : ℕ) (hj : j ≤ 5) :
    T5.toState.clearedDistanceSquare D (j + 1) 0 2 = (storedDistances6_02).getD j 0 := by
  by_cases hj' : j ≤ 4
  · have hKeep : T5.toState.clearedDistanceSquare D (j + 1) 0 2 =
        T4.toState.clearedDistanceSquare D (j + 1) 0 2 :=
      clearedDistanceSquare_of_pushed_rows D T4 P6 W5 (j + 1) (by change j + 1 < 6; omega) 0 2
    have hStored : (storedDistances5_02).getD j 0 = (storedDistances6_02).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances5_02_eq j hj').trans hStored)
  · have hLast : j = 5 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep6_02 : E := embed 108
theorem storedCubeStep6_02_eq : scalars.inverseCubeStep 5 0 2 = storedCubeStep6_02 := by
  decide +kernel
theorem cube6_02 : T5.toState.clearedNextInverseCube D scalars 5 0 2 = (W6.get 0).get 2 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T5.toState 5 0 2
    (fun j => (storedDistances6_02).getD j 0) storedDistances6_02_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep6_02_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances6_03 : Array E := #[
    ⟨0, ⟨⟨11, 0⟩, 0⟩⟩,
    ⟨⟨⟨203, 58⟩, 0⟩, 0⟩,
    ⟨0, ⟨⟨195, 0⟩, 0⟩⟩,
    ⟨⟨⟨109, 72⟩, 0⟩, 0⟩,
    ⟨0, ⟨⟨9, 58⟩, 0⟩⟩,
    ⟨⟨⟨139, 163⟩, 0⟩, 0⟩,]

theorem storedDistances6_03_eq (j : ℕ) (hj : j ≤ 5) :
    T5.toState.clearedDistanceSquare D (j + 1) 0 3 = (storedDistances6_03).getD j 0 := by
  by_cases hj' : j ≤ 4
  · have hKeep : T5.toState.clearedDistanceSquare D (j + 1) 0 3 =
        T4.toState.clearedDistanceSquare D (j + 1) 0 3 :=
      clearedDistanceSquare_of_pushed_rows D T4 P6 W5 (j + 1) (by change j + 1 < 6; omega) 0 3
    have hStored : (storedDistances5_03).getD j 0 = (storedDistances6_03).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances5_03_eq j hj').trans hStored)
  · have hLast : j = 5 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep6_03 : E := embed 111
theorem storedCubeStep6_03_eq : scalars.inverseCubeStep 5 0 3 = storedCubeStep6_03 := by
  decide +kernel
theorem cube6_03 : T5.toState.clearedNextInverseCube D scalars 5 0 3 = (W6.get 0).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T5.toState 5 0 3
    (fun j => (storedDistances6_03).getD j 0) storedDistances6_03_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep6_03_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances6_12 : Array E := #[
    ⟨0, ⟨⟨218, 0⟩, 0⟩⟩,
    ⟨⟨⟨203, 58⟩, 0⟩, 0⟩,
    ⟨0, ⟨⟨34, 0⟩, 0⟩⟩,
    ⟨⟨⟨109, 72⟩, 0⟩, 0⟩,
    ⟨0, ⟨⟨220, 171⟩, 0⟩⟩,
    ⟨⟨⟨139, 163⟩, 0⟩, 0⟩,]

theorem storedDistances6_12_eq (j : ℕ) (hj : j ≤ 5) :
    T5.toState.clearedDistanceSquare D (j + 1) 1 2 = (storedDistances6_12).getD j 0 := by
  by_cases hj' : j ≤ 4
  · have hKeep : T5.toState.clearedDistanceSquare D (j + 1) 1 2 =
        T4.toState.clearedDistanceSquare D (j + 1) 1 2 :=
      clearedDistanceSquare_of_pushed_rows D T4 P6 W5 (j + 1) (by change j + 1 < 6; omega) 1 2
    have hStored : (storedDistances5_12).getD j 0 = (storedDistances6_12).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances5_12_eq j hj').trans hStored)
  · have hLast : j = 5 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep6_12 : E := embed 111
theorem storedCubeStep6_12_eq : scalars.inverseCubeStep 5 1 2 = storedCubeStep6_12 := by
  decide +kernel
theorem cube6_12 : T5.toState.clearedNextInverseCube D scalars 5 1 2 = (W6.get 1).get 2 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T5.toState 5 1 2
    (fun j => (storedDistances6_12).getD j 0) storedDistances6_12_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep6_12_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances6_13 : Array E := #[
    ⟨⟨0, ⟨160, 175⟩⟩, 0⟩,
    ⟨⟨⟨136, 171⟩, 0⟩, 0⟩,
    ⟨⟨0, ⟨158, 67⟩⟩, 0⟩,
    ⟨⟨⟨62, 115⟩, 0⟩, 0⟩,
    ⟨⟨0, ⟨92, 108⟩⟩, 0⟩,
    ⟨⟨⟨92, 20⟩, 0⟩, 0⟩,]

theorem storedDistances6_13_eq (j : ℕ) (hj : j ≤ 5) :
    T5.toState.clearedDistanceSquare D (j + 1) 1 3 = (storedDistances6_13).getD j 0 := by
  by_cases hj' : j ≤ 4
  · have hKeep : T5.toState.clearedDistanceSquare D (j + 1) 1 3 =
        T4.toState.clearedDistanceSquare D (j + 1) 1 3 :=
      clearedDistanceSquare_of_pushed_rows D T4 P6 W5 (j + 1) (by change j + 1 < 6; omega) 1 3
    have hStored : (storedDistances5_13).getD j 0 = (storedDistances6_13).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances5_13_eq j hj').trans hStored)
  · have hLast : j = 5 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep6_13 : E := embed 108
theorem storedCubeStep6_13_eq : scalars.inverseCubeStep 5 1 3 = storedCubeStep6_13 := by
  decide +kernel
theorem cube6_13 : T5.toState.clearedNextInverseCube D scalars 5 1 3 = (W6.get 1).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T5.toState 5 1 3
    (fun j => (storedDistances6_13).getD j 0) storedDistances6_13_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep6_13_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


def storedDistances6_23 : Array E := #[
    0,
    ⟨⟨⟨119, 0⟩, 0⟩, ⟨0, ⟨78, 170⟩⟩⟩,
    0,
    ⟨⟨⟨58, 42⟩, 0⟩, ⟨0, ⟨73, 70⟩⟩⟩,
    0,
    ⟨⟨⟨176, 203⟩, 0⟩, ⟨0, ⟨216, 85⟩⟩⟩,]

theorem storedDistances6_23_eq (j : ℕ) (hj : j ≤ 5) :
    T5.toState.clearedDistanceSquare D (j + 1) 2 3 = (storedDistances6_23).getD j 0 := by
  by_cases hj' : j ≤ 4
  · have hKeep : T5.toState.clearedDistanceSquare D (j + 1) 2 3 =
        T4.toState.clearedDistanceSquare D (j + 1) 2 3 :=
      clearedDistanceSquare_of_pushed_rows D T4 P6 W5 (j + 1) (by change j + 1 < 6; omega) 2 3
    have hStored : (storedDistances5_23).getD j 0 = (storedDistances6_23).getD j 0 := by
      interval_cases j <;> rfl
    exact hKeep.trans ((storedDistances5_23_eq j hj').trans hStored)
  · have hLast : j = 5 := by omega
    subst j
    rw [clearedDistanceSquare, evalDenominator]
    simp only [pow_convolutionWeight_eq, evalDenominatorFifth]
    decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedCubeStep6_23 : E := embed 103
theorem storedCubeStep6_23_eq : scalars.inverseCubeStep 5 2 3 = storedCubeStep6_23 := by
  decide +kernel
theorem cube6_23 : T5.toState.clearedNextInverseCube D scalars 5 2 3 = (W6.get 2).get 3 := by
  have h := clearedNextInverseCube_of_distanceCoefficients D scalars T5.toState 5 2 3
    (fun j => (storedDistances6_23).getD j 0) storedDistances6_23_eq
  rw [h, evalDenominator, storedHalf_eq, storedCubeStep6_23_eq]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem pastCubeSymmetry6 (m : ℕ) (hm : m ≤ 5) (i l : Fin 4) :
    T5.toState.inverseCube m i l = T5.toState.inverseCube m l i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases l <;> rfl

private theorem cubeSymmetry6 (i l : Fin 4) : T5.toState.clearedNextInverseCube D scalars 5 i l = T5.toState.clearedNextInverseCube D scalars 5 l i := by
  apply clearedNextInverseCube_comm
  · exact zeroPRatioSparseInputs_cubeStep_comm param r 2 qSquare 5 i l
  · exact fun m hm => pastCubeSymmetry6 m hm i l

private theorem literalCubeSymmetry6 (i l : Fin 4) : (W6.get i).get l = (W6.get l).get i := by
  fin_cases i <;> fin_cases l <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries6 (i l : Fin 4) : T5.toState.clearedNextInverseCube D scalars 5 i l = (W6.get i).get l := by
  fin_cases i <;> fin_cases l
  · exact clearedNextInverseCube_diag D scalars T5.toState 5 0
  · exact cube6_01
  · exact cube6_02
  · exact cube6_03
  · exact (cubeSymmetry6 1 0).trans (cube6_01.trans (literalCubeSymmetry6 0 1))
  · exact clearedNextInverseCube_diag D scalars T5.toState 5 1
  · exact cube6_12
  · exact cube6_13
  · exact (cubeSymmetry6 2 0).trans (cube6_02.trans (literalCubeSymmetry6 0 2))
  · exact (cubeSymmetry6 2 1).trans (cube6_12.trans (literalCubeSymmetry6 1 2))
  · exact clearedNextInverseCube_diag D scalars T5.toState 5 2
  · exact cube6_23
  · exact (cubeSymmetry6 3 0).trans (cube6_03.trans (literalCubeSymmetry6 0 3))
  · exact (cubeSymmetry6 3 1).trans (cube6_13.trans (literalCubeSymmetry6 1 3))
  · exact (cubeSymmetry6 3 2).trans (cube6_23.trans (literalCubeSymmetry6 2 3))
  · exact clearedNextInverseCube_diag D scalars T5.toState 5 3

theorem nextCube6 :
    Vector.ofFn (fun i => Vector.ofFn ((T5.toState.clearedNextInverseCube D scalars 5) i)) = W6 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro l hl
  rw [Vector.getElem_ofFn]
  exact cubeEntries6 ⟨i, hi⟩ ⟨l, hl⟩

theorem table6 : computeClearedTable D pos vel scalars 6 = T6 := by
  rw [computeClearedTable, table5]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T5.toState.clearedNextPosition D scalars 5) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T5.toState.clearedNextInverseCube D scalars 5) i))) =
        (P7, W6) := Prod.ext nextPosition6 nextCube6
  exact congrArg (fun (rs : Pos × Cub) =>
    Table.mk (T5.positions.push rs.1) (T5.inverseCubes.push rs.2)) hRows

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 26000000

def P8 : Pos := #v[
  #v[⟨⟨⟨3, 59⟩, 0⟩, ⟨0, ⟨103, 130⟩⟩⟩,
    ⟨⟨⟨226, 170⟩, 0⟩, ⟨0, ⟨126, 99⟩⟩⟩,
    ⟨⟨⟨226, 170⟩, 0⟩, ⟨0, ⟨103, 130⟩⟩⟩,
    ⟨⟨⟨3, 59⟩, 0⟩, ⟨0, ⟨126, 99⟩⟩⟩],
  #v[⟨⟨⟨103, 201⟩, 0⟩, 0⟩,
    ⟨⟨⟨103, 201⟩, 0⟩, 0⟩,
    ⟨⟨⟨126, 28⟩, 0⟩, 0⟩,
    ⟨⟨⟨126, 28⟩, 0⟩, 0⟩]]

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def storedPositionStep7 : E := embed 218
theorem storedPositionStep7_eq : scalars.positionStep 6 = storedPositionStep7 := by decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position7_00 : T6.toState.clearedNextPosition D scalars 6 0 0 = (P8.get 0).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep7_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position7_01 : T6.toState.clearedNextPosition D scalars 6 0 1 = (P8.get 0).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep7_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position7_02 : T6.toState.clearedNextPosition D scalars 6 0 2 = (P8.get 0).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep7_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position7_03 : T6.toState.clearedNextPosition D scalars 6 0 3 = (P8.get 0).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep7_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem position7_10 : T6.toState.clearedNextPosition D scalars 6 1 0 = (P8.get 1).get 0 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep7_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position7_11 : T6.toState.clearedNextPosition D scalars 6 1 1 = (P8.get 1).get 1 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep7_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position7_12 : T6.toState.clearedNextPosition D scalars 6 1 2 = (P8.get 1).get 2 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep7_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

theorem position7_13 : T6.toState.clearedNextPosition D scalars 6 1 3 = (P8.get 1).get 3 := by
  rw [clearedNextPosition, evalDenominator, storedPositionStep7_eq]
  try simp only [evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem positionEntries7 (a : Fin 2) (i : Fin 4) : T6.toState.clearedNextPosition D scalars 6 a i = (P8.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position7_00
  · exact position7_01
  · exact position7_02
  · exact position7_03
  · exact position7_10
  · exact position7_11
  · exact position7_12
  · exact position7_13

theorem nextPosition7 :
    Vector.ofFn (fun a => Vector.ofFn ((T6.toState.clearedNextPosition D scalars 6) a)) = P8 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries7 ⟨a, ha⟩ ⟨i, hi⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


noncomputable def inertiaState8 : RectangleCoefficientState E :=
  (Table.mk (T6.positions.push P8) (T6.inverseCubes.push (zeroInverseCubeRow E))).toState
def inertiaCells8 : Vector (Vector E 2) 4 := #v[
  #v[⟨⟨⟨182, 90⟩, 0⟩, ⟨0, ⟨15, 10⟩⟩⟩, ⟨⟨⟨77, 47⟩, 0⟩, ⟨0, ⟨46, 121⟩⟩⟩],
  #v[⟨⟨⟨182, 90⟩, 0⟩, ⟨0, ⟨15, 10⟩⟩⟩, ⟨⟨⟨77, 47⟩, 0⟩, ⟨0, ⟨46, 121⟩⟩⟩],
  #v[⟨⟨⟨182, 90⟩, 0⟩, ⟨0, ⟨214, 219⟩⟩⟩, ⟨⟨⟨77, 47⟩, 0⟩, ⟨0, ⟨183, 108⟩⟩⟩],
  #v[⟨⟨⟨182, 90⟩, 0⟩, ⟨0, ⟨214, 219⟩⟩⟩, ⟨⟨⟨77, 47⟩, 0⟩, ⟨0, ⟨183, 108⟩⟩⟩]]

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem inertiaCell8_00 :
    clearedInertiaCell D inertiaState8 8 0 0 = (inertiaCells8.get 0).get 0 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

theorem inertiaCell8_01 :
    clearedInertiaCell D inertiaState8 8 0 1 = (inertiaCells8.get 0).get 1 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem inertiaCell8_10 :
    clearedInertiaCell D inertiaState8 8 1 0 = (inertiaCells8.get 1).get 0 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

theorem inertiaCell8_11 :
    clearedInertiaCell D inertiaState8 8 1 1 = (inertiaCells8.get 1).get 1 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem inertiaCell8_20 :
    clearedInertiaCell D inertiaState8 8 2 0 = (inertiaCells8.get 2).get 0 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

theorem inertiaCell8_21 :
    clearedInertiaCell D inertiaState8 8 2 1 = (inertiaCells8.get 2).get 1 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


theorem inertiaCell8_30 :
    clearedInertiaCell D inertiaState8 8 3 0 = (inertiaCells8.get 3).get 0 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

theorem inertiaCell8_31 :
    clearedInertiaCell D inertiaState8 8 3 1 = (inertiaCells8.get 3).get 1 := by
  simp only [clearedInertiaCell, evalDenominator, pow_convolutionWeight_eq, evalDenominatorFifth]
  decide +kernel

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2


namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2

open RectangleCoefficientState
open scoped BigOperators

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000


private theorem ofInertiaCellChecks8 (P : Fin 4 → Fin 2 → Prop)
    (h00 : P 0 0) (h01 : P 0 1) (h10 : P 1 0) (h11 : P 1 1)
    (h20 : P 2 0) (h21 : P 2 1) (h30 : P 3 0) (h31 : P 3 1) (i : Fin 4) (a : Fin 2) : P i a := by
  fin_cases i <;> fin_cases a <;> assumption

private theorem inertiaCellEquality8 (i : Fin 4) (a : Fin 2) :
    clearedInertiaCell D inertiaState8 8 i a = (inertiaCells8.get i).get a :=
  ofInertiaCellChecks8 (fun i a => clearedInertiaCell D inertiaState8 8 i a =
    (inertiaCells8.get i).get a) inertiaCell8_00 inertiaCell8_01 inertiaCell8_10 inertiaCell8_11 inertiaCell8_20 inertiaCell8_21 inertiaCell8_30 inertiaCell8_31 i a

private theorem inertiaSum8 : clearedInertiaFromFinalRow D T6 P8 8 =
    ∑ i : Fin 4, ∑ a : Fin 2, (inertiaCells8.get i).get a :=
  @clearedInertiaFromFinalRow_of_cells E _ D T6 P8 8 inertiaState8
    (fun i a => (inertiaCells8.get i).get a) rfl inertiaCellEquality8

private theorem inertiaProjection8 :
    (∑ i : Fin 4, ∑ a : Fin 2, (inertiaCells8.get i).get a).constant.constant = expected8 := by
  decide +kernel

attribute [local irreducible] computeClearedInertia clearedInertiaFromFinalRow

theorem replay8 : zeroPRatioSparseRemainderAt param r 2 8 = expected8 := by
  have hRaw := @computeClearedInertia_of_lastRow E _ D pos vel scalars 6 T6 P8 table6 nextPosition7
  have h : computeClearedInertia D pos vel scalars 8 = clearedInertiaFromFinalRow D T6 P8 8 := by
    simpa only [Nat.reduceAdd] using hRaw
  have hp : (computeClearedInertia D pos vel scalars 8).constant.constant = expected8 := by
    exact (congrArg (fun z : E => z.constant.constant) (h.trans inertiaSum8)).trans inertiaProjection8
  exact (zeroPRatioSparseRemainderAt_eq_of_qSquare param r 2 qSquare 8 evalOtherSquare).trans hp

#print axioms replay8

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate.ZeroPCriticalFactor2At2
