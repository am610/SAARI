import SaariVerification.TrueTripleCoefficientReplay

namespace SaariVerification.TrueTripleCoefficientTable

/-- The normalized true-triple initial data in Cartesian coordinates. -/
structure CartesianSeed (R : Type*) where
  omega : R
  imaginary : R
  offsetX : R
  offsetY : R
  spin : R
  alongFirst : R
  alongSecond : R
  sign : Fin 3 → R

namespace CartesianSeed

variable {R : Type*} [CommRing R]

def phase (A : CartesianSeed R) : Fin 3 → R := ![1, A.omega, A.omega ^ 2]

def row (q : ℚ →+* R) (A : CartesianSeed R) : Row R :=
  let c := -(A.omega + 2) * q (1 / 3)
  let x := (c, c * A.omega, c * A.omega ^ 2)
  ⟨x, x, (A.offsetX + A.imaginary * A.offsetY) * q (1 / 4),
    (A.offsetX - A.imaginary * A.offsetY) * q (1 / 4), (1, 1, 1), (A.sign 0, A.sign 1, A.sign 2)⟩

def resonance (q : ℚ →+* R) (A : CartesianSeed R) : Resonance R :=
  let v (i : Fin 3) := A.alongFirst * A.phase i + A.alongSecond * (A.phase i) ^ 2
  let vx := -(A.spin * A.offsetY)
  let vy := A.spin * A.offsetX
  ⟨v, v, (vx + A.imaginary * vy) * q (1 / 4), (vx - A.imaginary * vy) * q (1 / 4)⟩

def scalars (q : ℚ →+* R) (A : CartesianSeed R) : Scalars R where
  half := q (1 / 2)
  third := q (1 / 3)
  cube n := q ((2 * ((n : ℚ) + 1))⁻¹)
  parallel n := q ((3 * (((n + 1 : ℕ) : ℚ) - 2) * (((n + 1 : ℕ) : ℚ) + 3))⁻¹)
  normal n := q ((3 * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) + 1))⁻¹)
  exterior n := q (((3 / 2 : ℚ) * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 3))⁻¹)
  innerSquareInv := A.phase
  outerSquareInv := fun _ => 1

def replayInertia (q : ℚ →+* R) (A : CartesianSeed R) (n : ℕ) : R :=
  inertiaWith (ofRows (replay (A.scalars q) (A.resonance q) (A.row q) n)) n

def map {S : Type*} (f : R → S) (A : CartesianSeed R) : CartesianSeed S where
  omega := f A.omega
  imaginary := f A.imaginary
  offsetX := f A.offsetX
  offsetY := f A.offsetY
  spin := f A.spin
  alongFirst := f A.alongFirst
  alongSecond := f A.alongSecond
  sign := f ∘ A.sign

section Map

variable {S : Type*} [CommRing S] (f : R →+* S) (q : ℚ →+* R)

private theorem map_phase (A : CartesianSeed R) (i : Fin 3) : f (A.phase i) = (A.map f).phase i := by
  fin_cases i
  · exact map_one f
  · rfl
  · exact map_pow f _ 2

private theorem map_row (A : CartesianSeed R) : (A.row q).map f = (A.map f).row (f.comp q) := by
  simp only [row, Row.map, mapTuple, map, map_mul, map_neg, map_add, map_sub, map_one, map_pow, map_ofNat]
  rfl

private theorem map_resonance (A : CartesianSeed R) : (A.resonance q).map f = (A.map f).resonance (f.comp q) := by
  simp only [resonance, Resonance.map, Function.comp_def, map_add, map_sub, map_neg, map_mul, map_pow, map_phase]
  rfl

private theorem map_scalars (A : CartesianSeed R) : (A.scalars q).map f = (A.map f).scalars (f.comp q) := by
  simp only [scalars, Scalars.map, Function.comp_def, map_one, map_phase]
  rfl

theorem replayInertia_map (A : CartesianSeed R) (n : ℕ) :
    f (A.replayInertia q n) = (A.map f).replayInertia (f.comp q) n := by
  rw [replayInertia, inertiaWith_map, ofRows_map, replay_map, map_scalars, map_resonance, map_row, replayInertia]

end Map

end CartesianSeed

end SaariVerification.TrueTripleCoefficientTable
