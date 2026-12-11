import SaariVerification.RectangleSymbolicInertia

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

/-- Arithmetic in the basis `1, z` with the relation `z² = d`. This
lets the inertia recurrence use a squared mode without choosing a root. -/
@[ext] structure SquareExtension (R : Type*) (d : R) where
  constant : R
  linear : R
  deriving DecidableEq

namespace SquareExtension

variable {R : Type*} [CommRing R] {d : R}

instance : Zero (SquareExtension R d) := ⟨⟨0, 0⟩⟩
instance : One (SquareExtension R d) := ⟨⟨1, 0⟩⟩
instance : Add (SquareExtension R d) := ⟨fun x y => ⟨x.constant + y.constant, x.linear + y.linear⟩⟩
instance : Neg (SquareExtension R d) := ⟨fun x => ⟨-x.constant, -x.linear⟩⟩
instance : Mul (SquareExtension R d) :=
  ⟨fun x y => ⟨x.constant * y.constant + d * x.linear * y.linear, x.constant * y.linear + x.linear * y.constant⟩⟩

@[simp] theorem constant_zero : (0 : SquareExtension R d).constant = 0 := rfl
@[simp] theorem linear_zero : (0 : SquareExtension R d).linear = 0 := rfl
@[simp] theorem constant_one : (1 : SquareExtension R d).constant = 1 := rfl
@[simp] theorem linear_one : (1 : SquareExtension R d).linear = 0 := rfl
@[simp] theorem constant_add (x y : SquareExtension R d) : (x + y).constant = x.constant + y.constant := rfl
@[simp] theorem linear_add (x y : SquareExtension R d) : (x + y).linear = x.linear + y.linear := rfl
@[simp] theorem constant_neg (x : SquareExtension R d) : (-x).constant = -x.constant := rfl
@[simp] theorem linear_neg (x : SquareExtension R d) : (-x).linear = -x.linear := rfl
@[simp] theorem constant_mul (x y : SquareExtension R d) :
    (x * y).constant = x.constant * y.constant + d * x.linear * y.linear := rfl
@[simp] theorem linear_mul (x y : SquareExtension R d) :
    (x * y).linear = x.constant * y.linear + x.linear * y.constant := rfl

instance : AddCommGroup (SquareExtension R d) := by
  refine
    { add := (· + ·)
      zero := 0
      sub := fun x y => x + -y
      neg := Neg.neg
      nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := ?_
      zero_add := ?_
      add_zero := ?_
      neg_add_cancel := ?_
      add_comm := ?_ } <;>
    intros <;> ext <;> simp [add_assoc, add_left_comm, add_comm]

instance : AddGroupWithOne (SquareExtension R d) where
  natCast n := ⟨(n : R), 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast n := ⟨(n : R), 0⟩
  intCast_ofNat n := by
    ext
    · change ((n : ℤ) : R) = (n : R)
      simp
    · rfl
  intCast_negSucc n := by
    ext
    · change ((Int.negSucc n : ℤ) : R) = -((n + 1 : ℕ) : R)
      simp
    · change (0 : R) = -0
      simp

instance : CommRing (SquareExtension R d) := by
  refine
    { mul := (· * ·)
      npow := npowRec
      add_comm := ?_
      left_distrib := ?_
      right_distrib := ?_
      zero_mul := ?_
      mul_zero := ?_
      mul_assoc := ?_
      one_mul := ?_
      mul_one := ?_
      mul_comm := ?_ } <;>
    intros <;> ext <;> simp <;> ring

/-- Include a coefficient in the quadratic algebra. -/
def C : R →+* SquareExtension R d where
  toFun r := ⟨r, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

/-- The generator whose square is the specified coefficient. -/
def root : SquareExtension R d := ⟨0, 1⟩

theorem root_sq : (root : SquareExtension R d) ^ 2 = C d := by
  rw [pow_two]
  ext <;> simp [root, C]

/-- Substitute a root after mapping the coefficient ring. -/
def lift {S : Type*} [CommRing S] (f : R →+* S) (z : S) (hz : z ^ 2 = f d) : SquareExtension R d →+* S where
  toFun x := f x.constant + f x.linear * z
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [constant_mul, linear_mul, map_mul, map_add, ← hz]
    ring

@[simp] theorem lift_C {S : Type*} [CommRing S] (f : R →+* S) (z : S) (hz : z ^ 2 = f d) (r : R) :
    lift f z hz (C r) = f r := by simp [lift, C]

@[simp] theorem lift_root {S : Type*} [CommRing S] (f : R →+* S) (z : S) (hz : z ^ 2 = f d) :
    lift f z hz root = z := by simp [lift, root]

/-- Map the two coefficients while preserving the defining quadratic
relation in the target ring. -/
def map {S : Type*} [CommRing S] (f : R →+* S) {e : S} (he : f d = e) :
    SquareExtension R d →+* SquareExtension S e where
  toFun x := ⟨f x.constant, f x.linear⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [he]

@[simp] theorem map_C {S : Type*} [CommRing S] (f : R →+* S) {e : S} (he : f d = e) (r : R) :
    map f he (C r) = C (f r) := by ext <;> simp [map, C]

@[simp] theorem map_root {S : Type*} [CommRing S] (f : R →+* S) {e : S} (he : f d = e) :
    map f he root = root := by ext <;> simp [map, root]

end SquareExtension

/-- Reduce a four-mode polynomial in the checkerboard chart, where
only the two modes with known squares remain. -/
noncomputable def checkerboardReduction {R : Type*} [CommRing R] (p₂ q₂ : R)
    (p : MvPolynomial (Fin 4) R) : SquareExtension (SquareExtension R p₂) (SquareExtension.C q₂) :=
  MvPolynomial.eval₂ (SquareExtension.C.comp SquareExtension.C)
    (![0, 0, SquareExtension.C SquareExtension.root, SquareExtension.root]) p

theorem checkerboardReduction_eval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p₂ q₂ : R) (P Q : S) (hP : P ^ 2 = f p₂) (hQ : Q ^ 2 = f q₂)
    (p : MvPolynomial (Fin 4) R) :
    let ev₁ := SquareExtension.lift f P hP
    let ev₂ := SquareExtension.lift ev₁ Q (show Q ^ 2 = ev₁ (SquareExtension.C q₂) by simpa [ev₁] using hQ)
    ev₂ (checkerboardReduction p₂ q₂ p) = MvPolynomial.eval₂ f ![0, 0, P, Q] p := by
  intro ev₁ ev₂
  rw [checkerboardReduction, MvPolynomial.eval₂_comp_left]
  have hComp : ev₂.comp (SquareExtension.C.comp SquareExtension.C) = f := by
    ext r
    simp [ev₁, ev₂]
  rw [hComp]
  congr 1
  funext i
  fin_cases i <;> simp [ev₁, ev₂]

end SaariVerification.NewtonianTrajectory.RectangleCertificate
