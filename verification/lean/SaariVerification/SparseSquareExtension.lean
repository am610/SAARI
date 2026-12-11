import SaariVerification.RectangleSquaredVelocityAlgebra

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

/-- Quadratic arithmetic that skips products with a zero coefficient. -/
@[ext] structure SparseSquareExtension (R : Type*) (d : R) where
  constant : R
  linear : R
  deriving DecidableEq

namespace SparseSquareExtension

variable {R : Type*} [CommRing R] [DecidableEq R] {d : R}

private def product (a b : R) : R := if a = 0 ∨ b = 0 then 0 else a * b

private theorem product_eq (a b : R) : product a b = a * b := by
  unfold product
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · rfl

instance : Zero (SparseSquareExtension R d) := ⟨⟨0, 0⟩⟩
instance : One (SparseSquareExtension R d) := ⟨⟨1, 0⟩⟩
instance : Add (SparseSquareExtension R d) := ⟨fun a b => ⟨a.constant + b.constant, a.linear + b.linear⟩⟩
instance : Neg (SparseSquareExtension R d) := ⟨fun a => ⟨-a.constant, -a.linear⟩⟩
instance : Sub (SparseSquareExtension R d) := ⟨fun a b => a + -b⟩
instance : Mul (SparseSquareExtension R d) := ⟨fun a b =>
  ⟨product a.constant b.constant + product (product a.linear b.linear) d,
    product a.constant b.linear + product a.linear b.constant⟩⟩
instance : SMul ℕ (SparseSquareExtension R d) := ⟨nsmulRec⟩
instance : SMul ℤ (SparseSquareExtension R d) := ⟨zsmulRec⟩
instance : NatCast (SparseSquareExtension R d) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (SparseSquareExtension R d) := ⟨fun n => ⟨n, 0⟩⟩
instance : Pow (SparseSquareExtension R d) ℕ := ⟨fun a n => npowRec n a⟩

private def asPair (a : SparseSquareExtension R d) : SquareExtension R d := ⟨a.constant, a.linear⟩

omit [CommRing R] [DecidableEq R] in
private theorem asPair_injective : Function.Injective (asPair (R := R) (d := d)) := by
  intro a b hab
  exact SparseSquareExtension.ext (congrArg SquareExtension.constant hab) (congrArg SquareExtension.linear hab)

private theorem asPair_mul (a b : SparseSquareExtension R d) : asPair (a * b) = asPair a * asPair b := by
  change SquareExtension.mk _ _ = _
  apply SquareExtension.ext
  · change product a.constant b.constant + product (product a.linear b.linear) d =
      a.constant * b.constant + d * a.linear * b.linear
    simp only [product_eq]
    ring
  · exact congrArg₂ (· + ·) (product_eq _ _) (product_eq _ _)

omit [DecidableEq R] in
private theorem asPair_nsmul (n : ℕ) (a : SparseSquareExtension R d) : asPair (n • a) = n • asPair a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change asPair (n • a) + asPair a = n • asPair a + asPair a
    rw [ih]

omit [DecidableEq R] in
private theorem asPair_zsmul (n : ℤ) (a : SparseSquareExtension R d) : asPair (n • a) = n • asPair a := by
  cases n with
  | ofNat n => exact asPair_nsmul n a
  | negSucc n =>
    change -asPair ((n + 1) • a) = -((n + 1) • asPair a)
    rw [asPair_nsmul]

private theorem asPair_pow (a : SparseSquareExtension R d) (n : ℕ) : asPair (a ^ n) = asPair a ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    change asPair (npowRec n a * a) = _
    rw [asPair_mul, pow_succ]
    exact congrArg (· * asPair a) ih

instance : CommRing (SparseSquareExtension R d) :=
  (asPair_injective (R := R) (d := d)).commRing asPair rfl rfl (fun _ _ => rfl) asPair_mul
    (fun _ => rfl) (fun _ _ => rfl) asPair_nsmul asPair_zsmul asPair_pow (fun _ => rfl) (fun _ => rfl)

/-- Compare sparse arithmetic with the original quadratic extension. -/
def toSquareExtension : SparseSquareExtension R d →+* SquareExtension R d where
  toFun := asPair
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' := asPair_mul

/-- Map a sparse extension into a quadratic extension over a new base. -/
def mapToSquareExtension {S : Type*} [CommRing S] (f : R →+* S) {e : S} (he : f d = e) :
    SparseSquareExtension R d →+* SquareExtension S e :=
  (SquareExtension.map f he).comp toSquareExtension

@[simp] theorem mapToSquareExtension_constant {S : Type*} [CommRing S] (f : R →+* S) {e : S}
    (he : f d = e) (a : SparseSquareExtension R d) :
    (mapToSquareExtension f he a).constant = f a.constant := rfl

@[simp] theorem mapToSquareExtension_linear {S : Type*} [CommRing S] (f : R →+* S) {e : S}
    (he : f d = e) (a : SparseSquareExtension R d) :
    (mapToSquareExtension f he a).linear = f a.linear := rfl

def C : R →+* SparseSquareExtension R d where
  toFun c := ⟨c, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by
    ext
    · rfl
    · change (0 : R) = 0 + 0
      exact (add_zero 0).symm
  map_mul' a b := by
    apply asPair_injective
    rw [asPair_mul]
    exact (SquareExtension.C (d := d)).map_mul a b

def root : SparseSquareExtension R d := ⟨0, 1⟩

@[simp] theorem mapToSquareExtension_C {S : Type*} [CommRing S] (f : R →+* S) {e : S}
    (he : f d = e) (a : R) : mapToSquareExtension f he (C a) = SquareExtension.C (f a) := by
  ext
  · rfl
  · exact map_zero f

@[simp] theorem mapToSquareExtension_root {S : Type*} [CommRing S] (f : R →+* S) {e : S}
    (he : f d = e) : mapToSquareExtension f he root = SquareExtension.root := by
  ext <;> simp [root, SquareExtension.root]

end SparseSquareExtension

end SaariVerification.NewtonianTrajectory.RectangleCertificate
