import SaariVerification.TrueTripleSymbolicArithmetic

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open SaariVerification.NewtonianTrajectory.RectangleCertificate

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private def evaluateOffset (A : CartesianSeed K) : Offset →+* K :=
  ComputablePolynomial.eval₂ (Rat.castHom K) A.offsetX

private def evaluateFirst (A : CartesianSeed K) : FirstMode →+* K :=
  ComputablePolynomial.eval₂ (evaluateOffset A) A.alongFirst

private def evaluateSecond (A : CartesianSeed K) : SecondMode →+* K :=
  ComputablePolynomial.eval₂ (evaluateFirst A) A.alongSecond

private def evaluateBase (A : CartesianSeed K) : Base →+* K :=
  ComputablePolynomial.eval₂ (evaluateSecond A) A.spin

private theorem evaluateFirst_liftOffset (A : CartesianSeed K) (x : Offset) :
    evaluateFirst A (liftOffset x) = evaluateOffset A x := ComputablePolynomial.eval₂_C _ _ _

private theorem evaluateSecond_liftFirst (A : CartesianSeed K) (x : FirstMode) :
    evaluateSecond A (liftFirst x) = evaluateFirst A x := ComputablePolynomial.eval₂_C _ _ _

private theorem evaluateBase_liftSecond (A : CartesianSeed K) (x : SecondMode) :
    evaluateBase A (liftSecond x) = evaluateSecond A x := ComputablePolynomial.eval₂_C _ _ _

private theorem evaluateBase_baseX (A : CartesianSeed K) : evaluateBase A baseX = A.offsetX := by
  rw [baseX, evaluateBase_liftSecond, evaluateSecond_liftFirst, evaluateFirst_liftOffset]
  exact ComputablePolynomial.eval₂_X _ _

private def sparseLift {R : Type*} [CommRing R] [DecidableEq R] {d : R} (f : R →+* K)
    (z : K) (h : z ^ 2 = f d) : SparseSquareExtension R d →+* K :=
  (SquareExtension.lift f z h).comp SparseSquareExtension.toSquareExtension

private def evaluateY (A : CartesianSeed K) (hUnit : A.offsetX ^ 2 + A.offsetY ^ 2 = 1) : WithY →+* K :=
  let f := evaluateBase A
  sparseLift f A.offsetY (by
    simp only [f, ySquare, map_sub, map_one, map_pow, evaluateBase_baseX]
    linear_combination hUnit)

private def evaluateImaginary (A : CartesianSeed K) (hUnit : A.offsetX ^ 2 + A.offsetY ^ 2 = 1)
    (hI : A.imaginary ^ 2 = -1) : WithI →+* K :=
  let f := evaluateY A hUnit
  sparseLift f A.imaginary (by rw [iSquare, map_neg, map_one, hI])

def evaluate (A : CartesianSeed K) (hω : A.omega ^ 2 + A.omega + 1 = 0)
    (hUnit : A.offsetX ^ 2 + A.offsetY ^ 2 = 1) (hI : A.imaginary ^ 2 = -1) : Ring →+* K :=
  let f := evaluateImaginary A hUnit hI
  sparseLift f (2 * A.omega + 1) (by
    rw [rootSquare, map_neg, map_ofNat]
    linear_combination 4 * hω)

private theorem sparse_lift_C {R : Type*} [CommRing R] [DecidableEq R] {d : R} (f : R →+* K)
    (a : R) (z : K) (h : z ^ 2 = f d) :
    sparseLift f z h (SparseSquareExtension.C a) = f a := by
  change SquareExtension.lift f z h (SquareExtension.C a) = _
  exact SquareExtension.lift_C f z h a

private theorem sparse_lift_root {R : Type*} [CommRing R] [DecidableEq R] {d : R} (f : R →+* K)
    (z : K) (h : z ^ 2 = f d) :
    sparseLift f z h SparseSquareExtension.root = z := by
  change SquareExtension.lift f z h SquareExtension.root = _
  exact SquareExtension.lift_root f z h

variable (A : CartesianSeed K) (hω : A.omega ^ 2 + A.omega + 1 = 0)
    (hUnit : A.offsetX ^ 2 + A.offsetY ^ 2 = 1) (hI : A.imaginary ^ 2 = -1)

private theorem evaluate_liftI (a : WithI) : evaluate A hω hUnit hI (liftI a) = evaluateImaginary A hUnit hI a :=
  sparse_lift_C (R := WithI) (d := rootSquare) (evaluateImaginary A hUnit hI) a _ _

private theorem evaluateImaginary_liftY (a : WithY) : evaluateImaginary A hUnit hI (liftY a) = evaluateY A hUnit a :=
  sparse_lift_C (R := WithY) (d := iSquare) (evaluateY A hUnit) a _ _

private theorem evaluateY_liftBase (a : Base) : evaluateY A hUnit (liftBase a) = evaluateBase A a :=
  sparse_lift_C (R := Base) (d := ySquare) (evaluateBase A) a _ _

private theorem evaluate_baseEmbedding (a : Base) : evaluate A hω hUnit hI (baseEmbedding a) = evaluateBase A a := by
  change evaluate A hω hUnit hI (liftI (liftY (liftBase a))) = _
  rw [evaluate_liftI, evaluateImaginary_liftY, evaluateY_liftBase]

@[simp] theorem evaluate_x : evaluate A hω hUnit hI x = A.offsetX := by
  rw [x, evaluate_baseEmbedding]
  exact evaluateBase_baseX A

@[simp] theorem evaluate_y : evaluate A hω hUnit hI y = A.offsetY := by
  rw [y, evaluate_liftI, evaluateImaginary_liftY]
  exact sparse_lift_root (R := Base) (d := ySquare) (evaluateBase A) A.offsetY _

@[simp] theorem evaluate_p : evaluate A hω hUnit hI p = A.alongFirst := by
  rw [p, evaluate_baseEmbedding, baseP, evaluateBase_liftSecond, evaluateSecond_liftFirst]
  exact ComputablePolynomial.eval₂_X (evaluateOffset A) A.alongFirst

@[simp] theorem evaluate_q : evaluate A hω hUnit hI q = A.alongSecond := by
  rw [q, evaluate_baseEmbedding, baseQ, evaluateBase_liftSecond]
  exact ComputablePolynomial.eval₂_X (evaluateFirst A) A.alongSecond

@[simp] theorem evaluate_spin : evaluate A hω hUnit hI spin = A.spin := by
  rw [spin, evaluate_baseEmbedding]
  exact ComputablePolynomial.eval₂_X (evaluateSecond A) A.spin

@[simp] theorem evaluate_imaginary : evaluate A hω hUnit hI imaginary = A.imaginary := by
  rw [imaginary, evaluate_liftI]
  exact sparse_lift_root (R := WithY) (d := iSquare) (evaluateY A hUnit) A.imaginary _

@[simp] theorem evaluate_root : evaluate A hω hUnit hI root = 2 * A.omega + 1 := by
  exact sparse_lift_root (R := WithI) (d := rootSquare) (evaluateImaginary A hUnit hI) (2 * A.omega + 1) _

@[simp] theorem evaluate_rational (r : ℚ) : evaluate A hω hUnit hI (rational r) = (r : K) :=
  DFunLike.congr_fun (Subsingleton.elim ((evaluate A hω hUnit hI).comp rational) (Rat.castHom K)) r

@[simp] theorem evaluate_omega : evaluate A hω hUnit hI omega = A.omega := by
  let f := evaluateImaginary A hUnit hI
  have hf (r : ℚ) : f (lowerRat r) = (r : K) :=
    DFunLike.congr_fun (Subsingleton.elim (f.comp lowerRat) (Rat.castHom K)) r
  change f (lowerRat (-1 / 2)) + f (lowerRat (1 / 2)) * (2 * A.omega + 1) = A.omega
  rw [hf, hf, Rat.cast_div, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
  ring

theorem evaluate_seed (signs : Fin 3 → ℤ) (hSigns : ∀ i, (signs i : K) = A.sign i) :
    (seed signs).map (evaluate A hω hUnit hI) = A := by
  cases A with
  | mk ω ι X Y spin P Q signs' =>
    simp only [seed, CartesianSeed.map, evaluate_omega, evaluate_imaginary, evaluate_x, evaluate_y,
      evaluate_spin, evaluate_p, evaluate_q, Function.comp_def, evaluate_rational, Rat.cast_intCast, hSigns]

/-- Evaluating the formal polynomial replay gives the actual Cartesian replay. -/
theorem evaluate_inertia (signs : Fin 3 → ℤ) (hSigns : ∀ i, (signs i : K) = A.sign i) (n : ℕ) :
    evaluate A hω hUnit hI (inertia signs n) = A.replayInertia (Rat.castHom K) n := by
  rw [inertia, CartesianSeed.replayInertia_map, Subsingleton.elim ((evaluate A hω hUnit hI).comp rational) (Rat.castHom K),
    evaluate_seed A hω hUnit hI signs hSigns]

theorem evaluate_zeroSecond_inertia (signs : Fin 3 → ℤ) (hSigns : ∀ i, (signs i : K) = A.sign i)
    (hQ : A.alongSecond = 0) (n : ℕ) :
    evaluate A hω hUnit hI ((zeroSecondSeed signs).replayInertia rational n) = A.replayInertia (Rat.castHom K) n := by
  let f := evaluate A hω hUnit hI
  rw [CartesianSeed.replayInertia_map, Subsingleton.elim (f.comp rational) (Rat.castHom K)]
  have he : (zeroSecondSeed signs).map f = A := by
    change { (seed signs).map f with alongSecond := f 0 } = A
    rw [map_zero, evaluate_seed A hω hUnit hI signs hSigns, ← hQ]
  rw [he]

theorem evaluate_uniformSecondMode (signs : Fin 3 → ℤ) :
    evaluate A hω hUnit hI (uniformSecondMode signs) =
      ((3 - (2 * A.omega + 1)) / 12) * ((3 / 4 : K) * A.spin ^ 2 - (2 / 9 : K) * (signs 0 : K)) := by
  simp only [uniformSecondMode, map_mul, map_sub, map_pow, map_ofNat, evaluate_root, evaluate_rational, evaluate_spin,
    Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast]
  ring

theorem evaluate_zeroFirstSolved_inertia (signs : Fin 3 → ℤ) (hSigns : ∀ i, (signs i : K) = A.sign i)
    (hP : A.alongFirst = 0) (hQ : A.alongSecond =
      ((3 - (2 * A.omega + 1)) / 12) * ((3 / 4 : K) * A.spin ^ 2 - (2 / 9 : K) * (signs 0 : K))) (n : ℕ) :
    evaluate A hω hUnit hI ((zeroFirstSolvedSeed signs).replayInertia rational n) = A.replayInertia (Rat.castHom K) n := by
  let f := evaluate A hω hUnit hI
  rw [CartesianSeed.replayInertia_map, Subsingleton.elim (f.comp rational) (Rat.castHom K)]
  have he : (zeroFirstSolvedSeed signs).map f = A := by
    change { (seed signs).map f with alongFirst := f 0, alongSecond := f (uniformSecondMode signs) } = A
    rw [map_zero, evaluate_seed A hω hUnit hI signs hSigns, ← hP]
    change { A with alongFirst := A.alongFirst, alongSecond := evaluate A hω hUnit hI (uniformSecondMode signs) } = A
    rw [evaluate_uniformSecondMode, ← hQ]
  rw [he]

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic
