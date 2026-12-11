import SaariVerification.FiniteTriangleGoldenPhysicalJetAgreement
import SaariVerification.PolynomialSampleReplay
import SaariVerification.PolynomialTriangularInterpolation

namespace SaariVerification.PhysicalJetGrid

open Polynomial TriangleCoefficient

private def rows (m : Bool) : Fin 4 → List (List (List (List ℤ))) :=
  if m then ![[FiniteTriangleIndependentQuadraticInput.jet2C, FiniteTriangleIndependentQuadraticInput.jet2B, FiniteTriangleIndependentQuadraticInput.jet2A],
      [FiniteTriangleIndependentQuadraticInput.jet3C, FiniteTriangleIndependentQuadraticInput.jet3B, FiniteTriangleIndependentQuadraticInput.jet3A],
      [FiniteTriangleIndependentJetPair4.jet4E, FiniteTriangleIndependentJetPair4.jet4D, FiniteTriangleIndependentJetPair4.jet4C, FiniteTriangleIndependentJetPair4.jet4B, FiniteTriangleIndependentJetPair4.jet4A],
      [FiniteTriangleIndependentJetPair5.jet5E, FiniteTriangleIndependentJetPair5.jet5D, FiniteTriangleIndependentJetPair5.jet5C, FiniteTriangleIndependentJetPair5.jet5B, FiniteTriangleIndependentJetPair5.jet5A]]
  else ![[FiniteTriangleGoldenQuadraticInput.jet2C, FiniteTriangleGoldenQuadraticInput.jet2B, FiniteTriangleGoldenQuadraticInput.jet2A],
      [FiniteTriangleGoldenQuadraticInput.jet3C, FiniteTriangleGoldenQuadraticInput.jet3B, FiniteTriangleGoldenQuadraticInput.jet3A],
      [FiniteTriangleGoldenJetPair4.jet4E, FiniteTriangleGoldenJetPair4.jet4D, FiniteTriangleGoldenJetPair4.jet4C, FiniteTriangleGoldenJetPair4.jet4B, FiniteTriangleGoldenJetPair4.jet4A],
      [FiniteTriangleGoldenJetPair5.jet5E, FiniteTriangleGoldenJetPair5.jet5D, FiniteTriangleGoldenJetPair5.jet5C, FiniteTriangleGoldenJetPair5.jet5B, FiniteTriangleGoldenJetPair5.jet5A]]

private noncomputable def recorded {K : Type*} [Field K] (m : Bool) (i : Fin 4) (a q : K) : K[X][X] :=
  polynomialOfCoefficients ((rows m i).map (QuadraticJetReplay.scalePolynomial a q))

private theorem lengths (m : Bool) (i : Fin 4) : (rows m i).length ≤ 7 ∧
    ((rows m i).map List.length).all (fun k => k ≤ 6) := by
  cases m <;> fin_cases i <;> decide

private theorem recorded_degree {K : Type*} [Field K] (m : Bool) (i : Fin 4) (a q : K) :
    (recorded m i a q).natDegree ≤ 6 ∧ ∀ k, ((recorded m i a q).coeff k).natDegree ≤ 5 := by
  have hl := lengths m i
  constructor
  · exact natDegree_polynomialOfCoefficients_le _ _ (by simpa using hl.1)
  · intro k
    rw [recorded, coeff_polynomialOfCoefficients]
    unfold List.getD
    by_cases hk : k < (rows m i).length
    · have hm : k < ((rows m i).map (QuadraticJetReplay.scalePolynomial a q)).length := by simpa using hk
      rw [List.getElem?_eq_getElem hm, Option.getD_some, List.getElem_map]
      apply QuadraticJetReplay.scale_degree
      have hh := List.all_eq_true.mp hl.2 (List.length ((rows m i)[k])) (List.mem_map_of_mem (List.getElem_mem _))
      simpa using hh
    · have hm : ((rows m i).map (QuadraticJetReplay.scalePolynomial a q)).length ≤ k := by simpa using (Nat.le_of_not_gt hk)
      rw [List.getElem?_eq_none hm]
      simp

private theorem eval_recorded {K : Type*} [Field K] (m : Bool) (i : Fin 4) (a q h w : K) :
    (recorded m i a q).eval₂ (evalRingHom h) w = terminalRecordedJet m a q h w i := by
  cases m <;> fin_cases i
  · change (polynomialOfCoefficients [QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet2C, QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet2B, QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet2A]).eval₂ (evalRingHom h) w = FiniteTriangleGoldenRecordedJet.p2 a q h w
    simp only [FiniteTriangleGoldenRecordedJet.p2, NumeratorVanishing.eval2, polynomialOfCoefficients,
      eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, coe_evalRingHom]
    ring
  · change (polynomialOfCoefficients [QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet3C, QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet3B, QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet3A]).eval₂ (evalRingHom h) w = FiniteTriangleGoldenRecordedJet.p3 a q h w
    simp only [FiniteTriangleGoldenRecordedJet.p3, NumeratorVanishing.eval2, polynomialOfCoefficients,
      eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, coe_evalRingHom]
    ring
  · change (polynomialOfCoefficients [QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair4.jet4E, QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair4.jet4D, QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair4.jet4C, QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair4.jet4B, QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair4.jet4A]).eval₂ (evalRingHom h) w = FiniteTriangleGoldenRecordedJet.p4 a q h w
    simp only [FiniteTriangleGoldenRecordedJet.p4, NumeratorVanishing.eval4, polynomialOfCoefficients,
      eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, coe_evalRingHom]
    ring
  · change (polynomialOfCoefficients [QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair5.jet5E, QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair5.jet5D, QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair5.jet5C, QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair5.jet5B, QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair5.jet5A]).eval₂ (evalRingHom h) w = FiniteTriangleGoldenRecordedJet.p5 a q h w
    simp only [FiniteTriangleGoldenRecordedJet.p5, NumeratorVanishing.eval4, polynomialOfCoefficients,
      eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, coe_evalRingHom]
    ring
  · change (polynomialOfCoefficients [QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet2C, QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet2B, QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet2A]).eval₂ (evalRingHom h) w = FiniteTriangleIndependentRecordedJet.p2 a q h w
    simp only [FiniteTriangleIndependentRecordedJet.p2, NumeratorVanishing.eval2, polynomialOfCoefficients,
      eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, coe_evalRingHom]
    ring
  · change (polynomialOfCoefficients [QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet3C, QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet3B, QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet3A]).eval₂ (evalRingHom h) w = FiniteTriangleIndependentRecordedJet.p3 a q h w
    simp only [FiniteTriangleIndependentRecordedJet.p3, NumeratorVanishing.eval2, polynomialOfCoefficients,
      eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, coe_evalRingHom]
    ring
  · change (polynomialOfCoefficients [QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair4.jet4E, QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair4.jet4D, QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair4.jet4C, QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair4.jet4B, QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair4.jet4A]).eval₂ (evalRingHom h) w = FiniteTriangleIndependentRecordedJet.p4 a q h w
    simp only [FiniteTriangleIndependentRecordedJet.p4, NumeratorVanishing.eval4, polynomialOfCoefficients,
      eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, coe_evalRingHom]
    ring
  · change (polynomialOfCoefficients [QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair5.jet5E, QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair5.jet5D, QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair5.jet5C, QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair5.jet5B, QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair5.jet5A]).eval₂ (evalRingHom h) w = FiniteTriangleIndependentRecordedJet.p5 a q h w
    simp only [FiniteTriangleIndependentRecordedJet.p5, NumeratorVanishing.eval4, polynomialOfCoefficients,
      eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero, coe_evalRingHom]
    ring

/-- Integer coefficients in increasing powers of angle, scale, slope, and shape. -/
def archiveRows := rows

/-- Direct Horner evaluation of the archived integer arrays in any coefficient ring. -/
def archive {R : Type*} [CommRing R] (m : Bool) (i : Fin 4) (a q h w : R) : R :=
  hornerCoefficients w ((rows m i).map fun xs => hornerCoefficients h
    (xs.map fun ys => hornerCoefficients q (ys.map fun zs => evaluateCoefficients (Int.castRingHom R) a zs)))

private theorem map_horner {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (l : List R) :
    f (hornerCoefficients x l) = hornerCoefficients (f x) (l.map f) := by
  induction l with
  | nil => exact map_zero f
  | cons c cs ih => simp only [List.map_cons, hornerCoefficients, map_add, map_mul, ih]

theorem map_intHorner {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (l : List ℤ) :
    f (evaluateCoefficients (Int.castRingHom R) x l) = evaluateCoefficients (Int.castRingHom S) (f x) l := by
  induction l with
  | nil => exact map_zero f
  | cons c cs ih => simp only [evaluateCoefficients, map_add, map_mul, ih, Int.coe_castRingHom, map_intCast]

theorem map_archive {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : Bool) (i : Fin 4) (a q h w : R) :
    f (archive m i a q h w) = archive m i (f a) (f q) (f h) (f w) := by
  simp only [archive, map_horner, List.map_map, Function.comp_def, map_intHorner]

/-- Horner evaluation with a prescribed linear operation for multiplication
by the variable. This lets scalar variables act coefficient by coefficient. -/
def hornerWith {R : Type*} [AddMonoid R] (step : R → R) : List R → R
  | [] => 0
  | c :: cs => c + step (hornerWith step cs)

theorem hornerWith_eq {R : Type*} [CommRing R] (x : R) (l : List R) :
    hornerWith (fun v => x*v) l = hornerCoefficients x l := by
  induction l with
  | nil => rfl
  | cons c cs ih => simp only [hornerWith, hornerCoefficients, ih]

def archiveWith {R : Type*} [CommRing R] (m : Bool) (i : Fin 4)
    (shape : List ℤ → R) (slope scale angle : R → R) : R :=
  hornerWith angle ((rows m i).map fun xs => hornerWith scale
    (xs.map fun ys => hornerWith slope (ys.map shape)))

theorem archiveWith_eq {R : Type*} [CommRing R] (m : Bool) (i : Fin 4) (a q h w : R)
    (shape : List ℤ → R) (slope scale angle : R → R)
    (ha : ∀ l, shape l = evaluateCoefficients (Int.castRingHom R) a l)
    (hq : ∀ v, slope v = q*v) (hh : ∀ v, scale v = h*v) (hw : ∀ v, angle v = w*v) :
    archiveWith m i shape slope scale angle = archive m i a q h w := by
  unfold archiveWith archive
  rw [funext ha, funext hq, funext hh, funext hw]
  simp only [hornerWith_eq]

theorem archive_eq {K : Type*} [Field K] (m : Bool) (i : Fin 4) (a q h w : K) :
    archive m i a q h w = terminalRecordedJet m a q h w i := by
  rw [← eval_recorded, recorded, ← eval_map, map_polynomialOfCoefficients, eval_polynomialOfCoefficients]
  simp only [archive, List.map_map, Function.comp_def, coe_evalRingHom, QuadraticJetReplay.scalePolynomial,
    eval_polynomialOfCoefficients, triangleAngularExactRow, eval₂_polynomialOfCoefficients]

private theorem eval_mapped {L K : Type*} [CommRing L] [Field K] (g : L →+* K)
    (P : L[X][X]) (h w : K) : (P.map (mapRingHom g)).eval₂ (evalRingHom h) w =
      P.eval₂ (eval₂RingHom g h) w := by
  rw [eval₂_map]
  have he : (evalRingHom h).comp (mapRingHom g) = eval₂RingHom g h :=
    RingHom.ext (fun p => eval_map g h)
  rw [he]

/-- A grid point uses a positive integral scale and a nonnegative integral angle.
Only the profile root and the slope remain symbolic in these checks. -/
def Checks (m : Bool) (i : Fin 4) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a q : K),
    (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0 →
    let p := terminalColumns m a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    ∃ c : K, ∀ s t : Fin 7,
      let h : K := ((s.val+1 : ℕ) : K)
      let w : K := t.val
      let j := i.val+2
      c * (h^(j+1) * (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w)
        (j+1)).potentialCoeff j) = h^(i.val%2) * terminalRecordedJet m a q h w i

def ChecksOn (region : Fin 7 → Fin 7 → Prop) (m : Bool) (i : Fin 4) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a q : K),
    (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0 →
    let p := terminalColumns m a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    ∃ c : K, ∀ s t : Fin 7, region s t →
      let h : K := ((s.val+1 : ℕ) : K)
      let w : K := t.val
      let j := i.val+2
      c * (h^(j+1) * (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w)
        (j+1)).potentialCoeff j) = h^(i.val%2) * terminalRecordedJet m a q h w i

def triangle (i : Fin 4) (s t : Fin 7) : Prop := s.val+t.val ≤ i.val+3

private theorem recorded_row_lengths (m : Bool) (i : Fin 4) :
    (List.range (rows m i).length).all (fun k =>
      let n := ((rows m i).getD k []).length
      decide (0 < n ∧ n + k + i.val%2 ≤ i.val+4)) = true := by
  cases m <;> fin_cases i <;> decide +kernel

private theorem scaledRecorded_total {K : Type*} [Field K] (m : Bool) (i : Fin 4) (a q : K)
    (k : ℕ) (hn : (C (X^(i.val%2) : K[X]) * recorded m i a q).coeff k ≠ 0) :
    ((C (X^(i.val%2) : K[X]) * recorded m i a q).coeff k).natDegree + k ≤ i.val+3 := by
  rw [coeff_C_mul] at hn ⊢
  have hr := right_ne_zero_of_mul hn
  rw [recorded,coeff_polynomialOfCoefficients] at hr ⊢
  by_cases hk : k < (rows m i).length
  · have hb := List.all_eq_true.mp (recorded_row_lengths m i) k (List.mem_range.mpr hk)
    let r := (rows m i)[k]
    have hsize : 0 < r.length ∧ r.length + k + i.val%2 ≤ i.val+4 := by
      simpa only [decide_eq_true_eq,List.getD,List.getElem?_eq_getElem hk,Option.getD_some,r] using hb
    have hh : k < ((rows m i).map (QuadraticJetReplay.scalePolynomial a q)).length := by simpa using hk
    simp only [List.getD,List.getElem?_eq_getElem hh,Option.getD_some,List.getElem_map]
    have hdeg := QuadraticJetReplay.scale_degree a q r (r.length-1) (by omega)
    have hmul : ((X ^ (i.val%2) : K[X]) * QuadraticJetReplay.scalePolynomial a q r).natDegree ≤
        (X ^ (i.val%2) : K[X]).natDegree + (QuadraticJetReplay.scalePolynomial a q r).natDegree := natDegree_mul_le
    rw [natDegree_X_pow] at hmul
    apply (Nat.add_le_add_right hmul k).trans
    obtain ⟨hrpos,hrlen⟩ := hsize
    omega
  · have hh : ((rows m i).map (QuadraticJetReplay.scalePolynomial a q)).length ≤ k := by simpa using Nat.le_of_not_gt hk
    simp only [List.getD,List.getElem?_eq_none hh,Option.getD_none,ne_eq,not_true_eq_false] at hr

theorem equality_at_of_triangular_cells {K : Type} [Field K] [CharZero K] (m : Bool) (i : Fin 4) (a q h w c : K)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0) (hh : h ≠ 0) :
    let p := terminalColumns m a
    let j := i.val + 2
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    (∀ s t : Fin 7, s.val+t.val ≤ i.val+3 → let z : K := ((s.val + 1 : ℕ) : K)
      let y : K := t.val
      c * (z^(j+1) * (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q z y)
        (j+1)).potentialCoeff j) = z^(i.val%2) * terminalRecordedJet m a q z y i) →
    c * (h^(j+1) * (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w)
        (j+1)).potentialCoeff j) = h^(i.val%2) * terminalRecordedJet m a q h w i := by
  intro p j hg cells
  classical
  have h2 : 2 ≤ j := by dsimp [j]; omega
  have h5 : j ≤ 5 := by dsimp [j]; omega
  let u := Units.mk0 h hh
  obtain ⟨hf, phys⟩ := terminalClearedPotential_eval_of_conic m a q u ha hg
  let f := eval₂RingHom (AdjoinRoot.lift (Int.castRingHom K) a ha) q
  let g : Localization.Away (denominatorProduct (terminalConicRatios m)) →+* K := IsLocalization.Away.lift (denominatorProduct (terminalConicRatios m)) (g := f) (isUnit_iff_ne_zero.mpr hf)
  let P := terminalClearedPotential m j
  let lhs := C (C c) * P.map (mapRingHom g)
  let rhs := C (X^(i.val%2) : K[X]) * recorded m i a q
  have evalL (s t : K) : lhs.eval₂ (evalRingHom s) t = c * P.eval₂ (eval₂RingHom g s) t := by
    simp only [lhs, eval₂_mul, eval₂_C, coe_evalRingHom, eval_C, eval_mapped]
  have evalR (s t : K) : rhs.eval₂ (evalRingHom s) t = s^(i.val%2) * terminalRecordedJet m a q s t i := by
    simp only [rhs, eval₂_mul, eval₂_C, coe_evalRingHom, eval_pow, eval_X, eval_recorded]
  have heq : lhs = rhs := by
    apply bivariate_eq_of_triangular_samples lhs rhs (j+1)
    · intro k hn
      simp only [lhs, coeff_C_mul, coeff_map] at hn ⊢
      have hp : P.coeff k ≠ 0 := by
        intro hz
        apply hn
        rw [hz, map_zero, mul_zero]
      have hd := TriangleExteriorPolynomialData.clearedPotential_totalDegree_le _ _ j k hp
      change (P.coeff k).natDegree + k ≤ j+1 at hd
      exact (Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans natDegree_map_le) k).trans hd
    · exact scaledRecorded_total m i a q
    · intro s t hst
      have hs : s < 7 := by omega
      have ht : t < 7 := by omega
      let z : K := ((s+1 : ℕ) : K)
      have hz : z ≠ 0 := by dsimp [z]; exact_mod_cast Nat.succ_ne_zero s
      obtain ⟨_, gridPhys⟩ := terminalClearedPotential_eval_of_conic m a q (Units.mk0 z hz) ha hg
      have hev : P.eval₂ (eval₂RingHom g z) (t : K) =
          z^(j+1) * (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q z (t : K)) (j+1)).potentialCoeff j :=
        gridPhys _ j h2 h5
      rw [evalL,evalR,hev]
      exact cells ⟨s,hs⟩ ⟨t,ht⟩ hst
  have he := congrArg (fun V : K[X][X] => V.eval₂ (evalRingHom h) w) heq
  change lhs.eval₂ _ w = rhs.eval₂ _ w at he
  have hev : P.eval₂ (eval₂RingHom g h) w =
      h^(j+1) * (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w) (i.val+2+1)).potentialCoeff (i.val+2) :=
    phys w j h2 h5
  rw [evalL, evalR, hev] at he
  exact he

theorem equality_at_of_cells {K : Type} [Field K] [CharZero K] (m : Bool) (i : Fin 4) (a q h w c : K)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0) (hh : h ≠ 0) :
    let p := terminalColumns m a
    let j := i.val + 2
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    (∀ s t : Fin 7, let z : K := ((s.val + 1 : ℕ) : K)
      let y : K := t.val
      c * (z^(j+1) * (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q z y)
        (j+1)).potentialCoeff j) = z^(i.val%2) * terminalRecordedJet m a q z y i) →
    c * (h^(j+1) * (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w)
        (j+1)).potentialCoeff j) = h^(i.val%2) * terminalRecordedJet m a q h w i := by
  intro p j hg cells
  exact equality_at_of_triangular_cells m i a q h w c ha hh hg (fun s t _ => cells s t)

theorem agreement_of_checks (m : Bool) (i : Fin 4) (checks : Checks m i) : TerminalRecordedJetAgreementAt m i := by
  intro K _ _ a q h w ha hh p hg hj
  obtain ⟨c, cells⟩ := checks K a q ha hg
  have he := equality_at_of_cells m i a q h w c ha hh hg cells
  rw [hj, mul_zero, mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hh)

theorem agreement_of_triangular_checks (m : Bool) (i : Fin 4) (checks : ChecksOn (triangle i) m i) :
    TerminalRecordedJetAgreementAt m i := by
  intro K _ _ a q h w ha hh p hg hj
  obtain ⟨c,cells⟩ := checks K a q ha hg
  have he := equality_at_of_triangular_cells m i a q h w c ha hh hg cells
  rw [hj,mul_zero,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hh)

end SaariVerification.PhysicalJetGrid
