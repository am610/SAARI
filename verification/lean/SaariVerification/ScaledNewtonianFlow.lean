import SaariVerification.AffineLineDynamics
import SaariVerification.NewtonianPolynomialFlow

/-!
Adjoining a constant force multiplier gives homogeneous velocity tests.
Scaling the velocity by `c` and the multiplier by `c²` scales the
order-`n` potential jet by `cⁿ`.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators Polynomial

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The coordinate `none` is the constant force multiplier. -/
abbrev ScaledPhaseIndex (ι : Type*) := Option (PhaseIndex ι)

private def scaledCoord (k : Fin 4) (i : ι) : PhasePolynomial (ScaledPhaseIndex ι) :=
  MvPolynomial.X (some (.inl (k, i)))

private def scaledReciprocal (i j : ι) : PhasePolynomial (ScaledPhaseIndex ι) :=
  MvPolynomial.X (some (.inr (i, j)))

private def scaledAcceleration (k : Fin 4) (i : ι) : PhasePolynomial (ScaledPhaseIndex ι) :=
  ∑ j, (scaledCoord k j - scaledCoord k i) * scaledReciprocal i j ^ 3

/-- Newton's polynomial equations with all accelerations multiplied by
    the adjoined constant. At multiplier zero the motion is free. -/
def scaledPhaseVectorField : ScaledPhaseIndex ι → PhasePolynomial (ScaledPhaseIndex ι)
  | none => 0
  | some (.inl (k, i)) => (![scaledCoord 2 i, scaledCoord 3 i,
      MvPolynomial.X none * scaledAcceleration 0 i, MvPolynomial.X none * scaledAcceleration 1 i] :
      Fin 4 → PhasePolynomial (ScaledPhaseIndex ι)) k
  | some (.inr (i, j)) => -((scaledCoord 0 i - scaledCoord 0 j) *
      (scaledCoord 2 i - scaledCoord 2 j) + (scaledCoord 1 i - scaledCoord 1 j) *
      (scaledCoord 3 i - scaledCoord 3 j)) * scaledReciprocal i j ^ 3

/-- Potential difference with ordered pairs and zero diagonal terms. -/
def scaledPotentialObservable (U : ℂ) : PhasePolynomial (ScaledPhaseIndex ι) :=
  (∑ i : ι, ∑ j : ι, scaledReciprocal i j) - MvPolynomial.C U

theorem scaledPotentialObservable_coordinates (U : ℂ) :
    scaledPotentialObservable (ι := ι) U =
      (∑ i : ι, ∑ j : ι, MvPolynomial.X (some (.inr (i, j)))) - MvPolynomial.C U := rfl

theorem scaledPhaseVectorField_reciprocal (i j : ι) :
    scaledPhaseVectorField (some (.inr (i, j))) =
      -((MvPolynomial.X (some (.inl (0, i))) - MvPolynomial.X (some (.inl (0, j)))) *
          (MvPolynomial.X (some (.inl (2, i))) - MvPolynomial.X (some (.inl (2, j)))) +
        (MvPolynomial.X (some (.inl (1, i))) - MvPolynomial.X (some (.inl (1, j)))) *
          (MvPolynomial.X (some (.inl (3, i))) - MvPolynomial.X (some (.inl (3, j))))) *
        MvPolynomial.X (some (.inr (i, j))) ^ 3 := rfl

theorem scaledPhaseVectorField_position (i : ι) :
    scaledPhaseVectorField (some (.inl (0, i))) = MvPolynomial.X (some (.inl (2, i))) ∧
    scaledPhaseVectorField (some (.inl (1, i))) = MvPolynomial.X (some (.inl (3, i))) :=
  ⟨rfl, rfl⟩

theorem scaledPhaseVectorField_velocity (i : ι) :
    scaledPhaseVectorField (some (.inl (2, i))) = MvPolynomial.X none *
      (∑ j, (MvPolynomial.X (some (.inl (0, j))) - MvPolynomial.X (some (.inl (0, i)))) *
        MvPolynomial.X (some (.inr (i, j))) ^ 3) ∧
    scaledPhaseVectorField (some (.inl (3, i))) = MvPolynomial.X none *
      (∑ j, (MvPolynomial.X (some (.inl (1, j))) - MvPolynomial.X (some (.inl (1, i)))) *
        MvPolynomial.X (some (.inr (i, j))) ^ 3) :=
  ⟨rfl, rfl⟩

/-- The scalar factor on each extended Newtonian phase coordinate. -/
def scalingWeight (c : ℂ) : ScaledPhaseIndex ι → ℂ
  | none => c ^ 2
  | some (.inl (k, _)) => (![1, 1, c, c] : Fin 4 → ℂ) k
  | some (.inr _) => 1

/-- Scale the velocities by `c` and the force multiplier by `c²`. -/
def scalePhaseVariables (c : ℂ) :
    PhasePolynomial (ScaledPhaseIndex ι) →ₐ[ℂ] PhasePolynomial (ScaledPhaseIndex ι) :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (scalingWeight c i) * MvPolynomial.X i)

private theorem scale_vectorField_coordinate (c : ℂ) (i : ScaledPhaseIndex ι) :
    scalePhaseVariables c (scaledPhaseVectorField i) =
      MvPolynomial.C c * lieDerivative scaledPhaseVectorField
        (scalePhaseVariables c (MvPolynomial.X i)) := by
  cases i with
  | none =>
    simp [scalePhaseVariables, scalingWeight, scaledPhaseVectorField,
      Derivation.leibniz, smul_eq_mul]
  | some e =>
    rcases e with ⟨k, i⟩ | ⟨i, j⟩
    · fin_cases k <;> simp [scalePhaseVariables, scalingWeight, scaledPhaseVectorField,
        scaledCoord, scaledAcceleration, scaledReciprocal, Derivation.leibniz, smul_eq_mul,
        map_pow] <;> ring
    · simp [scalePhaseVariables, scalingWeight, scaledPhaseVectorField, scaledCoord,
        scaledReciprocal, Derivation.leibniz, smul_eq_mul]
      ring

/-- The order-`n` potential test is homogeneous in the velocity with
    weight two assigned to the force multiplier. -/
theorem scale_potential_lieJet (c U : ℂ) (n : ℕ) :
    scalePhaseVariables c (lieJet scaledPhaseVectorField (scaledPotentialObservable (ι := ι) U) n) =
      MvPolynomial.C (c ^ n) * lieJet scaledPhaseVectorField (scaledPotentialObservable U) n := by
  induction n with
  | zero => simp [lieJet, scalePhaseVariables, scaledPotentialObservable, scaledReciprocal, scalingWeight]
  | succ n ih =>
    have hD : lieDerivative (scaledPhaseVectorField (ι := ι)) (MvPolynomial.C (c ^ n)) = 0 := by
      simp
    simp only [lieJet, Function.iterate_succ_apply'] at *
    rw [map_lieDerivative_of_X scaledPhaseVectorField scaledPhaseVectorField (scalePhaseVariables c)
      (MvPolynomial.C c) (scale_vectorField_coordinate c), ih]
    simp only [Derivation.leibniz, smul_eq_mul, hD, mul_zero, add_zero, pow_succ,
      map_mul]
    ring

private def setForceMultiplier (c : ℂ) :
    PhasePolynomial (ScaledPhaseIndex ι) →ₐ[ℂ] PhasePolynomial (PhaseIndex ι) :=
  MvPolynomial.aeval (fun i => i.elim (MvPolynomial.C c) MvPolynomial.X)

private theorem setForceMultiplier_one_coord (i : PhaseIndex ι) :
    setForceMultiplier 1 (scaledPhaseVectorField (some i)) = phaseVectorField i := by
  rcases i with ⟨k, i⟩ | ⟨i, j⟩
  · fin_cases k <;>
      simp [setForceMultiplier, scaledPhaseVectorField, scaledAcceleration,
        scaledReciprocal, scaledCoord] <;> rfl
  · simp only [setForceMultiplier, scaledPhaseVectorField, scaledCoord, scaledReciprocal,
      map_mul, map_neg, map_add, map_sub, map_pow, MvPolynomial.aeval_X, Option.elim]
    rfl

variable {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- The Newtonian trajectory in the extended state space has force
    multiplier one. -/
def scaledPhaseValue (t : ℝ) : ScaledPhaseIndex ι → ℂ := fun i => i.elim 1 (q.phaseValue t)

theorem hasDerivAt_scaledPhaseValue {t : ℝ} (ht : t ∈ times) (i : ScaledPhaseIndex ι) :
    HasDerivAt (fun τ => q.scaledPhaseValue τ i)
      (MvPolynomial.aeval (q.scaledPhaseValue t) (scaledPhaseVectorField i)) t := by
  have hcomp : MvPolynomial.aeval (q.scaledPhaseValue t) =
      (MvPolynomial.aeval (q.phaseValue t)).comp (setForceMultiplier 1) := by
    apply MvPolynomial.algHom_ext
    intro e
    cases e <;> simp [scaledPhaseValue, setForceMultiplier]
  cases i with
  | none => simpa [scaledPhaseValue, scaledPhaseVectorField] using hasDerivAt_const t (1 : ℂ)
  | some e =>
    rw [hcomp, AlgHom.comp_apply, setForceMultiplier_one_coord]
    exact q.hasDerivAt_phaseValue ht e

/-- All extended potential jets vanish along a constant-inertia
    Newtonian trajectory at force multiplier one. -/
theorem scaledPotential_lieJets_zero (ho : IsOpen times) (hc : IsPreconnected times)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {t : ℝ} (ht : t ∈ times) (n : ℕ) :
    MvPolynomial.aeval (q.scaledPhaseValue t)
      (lieJet scaledPhaseVectorField (scaledPotentialObservable ((2 * q.potential t₀ : ℝ) : ℂ)) n)
      = 0 := by
  apply lieJets_zero_of_zero_on_open scaledPhaseVectorField q.scaledPhaseValue ho
    (fun _ h i => q.hasDerivAt_scaledPhaseValue h i) _ _ n t ht
  intro τ hτ
  simp only [scaledPotentialObservable, map_sub, map_sum, MvPolynomial.aeval_C, scaledReciprocal,
    MvPolynomial.aeval_X, scaledPhaseValue, Option.elim, phaseValue, sub_eq_zero]
  have hp := (q.potential_of_constant_inertia ho hc ht₀ hτ hI).1
  have he : (∑ i, ∑ j, (newtonDistance (q.x τ) (q.y τ) i j)⁻¹) = 2 * q.potential t₀ := by
    rw [← hp]
    unfold potential newtonPotential
    ring
  change (∑ i, ∑ j, ((newtonDistance (q.x τ) (q.y τ) i j)⁻¹ : ℝ)) = _ at he
  change (∑ i, ∑ j, (((newtonDistance (q.x τ) (q.y τ) i j)⁻¹ : ℝ) : ℂ)) =
    ((2 * q.potential t₀ : ℝ) : ℂ)
  simpa only [Complex.ofReal_sum] using congrArg (fun r : ℝ => (r : ℂ)) he

section FreeLine

variable [DecidableEq ι]

private abbrev OffDiagonal (ι : Type*) := {e : ι × ι // e.1 ≠ e.2}

private abbrev LinePolynomial := PhasePolynomial (Option (OffDiagonal ι))

private def freeDistances (x y u v : ι → ℂ) (e : OffDiagonal ι) : ℂ[X] :=
  let (i, j) := e.val
  affineSquaredLength (x i - x j) (y i - y j) (u i - u j) (v i - v j)

private def freeLineCoordinate (x y u v : ι → ℂ) :
    ScaledPhaseIndex ι → LinePolynomial (ι := ι)
  | none => 0
  | some (.inl (k, i)) =>
      let T : LinePolynomial (ι := ι) := MvPolynomial.X none
      (![MvPolynomial.C (x i) + MvPolynomial.C (u i) * T,
        MvPolynomial.C (y i) + MvPolynomial.C (v i) * T,
        MvPolynomial.C (u i), MvPolynomial.C (v i)] : Fin 4 → LinePolynomial (ι := ι)) k
  | some (.inr (i, j)) => if h : i ≠ j then MvPolynomial.X (some ⟨(i, j), h⟩) else 0

private def freeLineSubstitution (x y u v : ι → ℂ) :
    PhasePolynomial (ScaledPhaseIndex ι) →ₐ[ℂ] LinePolynomial (ι := ι) :=
  MvPolynomial.aeval (freeLineCoordinate x y u v)

private theorem affineSquaredLength_derivative (x y u v : ℂ) :
    (affineSquaredLength x y u v).derivative =
      2 * ((Polynomial.C x + Polynomial.C u * Polynomial.X) * Polynomial.C u +
           (Polynomial.C y + Polynomial.C v * Polynomial.X) * Polynomial.C v) := by
  simp [affineSquaredLength, Polynomial.derivative_add, Polynomial.derivative_pow,
    Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X]
  simp only [map_ofNat]
  ring

private theorem freeLineSubstitution_coord (x y u v : ι → ℂ) (i : ScaledPhaseIndex ι) :
    freeLineSubstitution x y u v (scaledPhaseVectorField i) =
      lieDerivative (affineLineVectorField (freeDistances x y u v))
        (freeLineSubstitution x y u v (MvPolynomial.X i)) := by
  cases i with
  | none => simp [freeLineSubstitution, freeLineCoordinate, scaledPhaseVectorField]
  | some e =>
    rcases e with ⟨k, i⟩ | ⟨i, j⟩
    · fin_cases k <;>
        simp [freeLineSubstitution, freeLineCoordinate, scaledPhaseVectorField, scaledCoord,
          affineLineVectorField, Derivation.leibniz, smul_eq_mul]
    · by_cases hij : i = j
      · subst j
        simp [freeLineSubstitution, freeLineCoordinate, scaledPhaseVectorField, scaledCoord,
          scaledReciprocal]
      · simp only [freeLineSubstitution, scaledPhaseVectorField, scaledCoord, scaledReciprocal,
          map_mul, map_neg, map_add, map_sub, map_pow, MvPolynomial.aeval_X,
          freeLineCoordinate, dif_pos hij, lieDerivative_X, affineLineVectorField,
          freeDistances, affineSquaredLength_derivative, Polynomial.aeval_C,
          Polynomial.aeval_X, map_ofNat]
        have hn : (-(MvPolynomial.C (1 / 2 : ℂ)) : LinePolynomial (ι := ι)) * 2 = -1 := by
          rw [← map_neg, ← map_ofNat (MvPolynomial.C : ℂ →+* LinePolynomial (ι := ι)) 2,
            ← map_mul]
          norm_num
        rw [← mul_assoc (-MvPolynomial.C (1 / 2 : ℂ)) (2 : LinePolynomial (ι := ι)), hn]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
        ring

private theorem freeLineSubstitution_potential (x y u v : ι → ℂ) (U : ℂ) :
    freeLineSubstitution x y u v (scaledPotentialObservable U) = affineLineObservable U := by
  simp only [scaledPotentialObservable, affineLineObservable, freeLineSubstitution,
    map_sub, map_sum, MvPolynomial.aeval_C, scaledReciprocal, MvPolynomial.aeval_X]
  congr 1
  let F (e : ι × ι) := freeLineCoordinate x y u v (some (.inr e))
  change (∑ a : ι, ∑ b : ι, F (a, b)) = ∑ e : OffDiagonal ι, MvPolynomial.X (some e)
  rw [← Fintype.sum_prod_type F]
  change (∑ e : ι × ι, F e) = ∑ e : OffDiagonal ι, MvPolynomial.X (some e)
  have hsplit : (∑ e : ι × ι, F e) =
      ∑ e ∈ Finset.univ.filter (fun e : ι × ι => e.1 ≠ e.2), F e := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ _
    by_cases h : i = j <;> simp [F, freeLineCoordinate, h]
  rw [hsplit, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  apply Finset.sum_congr rfl
  intro e _
  rcases e with ⟨⟨i, j⟩, h⟩
  simp [F, freeLineCoordinate, h]

private theorem freeLineSubstitution_lieJet (x y u v : ι → ℂ) (U : ℂ) (n : ℕ) :
    freeLineSubstitution x y u v
      (lieJet scaledPhaseVectorField (scaledPotentialObservable U) n) =
    lieJet (affineLineVectorField (freeDistances x y u v)) (affineLineObservable U) n := by
  rw [map_lieJet_of_X _ _ _ (freeLineSubstitution_coord x y u v), freeLineSubstitution_potential]

/-- Keep a real configuration and its physical reciprocal distances,
    and supply complex velocities and a force multiplier. -/
def complexVelocityPhaseValue (t : ℝ) (u v : ι → ℂ) (force : ℂ) :
    ScaledPhaseIndex ι → ℂ
  | none => force
  | some (.inl (k, i)) => (![q.x t i, q.y t i, u i, v i] : Fin 4 → ℂ) k
  | some (.inr (i, j)) => q.phaseValue t (.inr (i, j))

/-- A real Cartesian shape with freely chosen complex velocities and force multiplier. -/
def realShapeVelocityPhaseValue (x y : ι → ℝ) (u v : ι → ℂ) (force : ℂ) :
    ScaledPhaseIndex ι → ℂ
  | none => force
  | some (.inl (k, i)) => (![x i, y i, u i, v i] : Fin 4 → ℂ) k
  | some (.inr (i, j)) => ((newtonDistance x y i j)⁻¹ : ℝ)

private theorem zero_velocity_of_zero_force_at_shape [Nontrivial ι]
    (x₀ y₀ : ι → ℝ) (hDistinct : ∀ i j, i ≠ j → (x₀ i, y₀ i) ≠ (x₀ j, y₀ j))
    (u v : ι → ℂ) (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (U : ℂ) (hU : U ≠ 0)
    (hjet : (∀ n, MvPolynomial.aeval (realShapeVelocityPhaseValue x₀ y₀ u v 0)
        (lieJet scaledPhaseVectorField (scaledPotentialObservable U) n) = 0) ∨
      (Fintype.card ι = 4 ∧ ∀ n < 58, MvPolynomial.aeval (realShapeVelocityPhaseValue x₀ y₀ u v 0)
        (lieJet scaledPhaseVectorField (scaledPotentialObservable U) n) = 0)) :
    (∀ i, u i = 0) ∧ (∀ i, v i = 0) := by
  let x (i : ι) := (x₀ i : ℂ)
  let y (i : ι) := (y₀ i : ℂ)
  let p := freeDistances x y u v
  let w (e : OffDiagonal ι) := (((newtonDistance x₀ y₀ e.val.1 e.val.2)⁻¹ : ℝ) : ℂ)
  have hp (e : OffDiagonal ι) : 0 < (w e).re := by
    rcases e with ⟨⟨i, j⟩, h⟩
    change 0 < (newtonDistance x₀ y₀ i j)⁻¹
    exact inv_pos.mpr (newtonDistance_pos _ _ _ _ (hDistinct i j h))
  have hrec (e : OffDiagonal ι) : (w e) ^ 2 * (p e).eval 0 = 1 := by
    rcases e with ⟨⟨i, j⟩, h⟩
    let d := newtonDistance x₀ y₀ i j
    have hd : (d⁻¹) ^ 2 * squaredDistance (x₀ i, y₀ i) (x₀ j, y₀ j) = 1 := by
      rw [← newtonDistance_sq]
      change (d⁻¹) ^ 2 * d ^ 2 = 1
      have hdne : d ≠ 0 := (newtonDistance_pos _ _ _ _ (hDistinct i j h)).ne'
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hdne)]
    simp only [p, freeDistances, affineSquaredLength, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero]
    change (((d⁻¹ : ℝ) : ℂ)) ^ 2 * ((x i - x j) ^ 2 + (y i - y j) ^ 2) = 1
    simpa only [x, y, squaredDistance, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_pow] using congrArg (fun r : ℝ => (r : ℂ)) hd
  have hcomp : (MvPolynomial.aeval (affineLineInitial w)).comp (freeLineSubstitution x y u v) =
      MvPolynomial.aeval (realShapeVelocityPhaseValue x₀ y₀ u v 0) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | none => simp [freeLineSubstitution, freeLineCoordinate, realShapeVelocityPhaseValue]
    | some e =>
      rcases e with ⟨k, i⟩ | ⟨i, j⟩
      · fin_cases k <;> simp [freeLineSubstitution, freeLineCoordinate, realShapeVelocityPhaseValue,
          affineLineInitial, x, y]
      · by_cases h : i = j
        · subst j
          simp [freeLineSubstitution, freeLineCoordinate, realShapeVelocityPhaseValue]
        · simp [freeLineSubstitution, freeLineCoordinate, realShapeVelocityPhaseValue,
            affineLineInitial, w, h]
  have hjets (n : ℕ) : MvPolynomial.aeval (affineLineInitial w)
      (lieJet (affineLineVectorField p) (affineLineObservable U) n) =
      MvPolynomial.aeval (realShapeVelocityPhaseValue x₀ y₀ u v 0)
        (lieJet scaledPhaseVectorField (scaledPotentialObservable U) n) := by
    rw [← freeLineSubstitution_lieJet x y u v U n]
    change ((MvPolynomial.aeval (affineLineInitial w)).comp (freeLineSubstitution x y u v))
      (lieJet scaledPhaseVectorField (scaledPotentialObservable U) n) = _
    rw [hcomp]
  have hd (edge : OffDiagonal ι) : (p edge).natDegree = 0 := by
    rcases hjet with hAll | ⟨hFour, hBounded⟩
    · exact affineLine_radicands_constant_of_zero_lieJets p w U hU hp hrec
        (fun n => (hjets n).trans (hAll n)) edge
    · let e : ι ≃ Fin 4 := Fintype.equivFinOfCardEq hFour
      let Pairs := {a : Fin 4 × Fin 4 // a.1 < a.2}
      have hPairs : Fintype.card Pairs ≤ 6 := by decide
      let select (a : Pairs) : OffDiagonal ι :=
        ⟨(e.symm a.val.1, e.symm a.val.2), fun h => (ne_of_lt a.property) (e.symm.injective h)⟩
      have hSelect (a b : ι) (h : e a < e b) :
          select ⟨(e a, e b), h⟩ = ⟨(a, b), fun hEq => (ne_of_lt h) (congrArg e hEq)⟩ := by
        apply Subtype.ext
        simp [select]
      have hCover (f : OffDiagonal ι) : ∃ j, p f = p (select j) ∧ w f = w (select j) := by
        rcases f with ⟨⟨a, b⟩, hab⟩
        rcases lt_or_gt_of_ne (fun h => hab (e.injective h)) with h | h
        · refine ⟨⟨(e a, e b), h⟩, ?_⟩
          rw [hSelect a b h]
          exact ⟨rfl, rfl⟩
        · refine ⟨⟨(e b, e a), h⟩, ?_⟩
          rw [hSelect b a h]
          constructor
          · simp only [p, freeDistances, affineSquaredLength, map_sub]
            ring
          · simp only [w, newtonDistance_comm x₀ y₀ a b]
      have hDegree (j : Pairs) : (p (select j)).natDegree ≤ 2 :=
        affineSquaredLength_natDegree_le _ _ _ _
      exact affineLine_radicands_constant_of_zero_bounded_lieJets p w U hU hp hrec
        select hPairs hCover hDegree (fun n hn => (hjets n).trans (hBounded n hn)) edge
  have hpair (i j : ι) : u i = u j ∧ v i = v j := by
    by_cases hij : i = j
    · subst j
      exact ⟨rfl, rfl⟩
    have he : ((x₀ i - x₀ j) ^ 2 + (y₀ i - y₀ j) ^ 2 : ℝ) ≠ 0 := by
      have hD := (newtonDistance_pos _ _ _ _ (hDistinct i j hij)).ne'
      change squaredDistance (x₀ i, y₀ i) (x₀ j, y₀ j) ≠ 0
      rw [← newtonDistance_sq]
      exact pow_ne_zero 2 hD
    have hshape := hd ⟨(i, j), hij⟩
    change (affineSquaredLength (x i - x j) (y i - y j) (u i - u j) (v i - v j)).natDegree = 0
      at hshape
    have H := relative_velocity_eq_zero_of_constant_affine_squared_length
      (x₀ i - x₀ j) (y₀ i - y₀ j) (u i - u j) (v i - v j) he
      (by simpa only [Complex.ofReal_sub, x, y] using hshape)
    exact ⟨sub_eq_zero.mp H.1, sub_eq_zero.mp H.2⟩
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hzero (a : ι → ℂ) (ha : ∑ i, a i = 0) (he : ∀ i j, a i = a j) (i : ι) : a i = 0 := by
    have h := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => he j i)
    rw [ha, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hcard
  exact ⟨hzero u hu (fun i j => (hpair i j).1), hzero v hv (fun i j => (hpair i j).2)⟩

/-- At any real four-body collision-free shape, the order-57 potential
tests at zero force exclude every nonzero centered complex velocity. -/
theorem zero_velocity_of_zero_force_real_shape_through_57 [Nontrivial ι]
    (hFour : Fintype.card ι = 4)
    (x y : ι → ℝ) (hDistinct : ∀ i j, i ≠ j → (x i, y i) ≠ (x j, y j))
    (u v : ι → ℂ) (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (U : ℂ) (hU : U ≠ 0)
    (hjet : ∀ n < 58, MvPolynomial.aeval (realShapeVelocityPhaseValue x y u v 0)
      (lieJet scaledPhaseVectorField (scaledPotentialObservable U) n) = 0) :
    (∀ i, u i = 0) ∧ (∀ i, v i = 0) :=
  zero_velocity_of_zero_force_at_shape x y hDistinct u v hu hv U hU (Or.inr ⟨hFour, hjet⟩)

private theorem zero_velocity_of_zero_force_potential_jets [Nontrivial ι]
    {t : ℝ} (ht : t ∈ times) (u v : ι → ℂ)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (hjet : (∀ n, MvPolynomial.aeval (q.complexVelocityPhaseValue t u v 0)
        (lieJet scaledPhaseVectorField (scaledPotentialObservable ((2 * q.potential t : ℝ) : ℂ)) n) = 0) ∨
      (Fintype.card ι = 4 ∧ ∀ n < 58, MvPolynomial.aeval (q.complexVelocityPhaseValue t u v 0)
        (lieJet scaledPhaseVectorField (scaledPotentialObservable ((2 * q.potential t : ℝ) : ℂ))
          n) = 0)) : (∀ i, u i = 0) ∧ (∀ i, v i = 0) :=
  zero_velocity_of_zero_force_at_shape (q.x t) (q.y t) (q.distinct t ht) u v hu hv _
    (Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) (q.potential_positive ht)).ne') hjet

/-- At a real collision-free shape, centered complex velocities with
    zero force multiplier and vanishing potential jets must all vanish. -/
theorem zero_velocity_of_zero_force_potential_lieJets [Nontrivial ι]
    {t : ℝ} (ht : t ∈ times) (u v : ι → ℂ)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (hjet : ∀ n, MvPolynomial.aeval (q.complexVelocityPhaseValue t u v 0)
      (lieJet scaledPhaseVectorField (scaledPotentialObservable ((2 * q.potential t : ℝ) : ℂ)) n)
      = 0) : (∀ i, u i = 0) ∧ (∀ i, v i = 0) :=
  q.zero_velocity_of_zero_force_potential_jets ht u v hu hv (Or.inl hjet)

/-- The four-body zero-force tests require potential derivatives only
    through order 57, corresponding to inertia order 59. -/
theorem zero_velocity_of_zero_force_potential_jets_through_57 [Nontrivial ι]
    (hFour : Fintype.card ι = 4) {t : ℝ} (ht : t ∈ times) (u v : ι → ℂ)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (hjet : ∀ n < 58, MvPolynomial.aeval (q.complexVelocityPhaseValue t u v 0)
      (lieJet scaledPhaseVectorField (scaledPotentialObservable ((2 * q.potential t : ℝ) : ℂ)) n)
      = 0) : (∀ i, u i = 0) ∧ (∀ i, v i = 0) :=
  q.zero_velocity_of_zero_force_potential_jets ht u v hu hv (Or.inr ⟨hFour, hjet⟩)

end FreeLine

end
end SaariVerification.NewtonianTrajectory
