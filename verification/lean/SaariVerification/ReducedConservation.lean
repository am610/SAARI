import SaariVerification.ReducedPhaseAlgebra

/-!
The conserved inertia, signed angular momentum, and doubled kinetic
energy are identities in the reduced phase function field. The first
two coordinates obey the kinematics of the moving reference frame.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 150000

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

private theorem rotate_twiceKinetic (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (t : ℝ) :
    (q.rotate c s h).twiceKinetic t = q.twiceKinetic t := by
  unfold twiceKinetic speedSquared
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [rotate]
  linear_combination ((q.vx t a) ^ 2 + (q.vy t a) ^ 2) * h

private theorem rotate_angular (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (t : ℝ) :
    (q.rotate c s h).angular t = q.angular t := by
  unfold angular angularMomentum
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [rotate]
  linear_combination (q.x t a * q.vy t a - q.y t a * q.vx t a) * h

variable {i j : ι}

def reducedPhasePolynomialValue (p : PhasePolynomial (PhaseIndex ι)) :
    q.ReducedPhaseFunctionField i j :=
  algebraMap (q.ReducedPhaseCoordinateRing i j) (q.ReducedPhaseFunctionField i j)
    (Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j) p)

def reducedFieldCoordinate (e : PhaseIndex ι) : q.ReducedPhaseFunctionField i j :=
  q.reducedPhasePolynomialValue (i := i) (j := j) (MvPolynomial.X e)

def reducedFieldAngularRate : q.ReducedPhaseFunctionField i j :=
  (q.reducedFieldCoordinate (i := i) (j := j) (.inl (3, i)) -
    q.reducedFieldCoordinate (i := i) (j := j) (.inl (3, j))) *
      q.reducedFieldCoordinate (i := i) (j := j) (.inr (i, j))

@[simp] theorem reducedPhasePolynomialValue_zero :
    q.reducedPhasePolynomialValue (i := i) (j := j) 0 = 0 := by
  simp [reducedPhasePolynomialValue]

private def reduceAlgHom : PhasePolynomial (PhaseIndex ι) →ₐ[ℂ] q.ReducedPhaseFunctionField i j :=
  (IsScalarTower.toAlgHom ℂ (q.ReducedPhaseCoordinateRing i j) (q.ReducedPhaseFunctionField i j)).comp
    (Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j))

private theorem reduceAlgHom_eq_of_eval (p r : PhasePolynomial (PhaseIndex ι))
    (h : ∀ t ∈ times, MvPolynomial.aeval (q.reducedPhaseValue i j t) p =
      MvPolynomial.aeval (q.reducedPhaseValue i j t) r) :
    q.reduceAlgHom (i := i) (j := j) p = q.reduceAlgHom (i := i) (j := j) r := by
  apply congrArg (algebraMap (q.ReducedPhaseCoordinateRing i j) (q.ReducedPhaseFunctionField i j))
  apply Ideal.Quotient.eq.mpr
  apply mem_polynomialFlowIdeal.mpr
  intro t ht
  rw [map_sub, h t ht, sub_self]

/-- Centering in the physical coordinates persists in the moving-frame
    position coordinates of the reduced phase field. -/
theorem reducedField_centered (hij : i ≠ j) (hcenter : q.IsCentered) :
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    (∑ a, v (.inl (0, a))) = 0 ∧ (∑ a, v (.inl (1, a))) = 0 := by
  let X (d : Fin 4) (a : ι) := (MvPolynomial.X (.inl (d, a)) : PhasePolynomial (PhaseIndex ι))
  let g := q.reduceAlgHom (i := i) (j := j)
  have hx : g (∑ a, X 0 a) = g 0 := by
    apply q.reduceAlgHom_eq_of_eval
    intro t ht
    rw [q.reducedPhaseValue_eq_rotatedAt ht hij]
    simp only [X, map_sum, MvPolynomial.aeval_X, map_zero]
    change (∑ a, ((q.rotatedAt ht hij).x t a : ℂ)) = 0
    exact_mod_cast (q.rotatedAt_centered ht hij hcenter t ht).1
  have hy : g (∑ a, X 1 a) = g 0 := by
    apply q.reduceAlgHom_eq_of_eval
    intro t ht
    rw [q.reducedPhaseValue_eq_rotatedAt ht hij]
    simp only [X, map_sum, MvPolynomial.aeval_X, map_zero]
    change (∑ a, ((q.rotatedAt ht hij).y t a : ℂ)) = 0
    exact_mod_cast (q.rotatedAt_centered ht hij hcenter t ht).2
  exact ⟨by simpa only [X, map_sum, map_zero] using hx, by simpa only [X, map_sum, map_zero] using hy⟩

set_option maxHeartbeats 1400000 in
/-- The physical conserved quantities in the moving reference-edge frame
    hold identically in its reduced phase function field. -/
theorem reducedField_invariants (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) :
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let m := algebraMap ℂ (q.ReducedPhaseFunctionField i j)
    (∑ a, ((v (.inl (0, a))) ^ 2 + (v (.inl (1, a))) ^ 2)) = m (q.moment t₀) ∧
    (∑ a, (v (.inl (0, a)) * v (.inl (3, a)) - v (.inl (1, a)) * v (.inl (2, a)))) =
      m (q.angular t₀) ∧
    (∑ a, ((v (.inl (2, a))) ^ 2 + (v (.inl (3, a))) ^ 2)) = m (q.potential t₀) := by
  let X := fun (k : Fin 4) a => (MvPolynomial.X (.inl (k, a)) : PhasePolynomial (PhaseIndex ι))
  let I := ∑ a, ((X 0 a) ^ 2 + (X 1 a) ^ 2)
  let L := ∑ a, (X 0 a * X 3 a - X 1 a * X 2 a)
  let U := ∑ a, ((X 2 a) ^ 2 + (X 3 a) ^ 2)
  let g := q.reduceAlgHom (i := i) (j := j)
  have hI' : g I = g (MvPolynomial.C (q.moment t₀ : ℂ)) := by
    apply q.reduceAlgHom_eq_of_eval
    intro t ht
    rw [q.reducedPhaseValue_eq_rotatedAt ht hij]
    have he := (q.rotatedAt_moment ht hij t).trans (hI t ht)
    simp only [I, X, map_sum, map_add, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    let r := q.rotatedAt ht hij
    change (∑ a, (((r.x t a : ℂ) ^ 2 + (r.y t a : ℂ) ^ 2))) = (q.moment t₀ : ℂ)
    exact_mod_cast he
  have hL' : g L = g (MvPolynomial.C (q.angular t₀ : ℂ)) := by
    apply q.reduceAlgHom_eq_of_eval
    intro t ht
    rw [q.reducedPhaseValue_eq_rotatedAt ht hij]
    have he := (q.rotate_angular _ _ (q.frameAt_unit ht hij) t).trans (q.conserved ho hc ht₀ ht).2
    simp only [L, X, map_sum, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    let r := q.rotatedAt ht hij
    change (∑ a, ((r.x t a : ℂ) * (r.vy t a : ℂ) - (r.y t a : ℂ) * (r.vx t a : ℂ))) =
      (q.angular t₀ : ℂ)
    exact_mod_cast he
  have hU' : g U = g (MvPolynomial.C (q.potential t₀ : ℂ)) := by
    apply q.reduceAlgHom_eq_of_eval
    intro t ht
    rw [q.reducedPhaseValue_eq_rotatedAt ht hij]
    have he := (q.rotate_twiceKinetic _ _ (q.frameAt_unit ht hij) t).trans
      ((q.potential_of_constant_inertia ho hc ht₀ ht hI).2.trans
        (q.virial_of_constant_inertia ho ht₀ hI))
    simp only [U, X, map_sum, map_add, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    let r := q.rotatedAt ht hij
    change (∑ a, (((r.vx t a : ℂ) ^ 2 + (r.vy t a : ℂ) ^ 2))) = (q.potential t₀ : ℂ)
    exact_mod_cast he
  have hC (a : ℂ) : g (MvPolynomial.C a) = algebraMap ℂ (q.ReducedPhaseFunctionField i j) a :=
    g.commutes a
  exact ⟨by simpa only [I, X, map_sum, map_add, map_pow, hC] using hI',
    by simpa only [L, X, map_sum, map_sub, map_mul, hC] using hL',
    by simpa only [U, X, map_sum, map_add, map_pow, hC] using hU'⟩

set_option maxHeartbeats 1100000 in
/-- The reduced position derivative equals the inertial velocity in the
    moving frame plus the frame-rotation correction. -/
theorem reducedField_kinematics (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times)
    (hN : times.Nonempty) (a : ι) :
    let D := q.reducedPhaseFieldDerivation ho hc hN hij
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let ω := q.reducedFieldAngularRate (i := i) (j := j)
    D (v (.inl (0, a))) = v (.inl (2, a)) + ω * v (.inl (1, a)) ∧
    D (v (.inl (1, a))) = v (.inl (3, a)) - ω * v (.inl (0, a)) := by
  let J := Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j)
  let m := algebraMap (q.ReducedPhaseCoordinateRing i j) (q.ReducedPhaseFunctionField i j)
  let X := fun (k : Fin 4) a => (MvPolynomial.X (.inl (k, a)) : PhasePolynomial (PhaseIndex ι))
  let w := (X 3 i - X 3 j) * MvPolynomial.X (.inr (i, j))
  let D := q.reducedPhaseFieldDerivation ho hc hN hij
  have hD (e : PhaseIndex ι) :
      q.reducedPhaseFieldDerivation ho hc hN hij (m (J (MvPolynomial.X e))) =
        m (J (reducedPhaseVectorField i j e)) := by
    rw [q.reducedPhaseFieldDerivation_algebraMap, q.reducedPhaseDerivation_apply_mk, lieDerivative_X]
  constructor
  · have h := hD (.inl (0, a))
    change D (m (J (X 0 a))) = m (J (X 2 a + w * X 1 a)) at h
    change D (m (J (X 0 a))) = m (J (X 2 a)) + (m (J (X 3 i)) - m (J (X 3 j))) *
      m (J (MvPolynomial.X (.inr (i, j)))) * m (J (X 1 a))
    simpa only [w, map_add, map_sub, map_mul] using h
  · have h := hD (.inl (1, a))
    change D (m (J (X 1 a))) = m (J (X 3 a + w * (-X 0 a))) at h
    change D (m (J (X 1 a))) = m (J (X 3 a)) - (m (J (X 3 i)) - m (J (X 3 j))) *
      m (J (MvPolynomial.X (.inr (i, j)))) * m (J (X 0 a))
    simpa only [w, map_add, map_sub, map_mul, map_neg, mul_neg, sub_eq_add_neg] using h

end
end SaariVerification.NewtonianTrajectory
