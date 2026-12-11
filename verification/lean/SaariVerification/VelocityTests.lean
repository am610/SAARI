import Mathlib.RingTheory.Nullstellensatz
import SaariVerification.HomogeneousSubstitution
import SaariVerification.MacaulaySpan
import SaariVerification.ScaledNewtonianFlow

/-!
At each real collision-free shape, the homogeneous velocity equations
and the zero-kinetic equation have only the origin as a common complex
zero. The Nullstellensatz gives a power of each velocity coordinate in
the ideal they generate.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators Topology
open Filter

noncomputable section

variable {ι : Type*} [Fintype ι]

abbrev VelocityIndex (ι : Type*) := Fin 2 × ι

/-- Bilinear kinetic norm with coefficients in an arbitrary ring. -/
def kineticFormOver (R : Type*) [CommRing R] : MvPolynomial (VelocityIndex ι) R :=
  ∑ i : ι, ((MvPolynomial.X (0, i)) ^ 2 + (MvPolynomial.X (1, i)) ^ 2)

/-- Bilinear kinetic norm of the complex planar velocity. -/
abbrev kineticForm : PhasePolynomial (VelocityIndex ι) := kineticFormOver ℂ

/-- The linear equation for one component of centered velocity with
    coefficients in an arbitrary ring. -/
def velocityCenterFormOver (R : Type*) [CommRing R] (k : Fin 2) :
    MvPolynomial (VelocityIndex ι) R :=
  ∑ i : ι, MvPolynomial.X (k, i)

/-- One of the two linear equations for centered velocities. -/
abbrev velocityCenterForm (k : Fin 2) : PhasePolynomial (VelocityIndex ι) :=
  velocityCenterFormOver ℂ k

variable {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- At a fixed shape, substitute the kinetic norm divided by the
    physical potential for the force multiplier. -/
def velocityTestSubstitution (t : ℝ) :
    PhasePolynomial (ScaledPhaseIndex ι) →ₐ[ℂ] PhasePolynomial (VelocityIndex ι) :=
  MvPolynomial.aeval (fun e => match e with
    | none => MvPolynomial.C ((q.potential t : ℂ)⁻¹) * kineticForm
    | some (.inl (k, i)) =>
      (![MvPolynomial.C (q.x t i : ℂ), MvPolynomial.C (q.y t i : ℂ),
        MvPolynomial.X (0, i), MvPolynomial.X (1, i)] : Fin 4 → PhasePolynomial (VelocityIndex ι)) k
    | some (.inr (i, j)) => MvPolynomial.C (q.phaseValue t (.inr (i, j))))

/-- The order-`n` velocity test at a fixed real shape. -/
def potentialVelocityTest (t : ℝ) (n : ℕ) : PhasePolynomial (VelocityIndex ι) :=
  q.velocityTestSubstitution t
    (lieJet scaledPhaseVectorField (scaledPotentialObservable ((2 * q.potential t : ℝ) : ℂ)) n)

private theorem scale_kineticForm (c : ℂ) :
    scalePolynomial c (kineticForm (ι := ι)) =
      MvPolynomial.C (c ^ 2) * kineticForm := by
  simp only [kineticForm, kineticFormOver, map_sum, map_add, map_pow, scalePolynomial,
    MvPolynomial.aeval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem scale_velocityTestSubstitution (c : ℂ) (t : ℝ) :
    (scalePolynomial c).comp (q.velocityTestSubstitution t) =
      (q.velocityTestSubstitution t).comp (scalePhaseVariables c) := by
  apply MvPolynomial.algHom_ext
  intro e
  cases e with
  | none =>
    simp only [AlgHom.comp_apply, velocityTestSubstitution, scalePhaseVariables,
      scalingWeight, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C]
    rw [scale_kineticForm]
    have hC : scalePolynomial c (MvPolynomial.C ((q.potential t : ℂ)⁻¹) :
        PhasePolynomial (VelocityIndex ι)) = MvPolynomial.C ((q.potential t : ℂ)⁻¹) := by
      simp [scalePolynomial]
    rw [hC, MvPolynomial.algebraMap_eq]
    ring
  | some e =>
    rcases e with ⟨k, i⟩ | ⟨i, j⟩
    · fin_cases k <;>
        simp [velocityTestSubstitution, scalePhaseVariables, scalingWeight,
          scalePolynomial]
    · simp [velocityTestSubstitution, scalePhaseVariables, scalingWeight, scalePolynomial]

/-- In a fixed shape the order-`n` potential velocity test is homogeneous
    of degree `n` in the complex velocity variables. -/
theorem potentialVelocityTest_isHomogeneous (t : ℝ) (n : ℕ) :
    (q.potentialVelocityTest t n).IsHomogeneous n := by
  apply isHomogeneous_of_scalePolynomial_two
  have h := DFunLike.congr_fun (q.scale_velocityTestSubstitution 2 t)
    (lieJet scaledPhaseVectorField (scaledPotentialObservable ((2 * q.potential t : ℝ) : ℂ)) n)
  simp only [AlgHom.comp_apply, scale_potential_lieJet, map_mul, MvPolynomial.aeval_C,
    velocityTestSubstitution] at h
  exact h

private theorem eval_velocityTestSubstitution (t : ℝ) (w : VelocityIndex ι → ℂ) :
    (MvPolynomial.aeval w).comp (q.velocityTestSubstitution t) =
      MvPolynomial.aeval (q.complexVelocityPhaseValue t
        (fun i => w (0, i)) (fun i => w (1, i))
        ((q.potential t : ℂ)⁻¹ * MvPolynomial.aeval w kineticForm)) := by
  apply MvPolynomial.algHom_ext
  intro j
  cases j with
  | none => simp [velocityTestSubstitution, complexVelocityPhaseValue]
  | some e =>
    rcases e with ⟨k, i⟩ | ⟨i, j⟩
    · fin_cases k <;> simp [velocityTestSubstitution, complexVelocityPhaseValue]
    · simp [velocityTestSubstitution, complexVelocityPhaseValue]

private theorem velocity_tests_zero_with_cutoff [DecidableEq ι] [Nontrivial ι]
    {t : ℝ} (ht : t ∈ times) (w : VelocityIndex ι → ℂ)
    (hcenter : ∀ k, MvPolynomial.aeval w (velocityCenterForm k) = 0)
    (hkinetic : MvPolynomial.aeval w kineticForm = 0)
    (hpot : (∀ n, MvPolynomial.aeval w (q.potentialVelocityTest t n) = 0) ∨
      (Fintype.card ι = 4 ∧ ∀ n < 58, MvPolynomial.aeval w (q.potentialVelocityTest t n) = 0)) :
    w = 0 := by
  have hJet (n : ℕ) (hn : MvPolynomial.aeval w (q.potentialVelocityTest t n) = 0) :
      MvPolynomial.aeval (q.complexVelocityPhaseValue t
      (fun i => w (0, i)) (fun i => w (1, i)) 0)
      (lieJet scaledPhaseVectorField (scaledPotentialObservable ((2 * q.potential t : ℝ) : ℂ)) n)
      = 0 := by
    change ((MvPolynomial.aeval w).comp (q.velocityTestSubstitution t))
      (lieJet scaledPhaseVectorField (scaledPotentialObservable
        ((2 * q.potential t : ℝ) : ℂ)) n) = 0 at hn
    simpa only [q.eval_velocityTestSubstitution, hkinetic, mul_zero] using hn
  have hsum (k : Fin 2) : ∑ i, w (k, i) = 0 := by
    simpa only [velocityCenterForm, velocityCenterFormOver, map_sum, MvPolynomial.aeval_X] using hcenter k
  have hvel : (∀ i, w (0, i) = 0) ∧ (∀ i, w (1, i) = 0) := by
    rcases hpot with hAll | ⟨hFour, hBounded⟩
    · exact q.zero_velocity_of_zero_force_potential_lieJets ht
        (fun i => w (0, i)) (fun i => w (1, i)) (hsum 0) (hsum 1) (fun n => hJet n (hAll n))
    · exact q.zero_velocity_of_zero_force_potential_jets_through_57 hFour ht
        (fun i => w (0, i)) (fun i => w (1, i)) (hsum 0) (hsum 1)
        (fun n hn => hJet n (hBounded n hn))
  funext e
  obtain ⟨k, i⟩ := e
  fin_cases k
  · exact hvel.1 i
  · exact hvel.2 i

/-- The two centered-velocity equations and all potential Lie tests
    exclude every nonzero velocity of zero bilinear kinetic norm. -/
theorem velocity_tests_zero_of_kinetic_zero [DecidableEq ι] [Nontrivial ι]
    {t : ℝ} (ht : t ∈ times) (w : VelocityIndex ι → ℂ)
    (hcenter : ∀ k, MvPolynomial.aeval w (velocityCenterForm k) = 0)
    (hkinetic : MvPolynomial.aeval w kineticForm = 0)
    (hpot : ∀ n, MvPolynomial.aeval w (q.potentialVelocityTest t n) = 0) : w = 0 :=
  q.velocity_tests_zero_with_cutoff ht w hcenter hkinetic (Or.inl hpot)

/-- Through order 57 of the potential, the four-body tests exclude every
    nonzero centered complex velocity of zero bilinear kinetic norm. -/
theorem velocity_tests_zero_of_kinetic_zero_through_57 [DecidableEq ι] [Nontrivial ι]
    (hFour : Fintype.card ι = 4) {t : ℝ} (ht : t ∈ times) (w : VelocityIndex ι → ℂ)
    (hcenter : ∀ k, MvPolynomial.aeval w (velocityCenterForm k) = 0)
    (hkinetic : MvPolynomial.aeval w kineticForm = 0)
    (hpot : ∀ n < 58, MvPolynomial.aeval w (q.potentialVelocityTest t n) = 0) : w = 0 :=
  q.velocity_tests_zero_with_cutoff ht w hcenter hkinetic (Or.inr ⟨hFour, hpot⟩)

/-- The ideal of centered velocity, zero kinetic norm, and potential
    jet constraints at a fixed shape. -/
def nullVelocityIdeal (t : ℝ) : Ideal (PhasePolynomial (VelocityIndex ι)) :=
  Ideal.span ({kineticForm} ∪ Set.range velocityCenterForm ∪ Set.range (q.potentialVelocityTest t))

/-- Some positive power of every velocity coordinate belongs to the
    ideal of the homogeneous zero-kinetic equations. -/
theorem velocity_coordinate_power_mem_nullIdeal [DecidableEq ι] [Nontrivial ι]
    {t : ℝ} (ht : t ∈ times) (e : VelocityIndex ι) :
    ∃ n > 0, MvPolynomial.X e ^ n ∈ q.nullVelocityIdeal t := by
  have hx : MvPolynomial.X e ∈ (q.nullVelocityIdeal t).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro w hw
    have he : w = 0 := q.velocity_tests_zero_of_kinetic_zero ht w
      (fun k => hw _ (Ideal.subset_span (Or.inl (Or.inr (Set.mem_range_self k)))))
      (hw _ (Ideal.subset_span (Or.inl (Or.inl (Set.mem_singleton _)))))
      (fun n => hw _ (Ideal.subset_span (Or.inr (Set.mem_range_self n))))
    rw [MvPolynomial.eval_X, he, Pi.zero_apply]
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  rw [pow_succ, mul_comm]
  exact (q.nullVelocityIdeal t).mul_mem_left _ hn

/-- The kinetic polynomial, the two center equations, and potential
    jets from order zero to order `N`. -/
abbrev VelocityTestIndex (N : ℕ) := Option (Fin 2 ⊕ Fin (N + 1))

def velocityTestDegree {N : ℕ} : VelocityTestIndex N → ℕ
  | none => 2
  | some (.inl _) => 1
  | some (.inr n) => n.val

def finiteVelocityTest (t : ℝ) {N : ℕ} : VelocityTestIndex N → PhasePolynomial (VelocityIndex ι)
  | none => kineticForm
  | some (.inl k) => velocityCenterForm k
  | some (.inr n) => q.potentialVelocityTest t n.val

theorem finiteVelocityTest_isHomogeneous (t : ℝ) {N : ℕ} (j : VelocityTestIndex N) :
    (q.finiteVelocityTest t j).IsHomogeneous (velocityTestDegree j) := by
  cases j with
  | none =>
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    exact (MvPolynomial.isHomogeneous_X_pow (0, i) 2).add
      (MvPolynomial.isHomogeneous_X_pow (1, i) 2)
  | some j =>
    rcases j with k | n
    · apply MvPolynomial.IsHomogeneous.sum
      intro i _
      exact MvPolynomial.isHomogeneous_X ℂ (k, i)
    · exact q.potentialVelocityTest_isHomogeneous t n.val

/-- At a real shape, some finite jet system includes every monomial in
    some positive degree in its homogeneous ideal. -/
theorem exists_finite_velocity_test_degree [DecidableEq ι] [Nontrivial ι]
    {t : ℝ} (ht : t ∈ times) :
    ∃ (N D : ℕ), 0 < D ∧ ∀ m : VelocityIndex ι →₀ ℕ, m.degree = D →
      MvPolynomial.monomial m (1 : ℂ) ∈
        Ideal.span (Set.range (q.finiteVelocityTest t (N := N))) := by
  let J (N : ℕ) := Ideal.span (Set.range (q.finiteVelocityTest t (N := N)))
  have hmono : Monotone J := by
    intro m n hmn
    apply Ideal.span_mono
    rintro _ ⟨e, rfl⟩
    rcases e with _ | e
    · exact ⟨none, rfl⟩
    · rcases e with i | k
      · exact ⟨some (.inl i), rfl⟩
      · exact ⟨some (.inr ⟨k.val, k.isLt.trans_le (Nat.succ_le_succ hmn)⟩), rfl⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) ⟨J, hmono⟩
  have hle : q.nullVelocityIdeal t ≤ J N := by
    apply Ideal.span_le.mpr
    intro p hp
    rcases hp with (h | h) | h
    · obtain rfl := h
      exact Ideal.subset_span (Set.mem_range_self none)
    · obtain ⟨k, rfl⟩ := h
      exact Ideal.subset_span ⟨(some (.inl k) : VelocityTestIndex N), rfl⟩
    · obtain ⟨k, rfl⟩ := h
      have hm : q.potentialVelocityTest t k ∈ J (max N k) :=
        Ideal.subset_span ⟨(some (.inr ⟨k, Nat.lt_succ_of_le (le_max_right N k)⟩) :
          VelocityTestIndex (max N k)), rfl⟩
      have he : J N = J (max N k) := hN (max N k) (le_max_left N k)
      rwa [← he] at hm
  obtain ⟨D, hD, h⟩ := exists_degree_monomials_mem_ideal (J N) (fun i => by
    obtain ⟨n, _, hn⟩ := q.velocity_coordinate_power_mem_nullIdeal ht i
    exact ⟨n, hle hn⟩)
  exact ⟨N, D, hD, fun m hm => h m hm.ge⟩

/-- For four bodies, the homogeneous ideal through inertia order 59
    contains all velocity monomials of some positive degree. -/
theorem exists_velocity_test_degree_through_57 [DecidableEq ι] [Nontrivial ι]
    (hFour : Fintype.card ι = 4) {t : ℝ} (ht : t ∈ times) :
    ∃ D : ℕ, 0 < D ∧ ∀ m : VelocityIndex ι →₀ ℕ, m.degree = D →
      MvPolynomial.monomial m (1 : ℂ) ∈
        Ideal.span (Set.range (q.finiteVelocityTest t (N := 57))) := by
  let J := Ideal.span (Set.range (q.finiteVelocityTest t (N := 57)))
  have hPow (i : VelocityIndex ι) : ∃ n : ℕ, MvPolynomial.X i ^ n ∈ J := by
    apply Ideal.mem_radical_iff.mp
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro w hw
    have hAt (j : VelocityTestIndex 57) :
        MvPolynomial.aeval w (q.finiteVelocityTest t j) = 0 :=
      hw _ (Ideal.subset_span (Set.mem_range_self j))
    have he : w = 0 := q.velocity_tests_zero_of_kinetic_zero_through_57 hFour ht w
      (fun k => hAt (some (.inl k))) (hAt none) (fun n hn => hAt (some (.inr ⟨n, hn⟩)))
    rw [MvPolynomial.eval_X, he, Pi.zero_apply]
  obtain ⟨D, hD, h⟩ := exists_degree_monomials_mem_ideal J hPow
  exact ⟨D, hD, fun m hm => h m hm.ge⟩

/-- The physical velocity expressed as a point of the complex velocity
    space. -/
def actualVelocityPoint (t : ℝ) : VelocityIndex ι → ℂ :=
  fun e => ((![q.vx t e.2, q.vy t e.2] : Fin 2 → ℝ) e.1 : ℂ)

private theorem centered_velocity_sums (ho : IsOpen times) (hc : q.IsCentered)
    {t : ℝ} (ht : t ∈ times) :
    (∑ i, q.vx t i) = 0 ∧ (∑ i, q.vy t i) = 0 := by
  have hX : HasDerivAt (fun τ => ∑ i, q.x τ i) 0 t := by
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds ht] with τ hτ
    exact (hc τ hτ).1
  have hY : HasDerivAt (fun τ => ∑ i, q.y τ i) 0 t := by
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds ht] with τ hτ
    exact (hc τ hτ).2
  exact ⟨(HasDerivAt.sum (fun i (_ : i ∈ Finset.univ) => q.dx t ht i)).unique hX,
    (HasDerivAt.sum (fun i (_ : i ∈ Finset.univ) => q.dy t ht i)).unique hY⟩

/-- The actual velocity of a centered constant-inertia trajectory
    satisfies all the homogeneous tests at its physical kinetic level. -/
theorem eval_finiteVelocityTest_actual [Nontrivial ι] (ho : IsOpen times)
    (hc : IsPreconnected times) (hcenter : q.IsCentered) {t : ℝ} (ht : t ∈ times)
    (hI : ∀ τ ∈ times, q.moment τ = q.moment t)
    {N : ℕ} (j : VelocityTestIndex N) :
    MvPolynomial.aeval (q.actualVelocityPoint t) (q.finiteVelocityTest t j) =
      if j = none then (q.potential t : ℂ) else 0 := by
  classical
  have hK : MvPolynomial.aeval (q.actualVelocityPoint t) kineticForm = (q.potential t : ℂ) := by
    simp only [kineticForm, kineticFormOver, map_sum, map_add, map_pow, MvPolynomial.aeval_X,
      actualVelocityPoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    simpa only [twiceKinetic, speedSquared, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_pow]
      using congrArg (fun r : ℝ => (r : ℂ)) (q.virial_of_constant_inertia ho ht hI)
  cases j with
  | none => simpa only [finiteVelocityTest, if_pos rfl] using hK
  | some j =>
    rcases j with k | n
    · have hh := q.centered_velocity_sums ho hcenter ht
      simp only [finiteVelocityTest, velocityCenterForm, velocityCenterFormOver, map_sum,
        MvPolynomial.aeval_X, Option.some_ne_none, if_false]
      fin_cases k
      · simpa only [actualVelocityPoint, Matrix.cons_val_zero, Complex.ofReal_sum,
          Complex.ofReal_zero] using congrArg (fun r : ℝ => (r : ℂ)) hh.1
      · simpa only [actualVelocityPoint, Matrix.cons_val_one, Complex.ofReal_sum,
          Complex.ofReal_zero] using congrArg (fun r : ℝ => (r : ℂ)) hh.2
    · simp only [finiteVelocityTest, Option.some_ne_none, if_false, potentialVelocityTest]
      let f : PhasePolynomial (ScaledPhaseIndex ι) :=
        lieJet scaledPhaseVectorField (scaledPotentialObservable
        ((2 * q.potential t : ℝ) : ℂ)) n.val
      change ((MvPolynomial.aeval (q.actualVelocityPoint t)).comp (q.velocityTestSubstitution t)) f = 0
      rw [q.eval_velocityTestSubstitution, hK, inv_mul_cancel₀
        (Complex.ofReal_ne_zero.mpr (q.potential_positive ht).ne')]
      have he : q.complexVelocityPhaseValue t (fun i => q.actualVelocityPoint t (0, i))
          (fun i => q.actualVelocityPoint t (1, i)) 1 = q.scaledPhaseValue t := by
        funext e
        cases e with
        | none => rfl
        | some e =>
          rcases e with ⟨k, i⟩ | ⟨i, j⟩
          · fin_cases k <;> rfl
          · rfl
      rw [he]
      exact q.scaledPotential_lieJets_zero ho hc ht hI ht n.val

end
end SaariVerification.NewtonianTrajectory
