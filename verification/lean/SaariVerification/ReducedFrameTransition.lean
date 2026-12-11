import SaariVerification.ReducedPhaseAlgebra

/-!
Changing the reference edge is a polynomial operation on the reduced
positions, velocities and reciprocal distances. This permits choosing a
nonvanishing reference at a finite boundary.
-/
namespace SaariVerification.NewtonianTrajectory

open Filter
open scoped Topology

noncomputable section

set_option synthInstance.maxHeartbeats 160000

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

private def frameTransitionCoordinates {R : Type*} [CommRing R]
    (u : PhaseIndex ι → R) (i j : ι) : PhaseIndex ι → R :=
  let c := (u (.inl (0, i)) - u (.inl (0, j))) * u (.inr (i, j))
  let s := (u (.inl (1, i)) - u (.inl (1, j))) * u (.inr (i, j))
  fun
    | .inl (k, a) =>
      (![c * u (.inl (0, a)) + s * u (.inl (1, a)),
        c * u (.inl (1, a)) - s * u (.inl (0, a)),
        c * u (.inl (2, a)) + s * u (.inl (3, a)),
        c * u (.inl (3, a)) - s * u (.inl (2, a))] : Fin 4 → R) k
    | .inr e => u (.inr e)

omit [Fintype ι] in
private theorem map_frameTransitionCoordinates {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : PhaseIndex ι → R) (k l : ι) (e : PhaseIndex ι) :
    f (frameTransitionCoordinates u k l e) = frameTransitionCoordinates (f ∘ u) k l e := by
  rcases e with ⟨a, i⟩ | e
  · fin_cases a <;> simp [frameTransitionCoordinates]
  · rfl

private theorem frameTransition_reducedPhaseValue {t : ℝ} (ht : t ∈ times)
    {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (e : PhaseIndex ι) :
    frameTransitionCoordinates (q.reducedPhaseValue i j t) k l e =
      q.reducedPhaseValue k l t e := by
  let c : ℂ := q.frameCosAt t i j
  let s : ℂ := q.frameSinAt t i j
  let d : ℂ := q.frameCosAt t k l
  let v : ℂ := q.frameSinAt t k l
  let u := (q.rotatedAt ht hij).phaseValue t
  have hNorm : c ^ 2 + s ^ 2 = 1 := by
    simpa only [c, s, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg (fun a : ℝ => (a : ℂ)) (q.frameAt_unit ht hij)
  have hX (a : ι) : u (.inl (0, a)) = c * (q.x t a : ℂ) + s * (q.y t a : ℂ) := by
    simp [u, phaseValue, rotatedAt, rotate, c, s]
  have hY (a : ι) : u (.inl (1, a)) = c * (q.y t a : ℂ) - s * (q.x t a : ℂ) := by
    simp [u, phaseValue, rotatedAt, rotate, c, s]
  have hW : u (.inr (k, l)) = q.phaseValue t (.inr (k, l)) :=
    q.rotatedAt_reciprocal ht hij t (k, l)
  have hC : (u (.inl (0, k)) - u (.inl (0, l))) * u (.inr (k, l)) = c * d + s * v := by
    rw [hX, hX, hW]
    simp only [phaseValue, d, v, frameCosAt, frameSinAt,
      Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have hS : (u (.inl (1, k)) - u (.inl (1, l))) * u (.inr (k, l)) = c * v - s * d := by
    rw [hY, hY, hW]
    simp only [phaseValue, d, v, frameCosAt, frameSinAt,
      Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  rw [q.reducedPhaseValue_eq_rotatedAt ht hij, q.reducedPhaseValue_eq_rotatedAt ht hkl]
  change frameTransitionCoordinates u k l e = (q.rotatedAt ht hkl).phaseValue t e
  rcases e with ⟨a, b⟩ | e
  · fin_cases a <;>
      simp only [frameTransitionCoordinates, hC, hS, Matrix.cons_val_zero', Matrix.cons_val_succ']
    all_goals
      simp only [u, phaseValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_succ, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        rotatedAt, rotate, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, ← show c = (q.frameCosAt t i j : ℂ) from rfl,
        ← show s = (q.frameSinAt t i j : ℂ) from rfl,
        ← show d = (q.frameCosAt t k l : ℂ) from rfl,
        ← show v = (q.frameSinAt t k l : ℂ) from rfl]
    · linear_combination (d * (q.x t b : ℂ) + v * (q.y t b : ℂ)) * hNorm
    · linear_combination (d * (q.y t b : ℂ) - v * (q.x t b : ℂ)) * hNorm
    · linear_combination (d * (q.vx t b : ℂ) + v * (q.vy t b : ℂ)) * hNorm
    · linear_combination (d * (q.vy t b : ℂ) - v * (q.vx t b : ℂ)) * hNorm
  · exact (q.rotatedAt_reciprocal ht hij t e).trans (q.rotatedAt_reciprocal ht hkl t e).symm

/-- Evaluate the reduced phase coordinate ring at an instant of the orbit. -/
def evalReducedPhaseRing (i j : ι) (t : ℝ) (ht : t ∈ times) :
    q.ReducedPhaseCoordinateRing i j →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (q.reducedPhaseIdeal i j) (MvPolynomial.aeval (q.reducedPhaseValue i j t))
    (fun _ hp => mem_polynomialFlowIdeal.mp hp t ht)

theorem evalReducedPhaseRing_mk (i j : ι) (t : ℝ) (ht : t ∈ times)
    (p : PhasePolynomial (PhaseIndex ι)) :
    q.evalReducedPhaseRing i j t ht (Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j) p) =
      MvPolynomial.aeval (q.reducedPhaseValue i j t) p := rfl

theorem reducedPhaseRing_eq_of_eval {i j : ι} (a b : q.ReducedPhaseCoordinateRing i j)
    (h : ∀ t (ht : t ∈ times), q.evalReducedPhaseRing i j t ht a = q.evalReducedPhaseRing i j t ht b) :
    a = b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (q.reducedPhaseIdeal i j) a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (q.reducedPhaseIdeal i j) b
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply mem_polynomialFlowIdeal.mpr
  intro t ht
  rw [map_sub, sub_eq_zero, ← q.evalReducedPhaseRing_mk _ _ _ ht, ← q.evalReducedPhaseRing_mk _ _ _ ht]
  exact h t ht

private def reframePolynomial (i j k l : ι) :
    PhasePolynomial (PhaseIndex ι) →ₐ[ℂ] q.ReducedPhaseCoordinateRing i j :=
  MvPolynomial.aeval (frameTransitionCoordinates
    (fun e => Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j) (MvPolynomial.X e)) k l)

private theorem eval_reframePolynomial {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    {t : ℝ} (ht : t ∈ times) :
    (q.evalReducedPhaseRing i j t ht).comp (q.reframePolynomial i j k l) =
      MvPolynomial.aeval (q.reducedPhaseValue k l t) := by
  apply MvPolynomial.algHom_ext
  intro e
  simp only [AlgHom.comp_apply, reframePolynomial, MvPolynomial.aeval_X]
  change (q.evalReducedPhaseRing i j t ht).toRingHom (frameTransitionCoordinates
    (fun a => Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j) (MvPolynomial.X a)) k l e) = _
  rw [map_frameTransitionCoordinates (q.evalReducedPhaseRing i j t ht).toRingHom]
  have hCoordinates : (q.evalReducedPhaseRing i j t ht).toRingHom ∘
      (fun a => Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j) (MvPolynomial.X a)) =
        q.reducedPhaseValue i j t := by
    funext a
    exact MvPolynomial.aeval_X _ _
  rw [hCoordinates]
  exact q.frameTransition_reducedPhaseValue ht hij hkl e

/-- Read the phase coordinates of a new reference edge in the ring of
    the old reference edge. -/
def reducedPhaseChangeFrame {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) :
    q.ReducedPhaseCoordinateRing k l →ₐ[ℂ] q.ReducedPhaseCoordinateRing i j :=
  Ideal.Quotient.liftₐ (q.reducedPhaseIdeal k l) (q.reframePolynomial i j k l) <| fun p hp =>
    q.reducedPhaseRing_eq_of_eval _ 0 <| fun t ht => by
      rw [map_zero]
      have h := DFunLike.congr_fun (q.eval_reframePolynomial hij hkl ht) p
      exact h.trans (mem_polynomialFlowIdeal.mp hp t ht)

theorem eval_reducedPhaseChangeFrame {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    {t : ℝ} (ht : t ∈ times) (a : q.ReducedPhaseCoordinateRing k l) :
    q.evalReducedPhaseRing i j t ht (q.reducedPhaseChangeFrame hij hkl a) =
      q.evalReducedPhaseRing k l t ht a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (q.reducedPhaseIdeal k l) a
  exact DFunLike.congr_fun (q.eval_reframePolynomial hij hkl ht) p

theorem reducedPhaseChangeFrame_reciprocal {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (e : ι × ι) :
    q.reducedPhaseChangeFrame hij hkl
        (Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal k l) (MvPolynomial.X (.inr e))) =
      Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j) (MvPolynomial.X (.inr e)) := by
  apply q.reducedPhaseRing_eq_of_eval
  intro t ht
  rw [q.eval_reducedPhaseChangeFrame hij hkl ht, q.evalReducedPhaseRing_mk,
    q.evalReducedPhaseRing_mk, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl

/-- The polynomial frame change commutes with the Newtonian derivation. -/
theorem reducedPhaseDerivation_changeFrame (ho : IsOpen times)
    {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (a : q.ReducedPhaseCoordinateRing k l) :
    q.reducedPhaseDerivation ho hij (q.reducedPhaseChangeFrame hij hkl a) =
      q.reducedPhaseChangeFrame hij hkl (q.reducedPhaseDerivation ho hkl a) := by
  apply q.reducedPhaseRing_eq_of_eval
  intro t ht
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (q.reducedPhaseIdeal k l) a
  obtain ⟨r, hr⟩ := Ideal.Quotient.mkₐ_surjective ℂ (q.reducedPhaseIdeal i j)
    (q.reducedPhaseChangeFrame hij hkl (Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal k l) p))
  have hSame : (fun τ => MvPolynomial.aeval (q.reducedPhaseValue k l τ) p) =ᶠ[𝓝 t]
      (fun τ => MvPolynomial.aeval (q.reducedPhaseValue i j τ) r) := by
    filter_upwards [ho.mem_nhds ht] with τ hτ
    rw [← q.evalReducedPhaseRing_mk k l τ hτ, ← q.evalReducedPhaseRing_mk i j τ hτ, hr,
      q.eval_reducedPhaseChangeFrame hij hkl hτ]
  rw [q.eval_reducedPhaseChangeFrame hij hkl ht, ← hr, q.reducedPhaseDerivation_apply_mk ho hij,
    q.reducedPhaseDerivation_apply_mk ho hkl, q.evalReducedPhaseRing_mk, q.evalReducedPhaseRing_mk]
  have hOld := hasDerivAt_polynomial_along_flow (reducedPhaseVectorField i j)
    (q.reducedPhaseValue i j) (q.hasDerivAt_reducedPhaseValue ht hij) r
  have hNew := hasDerivAt_polynomial_along_flow (reducedPhaseVectorField k l)
    (q.reducedPhaseValue k l) (q.hasDerivAt_reducedPhaseValue ht hkl) p
  exact (hOld.congr_of_eventuallyEq hSame).unique hNew

/-- The reduced coordinate rings for two nondegenerate reference
    edges are isomorphic, fixing their signed-distance observables. -/
def reducedPhaseFrameEquiv {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) :
    q.ReducedPhaseCoordinateRing k l ≃ₐ[ℂ] q.ReducedPhaseCoordinateRing i j :=
  AlgEquiv.ofAlgHom (q.reducedPhaseChangeFrame hij hkl) (q.reducedPhaseChangeFrame hkl hij)
    (by
      apply AlgHom.ext
      intro a
      apply q.reducedPhaseRing_eq_of_eval
      intro t ht
      simp only [AlgHom.comp_apply, AlgHom.id_apply, q.eval_reducedPhaseChangeFrame _ _ ht])
    (by
      apply AlgHom.ext
      intro a
      apply q.reducedPhaseRing_eq_of_eval
      intro t ht
      simp only [AlgHom.comp_apply, AlgHom.id_apply, q.eval_reducedPhaseChangeFrame _ _ ht])

section FunctionFields

variable {i j k l : ι} [(q.reducedPhaseIdeal i j).IsPrime] [(q.reducedPhaseIdeal k l).IsPrime]

/-- Frame change induces an isomorphism of the reduced function fields. -/
def reducedPhaseFunctionFieldFrameEquiv (hij : i ≠ j) (hkl : k ≠ l) :
    q.ReducedPhaseFunctionField k l ≃ₐ[ℂ] q.ReducedPhaseFunctionField i j :=
  IsFractionRing.algEquivOfAlgEquiv (q.reducedPhaseFrameEquiv hij hkl)

omit [(q.reducedPhaseIdeal i j).IsPrime] [(q.reducedPhaseIdeal k l).IsPrime] in
theorem reducedPhaseFunctionFieldFrameEquiv_algebraMap (hij : i ≠ j) (hkl : k ≠ l)
    (a : q.ReducedPhaseCoordinateRing k l) :
    q.reducedPhaseFunctionFieldFrameEquiv hij hkl
        (algebraMap _ (q.ReducedPhaseFunctionField k l) a) =
      algebraMap _ (q.ReducedPhaseFunctionField i j) (q.reducedPhaseChangeFrame hij hkl a) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap (q.reducedPhaseFrameEquiv hij hkl) a

theorem reducedPhaseFieldDerivation_changeFrame (ho : IsOpen times) (hc : IsPreconnected times)
    (hn : times.Nonempty) (hij : i ≠ j) (hkl : k ≠ l) (x : q.ReducedPhaseFunctionField k l) :
    q.reducedPhaseFieldDerivation ho hc hn hij (q.reducedPhaseFunctionFieldFrameEquiv hij hkl x) =
      q.reducedPhaseFunctionFieldFrameEquiv hij hkl (q.reducedPhaseFieldDerivation ho hc hn hkl x) := by
  obtain ⟨a, b, _, hx⟩ := IsFractionRing.div_surjective (A := q.ReducedPhaseCoordinateRing k l) x
  rw [← hx, map_div₀, (q.reducedPhaseFieldDerivation ho hc hn hij).leibniz_div,
    (q.reducedPhaseFieldDerivation ho hc hn hkl).leibniz_div]
  simp only [smul_eq_mul, map_inv₀, map_mul, map_pow, map_sub,
    q.reducedPhaseFunctionFieldFrameEquiv_algebraMap hij hkl,
    q.reducedPhaseFieldDerivation_algebraMap ho hc hn,
    q.reducedPhaseDerivation_changeFrame ho hij hkl]

end FunctionFields

end

end SaariVerification.NewtonianTrajectory
