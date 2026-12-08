import SaariVerification.ReducedPhase

/-!
The reference-edge frame rotates with angular speed equal to its
transverse relative velocity times its reciprocal length. The
Newtonian equations in this frame have polynomial correction terms.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- Angular velocity of the direction of the labelled reference edge. -/
def frameAngularRate (t : ℝ) (i j : ι) : ℝ :=
  (q.frameCosAt t i j * (q.vy t i - q.vy t j) -
    q.frameSinAt t i j * (q.vx t i - q.vx t j)) *
      (newtonDistance (q.x t) (q.y t) i j)⁻¹

theorem hasDerivAt_frameAt {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j) :
    HasDerivAt (fun τ => q.frameCosAt τ i j) (-q.frameSinAt t i j * q.frameAngularRate t i j) t ∧
    HasDerivAt (fun τ => q.frameSinAt τ i j) (q.frameCosAt t i j * q.frameAngularRate t i j) t := by
  let d := newtonDistance (q.x t) (q.y t) i j
  let x := q.x t i - q.x t j
  let y := q.y t i - q.y t j
  let u := q.vx t i - q.vx t j
  let v := q.vy t i - q.vy t j
  have hd : d ≠ 0 := (newtonDistance_pos _ _ _ _ (q.distinct t ht i j hij)).ne'
  have hD : d ^ 2 = x ^ 2 + y ^ 2 := newtonDistance_sq _ _ _ _
  have hcos : u * d⁻¹ + x * (-((x * u + y * v) / d ^ 3)) =
      -(y * d⁻¹) * (((x * d⁻¹) * v - (y * d⁻¹) * u) * d⁻¹) := by
    field_simp [hd]
    linear_combination u * d ^ 4 * hD
  have hsin : v * d⁻¹ + y * (-((x * u + y * v) / d ^ 3)) =
      (x * d⁻¹) * (((x * d⁻¹) * v - (y * d⁻¹) * u) * d⁻¹) := by
    field_simp [hd]
    linear_combination v * d ^ 4 * hD
  refine ⟨(((q.dx t ht i).sub (q.dx t ht j)).mul
      (q.hasDerivAt_invDistance ht i j)).congr_deriv ?_,
    (((q.dy t ht i).sub (q.dy t ht j)).mul
      (q.hasDerivAt_invDistance ht i j)).congr_deriv ?_⟩
  · exact hcos
  · exact hsin

private def frameX (i j : ι) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  q.frameCosAt t i j * f t + q.frameSinAt t i j * g t

private def frameY (i j : ι) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  q.frameCosAt t i j * g t - q.frameSinAt t i j * f t

private theorem hasDerivAt_frameX {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j)
    {f g : ℝ → ℝ} {a b : ℝ} (df : HasDerivAt f a t) (dg : HasDerivAt g b t) :
    HasDerivAt (q.frameX i j f g)
      (q.frameCosAt t i j * a + q.frameSinAt t i j * b +
        q.frameAngularRate t i j * q.frameY i j f g t) t := by
  obtain ⟨dc, ds⟩ := q.hasDerivAt_frameAt ht hij
  apply ((dc.mul df).add (ds.mul dg)).congr_deriv
  unfold frameY
  ring

private theorem hasDerivAt_frameY {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j)
    {f g : ℝ → ℝ} {a b : ℝ} (df : HasDerivAt f a t) (dg : HasDerivAt g b t) :
    HasDerivAt (q.frameY i j f g)
      (q.frameCosAt t i j * b - q.frameSinAt t i j * a -
        q.frameAngularRate t i j * q.frameX i j f g t) t := by
  obtain ⟨dc, ds⟩ := q.hasDerivAt_frameAt ht hij
  apply ((dc.mul dg).sub (ds.mul df)).congr_deriv
  unfold frameX
  ring

/-- Position, inertial velocity, and reciprocal length in the moving
    frame defined by the reference edge. -/
def reducedPhaseValue (i j : ι) (t : ℝ) : PhaseIndex ι → ℂ
  | .inl (k, a) => ((![q.frameX i j (fun τ => q.x τ a) (fun τ => q.y τ a) t,
       q.frameY i j (fun τ => q.x τ a) (fun τ => q.y τ a) t,
       q.frameX i j (fun τ => q.vx τ a) (fun τ => q.vy τ a) t,
       q.frameY i j (fun τ => q.vx τ a) (fun τ => q.vy τ a) t] : Fin 4 → ℝ) k : ℂ)
  | .inr e => q.phaseValue t (.inr e)

theorem reducedPhaseValue_eq_rotatedAt {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j) :
    q.reducedPhaseValue i j t = (q.rotatedAt ht hij).phaseValue t := by
  funext e
  rcases e with ⟨k, a⟩ | ⟨a, b⟩
  · fin_cases k <;> rfl
  · exact (q.rotatedAt_reciprocal ht hij t (a, b)).symm

private def reducedAngularPolynomial (i j : ι) : PhasePolynomial (PhaseIndex ι) :=
  (MvPolynomial.X (.inl (3, i)) - MvPolynomial.X (.inl (3, j))) *
    MvPolynomial.X (.inr (i, j))

/-- The reduced Newtonian vector field with the moving-frame terms. -/
def reducedPhaseVectorField (i j : ι) : PhaseIndex ι → PhasePolynomial (PhaseIndex ι)
  | .inl (k, a) => phaseVectorField (.inl (k, a)) + reducedAngularPolynomial i j *
    (![MvPolynomial.X (.inl (1, a)), -MvPolynomial.X (.inl (0, a)),
        MvPolynomial.X (.inl (3, a)), -MvPolynomial.X (.inl (2, a))] :
        Fin 4 → PhasePolynomial (PhaseIndex ι)) k
  | .inr e => phaseVectorField (.inr e)

private theorem eval_reducedAngularPolynomial {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j) :
    MvPolynomial.aeval ((q.rotatedAt ht hij).phaseValue t) (reducedAngularPolynomial i j) =
      (q.frameAngularRate t i j : ℂ) := by
  simp only [reducedAngularPolynomial, map_mul, map_sub, MvPolynomial.aeval_X,
    q.rotatedAt_reciprocal ht hij t (i, j)]
  let r := q.rotatedAt ht hij
  change ((r.vy t i : ℂ) - (r.vy t j : ℂ)) *
    (((newtonDistance (q.x t) (q.y t) i j)⁻¹ : ℝ) : ℂ) =
      (q.frameAngularRate t i j : ℂ)
  simp only [r, rotatedAt, rotate, frameAngularRate, Complex.ofReal_mul, Complex.ofReal_sub]
  ring

private theorem phase_position_eval (t : ℝ) (ht : t ∈ times) (i : ι) :
    (MvPolynomial.aeval (q.phaseValue t) (phaseVectorField (.inl (0, i))) = (q.vx t i : ℂ)) ∧
      (MvPolynomial.aeval (q.phaseValue t) (phaseVectorField (.inl (1, i))) = (q.vy t i : ℂ)) := by
  constructor
  · exact (q.hasDerivAt_phaseValue ht (.inl (0, i))).unique (ofReal_hasDerivAt (q.dx t ht i))
  · exact (q.hasDerivAt_phaseValue ht (.inl (1, i))).unique (ofReal_hasDerivAt (q.dy t ht i))

private theorem phase_velocity_eval (t : ℝ) (ht : t ∈ times) (i : ι) :
    (MvPolynomial.aeval (q.phaseValue t) (phaseVectorField (.inl (2, i))) =
      (newtonAcceleration (q.x t) (q.y t) (q.x t) i : ℂ)) ∧
    (MvPolynomial.aeval (q.phaseValue t) (phaseVectorField (.inl (3, i))) =
      (newtonAcceleration (q.x t) (q.y t) (q.y t) i : ℂ)) := by
  constructor
  · exact (q.hasDerivAt_phaseValue ht (.inl (2, i))).unique (ofReal_hasDerivAt (q.dvx t ht i))
  · exact (q.hasDerivAt_phaseValue ht (.inl (3, i))).unique (ofReal_hasDerivAt (q.dvy t ht i))

/-- The actual reduced phase curve solves the polynomial moving-frame
    Newtonian equations. -/
theorem hasDerivAt_reducedPhaseValue {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j)
    (e : PhaseIndex ι) :
    HasDerivAt (fun τ => q.reducedPhaseValue i j τ e)
      (MvPolynomial.aeval (q.reducedPhaseValue i j t) (reducedPhaseVectorField i j e)) t := by
  let r := q.rotatedAt ht hij
  let c := q.frameCosAt t i j
  let s := q.frameSinAt t i j
  let w := q.frameAngularRate t i j
  have hR : q.reducedPhaseValue i j t = r.phaseValue t := q.reducedPhaseValue_eq_rotatedAt ht hij
  have hrate : MvPolynomial.aeval (r.phaseValue t) (reducedAngularPolynomial i j) = (w : ℂ) :=
    q.eval_reducedAngularPolynomial ht hij
  rw [hR]
  rcases e with ⟨k, a⟩ | ⟨a, b⟩
  · have hax : c * newtonAcceleration (q.x t) (q.y t) (q.x t) a +
      s * newtonAcceleration (q.x t) (q.y t) (q.y t) a =
        newtonAcceleration (r.x t) (r.y t) (r.x t) a :=
    (rotate_acceleration c s (q.frameAt_unit ht hij) c s _ _ _ _ _).symm
    have hay : c * newtonAcceleration (q.x t) (q.y t) (q.y t) a -
      s * newtonAcceleration (q.x t) (q.y t) (q.x t) a =
        newtonAcceleration (r.x t) (r.y t) (r.y t) a := by
      simpa [r, rotatedAt, rotate, sub_eq_add_neg, neg_mul] using
        (rotate_acceleration c s (q.frameAt_unit ht hij) c (-s) _ _ _ _ a).symm
    fin_cases k
    · simp [reducedPhaseVectorField, hrate, (r.phase_position_eval t ht a).1]
      convert ofReal_hasDerivAt (q.hasDerivAt_frameX ht hij (q.dx t ht a) (q.dy t ht a)) using 1
      simp [phaseValue, frameY, r, rotatedAt, rotate, w]
    · simp [reducedPhaseVectorField, hrate, (r.phase_position_eval t ht a).2]
      convert ofReal_hasDerivAt (q.hasDerivAt_frameY ht hij (q.dx t ht a) (q.dy t ht a)) using 1
      simp [phaseValue, frameX, r, rotatedAt, rotate, w]
      ring
    · simp [reducedPhaseVectorField, hrate, (r.phase_velocity_eval t ht a).1]
      have hd := q.hasDerivAt_frameX ht hij (q.dvx t ht a) (q.dvy t ht a)
      change HasDerivAt (q.frameX i j (fun τ => q.vx τ a) (fun τ => q.vy τ a))
        (c * _ + s * _ + w * _) t at hd
      rw [hax] at hd
      convert ofReal_hasDerivAt hd using 1
      simp [phaseValue, frameY, r, rotatedAt, rotate]
    · simp [reducedPhaseVectorField, hrate, (r.phase_velocity_eval t ht a).2]
      have hd := q.hasDerivAt_frameY ht hij (q.dvx t ht a) (q.dvy t ht a)
      change HasDerivAt (q.frameY i j (fun τ => q.vx τ a) (fun τ => q.vy τ a))
        (c * _ - s * _ - w * _) t at hd
      rw [hay] at hd
      convert ofReal_hasDerivAt hd using 1
      simp [phaseValue, frameX, r, rotatedAt, rotate]
      ring
  · change HasDerivAt (fun τ => q.phaseValue τ (.inr (a, b)))
      (MvPolynomial.aeval (r.phaseValue t) (phaseVectorField (.inr (a, b)))) t
    apply (r.hasDerivAt_phaseValue ht (.inr (a, b))).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun τ => (q.rotatedAt_reciprocal ht hij τ (a, b)).symm)

end
end SaariVerification.NewtonianTrajectory
