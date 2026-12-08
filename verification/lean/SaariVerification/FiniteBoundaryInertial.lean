import SaariVerification.FiniteBoundaryAngularRate
import SaariVerification.LocalRotationApproximation
import SaariVerification.TangentLocalRotation

/-!
Rotating the two circular components by inverse factors puts the
Newtonian equations in inertial coordinates up to a controllably high
power of a transverse local parameter.
-/
namespace SaariVerification

private theorem scaled_circular_derivative {k K : Type*} [Field k] [Field K] [Algebra k K]
    (D : Derivation k K K) (c ω j x y vx vy : K)
    (hj : j ^ 2 = -1) (hDj : D j = 0)
    (hx : D x = vx + ω * y) (hy : D y = vy - ω * x) :
    (c • D) (x + j * y) = c * (vx + j * vy) - j * (c * ω) * (x + j * y) := by
  simp only [Derivation.smul_apply, smul_eq_mul, map_add, D.leibniz, hDj, mul_zero,
    add_zero, hx, hy]
  linear_combination (c * ω * y) * hj

private theorem rotated_circular_derivative {k K : Type*} [Field k] [Field K] [Algebra k K]
    (D : Derivation k K K) (c B ε s x v : K)
    (hs : D s = (B + ε) * s) (hx : D x = c * v - B * x) :
    D (s * x) = c * (s * v) + ε * (s * x) := by
  simp only [D.leibniz, smul_eq_mul, hs, hx]
  ring

/-- The circular products are inertia and doubled kinetic energy, and
    the circular wedge is the signed Cartesian angular momentum times
    `-2*e`. The reciprocal rotation factors cancel in every product. -/
private theorem circular_conservation_of_cartesian {k F ι : Type*}
    [Field k] [Field F] [Algebra k F] [Fintype ι]
    (D : Derivation k F F) (e s : F) (he : e ^ 2 = -1) (hs : s ≠ 0)
    (x y vx vy X Y : ι → F)
    (hX : ∀ i, X i = s * (x i + e * y i))
    (hY : ∀ i, Y i = s⁻¹ * (x i - e * y i))
    (hVX : ∀ i, D (X i) = s * (vx i + e * vy i))
    (hVY : ∀ i, D (Y i) = s⁻¹ * (vx i - e * vy i)) :
    (((∑ i, x i) = 0 ∧ (∑ i, y i) = 0) → (∑ i, X i) = 0 ∧ (∑ i, Y i) = 0) ∧
    (∑ i, X i * Y i) = (∑ i, ((x i) ^ 2 + (y i) ^ 2)) ∧
    (∑ i, (X i * D (Y i) - D (X i) * Y i)) = (-2 * e) * (∑ i, (x i * vy i - y i * vx i)) ∧
    (∑ i, D (X i) * D (Y i)) = (∑ i, ((vx i) ^ 2 + (vy i) ^ 2)) := by
  have hMul (a b : F) : (s * a) * (s⁻¹ * b) = a * b := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hs, one_mul]
  have hNorm (a b : F) : (s * (a + e * b)) * (s⁻¹ * (a - e * b)) = a ^ 2 + b ^ 2 := by
    rw [hMul]
    linear_combination -(b ^ 2) * he
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hx, hy⟩
    constructor
    · simp only [hX, ← Finset.mul_sum, Finset.sum_add_distrib, hx, hy, mul_zero, add_zero]
    · simp only [hY, ← Finset.mul_sum, Finset.sum_sub_distrib, hx, hy, mul_zero, sub_zero]
  · apply Finset.sum_congr rfl
    intro i _
    rw [hX, hY, hNorm]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hVX, hVY, hX, hY, hMul, hMul]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [hVX, hVY, hNorm]

end SaariVerification

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 160000

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)
  {i j : ι} [(q.reducedPhaseIdeal i j).IsPrime]

set_option maxHeartbeats 1800000 in
/-- An arbitrary complex circular component of the inertial Newtonian
    equations is recovered by a rotation whose logarithmic derivative
    agrees with the required angular rate up to the given error. -/
theorem reducedField_rotated_circular_dynamics (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) (hN : times.Nonempty) (η : ℂ) (hη : η ^ 2 = -1)
    (c ε s : q.ReducedPhaseFunctionField i j)
    (hs : let D := q.reducedPhaseFieldDerivation ho hc hN hij
      let ω := q.reducedFieldAngularRate (i := i) (j := j)
      (c • D) s = ((algebraMap ℂ _ η) * (c * ω) + ε) * s) :
    let D := q.reducedPhaseFieldDerivation ho hc hN hij
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let ηK := algebraMap ℂ (q.ReducedPhaseFunctionField i j) η
    let X (a : ι) := s * (v (.inl (0, a)) + ηK * v (.inl (1, a)))
    let V (a : ι) := s * (v (.inl (2, a)) + ηK * v (.inl (3, a)))
    ∀ a, (c • D) (X a) = c * V a + ε * X a ∧
      (c • D) (V a) =
        c * (∑ b, (X b - X a) * v (.inr (a, b)) ^ 3) + ε * V a := by
  let L := q.ReducedPhaseFunctionField i j
  let D := q.reducedPhaseFieldDerivation ho hc hN hij
  let v := q.reducedFieldCoordinate (i := i) (j := j)
  let Ω := q.reducedFieldAngularRate (i := i) (j := j)
  let e := algebraMap ℂ L η
  let x (a : ι) := v (.inl (0, a))
  let y (a : ι) := v (.inl (1, a))
  let vx (a : ι) := v (.inl (2, a))
  let vy (a : ι) := v (.inl (3, a))
  let w (a b : ι) := v (.inr (a, b))
  let X (a : ι) := s * (x a + e * y a)
  let V (a : ι) := s * (vx a + e * vy a)
  have he : e ^ 2 = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg (algebraMap ℂ L) hη
  have hDe : D e = 0 := D.map_algebraMap η
  change ∀ a : ι, (c • D) (X a) = c * V a + ε * X a ∧
    (c • D) (V a) = c * (∑ b, (X b - X a) * w a b ^ 3) + ε * V a
  intro a
  obtain ⟨hX, hY⟩ := q.reducedField_kinematics hij ho hc hN a
  obtain ⟨hVx, hVy⟩ := q.reducedField_accelerations hij ho hc hN a
  constructor
  · exact rotated_circular_derivative (c • D) c (e * (c * Ω)) ε s
      (x a + e * y a) (vx a + e * vy a) hs
      (scaled_circular_derivative D c Ω e (x a) (y a) (vx a) (vy a) he hDe hX hY)
  · let Ux := ∑ b, (x b - x a) * w a b ^ 3
    let Uy := ∑ b, (y b - y a) * w a b ^ 3
    have hRotate : s * (Ux + e * Uy) = ∑ b, (X b - X a) * w a b ^ 3 := by
      change s * ((∑ b, (x b - x a) * w a b ^ 3) +
        e * (∑ b, (y b - y a) * w a b ^ 3)) = _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [X]
      ring
    have h := rotated_circular_derivative (c • D) c (e * (c * Ω)) ε s
      (vx a + e * vy a) (Ux + e * Uy) hs
      (scaled_circular_derivative D c Ω e (vx a) (vy a) Ux Uy he hDe hVx hVy)
    rw [hRotate] at h
    exact h

set_option maxHeartbeats 1800000 in
omit [(q.reducedPhaseIdeal i j).IsPrime] in
/-- An exact rotation in a differential field extension gives the
    inertial velocities and Newton equations for the circular positions. -/
theorem reducedField_inertial_circular_dynamics_in_extension (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) (hN : times.Nonempty)
    {L : Type*} [Field L] [Algebra ℂ L]
    (b : q.ReducedPhaseFunctionField i j →ₐ[ℂ] L) (E : Derivation ℂ L L)
    (hE : ∀ a, E (b a) = b (q.reducedPhaseFieldDerivation ho hc hN hij a))
    (η : ℂ) (hη : η ^ 2 = -1) (s : L)
    (hs : E s = algebraMap ℂ L η * b (q.reducedFieldAngularRate (i := i) (j := j)) * s) :
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let X (a : ι) := s * (b (v (.inl (0, a))) + algebraMap ℂ L η * b (v (.inl (1, a))))
    let V (a : ι) := s * (b (v (.inl (2, a))) + algebraMap ℂ L η * b (v (.inl (3, a))))
    ∀ a, E (X a) = V a ∧ E (E (X a)) = ∑ d, (X d - X a) * b (v (.inr (a, d))) ^ 3 := by
  let v := q.reducedFieldCoordinate (i := i) (j := j)
  let e := algebraMap ℂ L η
  let ω := b (q.reducedFieldAngularRate (i := i) (j := j))
  let x (a : ι) := b (v (.inl (0, a)))
  let y (a : ι) := b (v (.inl (1, a)))
  let vx (a : ι) := b (v (.inl (2, a)))
  let vy (a : ι) := b (v (.inl (3, a)))
  let w (a d : ι) := b (v (.inr (a, d)))
  let X (a : ι) := s * (x a + e * y a)
  let V (a : ι) := s * (vx a + e * vy a)
  have he : e ^ 2 = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg (algebraMap ℂ L) hη
  have hDe : E e = 0 := E.map_algebraMap η
  change E s = e * ω * s at hs
  change ∀ a, E (X a) = V a ∧ E (E (X a)) = ∑ d, (X d - X a) * w a d ^ 3
  intro a
  obtain ⟨hx, hy⟩ := q.reducedField_kinematics hij ho hc hN a
  obtain ⟨hvx, hvy⟩ := q.reducedField_accelerations hij ho hc hN a
  have hx' : E (x a) = vx a + ω * y a := by
    simpa only [x, y, vx, ω, hE, map_add, map_mul] using congrArg b hx
  have hy' : E (y a) = vy a - ω * x a := by
    simpa only [x, y, vy, ω, hE, map_sub, map_mul] using congrArg b hy
  let Ux := ∑ d, (x d - x a) * w a d ^ 3
  let Uy := ∑ d, (y d - y a) * w a d ^ 3
  have hvx' : E (vx a) = Ux + ω * vy a := by
    simpa only [vx, vy, Ux, x, w, ω, hE, map_sum, map_add, map_sub, map_mul, map_pow]
      using congrArg b hvx
  have hvy' : E (vy a) = Uy - ω * vx a := by
    simpa only [vx, vy, Uy, y, w, ω, hE, map_sum, map_add, map_sub, map_mul, map_pow]
      using congrArg b hvy
  have hRot (p q p' q' : L) (hp : E p = p' + ω * q) (hq : E q = q' - ω * p) :
      E (s * (p + e * q)) = s * (p' + e * q') := by
    simp only [E.leibniz, smul_eq_mul, map_add, hs, hp, hq, hDe, mul_zero, add_zero]
    linear_combination (s * ω * q) * he
  have hX : E (X a) = V a := hRot (x a) (y a) (vx a) (vy a) hx' hy'
  have hV : E (V a) = s * (Ux + e * Uy) := hRot (vx a) (vy a) Ux Uy hvx' hvy'
  refine ⟨hX, ?_⟩
  rw [hX, hV]
  dsimp only [Ux, Uy]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  dsimp only [X]
  ring

set_option maxHeartbeats 1800000 in
omit [(q.reducedPhaseIdeal i j).IsPrime] in
/-- An exact rotation in a differential field extension gives the
    inertial Newton equations for the circular positions. -/
theorem reducedField_inertial_circular_in_extension (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) (hN : times.Nonempty)
    {L : Type*} [Field L] [Algebra ℂ L]
    (b : q.ReducedPhaseFunctionField i j →ₐ[ℂ] L) (E : Derivation ℂ L L)
    (hE : ∀ a, E (b a) = b (q.reducedPhaseFieldDerivation ho hc hN hij a))
    (η : ℂ) (hη : η ^ 2 = -1) (s : L)
    (hs : E s = algebraMap ℂ L η * b (q.reducedFieldAngularRate (i := i) (j := j)) * s) :
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let X (a : ι) := s * (b (v (.inl (0, a))) + algebraMap ℂ L η * b (v (.inl (1, a))))
    ∀ a, E (E (X a)) = ∑ d, (X d - X a) * b (v (.inr (a, d))) ^ 3 := by
  exact fun a => (q.reducedField_inertial_circular_dynamics_in_extension hij ho hc hN b E
    hE η hη s hs a).2

set_option maxHeartbeats 5400000 in
/-- A finite regular moving frame lifts to two regular inertial
    circular columns with the physical invariants and the exact polynomial embedding. -/
theorem reducedField_exists_regular_inertial_circular_with_polynomial_embedding (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (η₀ : ℂ) (hη₀ : η₀ ^ 2 = -1)
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (z : A) (hz : f z ≠ 0) (n : ℕ)
    (hPositions : let v := q.reducedFieldCoordinate (i := i) (j := j)
      ∀ a, v (.inl (0, a)) ∈ f.toRingHom.range ∧ v (.inl (1, a)) ∈ f.toRingHom.range)
    (hRegular : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ a, f z ^ n * D (f a) ∈ f.toRingHom.range) :
    let F := q.ReducedPhaseFunctionField i j
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := RatFunc F
    let b := algebraMap F L
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let w (a d : ι) := b (v (.inr (a, d)))
    ∃ (g : B →ₐ[ℂ] L) (δ : Derivation ℂ B B) (E : Derivation ℂ L L) (x y : ι → B),
      Function.Injective g ∧
      (∀ a : A, g (algebraMap (Polynomial A) B (Polynomial.C a)) = b (f a)) ∧
      (∀ a : B, g (δ a) = (b (f z)) ^ n * E (g a)) ∧
      (∀ a : F, E (b a) = b (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij a)) ∧
      (∀ a, E (E (g (x a))) = ∑ d, (g (x d) - g (x a)) * w a d ^ 3) ∧
      (∀ a, E (E (g (y a))) = ∑ d, (g (y d) - g (y a)) * w a d ^ 3) ∧
      (∀ a d, (g (x a) - g (x d)) * (g (y a) - g (y d)) =
        (b (v (.inl (0, a))) - b (v (.inl (0, d)))) ^ 2 +
        (b (v (.inl (1, a))) - b (v (.inl (1, d)))) ^ 2) ∧
      (q.IsCentered → (∑ a, x a) = 0 ∧ (∑ a, y a) = 0) ∧
      (∑ a, g (x a) * g (y a)) = algebraMap ℂ L (q.moment t₀) ∧
      (∑ a, (g (x a) * E (g (y a)) - E (g (x a)) * g (y a))) =
        algebraMap ℂ L (-2 * η₀ * (q.angular t₀ : ℂ)) ∧
      (∑ a, E (g (x a)) * E (g (y a))) = algebraMap ℂ L (q.potential t₀) ∧
      (∀ a, ∃ x₀ y₀ : A,
        f x₀ = v (.inl (0, a)) + algebraMap ℂ F η₀ * v (.inl (1, a)) ∧
        f y₀ = v (.inl (0, a)) - algebraMap ℂ F η₀ * v (.inl (1, a)) ∧
        x a = algebraMap (Polynomial A) B Polynomial.X * algebraMap (Polynomial A) B (Polynomial.C x₀) ∧
        algebraMap (Polynomial A) B Polynomial.X * y a = algebraMap (Polynomial A) B (Polynomial.C y₀))
      ∧ (∀ p : Polynomial A, g (algebraMap (Polynomial A) B p) =
        algebraMap (Polynomial F) L (p.map f)) := by
  let F := q.ReducedPhaseFunctionField i j
  let B := Localization.AtPrime (polynomialResidueIdeal A)
  let L := RatFunc F
  letI : IsScalarTower ℂ F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b : F →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ F L
  let v := q.reducedFieldCoordinate (i := i) (j := j)
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  let Dloc := regularDerivationRestrict f hf (f z ^ n • D) hRegular
  have hDloc (a : A) : f (Dloc a) = f z ^ (n : ℤ) * D (f a) := by
    simpa only [zpow_natCast] using regularDerivationRestrict_apply f hf
      (f z ^ n • D) hRegular a
  have hAng := q.reducedField_scaledAngularRate_regular hij ho hc ht₀ hI f z n hPositions hRegular
  let Ω := q.reducedFieldAngularRate (i := i) (j := j)
  let η := algebraMap ℂ F η₀
  have hω : f z ^ n * (η * Ω) ∈ f.toRingHom.range := by
    rw [mul_left_comm]
    exact f.toRingHom.range.mul_mem ⟨algebraMap ℂ A η₀, f.commutes _⟩ hAng
  obtain ⟨c, hc'⟩ := hω
  have hCoeff : f c = f z ^ (n : ℤ) * (η * Ω) := by
    rw [zpow_natCast]
    exact hc'
  obtain ⟨g, δ, E, u, hg, hPolynomial, hScale, hE, hRot, hGenerator⟩ :=
    exists_exact_local_rotation_with_polynomial_embedding f hf Dloc D hz (n : ℤ) hDloc (η * Ω) c hCoeff
  have hLift (a : A) : g (algebraMap (Polynomial A) B (Polynomial.C a)) = b (f a) := by
    rw [hPolynomial, Polynomial.map_C]
    rfl
  have hx (a : ι) : ∃ p : A, f p = v (.inl (0, a)) := (hPositions a).1
  have hy (a : ι) : ∃ p : A, f p = v (.inl (1, a)) := (hPositions a).2
  choose x hx using hx
  choose y hy using hy
  let lift (a : A) : B := algebraMap (Polynomial A) B (Polynomial.C a)
  let ε := algebraMap ℂ A η₀
  let X (a : ι) := (u : B) * (lift (x a) + lift ε * lift (y a))
  let Y (a : ι) := (↑u⁻¹ : B) * (lift (x a) - lift ε * lift (y a))
  have hLift' (a : A) : g (lift a) = b (f a) := hLift a
  have hη : b (f ε) = algebraMap ℂ L η₀ := by
    change b (f (algebraMap ℂ A η₀)) = _
    rw [f.commutes, b.commutes]
  have hX (a : ι) : g (X a) = g (u : B) * (b (v (.inl (0, a))) +
      algebraMap ℂ L η₀ * b (v (.inl (1, a)))) := by
    simp only [X, map_mul, map_add, hLift', hx, hy, hη]
  have hY (a : ι) : g (Y a) = g (↑u⁻¹ : B) * (b (v (.inl (0, a))) -
      algebraMap ℂ L η₀ * b (v (.inl (1, a)))) := by
    simp only [Y, map_mul, map_sub, hLift', hx, hy, hη]
  have hRot' : E (g (u : B)) =
      algebraMap ℂ L η₀ * b Ω * g (u : B) := by
    change E (g (u : B)) = b (η * Ω) * g (u : B) at hRot
    simpa only [η, map_mul, b.commutes] using hRot
  have hu : g (u : B) ≠ 0 := (u.isUnit.map g).ne_zero
  have hInv : g (↑u⁻¹ : B) = (g (u : B))⁻¹ := map_units_inv g u
  have hRotInv : E (g (↑u⁻¹ : B)) =
      algebraMap ℂ L (-η₀) * b Ω * g (↑u⁻¹ : B) := by
    rw [hInv, E.leibniz_inv, smul_eq_mul, hRot', map_neg]
    field_simp
    ring
  have hY' (a : ι) : g (Y a) =
      g (↑u⁻¹ : B) * (b (v (.inl (0, a))) + algebraMap ℂ L (-η₀) *
        b (v (.inl (1, a)))) := by
    rw [hY, map_neg]
    ring
  have hDX := q.reducedField_inertial_circular_dynamics_in_extension hij ho hc ⟨t₀, ht₀⟩
    b E hE η₀ hη₀ (g (u : B)) hRot'
  have hDY := q.reducedField_inertial_circular_dynamics_in_extension hij ho hc ⟨t₀, ht₀⟩
    b E hE (-η₀) (by rw [neg_sq, hη₀]) (g (↑u⁻¹ : B)) hRotInv
  have hCircSq : (algebraMap ℂ L η₀) ^ 2 = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg (algebraMap ℂ L) hη₀
  have hVX (a : ι) : E (g (X a)) = g (u : B) *
      (b (v (.inl (2, a))) + algebraMap ℂ L η₀ * b (v (.inl (3, a)))) := by
    simpa only [hX] using (hDX a).1
  have hVY (a : ι) : E (g (Y a)) = (g (u : B))⁻¹ *
      (b (v (.inl (2, a))) - algebraMap ℂ L η₀ * b (v (.inl (3, a)))) := by
    rw [hY']
    convert (hDY a).1 using 1
    rw [hInv, map_neg]
    ring
  obtain ⟨hCenter, hMoment, hAngular, hKinetic⟩ := circular_conservation_of_cartesian E
    (algebraMap ℂ L η₀) (g (u : B)) hCircSq hu
    (fun a => b (v (.inl (0, a)))) (fun a => b (v (.inl (1, a))))
    (fun a => b (v (.inl (2, a)))) (fun a => b (v (.inl (3, a))))
    (g ∘ X) (g ∘ Y) hX (fun a => (hY a).trans (by rw [hInv])) hVX hVY
  simp only [Function.comp_apply] at hMoment hAngular hKinetic
  obtain ⟨hI₀, hJ₀, hK₀⟩ := q.reducedField_invariants hij ho hc ht₀ hI
  refine ⟨g, δ, E, X, Y, hg, hLift, ?_, hE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hPolynomial⟩
  · intro a
    simpa only [zpow_natCast] using hScale a
  · intro a
    simpa only [hX] using (hDX a).2
  · intro a
    simpa only [hY'] using (hDY a).2
  · intro a d
    let e := algebraMap ℂ L η₀
    let dx := b (v (.inl (0, a))) - b (v (.inl (0, d)))
    let dy := b (v (.inl (1, a))) - b (v (.inl (1, d)))
    have hη₂ : e ^ 2 = -1 := by
      simpa only [map_pow, map_neg, map_one] using congrArg (algebraMap ℂ L) hη₀
    simp only [hX, hY, hInv]
    calc
      _ = (g (u : B) * (dx + e * dy)) * ((g (u : B))⁻¹ * (dx - e * dy)) := by
        dsimp only [dx, dy, e]
        ring
      _ = (dx + e * dy) * (dx - e * dy) := by
        rw [mul_mul_mul_comm, mul_inv_cancel₀ hu, one_mul]
      _ = dx ^ 2 + dy ^ 2 := by linear_combination -(dy ^ 2) * hη₂
  · intro hCentered
    obtain ⟨hCX, hCY⟩ := q.reducedField_centered hij hCentered
    have hCX' : (∑ a, b (v (.inl (0, a)))) = 0 := by
      simpa only [map_sum, map_zero] using congrArg b hCX
    have hCY' : (∑ a, b (v (.inl (1, a)))) = 0 := by
      simpa only [map_sum, map_zero] using congrArg b hCY
    obtain ⟨hx, hy⟩ := hCenter ⟨hCX', hCY'⟩
    exact ⟨hg (by simpa only [map_sum, map_zero, Function.comp_apply] using hx),
      hg (by simpa only [map_sum, map_zero, Function.comp_apply] using hy)⟩
  · rw [hMoment]
    simpa only [map_sum, map_add, map_pow, b.commutes] using congrArg b hI₀
  · rw [hAngular]
    have he : (∑ a, (b (v (.inl (0, a))) * b (v (.inl (3, a))) -
        b (v (.inl (1, a))) * b (v (.inl (2, a))))) = algebraMap ℂ L (q.angular t₀) := by
      simpa only [map_sum, map_sub, map_mul, b.commutes] using congrArg b hJ₀
    rw [he, map_mul, map_mul, map_neg, map_ofNat]
  · rw [hKinetic]
    simpa only [map_sum, map_add, map_pow, b.commutes] using congrArg b hK₀

  · intro a
    refine ⟨x a + ε * y a, x a - ε * y a, ?_, ?_, ?_, ?_⟩
    · simp only [ε, map_add, map_mul, hx, hy, f.commutes, v]
    · simp only [ε, map_sub, map_mul, hx, hy, f.commutes, v]
    · rw [← hGenerator]
      simp only [X, lift, map_add, map_mul]
      rfl
    · rw [← hGenerator]
      simp only [Y, lift, map_sub, map_mul, ← mul_assoc, Units.mul_inv, one_mul]
      rfl

set_option maxHeartbeats 5400000 in
/-- A finite regular moving frame lifts to two regular inertial
    circular columns with the physical invariants for either choice of orientation. -/
theorem reducedField_exists_regular_inertial_circular_with_oriented_invariants (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (η₀ : ℂ) (hη₀ : η₀ ^ 2 = -1)
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (z : A) (hz : f z ≠ 0) (n : ℕ)
    (hPositions : let v := q.reducedFieldCoordinate (i := i) (j := j)
      ∀ a, v (.inl (0, a)) ∈ f.toRingHom.range ∧ v (.inl (1, a)) ∈ f.toRingHom.range)
    (hRegular : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ a, f z ^ n * D (f a) ∈ f.toRingHom.range) :
    let F := q.ReducedPhaseFunctionField i j
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := RatFunc F
    let b := algebraMap F L
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let w (a d : ι) := b (v (.inr (a, d)))
    ∃ (g : B →ₐ[ℂ] L) (δ : Derivation ℂ B B) (E : Derivation ℂ L L) (x y : ι → B),
      Function.Injective g ∧
      (∀ a : A, g (algebraMap (Polynomial A) B (Polynomial.C a)) = b (f a)) ∧
      (∀ a : B, g (δ a) = (b (f z)) ^ n * E (g a)) ∧
      (∀ a : F, E (b a) = b (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij a)) ∧
      (∀ a, E (E (g (x a))) = ∑ d, (g (x d) - g (x a)) * w a d ^ 3) ∧
      (∀ a, E (E (g (y a))) = ∑ d, (g (y d) - g (y a)) * w a d ^ 3) ∧
      (∀ a d, (g (x a) - g (x d)) * (g (y a) - g (y d)) =
        (b (v (.inl (0, a))) - b (v (.inl (0, d)))) ^ 2 +
        (b (v (.inl (1, a))) - b (v (.inl (1, d)))) ^ 2) ∧
      (q.IsCentered → (∑ a, x a) = 0 ∧ (∑ a, y a) = 0) ∧
      (∑ a, g (x a) * g (y a)) = algebraMap ℂ L (q.moment t₀) ∧
      (∑ a, (g (x a) * E (g (y a)) - E (g (x a)) * g (y a))) =
        algebraMap ℂ L (-2 * η₀ * (q.angular t₀ : ℂ)) ∧
      (∑ a, E (g (x a)) * E (g (y a))) = algebraMap ℂ L (q.potential t₀) ∧
      (∀ a, ∃ x₀ y₀ : A,
        f x₀ = v (.inl (0, a)) + algebraMap ℂ F η₀ * v (.inl (1, a)) ∧
        f y₀ = v (.inl (0, a)) - algebraMap ℂ F η₀ * v (.inl (1, a)) ∧
        x a = algebraMap (Polynomial A) B Polynomial.X * algebraMap (Polynomial A) B (Polynomial.C x₀) ∧
        algebraMap (Polynomial A) B Polynomial.X * y a = algebraMap (Polynomial A) B (Polynomial.C y₀)) := by
  obtain ⟨g, δ, E, x, y, hg, hC, hD, hE, hX, hY, hGeom, hCentered, hMoment, hAng,
    hKinetic, hForm, -⟩ :=
    q.reducedField_exists_regular_inertial_circular_with_polynomial_embedding hij ho hc ht₀ hI
      η₀ hη₀ f hf z hz n hPositions hRegular
  exact ⟨g, δ, E, x, y, hg, hC, hD, hE, hX, hY, hGeom, hCentered, hMoment, hAng,
    hKinetic, hForm⟩

set_option maxHeartbeats 5400000 in
/-- A finite regular moving frame lifts to two regular inertial
    circular columns with the physical invariants in a local rotation extension. -/
theorem reducedField_exists_regular_inertial_circular_with_invariants (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (z : A) (hz : f z ≠ 0) (n : ℕ)
    (hPositions : let v := q.reducedFieldCoordinate (i := i) (j := j)
      ∀ a, v (.inl (0, a)) ∈ f.toRingHom.range ∧ v (.inl (1, a)) ∈ f.toRingHom.range)
    (hRegular : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ a, f z ^ n * D (f a) ∈ f.toRingHom.range) :
    let F := q.ReducedPhaseFunctionField i j
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := RatFunc F
    let b := algebraMap F L
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let w (a d : ι) := b (v (.inr (a, d)))
    ∃ (g : B →ₐ[ℂ] L) (δ : Derivation ℂ B B) (E : Derivation ℂ L L) (x y : ι → B),
      Function.Injective g ∧
      (∀ a : A, g (algebraMap (Polynomial A) B (Polynomial.C a)) = b (f a)) ∧
      (∀ a : B, g (δ a) = (b (f z)) ^ n * E (g a)) ∧
      (∀ a : F, E (b a) = b (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij a)) ∧
      (∀ a, E (E (g (x a))) = ∑ d, (g (x d) - g (x a)) * w a d ^ 3) ∧
      (∀ a, E (E (g (y a))) = ∑ d, (g (y d) - g (y a)) * w a d ^ 3) ∧
      (∀ a d, (g (x a) - g (x d)) * (g (y a) - g (y d)) =
        (b (v (.inl (0, a))) - b (v (.inl (0, d)))) ^ 2 +
        (b (v (.inl (1, a))) - b (v (.inl (1, d)))) ^ 2) ∧
      (q.IsCentered → (∑ a, x a) = 0 ∧ (∑ a, y a) = 0) ∧
      (∑ a, g (x a) * g (y a)) = algebraMap ℂ L (q.moment t₀) ∧
      (∑ a, (g (x a) * E (g (y a)) - E (g (x a)) * g (y a))) =
        algebraMap ℂ L (-2 * Complex.I * (q.angular t₀ : ℂ)) ∧
      (∑ a, E (g (x a)) * E (g (y a))) = algebraMap ℂ L (q.potential t₀) ∧
      (∀ a, ∃ x₀ y₀ : A,
        x a = algebraMap (Polynomial A) B Polynomial.X * algebraMap (Polynomial A) B (Polynomial.C x₀) ∧
        algebraMap (Polynomial A) B Polynomial.X * y a = algebraMap (Polynomial A) B (Polynomial.C y₀)) := by
  obtain ⟨g, δ, E, x, y, hg, hC, hD, hE, hX, hY, hGeom, hCentered, hMoment, hAng,
    hKinetic, hForm⟩ :=
    q.reducedField_exists_regular_inertial_circular_with_oriented_invariants hij ho hc ht₀ hI
      Complex.I Complex.I_sq f hf z hz n hPositions hRegular
  refine ⟨g, δ, E, x, y, hg, hC, hD, hE, hX, hY, hGeom, hCentered, hMoment, hAng, hKinetic, ?_⟩
  intro a
  obtain ⟨x₀, y₀, _, _, hx, hy⟩ := hForm a
  exact ⟨x₀, y₀, hx, hy⟩

set_option maxHeartbeats 3300000 in
/-- A finite regular moving frame lifts to two regular inertial
    circular columns in a local rotation extension. -/
theorem reducedField_exists_regular_inertial_circular (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (z : A) (hz : f z ≠ 0) (n : ℕ)
    (hPositions : let v := q.reducedFieldCoordinate (i := i) (j := j)
      ∀ a, v (.inl (0, a)) ∈ f.toRingHom.range ∧ v (.inl (1, a)) ∈ f.toRingHom.range)
    (hRegular : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ a, f z ^ n * D (f a) ∈ f.toRingHom.range) :
    let F := q.ReducedPhaseFunctionField i j
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := RatFunc F
    let b := algebraMap F L
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let w (a d : ι) := b (v (.inr (a, d)))
    ∃ (g : B →ₐ[ℂ] L) (δ : Derivation ℂ B B) (E : Derivation ℂ L L) (x y : ι → B),
      Function.Injective g ∧
      (∀ a : A, g (algebraMap (Polynomial A) B (Polynomial.C a)) = b (f a)) ∧
      (∀ a : B, g (δ a) = (b (f z)) ^ n * E (g a)) ∧
      (∀ a : F, E (b a) = b (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij a)) ∧
      (∀ a, E (E (g (x a))) = ∑ d, (g (x d) - g (x a)) * w a d ^ 3) ∧
      (∀ a, E (E (g (y a))) = ∑ d, (g (y d) - g (y a)) * w a d ^ 3) ∧
      (∀ a d, (g (x a) - g (x d)) * (g (y a) - g (y d)) =
        (b (v (.inl (0, a))) - b (v (.inl (0, d)))) ^ 2 +
        (b (v (.inl (1, a))) - b (v (.inl (1, d)))) ^ 2) := by
  obtain ⟨g, D, E, x, y, hg, hLift, hD, hE, hx, hy, hGeometry, -, -, -, -, -⟩ :=
    q.reducedField_exists_regular_inertial_circular_with_invariants hij ho hc ht₀ hI
      f hf z hz n hPositions hRegular
  exact ⟨g, D, E, x, y, hg, hLift, hD, hE, hx, hy, hGeometry⟩

set_option maxHeartbeats 1500000 in
/-- At a finite transverse boundary, a unit rotation satisfies the
    angular-rate equation to any prescribed order. The reciprocal unit
    rotates the other circular component. -/
theorem reducedField_exists_approximate_rotation (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (η : ℂ)
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (z : A) (hz : z ∈ IsLocalRing.maximalIdeal A) (n N : ℕ)
    (hPositions : let v := q.reducedFieldCoordinate (i := i) (j := j)
      ∀ a, v (.inl (0, a)) ∈ f.toRingHom.range ∧ v (.inl (1, a)) ∈ f.toRingHom.range)
    (hRegular : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ a, (f z) ^ n * D (f a) ∈ f.toRingHom.range)
    (hTransverse : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∃ d : Aˣ, (f z) ^ n * D (f z) = f (d : A)) :
    ∃ (u : Aˣ) (a : A), (u : A) - 1 ∈ IsLocalRing.maximalIdeal A ∧
      let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      let c := (f z) ^ n
      let s := f (u : A)
      let ε := (f z) ^ N * f a
      let B := algebraMap ℂ _ η * (c * q.reducedFieldAngularRate (i := i) (j := j))
      (c • D) s = (B + ε) * s ∧ (c • D) s⁻¹ = (-B - ε) * s⁻¹ := by
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  let c := (f z) ^ n
  let α := c * q.reducedFieldAngularRate (i := i) (j := j)
  have hα : α ∈ f.toRingHom.range :=
    q.reducedField_scaledAngularRate_regular hij ho hc ht₀ hI f z n hPositions hRegular
  let B := algebraMap ℂ (q.ReducedPhaseFunctionField i j) η * α
  have hB : B ∈ f.toRingHom.range :=
    f.toRingHom.range.mul_mem ⟨algebraMap ℂ A η, f.commutes _⟩ hα
  have hReg : ∀ a, (c • D) (f a) ∈ f.toRingHom.range := hRegular
  have hTrans : ∃ d : Aˣ, (c • D) (f z) = f (d : A) := hTransverse
  exact exists_unit_field_derivation_equation_mod_uniformizer f hf (c • D) hReg z hz hTrans B hB N

end

end SaariVerification.NewtonianTrajectory
