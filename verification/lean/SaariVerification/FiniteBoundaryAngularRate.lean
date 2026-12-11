import SaariVerification.ReducedConservation

/-!
The scaled angular rate is regular at a finite boundary with a
nonzero reference edge. This follows from the inertia and angular
momentum identities in the moving frame.
-/
namespace SaariVerification

open scoped BigOperators

theorem scaled_angularRate_regular_of_positions
    {k A K ι : Type*} [Field k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]
    [Fintype ι] (f : A →ₐ[k] K) (D : Derivation k K K)
    {c ω : K} {I L : k} (hI₀ : I ≠ 0) (hc : c ∈ f.toRingHom.range)
    (x y vx vy : ι → K)
    (hX : ∀ i, x i ∈ f.toRingHom.range) (hY : ∀ i, y i ∈ f.toRingHom.range)
    (hDX : ∀ i, c * D (x i) ∈ f.toRingHom.range)
    (hDY : ∀ i, c * D (y i) ∈ f.toRingHom.range)
    (hKinX : ∀ i, D (x i) = vx i + ω * y i)
    (hKinY : ∀ i, D (y i) = vy i - ω * x i)
    (hI : (∑ i, (x i ^ 2 + y i ^ 2)) = algebraMap k K I)
    (hL : (∑ i, (x i * vy i - y i * vx i)) = algebraMap k K L) :
    c * ω ∈ f.toRingHom.range := by
  let R := f.toRingHom.range
  let S := ∑ i, (x i * (c * D (y i)) - y i * (c * D (x i)))
  have hS : S ∈ R := by
    apply R.sum_mem
    intro i _
    exact R.sub_mem (R.mul_mem (hX i) (hDY i)) (R.mul_mem (hY i) (hDX i))
  have hEq : S = c * (algebraMap k K L) - c * ω * (algebraMap k K I) := by
    rw [← hI, ← hL, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hKinX, hKinY]
    ring
  have hConst (a : k) : algebraMap k K a ∈ R := ⟨algebraMap k A a, f.commutes a⟩
  have hI_K : algebraMap k K I ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k K).injective).mpr hI₀
  have hSol : c * ω = (c * (algebraMap k K L) - S) / (algebraMap k K I) := by
    apply (eq_div_iff hI_K).mpr
    rw [hEq]
    ring
  rw [hSol, div_eq_mul_inv, ← map_inv₀ (algebraMap k K)]
  exact R.mul_mem (R.sub_mem (R.mul_mem hc (hConst L)) hS) (hConst I⁻¹)

end SaariVerification

namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option synthInstance.maxHeartbeats 160000

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)
  {i j : ι} [(q.reducedPhaseIdeal i j).IsPrime]

set_option maxHeartbeats 1400000 in
/-- The scaled frame angular rate has no pole at a finite boundary with
    regular reduced positions. -/
theorem reducedField_scaledAngularRate_regular (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (z : A) (n : ℕ)
    (hPositions : let v := q.reducedFieldCoordinate (i := i) (j := j)
      ∀ a, v (.inl (0, a)) ∈ f.toRingHom.range ∧ v (.inl (1, a)) ∈ f.toRingHom.range)
    (hRegular : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ a, (f z) ^ n * D (f a) ∈ f.toRingHom.range) :
    (f z) ^ n * q.reducedFieldAngularRate (i := i) (j := j) ∈ f.toRingHom.range := by
  letI : Nontrivial ι := nontrivial_of_ne i j hij
  let v := q.reducedFieldCoordinate (i := i) (j := j)
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  have hDerivative {x : q.ReducedPhaseFunctionField i j} (hx : x ∈ f.toRingHom.range) :
      (f z) ^ n * D x ∈ f.toRingHom.range := by
    obtain ⟨a, rfl⟩ := hx
    exact hRegular a
  obtain ⟨hInertia, hAngular, _⟩ := q.reducedField_invariants hij ho hc ht₀ hI
  exact scaled_angularRate_regular_of_positions f D
    (Complex.ofReal_ne_zero.mpr (q.moment_positive ht₀).ne')
    ⟨z ^ n, map_pow f z n⟩
    (fun a => v (.inl (0, a))) (fun a => v (.inl (1, a)))
    (fun a => v (.inl (2, a))) (fun a => v (.inl (3, a)))
    (fun a => (hPositions a).1) (fun a => (hPositions a).2)
    (fun a => hDerivative (hPositions a).1) (fun a => hDerivative (hPositions a).2)
    (fun a => (q.reducedField_kinematics hij ho hc ⟨t₀, ht₀⟩ a).1)
    (fun a => (q.reducedField_kinematics hij ho hc ⟨t₀, ht₀⟩ a).2)
    hInertia hAngular

set_option maxHeartbeats 1500000 in
omit [(q.reducedPhaseIdeal i j).IsPrime] in
/-- The velocity equations in the reference frame consist of Newtonian
    acceleration and the moving-frame term. -/
theorem reducedField_accelerations (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times)
    (hN : times.Nonempty) (a : ι) :
    let D := q.reducedPhaseFieldDerivation ho hc hN hij
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let ω := q.reducedFieldAngularRate (i := i) (j := j)
    (D (v (.inl (2, a))) = (∑ b, (v (.inl (0, b)) - v (.inl (0, a))) * v (.inr (a, b)) ^ 3)
      + ω * v (.inl (3, a))) ∧
    (D (v (.inl (3, a))) = (∑ b, (v (.inl (1, b)) - v (.inl (1, a))) * v (.inr (a, b)) ^ 3)
      - ω * v (.inl (2, a))) := by
  let L := q.ReducedPhaseFunctionField i j
  let J := Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j)
  let m := algebraMap (q.ReducedPhaseCoordinateRing i j) L
  let D := q.reducedPhaseFieldDerivation ho hc hN hij
  let X (k : Fin 4) (a : ι) := (MvPolynomial.X (.inl (k, a)) : PhasePolynomial (PhaseIndex ι))
  let W (a b : ι) := (MvPolynomial.X (.inr (a, b)) : PhasePolynomial (PhaseIndex ι))
  let Ω := (X 3 i - X 3 j) * W i j
  have hD (e : PhaseIndex ι) : D (m (J (MvPolynomial.X e))) =
      m (J (reducedPhaseVectorField i j e)) := by
    change q.reducedPhaseFieldDerivation ho hc hN hij (m (J (MvPolynomial.X e))) = _
    rw [q.reducedPhaseFieldDerivation_algebraMap, q.reducedPhaseDerivation_apply_mk, lieDerivative_X]
  constructor
  · have h := hD (.inl (2, a))
    change D (m (J (X 2 a))) =
      m (J ((∑ b, (X 0 b - X 0 a) * W a b ^ 3) + Ω * X 3 a)) at h
    change D (m (J (X 2 a))) =
      (∑ b, (m (J (X 0 b)) - m (J (X 0 a))) * m (J (W a b)) ^ 3) +
        (m (J (X 3 i)) - m (J (X 3 j))) * m (J (W i j)) * m (J (X 3 a))
    simpa only [Ω, map_add, map_sub, map_sum, map_mul, map_pow] using h
  · have h := hD (.inl (3, a))
    change D (m (J (X 3 a))) =
      m (J ((∑ b, (X 1 b - X 1 a) * W a b ^ 3) + Ω * (-X 2 a))) at h
    change D (m (J (X 3 a))) =
      (∑ b, (m (J (X 1 b)) - m (J (X 1 a))) * m (J (W a b)) ^ 3) -
        (m (J (X 3 i)) - m (J (X 3 j))) * m (J (W i j)) * m (J (X 2 a))
    simpa only [Ω, map_add, map_sub, map_sum, map_mul, map_pow, map_neg, mul_neg,
      sub_eq_add_neg] using h

end

end SaariVerification.NewtonianTrajectory
