import SaariVerification.InfinityAdjacentTangentLengths
import SaariVerification.ReducedAdjacentReciprocals
import SaariVerification.ReducedCircularAcceleration
import SaariVerification.ReducedScaledCircularResidues

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open scoped BigOperators

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 15000000 in
/-- A tangent infinite four-pole chart is excluded in a reduced
frame whose reference length has maximal pole order. -/
theorem reducedField_tangent_adjacent_four_poles_false
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A B₀ : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    [CommRing B₀] [IsDomain B₀] [Algebra ℂ B₀] [Algebra.FiniteType ℂ B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower ℂ B₀ (IsLocalRing.ResidueField A)]
    (D₀ : Derivation ℂ A A)
    (d₀ : Derivation ℂ (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ u, d₀ (IsLocalRing.residue A u) = IsLocalRing.residue A (D₀ u))
    (hDim : Algebra.trdeg ℂ (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (m : ℤ) (c : A) (n : ℕ) (hn : 0 < n) (r : Fin 6 → A)
    (a b pivot : Fin 6) (hab : a ≠ b)
    (hAdj : (fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2) :
    let F := q.ReducedPhaseFunctionField i j
    let f := algebraMap A F
    let g := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    (∀ u, f (D₀ u) = f z ^ m * D (f u)) → D₀ z = z * c →
    (∀ e, f (r e) = f z ^ n * g (q.signedLength e)) →
    (∃ v : Aˣ, f (v : A) = f z ^ n * g (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))) →
    (∀ e, e ≠ a → e ≠ b → IsUnit (r e)) →
    (∃ u : A, IsLocalRing.residue A u = 0 ∧ f u = g (q.signedLength a)) →
    (∃ v : A, IsLocalRing.residue A v = 0 ∧ f v = g (q.signedLength b)) →
    (∃ e, d₀ (IsLocalRing.residue A (r e) / IsLocalRing.residue A (r pivot)) ≠ 0) → False := by
  intro F f g D hReg hTan hr hRef hUnits ha hb hVar
  let ℓ (e : Fin 6) := g (q.signedLength e)
  let v := q.reducedFieldCoordinate (i := i) (j := j)
  let ω := algebraMap ℂ F Complex.I * q.reducedFieldAngularRate (i := i) (j := j)
  let w (a b : Fin 4) := v (.inr (a, b))
  have hf := IsFractionRing.injective A F
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzρ : IsLocalRing.residue A z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr
    (hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z)
  obtain ⟨x, y, hx, hy, hSq, hX, hY, hI'⟩ :=
    q.reducedField_scaled_circular_residue_data hij ho hc ht₀ hcenter hI z hzρ n hn r hr hRef
  have hU : ∀ t ∈ times, q.potential t = q.potential t₀ :=
    fun t ht => (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  have hPot : (∑ e, (ℓ e)⁻¹) = algebraMap ℂ F (q.potential t₀ : ℂ) := by
    have he := congrArg g (q.signedLength_inverse_sum ht₀ hU)
    simpa only [ℓ, map_sum, map_inv₀, g.commutes] using he
  have hNonzero : (q.potential t₀ : ℂ) ≠ 0 := by
    exact_mod_cast (q.potential_positive ht₀).ne'
  have hLift (e : Fin 6) (h : ∃ u : A, IsLocalRing.residue A u = 0 ∧ f u = ℓ e) :
      ∃ u : A, u ≠ 0 ∧ IsLocalRing.residue A u = 0 ∧ f u = ℓ e := by
    obtain ⟨u, hρ, hu⟩ := h
    refine ⟨u, ?_, hρ, hu⟩
    intro hZero
    rw [hZero, map_zero] at hu
    exact ((map_ne_zero_iff g g.injective).mpr (q.signedLength_ne_zero ht₀ e)) hu.symm
  have hW (e : Fin 6) : w (fourPairs e).1 (fourPairs e).2 = (ℓ e)⁻¹ := by
    have hPairs : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
    have he : ℓ e = (w (fourPairs e).1 (fourPairs e).2)⁻¹ :=
      q.signedDistance_eq_inverse_reducedReciprocal hij (hPairs e)
    rw [he, inv_inv]
  have hSym (a b : Fin 4) : w a b = w b a := by
    by_cases h : a = b
    · rw [h]
    · exact q.reducedReciprocal_comm hij h
  have hInv : f z ^ (-(n : ℤ)) * f z ^ n = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hz₀)]
  have hPlus (a : Fin 4) :
      f z ^ (-(n : ℤ)) * f (x a) = v (.inl (0, a)) + algebraMap ℂ F Complex.I * v (.inl (1, a)) := by
    have he : f (x a) = f z ^ n * (v (.inl (0, a)) + Complex.I • v (.inl (1, a))) := hx a
    rw [he, ← mul_assoc, hInv, one_mul, Algebra.smul_def]
  have hMinus (a : Fin 4) :
      f z ^ (-(n : ℤ)) * f (y a) = v (.inl (0, a)) + algebraMap ℂ F (-Complex.I) * v (.inl (1, a)) := by
    have he : f (y a) = f z ^ n * (v (.inl (0, a)) - Complex.I • v (.inl (1, a))) := hy a
    rw [he, ← mul_assoc, hInv, one_mul, Algebra.smul_def, map_neg, neg_mul, sub_eq_add_neg]
  refine infinity_adjacent_tangent_false_of_lengths (B₀ := B₀) D D₀ d₀ hd₀ hDim hz c m n hn ω
    x y w ℓ r a b pivot hab hAdj (q.potential t₀ : ℂ) hNonzero
    hReg hTan hX hY hI' hr hSq hUnits (hLift a ha) (hLift b hb) hPot hVar hSym
    (q.reducedField_reciprocal_diagonal) hW ?_ ?_
  · intro a
    let X (b : Fin 4) := f z ^ (-(n : ℤ)) * f (x b)
    let T (b : F) := D b + ω * b
    change T (T (X a)) = ∑ b, (X b - X a) * w a b ^ 3
    simp only [X, hPlus]
    exact q.reducedField_circular_covariant_acceleration hij ho hc ⟨t₀, ht₀⟩ Complex.I Complex.I_sq a
  · intro a
    let Y (b : Fin 4) := f z ^ (-(n : ℤ)) * f (y b)
    let T (b : F) := D b + (-ω) * b
    change T (T (Y a)) = ∑ b, (Y b - Y a) * w a b ^ 3
    simp only [Y, hMinus, T]
    have hη : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    have hω : algebraMap ℂ F (-Complex.I) * q.reducedFieldAngularRate (i := i) (j := j) = -ω := by
      rw [map_neg, neg_mul]
    rw [← hω]
    exact q.reducedField_circular_covariant_acceleration hij ho hc ⟨t₀, ht₀⟩ (-Complex.I) hη a

end

end SaariVerification.NewtonianTrajectory
