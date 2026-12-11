import SaariVerification.FiniteCubicTrianglePhysicalChart
import SaariVerification.FiniteTriangleEliminationInput

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

/-- Reciprocals of the leading signed lengths in the cyclic inner edge order. -/
def finiteTriangleLeadingReciprocals {K : Type*} [Field K] (N : ℕ) (l : Fin 4 → Fin 4 → K⟦X⟧) :
    Fin 3 → K := fun i =>
  (coeff K (N / 2) ((![l 1 2, l 2 3, l 3 1] : Fin 3 → K⟦X⟧) i))⁻¹

set_option maxRecDepth 4700 in
set_option maxHeartbeats 13600000 in
/-- At a finite nontrue triangle, a nonrigid physical orbit supplies an
admissible noncubic conic seed and its unnormalized leading reciprocals. -/
theorem exists_noncubic_physical_elimination_input_with_leading_reciprocals
    {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (ho : IsOpen times) (hc : IsPreconnected times) (hCenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation) (Jc : ℂ) (hJc : Jc ^ 2 = (-2 * Complex.I * (q.angular t₀ : ℂ)) ^ 2)
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K] (N : ℕ) (d : K) (hd : d ≠ 0) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C d) (0 : Derivation ℂ K K)
    ∀ S : FiniteLaurentNewtonianSystem ℂ K D (q.moment t₀ : ℂ)
      Jc (q.potential t₀ : ℂ),
      (∀ i j : Fin 3, i ≠ j → IsUnit (S.x i.succ - S.x j.succ)) →
      (∀ i j : Fin 3, i ≠ j → ρ (S.length i.succ j.succ) = 0) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      ∃ (x y ζ : Fin 3 → K) (s h ℓ : K), IsNormalizedNoncubicTriangle x y ζ ∧
        (∃ b : Kˣ, ∀ i, finiteTriangleLeadingReciprocals N S.length i = (b : K) * ζ i) ∧
        let c := (x 2 - x 0) / (x 2 - x 1)
        let u := (2 * c * s - c * s ^ 2 - 1) / (1 - c * s ^ 2)
        let v := (1 + c * s ^ 2 - 2 * s) / (1 - c * s ^ 2)
        let b := (u ^ 2 - 1) / (x 2 - x 0)
        let a := x 2 + b⁻¹
        h ≠ 0 ∧ 1 - c * s ^ 2 ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ b ≠ 0 ∧ a ≠ 0 ∧
        TriangleJetSeed.secondPlusDeterminant y ζ ≠ 0 ∧
        ∀ j : ℕ, 0 < j → TriangleJetCoefficients.potentialCoeff
          (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x y ζ s h ℓ) (j + 1)) j = 0 := by
  intro t ρ D S hLarge hZero hOuter
  let A := K⟦X⟧
  let I := (q.moment t₀ : ℂ)
  let J := Jc
  let U := (q.potential t₀ : ℂ)
  obtain ⟨g, T, Q, hQ, hβ, hX0, hY0, _, b, hInner⟩ :=
    FiniteLaurentNewtonianSystem.exists_normalized_centered_triangle N d hd I J U S hLarge hZero hOuter
  let I' := ((g : K) ^ 2) ^ 2 * algebraMap ℂ K I
  let J' := (g : K) * algebraMap ℂ K J
  let U' := ((g : K) ^ 2)⁻¹ * algebraMap ℂ K U
  let x := ρ ∘ Q.x
  let y := ρ ∘ Q.y
  let β (i : Fin 3) := ρ (Q.u i : A)
  let ζ (i : Fin 3) := (β i)⁻¹
  let r (i : Fin 3) := ρ (Q.e i : A)
  let s := (r 1 / r 2 - 1) / (r 0 / r 2 - 1)
  let ℓ := -(algebraMap K K J') / 2
  have hMoment : I ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (q.moment_positive ht₀))
  have hI' : I' ≠ 0 := mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ g.ne_zero))
    ((map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr hMoment)
  have hQ' : ζ 0 * ζ 1 + ζ 1 * ζ 2 + ζ 2 * ζ 0 ≠ 0 := by
    exact q.finite_cubic_triangle_physical_chart_false_with_angular_sign ho hc hCenter ht₀ hI hn Jc hJc g T Q hQ hβ hX0 hY0
  have hR := FiniteLaurentNewtonianSystem.CenteredTriangle.jet_profiles (1 / 2 : K)
    (by norm_num) I' J' U' T Q hQ
  have hAlt := hR.2.resolve_left hQ'
  have hDiff (p : Fin 3 → A) :
      ρ ∘ triangleCircularDifferences p = triangleCircularDifferences (ρ ∘ p) :=
    funext fun i => map_triangle_circular_differences ρ.toAddMonoidHom p i
  rw [hDiff, hDiff] at hAlt
  have hSq (i : Fin 3) : (ζ i)⁻¹ ^ 2 = triangleEdgeProduct x y i := by
    change (β i)⁻¹⁻¹ ^ 2 = _
    rw [inv_inv]
    have h := congrArg ρ (Q.inner_square i)
    rwa [map_pow, map_triangle_edge_product] at h
  have hX : ∑ i, x i = 0 := by simpa only [x, Function.comp_apply, map_sum, map_zero] using congrArg ρ Q.centered_x
  have hY : ∑ i, y i = 0 := by simpa only [y, Function.comp_apply, map_sum, map_zero] using congrArg ρ Q.centered_y
  have hζ₀ : ζ 0 = 1 := by change (ρ (Q.u 0 : A))⁻¹ = 1; rw [hβ, inv_one]
  have hProfile : IsNormalizedNoncubicTriangle x y ζ :=
    ⟨ζ 1, triangle_noncubic_columns_eq_parameters ζ x y hζ₀ hR.1 hX hY hX0 hY0 hSq hAlt⟩
  have hd := FiniteLaurentNewtonianSystem.CenteredTriangle.noncubic_seed_determinant_ne_zero I' J' U' T Q hQ hQ'
  have hForce : triangleWeightedForce (fun i => ζ i ^ 3) y = triangleNewtonForce β y := by
    funext i
    fin_cases i <;> simp only [triangleWeightedForce, triangleNewtonForce, ζ, div_eq_mul_inv, inv_pow]
  have hd' : TriangleJetSeed.secondPlusDeterminant y ζ ≠ 0 := by
    dsimp only [TriangleJetSeed.secondPlusDeterminant]
    rwa [hForce]
  obtain ⟨hh, hDen, hu, hv, hb, ha, hC⟩ := TriangleJetSeed.conic_potentialCoeff_eq_zero I' J' U' hI' T Q hQ hd
  have hRaw (i : Fin 3) : finiteTriangleLeadingReciprocals N S.length i = (b : K) * ζ i := by
    change (coeff K (N / 2) ((![S.length 1 2, S.length 2 3, S.length 3 1] : Fin 3 → A) i))⁻¹ =
      (b : K) * (ρ (Q.u i : A))⁻¹
    rw [hInner i, mul_inv_rev, mul_comm _ (b : K)⁻¹, ← mul_assoc, mul_inv_cancel₀ b.ne_zero, one_mul]
  exact ⟨x, y, ζ, s, r 2, ℓ, hProfile, ⟨b, hRaw⟩, hh, hDen, hu, hv, hb, ha, hd', hC⟩

/-- At a finite nontrue triangle, a nonrigid physical orbit supplies an
admissible noncubic conic seed satisfying every positive potential jet. -/
theorem exists_noncubic_physical_elimination_input_with_angular_sign
    {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (ho : IsOpen times) (hc : IsPreconnected times) (hCenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation) (Jc : ℂ) (hJc : Jc ^ 2 = (-2 * Complex.I * (q.angular t₀ : ℂ)) ^ 2)
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K] (N : ℕ) (d : K) (hd : d ≠ 0) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C d) (0 : Derivation ℂ K K)
    ∀ S : FiniteLaurentNewtonianSystem ℂ K D (q.moment t₀ : ℂ)
      Jc (q.potential t₀ : ℂ),
      (∀ i j : Fin 3, i ≠ j → IsUnit (S.x i.succ - S.x j.succ)) →
      (∀ i j : Fin 3, i ≠ j → ρ (S.length i.succ j.succ) = 0) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      ∃ (x y ζ : Fin 3 → K) (s h ℓ : K), IsNormalizedNoncubicTriangle x y ζ ∧
        let c := (x 2 - x 0) / (x 2 - x 1)
        let u := (2 * c * s - c * s ^ 2 - 1) / (1 - c * s ^ 2)
        let v := (1 + c * s ^ 2 - 2 * s) / (1 - c * s ^ 2)
        let b := (u ^ 2 - 1) / (x 2 - x 0)
        let a := x 2 + b⁻¹
        h ≠ 0 ∧ 1 - c * s ^ 2 ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ b ≠ 0 ∧ a ≠ 0 ∧
        TriangleJetSeed.secondPlusDeterminant y ζ ≠ 0 ∧
        ∀ j : ℕ, 0 < j → TriangleJetCoefficients.potentialCoeff
          (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x y ζ s h ℓ) (j + 1)) j = 0 := by
  intro t ρ D S hLarge hZero hOuter
  obtain ⟨x, y, ζ, s, h, ℓ, hProfile, _, hJets⟩ :=
    q.exists_noncubic_physical_elimination_input_with_leading_reciprocals ho hc hCenter ht₀ hI hn
      Jc hJc N d hd S hLarge hZero hOuter
  exact ⟨x, y, ζ, s, h, ℓ, hProfile, hJets⟩

/-- The positive angular sign gives the original circular orientation. -/
theorem exists_noncubic_physical_elimination_input
    {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (ho : IsOpen times) (hc : IsPreconnected times) (hCenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation)
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K] (N : ℕ) (d : K) (hd : d ≠ 0) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C d) (0 : Derivation ℂ K K)
    ∀ S : FiniteLaurentNewtonianSystem ℂ K D (q.moment t₀ : ℂ)
      (-2 * Complex.I * (q.angular t₀ : ℂ)) (q.potential t₀ : ℂ),
      (∀ i j : Fin 3, i ≠ j → IsUnit (S.x i.succ - S.x j.succ)) →
      (∀ i j : Fin 3, i ≠ j → ρ (S.length i.succ j.succ) = 0) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      ∃ (x y ζ : Fin 3 → K) (s h ℓ : K), IsNormalizedNoncubicTriangle x y ζ ∧
        let c := (x 2 - x 0) / (x 2 - x 1)
        let u := (2 * c * s - c * s ^ 2 - 1) / (1 - c * s ^ 2)
        let v := (1 + c * s ^ 2 - 2 * s) / (1 - c * s ^ 2)
        let b := (u ^ 2 - 1) / (x 2 - x 0)
        let a := x 2 + b⁻¹
        h ≠ 0 ∧ 1 - c * s ^ 2 ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ b ≠ 0 ∧ a ≠ 0 ∧
        TriangleJetSeed.secondPlusDeterminant y ζ ≠ 0 ∧
        ∀ j : ℕ, 0 < j → TriangleJetCoefficients.potentialCoeff
          (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x y ζ s h ℓ) (j + 1)) j = 0 := by
  exact q.exists_noncubic_physical_elimination_input_with_angular_sign ho hc hCenter ht₀ hI hn
    (-2 * Complex.I * (q.angular t₀ : ℂ)) rfl N d hd

end

end SaariVerification.NewtonianTrajectory
