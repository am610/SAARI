import SaariVerification.FiniteCubicTriangleChartInertia
import SaariVerification.FiniteCubicTrianglePhysicalExterior

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxHeartbeats 9700000 in
/-- The normalized finite nontrue triangle of a nonrigid physical orbit
has a noncubic reciprocal profile. -/
theorem finite_cubic_triangle_physical_chart_false_with_angular_sign
    {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (ho : IsOpen times) (hc : IsPreconnected times) (hCenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation) (Jc : ℂ) (hJc : Jc ^ 2 = (-2 * Complex.I * (q.angular t₀ : ℂ)) ^ 2)
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K] (h : Kˣ) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation K K K)
    let f := algebraMap ℂ K
    let I := ((h : K) ^ 2) ^ 2 * f (q.moment t₀ : ℂ)
    let J := (h : K) * f Jc
    let U := ((h : K) ^ 2)⁻¹ * f (q.potential t₀ : ℂ)
    ∀ (S : FiniteLaurentNewtonianSystem K K D I J U) (P : S.CenteredTriangle), P.n = 1 →
      let β (i : Fin 3) := ρ (P.u i : A)
      β 0 = 1 → ρ (P.x 1) - ρ (P.x 0) = 1 → ρ (P.y 1) - ρ (P.y 0) = 1 →
      (β 0)⁻¹ * (β 1)⁻¹ + (β 1)⁻¹ * (β 2)⁻¹ + (β 2)⁻¹ * (β 0)⁻¹ = 0 →
      False := by
  intro A t ρ D f I J U S P hOrder β hβ hdX hdY hPair
  let K₀ := q.moment t₀ * q.potential t₀ ^ 2
  let J₀ := q.potential t₀ * q.angular t₀ ^ 2
  have hK₀ : 54 ≤ K₀ := q.four_body_invariant_bound hCenter ht₀
  obtain ⟨hJ₀, hJK⟩ := q.nonrigid_invariant_range ho hc ht₀ hI hn
  have hJ₀' : 0 ≤ J₀ := hJ₀
  have hJK' : J₀ ≤ K₀ := hJK.le
  have hK : I * U ^ 2 = f (K₀ : ℂ) := by
    have hh : (h : K) ≠ 0 := h.ne_zero
    dsimp only [I, U, K₀]
    push_cast
    rw [map_mul f, map_pow f]
    field_simp [hh]
    <;> ring
  have hI₀ : I ≠ 0 := by
    have hf : f (K₀ : ℂ) ≠ 0 :=
      (map_ne_zero_iff f (algebraMap ℂ K).injective).mpr (Complex.ofReal_ne_zero.mpr (by linarith))
    exact left_ne_zero_of_mul (hK.trans_ne hf)
  let ell : K := -J / 2
  have hJ : -(ell ^ 2) * U = f (J₀ : ℂ) := by
    have hh : (h : K) ≠ 0 := h.ne_zero
    have hi : f Complex.I ^ 2 = -1 := by rw [← map_pow f, Complex.I_sq, map_neg f, map_one f]
    have hℓ : ell ^ 2 = -((h : K) ^ 2 * f (q.angular t₀ : ℂ) ^ 2) := by
      dsimp only [ell, J]
      rw [div_pow, neg_sq, mul_pow, ← map_pow f, hJc]
      simp only [mul_pow, map_mul f, map_pow f, map_neg f, map_ofNat f, hi]
      ring
    rw [hℓ]
    dsimp only [U, J₀]
    push_cast
    rw [map_mul f, map_pow f]
    field_simp [hh]
    <;> ring
  obtain ⟨_, _, _, _, hx, hCubes, _⟩ :=
    FiniteLaurentNewtonianSystem.CenteredTriangle.cubic_leading_coefficients I J U S P hOrder hβ hdX hdY hPair
  obtain ⟨ha, hb, hMoment, he, hU, hEnergy⟩ :=
    FiniteLaurentNewtonianSystem.CenteredTriangle.cubic_exterior_conserved_values I J U hI₀
      S P hOrder hβ hdX hdY hPair
  let x := ρ ∘ P.x
  let w (i : Fin 3) := (ρ (P.e i : A))⁻¹
  have hX : ∑ i, x i = 0 := by
    simpa only [x, Function.comp_apply, map_sum, map_zero] using congrArg ρ P.centered_x
  have hId (a : K) : algebraMap K K a = a := rfl
  simp only [hId] at hMoment hU hEnergy
  exact finite_cubic_triangle_physical_exterior_false_over (4 * ρ P.wPlus) (4 * ρ P.wMinus)
    ha hb x w (hx 0) hX hCubes I ell U hMoment he hU hEnergy K₀ J₀ hK₀ hJ₀' hJK' hK hJ

/-- The physical circular orientation is the positive angular sign. -/
theorem finite_cubic_triangle_physical_chart_false
    {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (ho : IsOpen times) (hc : IsPreconnected times) (hCenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation)
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K] (h : Kˣ) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation K K K)
    let f := algebraMap ℂ K
    let I := ((h : K) ^ 2) ^ 2 * f (q.moment t₀ : ℂ)
    let J := (h : K) * f (-2 * Complex.I * (q.angular t₀ : ℂ))
    let U := ((h : K) ^ 2)⁻¹ * f (q.potential t₀ : ℂ)
    ∀ (S : FiniteLaurentNewtonianSystem K K D I J U) (P : S.CenteredTriangle), P.n = 1 →
      let β (i : Fin 3) := ρ (P.u i : A)
      β 0 = 1 → ρ (P.x 1) - ρ (P.x 0) = 1 → ρ (P.y 1) - ρ (P.y 0) = 1 →
      (β 0)⁻¹ * (β 1)⁻¹ + (β 1)⁻¹ * (β 2)⁻¹ + (β 2)⁻¹ * (β 0)⁻¹ = 0 →
      False := by
  exact q.finite_cubic_triangle_physical_chart_false_with_angular_sign ho hc hCenter ht₀ hI hn
    (-2 * Complex.I * (q.angular t₀ : ℂ)) rfl h

end

end SaariVerification.NewtonianTrajectory
