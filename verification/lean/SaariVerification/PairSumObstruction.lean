import SaariVerification.PairSumQuadric

/-!
The complementary Gram relation obstructs a quadric with two
independent parameters when the complementary partial potentials
are constant.
-/
namespace SaariVerification

noncomputable section

open Polynomial

private theorem same_circular_coordinates {K : Type*} [Field K] [CharZero K]
    {i v a b c d : K} (hi : i ^ 2 = -1) (hv : v ≠ 0)
    (h₁ : a + i * b = v) (h₂ : c + i * d = v)
    (hq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) : a = c ∧ b = d := by
  have hneg : v * (a - i * b) = v * (c - i * d) := by
    linear_combination -(a - i * b) * h₁ + (c - i * d) * h₂ -
      (b ^ 2 - d ^ 2) * hi + hq
  have he := mul_left_cancel₀ hv hneg
  have ha : a = c := by linear_combination (h₁ - h₂ + he) / 2
  have hmul : i * (b - d) = 0 := by linear_combination h₁ - h₂ - ha
  have hi₀ : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  exact ⟨ha, sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hi₀)⟩

/-- The Gram equation rules out constant complementary partial potentials
    if the two parameters of the pair-sum quadric are transcendental
    in succession. -/
theorem pairSumQuadric_gram_obstruction {F K : Type*} [Field F] [Field K] [CharZero K]
    [Algebra ℂ F] [Algebra ℂ K] [Algebra F K] [IsScalarTower ℂ F K]
    {u : F} (hu : Transcendental ℂ u)
    {c₁ c₂ c₃ I : ℝ} (hc₁ : c₁ ≠ 0)
    (r₁ r₂ r₃ b₁ b₂ b₃ : K)
    (h₁ : r₁ * b₁ = algebraMap ℂ K c₁ * (r₁ + b₁))
    (h₂ : r₂ * b₂ = algebraMap ℂ K c₂ * (r₂ + b₂))
    (h₃ : r₃ * b₃ = algebraMap ℂ K c₃ * (r₃ + b₃))
    (hg : doubledGram (r₁ ^ 2) (r₂ ^ 2) (r₃ ^ 2) (b₃ ^ 2) (b₂ ^ 2) (b₁ ^ 2) = 0)
    (ht : Transcendental F (r₁ + b₁))
    (hQ : (r₁ + b₁ - algebraMap ℂ K c₁) ^ 2 +
      (r₂ + b₂ - algebraMap ℂ K c₂) ^ 2 +
      (r₃ + b₃ - algebraMap ℂ K c₃) ^ 2 =
      algebraMap ℂ K ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ))
    (hU : r₂ + b₂ - algebraMap ℂ K c₂ +
      algebraMap ℂ K Complex.I * (r₃ + b₃ - algebraMap ℂ K c₃) = algebraMap F K u) :
    False := by
  let g : F[X] →ₐ[F] K := aeval (r₁ + b₁)
  have hg₀ : Function.Injective g := transcendental_iff_injective.mp ht
  let f : RatFunc F →ₐ[F] K := IsFractionRing.liftAlgHom hg₀
  let c : ℂ →+* RatFunc F := RatFunc.C.comp (algebraMap ℂ F)
  have hX : f RatFunc.X = r₁ + b₁ := by
    rw [← RatFunc.algebraMap_X]
    exact (IsFractionRing.lift_algebraMap (K := RatFunc F) hg₀ X).trans (aeval_X _)
  have hfC (v : F) : f (RatFunc.C v) = algebraMap F K v := f.commutes v
  have hc (v : ℂ) : f (c v) = algebraMap ℂ K v := by
    rw [RingHom.comp_apply, hfC, ← IsScalarTower.algebraMap_apply]
  obtain ⟨x, y, z, hx, hu', hQ', hns⟩ := pairSumQuadric_discriminant_nonsquare u hu
    (c₂ := c₂) (c₃ := c₃) (I := I) hc₁
  change y - c c₂ + c Complex.I * (z - c c₃) = RatFunc.C u at hu'
  change (x - c c₁) ^ 2 + (y - c c₂) ^ 2 + (z - c c₃) ^ 2 =
    c ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ) at hQ'
  change ¬ IsSquare (x * (x - 4 * c c₁) * (y * (y - 4 * c c₂)) *
    (z * (z - 4 * c c₃))) at hns
  have hx' : f x = r₁ + b₁ := hx ▸ hX
  have hU' : f y - algebraMap ℂ K c₂ +
      algebraMap ℂ K Complex.I * (f z - algebraMap ℂ K c₃) = algebraMap F K u := by
    simpa only [map_add, map_sub, map_mul, hc, hfC] using congrArg f hu'
  have hQ'' : (r₁ + b₁ - algebraMap ℂ K c₁) ^ 2 +
      (f y - algebraMap ℂ K c₂) ^ 2 + (f z - algebraMap ℂ K c₃) ^ 2 =
      algebraMap ℂ K ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ) := by
    simpa only [map_add, map_sub, map_pow, hc, hx'] using congrArg f hQ'
  have hi : (algebraMap ℂ K Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hU₀ : algebraMap F K u ≠ 0 := by
    apply (map_ne_zero_iff _ (algebraMap F K).injective).mpr
    intro h
    apply X_ne_zero (R := ℂ)
    apply transcendental_iff_injective.mp hu
    simpa only [aeval_X, map_zero] using h
  have hab :
      (r₂ + b₂ - algebraMap ℂ K c₂) ^ 2 + (r₃ + b₃ - algebraMap ℂ K c₃) ^ 2 =
      (f y - algebraMap ℂ K c₂) ^ 2 + (f z - algebraMap ℂ K c₃) ^ 2 := by
    linear_combination hQ - hQ''
  obtain ⟨hy, hz⟩ := same_circular_coordinates hi hU₀ hU hU' hab
  have hy' : r₂ + b₂ = f y := by linear_combination hy
  have hz' : r₃ + b₃ = f z := by linear_combination hz
  have hn : x * y * z ≠ 0 := by
    simpa only [mul_ne_zero_iff, and_assoc] using
      (show x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 from by
        refine ⟨?_, ?_, ?_⟩
        · intro h
          apply hns
          simp [h]
        · intro h
          apply hns
          simp [h]
        · intro h
          apply hns
          simp [h])
  apply hns
  apply gram_square_in_base f.toRingHom x y z (c c₁) (c c₂) (c c₃)
    r₁ r₂ r₃ b₁ b₂ b₃ hx'.symm hy' hz' hn
  · change r₁ * b₁ = f (c c₁) * (r₁ + b₁)
    rwa [hc]
  · change r₂ * b₂ = f (c c₂) * (r₂ + b₂)
    rwa [hc]
  · change r₃ * b₃ = f (c c₃) * (r₃ + b₃)
    rwa [hc]
  · exact hg

end
end SaariVerification
