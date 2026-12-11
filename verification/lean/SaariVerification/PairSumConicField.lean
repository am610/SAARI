import SaariVerification.Conic

namespace SaariVerification

open Polynomial

/-- A nondegenerate plane conic determines a point away from its base
point's first coordinate by the slope of the line through the base. -/
theorem pair_sum_conic_point_of_slope {F : Type*} [Field F] [CharZero F]
    (S Q a b c x y z : F) (hDim : 3 * Q - S ^ 2 ≠ 0)
    (hBaseS : a + b + c = S) (hBaseQ : a ^ 2 + b ^ 2 + c ^ 2 = Q)
    (hS : x + y + z = S) (hQ : x ^ 2 + y ^ 2 + z ^ 2 = Q) (hx : x ≠ a) :
    let t := (y - b) / (x - a)
    let A := 1 + t ^ 2 + (1 + t) ^ 2
    let B := a + t * b - (1 + t) * c
    A ≠ 0 ∧ x = a - 2 * B / A ∧ y = b + t * (x - a) ∧ z = c - (1 + t) * (x - a) := by
  intro t A B
  have hX : x - a ≠ 0 := sub_ne_zero.mpr hx
  have hY : y = b + t * (x - a) := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ hX]
    ring
  have hZ : z = c - (1 + t) * (x - a) := by linear_combination hS - hBaseS - hY
  have he : (x - a) * ((x - a) * A + 2 * B) = 0 := by
    rw [hY, hZ] at hQ
    dsimp only [A, B]
    linear_combination hQ - hBaseQ
  have hLine := (mul_eq_zero.mp he).resolve_left hX
  have hA : A ≠ 0 := by
    intro hZero
    have hB₀ : B = 0 := by
      rw [hZero, mul_zero, zero_add] at hLine
      exact (mul_eq_zero.mp hLine).resolve_left (by norm_num)
    have hAC : a - c = -t * (b - c) := by
      dsimp only [B] at hB₀
      linear_combination hB₀
    have hDisc : 3 * Q - S ^ 2 = 2 * ((a - c) ^ 2 - (a - c) * (b - c) + (b - c) ^ 2) := by
      rw [← hBaseS, ← hBaseQ]
      ring
    rw [hAC] at hDisc
    have hProd : 3 * Q - S ^ 2 = (b - c) ^ 2 * A := by
      dsimp only [A]
      linear_combination hDisc
    exact hDim (hProd.trans (by rw [hZero, mul_zero]))
  have hFirst : x - a = -2 * B / A := (eq_div_iff hA).mpr (by linear_combination hLine)
  exact ⟨hA, by linear_combination hFirst, hY, hZ⟩

/-- Two points of the pair-sum conic with the same finite slope from the
specified base point have the same three coordinates. -/
theorem pair_sum_conic_slope_injective {F : Type*} [Field F] [CharZero F]
    (S Q a b c x y z X Y Z : F) (hDim : 3 * Q - S ^ 2 ≠ 0)
    (hBaseS : a + b + c = S) (hBaseQ : a ^ 2 + b ^ 2 + c ^ 2 = Q)
    (hS : x + y + z = S) (hQ : x ^ 2 + y ^ 2 + z ^ 2 = Q) (hx : x ≠ a)
    (hS' : X + Y + Z = S) (hQ' : X ^ 2 + Y ^ 2 + Z ^ 2 = Q) (hX : X ≠ a)
    (ht : (y - b) / (x - a) = (Y - b) / (X - a)) : x = X ∧ y = Y ∧ z = Z := by
  obtain ⟨_, hₓ, hᵧ, h𝓏⟩ := pair_sum_conic_point_of_slope S Q a b c x y z hDim hBaseS hBaseQ hS hQ hx
  obtain ⟨_, hₓ', hᵧ', h𝓏'⟩ := pair_sum_conic_point_of_slope S Q a b c X Y Z hDim hBaseS hBaseQ hS' hQ' hX
  rw [ht] at hₓ hᵧ h𝓏
  have he : x = X := hₓ.trans hₓ'.symm
  rw [he] at hᵧ h𝓏
  exact ⟨he, hᵧ.trans hᵧ'.symm, h𝓏.trans h𝓏'.symm⟩

set_option maxHeartbeats 5700000 in
/-- The actual signed lengths cannot lie over the normalized conic
produced by constant complementary potentials and cancellation at infinity. -/
theorem pair_sum_conic_gram_false {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
    {a b c S Q : ℝ} (ha : 4 < a) (hb : 4 < b) (hc : 4 < c)
    (hs : a + b + c = S) (hq : a ^ 2 + b ^ 2 + c ^ 2 = Q) (hnd : S ^ 2 < 3 * Q)
    (r₁ r₂ r₃ b₁ b₂ b₃ : K) :
    let m := algebraMap ℂ K
    let x := r₁ + b₁
    let y := r₂ + b₂
    let z := r₃ + b₃
    r₁ * b₁ = x → r₂ * b₂ = y → r₃ * b₃ = z →
    x + y + z = m (S : ℂ) → x ^ 2 + y ^ 2 + z ^ 2 = m (Q : ℂ) →
    x ∉ Set.range m → doubledGram (r₁ ^ 2) (r₂ ^ 2) (r₃ ^ 2) (b₃ ^ 2) (b₂ ^ 2) (b₁ ^ 2) = 0 → False := by
  intro m x y z h₁ h₂ h₃ hS hQ hNC hGram
  obtain ⟨X, Y, Z, hSr, hQr, ⟨a₀, b₀, c₀, u₀, hBaseS, hBaseQ, hXr, hParam⟩, hDisc⟩ :=
    conic_discriminant_nonsquare_with_base ha hb hc hs hq hnd
  have hN : (3 * (Q : ℂ) - (S : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hnd) : (3 * Q - S ^ 2) ≠ 0)
  have hN' : 3 * m (Q : ℂ) - m (S : ℂ) ^ 2 ≠ 0 := by
    simpa only [map_sub, map_mul, map_ofNat, map_pow] using (map_ne_zero_iff m m.injective).mpr hN
  have hBa : m a₀ + m b₀ + m c₀ = m (S : ℂ) := by simpa only [map_add] using congrArg m hBaseS
  have hBb : m a₀ ^ 2 + m b₀ ^ 2 + m c₀ ^ 2 = m (Q : ℂ) := by
    simpa only [map_add, map_pow] using congrArg m hBaseQ
  have hx : x ≠ m a₀ := fun he => hNC ⟨a₀, he.symm⟩
  let t := (y - m b₀) / (x - m a₀)
  let τ := t - m u₀
  have hτ : τ ∉ Set.range m := by
    rintro ⟨v, hv⟩
    have ht : t = m (v + u₀) := by
      rw [map_add, hv]
      dsimp only [τ]
      ring
    obtain ⟨_, hFirst, _, _⟩ := pair_sum_conic_point_of_slope
      (m (S : ℂ)) (m (Q : ℂ)) (m a₀) (m b₀) (m c₀) x y z hN' hBa hBb hS hQ hx
    change x = m a₀ - 2 * (m a₀ + t * m b₀ - (1 + t) * m c₀) / (1 + t ^ 2 + (1 + t) ^ 2) at hFirst
    apply hNC
    refine ⟨a₀ - 2 * (a₀ + (v + u₀) * b₀ - (1 + (v + u₀)) * c₀) /
      (1 + (v + u₀) ^ 2 + (1 + (v + u₀)) ^ 2), ?_⟩
    simpa only [← ht, map_sub, map_div₀, map_mul, map_add, map_pow, map_one, map_ofNat] using hFirst.symm
  let e : ℂ[X] →ₐ[ℂ] K := aeval τ
  have he : Function.Injective e := by
    apply transcendental_iff_injective.mp
    intro hAlgebraic
    have hI := hAlgebraic.isIntegral
    have hDegree := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hI)
    have h := minpoly.aeval ℂ τ
    rw [eq_X_add_C_of_degree_eq_one hDegree, minpoly.monic hI, C_1, one_mul, map_add, aeval_X, aeval_C] at h
    apply hτ
    refine ⟨-(minpoly ℂ τ).coeff 0, ?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left h).symm
  let f : RatFunc ℂ →ₐ[ℂ] K := IsFractionRing.liftAlgHom he
  have hFX : f RatFunc.X = τ := by
    change f (algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X) = _
    exact (IsFractionRing.lift_algebraMap (K := RatFunc ℂ) he Polynomial.X).trans (aeval_X τ)
  have hC (v : ℂ) : f (RatFunc.C v) = m v := f.commutes v
  have hSF : f X + f Y + f Z = m (S : ℂ) := by simpa only [map_add, hC] using congrArg f hSr
  have hQF : f X ^ 2 + f Y ^ 2 + f Z ^ 2 = m (Q : ℂ) := by
    simpa only [map_add, map_pow, hC] using congrArg f hQr
  have hXF : f X ≠ m a₀ := fun h => hXr (f.injective (h.trans (hC a₀).symm))
  have ht : t = (f Y - m b₀) / (f X - m a₀) := by
    have h := congrArg f hParam
    simp only [map_sub, map_div₀, hC, hFX] at h
    change _ = t - m u₀ at h
    linear_combination -h
  obtain ⟨hX, hY, hZ⟩ := pair_sum_conic_slope_injective (m (S : ℂ)) (m (Q : ℂ)) (m a₀) (m b₀) (m c₀)
    x y z (f X) (f Y) (f Z) hN' hBa hBb hS hQ hx hSF hQF hXF ht
  exact normalized_pair_gram_obstruction f.toRingHom X Y Z r₁ r₂ r₃ b₁ b₂ b₃
    hDisc hX hY hZ h₁ h₂ h₃ hGram

end SaariVerification
