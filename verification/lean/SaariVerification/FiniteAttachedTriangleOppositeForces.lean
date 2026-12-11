import SaariVerification.FiniteAttachedTriangleScaledForces
import SaariVerification.DerivationModuloPowers

namespace SaariVerification

set_option maxHeartbeats 13000000 in
/-- With opposite maximal edges, the two undivided and two divided
accelerations have exact expansions for the third-derivative comparison. -/
theorem finite_attached_triangle_opposite_force_expansions {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) {z : A} (hz : z ≠ 0)
    (hzR : IsLocalRing.residue A z = 0) (hDz : D z = 0)
    (m s t δ j : ℕ) (ht : 0 < t) (hst : t < s)
    (hδ : 2 * m = 3 * s + δ) (hj : δ = 2 * t + j)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (u : Fin 4 → Aˣ) (x y extX extY : Fin 3 → A) (a₀ a₁ a b : A)
    (hy₀ : y 0 = z ^ (2 * t) * a₀) (hy₁ : y 1 = z ^ (2 * t) * a₁)
    (ha : y 1 - y 0 = z ^ (2 * s) * a) (hb : x 2 = z ^ (2 * s) * b) :
    let n : Fin 4 → ℕ := ![t, t, s, s]
    let r (i : Fin 4) := z ^ n i * (u i : A)
    (∀ i, Dtime (Dtime (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, Dtime (Dtime (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (extY i)) →
    let h := x 1 - x 0
    let w := y 2
    let ℓ := s - t
    let ρ := IsLocalRing.residue A
    let Q (i : Fin 4) := (ρ (u i : A))⁻¹ ^ 3
    ∃ H W U V M ra rb : A,
      D (D h) = z ^ δ * H ∧ D (D w) = z ^ δ * W ∧
      D (D a) = z ^ δ * U + z ^ (δ + 1) * ra ∧
      D (D b) = z ^ δ * V + z ^ (j + ℓ) * M + z ^ (δ + 1) * rb ∧
      ρ H = -2 * ρ h * Q 2 ∧ ρ W = -2 * ρ w * Q 3 ∧
      ρ U = -2 * ρ a * Q 2 ∧ ρ V = -2 * ρ b * Q 3 ∧
      ρ M = -ρ (x 0) * Q 0 - ρ (x 1) * Q 1 := by
  intro n r hForceX hForceY h w ℓ ρ Q
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz
  have hs : 0 < s := by omega
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; omega
  have hMax (i : Fin 4) : n i ≤ s := by fin_cases i <;> first | exact le_rfl | exact hst.le
  let v := attachedTriangleScaledWeight z s n u
  let vinv (i : Fin 4) := (↑(u i)⁻¹ : A) ^ 3
  have hv₀ : v 0 = z ^ (3 * ℓ) * vinv 0 := rfl
  have hv₁ : v 1 = z ^ (3 * ℓ) * vinv 1 := rfl
  have hTop (i : Fin 4) (hi : n i = s) : v i = vinv i := by
    simp only [v, vinv, attachedTriangleScaledWeight, hi, Nat.sub_self, mul_zero, pow_zero, one_mul]
  have hv₂ := hTop 2 rfl
  have hv₃ := hTop 3 rfl
  let force (g ext : Fin 3 → A) (i : Fin 3) :=
    attachedTriangleRelativeForce g v i + z ^ (3 * s) * ext i
  have hAcc (g ext : Fin 3 → A)
      (he : ∀ i, Dtime (Dtime (f (g i))) = attachedTriangleRelativeForce (f ∘ g)
        (fun j => (f (r j))⁻¹ ^ 3) i + f (ext i)) (i : Fin 3) :
      D (D (g i)) = z ^ δ * force g ext i := by
    have hb₀ := attached_triangle_scaled_accelerations f Dtime hzF s n hMax u g ext he i
    exact horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hDz m hD
      (g i) (force g ext i) 0 (3 * s) δ (by omega) (by simpa only [pow_zero, one_mul] using hb₀)
  have hDiff (g ext : Fin 3 → A)
      (he : ∀ i, D (D (g i)) = z ^ δ * force g ext i) :
      D (D (g 1 - g 0)) = z ^ δ * (-2 * (g 1 - g 0) * v 2 +
        g 0 * v 0 - g 1 * v 1 + z ^ (3 * s) * (ext 1 - ext 0)) := by
    rw [map_sub, map_sub, he 1, he 0]
    change z ^ δ * (-g 0 * v 0 - 2 * g 1 * v 1 + (g 0 - g 1) * v 2 - g 2 * v 3 +
      z ^ (3 * s) * ext 1) - z ^ δ * (-2 * g 0 * v 0 - g 1 * v 1 + (g 1 - g 0) * v 2 -
      g 2 * v 3 + z ^ (3 * s) * ext 0) = _
    ring
  let H := -2 * h * vinv 2 + z ^ (3 * ℓ) * (x 0 * vinv 0 - x 1 * vinv 1) +
    z ^ (3 * s) * (extX 1 - extX 0)
  let W := -2 * w * vinv 3 + z ^ (3 * ℓ) * (-y 0 * vinv 0 - y 1 * vinv 1) + z ^ (3 * s) * extY 2
  let U := -2 * a * vinv 2
  let V := -2 * b * vinv 3
  let M := -x 0 * vinv 0 - x 1 * vinv 1
  let ra := z ^ (ℓ - 1) * (a₀ * vinv 0 - a₁ * vinv 1) + z ^ (s - 1) * (extY 1 - extY 0)
  let rb := z ^ (s - 1) * extX 2
  have hH : D (D h) = z ^ δ * H := by
    dsimp only [h, H]
    rw [hDiff x extX (hAcc x extX hForceX), hv₀, hv₁, hv₂]
    ring
  have hW : D (D w) = z ^ δ * W := by
    have he := hAcc y extY hForceY 2
    change D (D w) = z ^ δ * (-y 0 * v 0 - y 1 * v 1 - 2 * w * v 3 + z ^ (3 * s) * extY 2) at he
    rw [he, hv₀, hv₁, hv₃]
    dsimp only [W]
    ring
  have hPowA : z ^ (2 * t) * z ^ (3 * ℓ) = z ^ (2 * s) * z ^ ℓ := by
    rw [← pow_add, ← pow_add]
    congr 1
    dsimp only [ℓ]
    omega
  have hPowB : z ^ δ * z ^ (3 * ℓ) = z ^ (2 * s) * z ^ (j + ℓ) := by
    rw [← pow_add, ← pow_add]
    congr 1
    dsimp only [ℓ]
    omega
  have hPowExt : z ^ (3 * s) = z ^ (2 * s) * z ^ s := by
    rw [← pow_add]
    congr 1
    omega
  have hxPow (n : ℕ) (hn : 0 < n) : z ^ n = z * z ^ (n - 1) := by
    calc
      _ = z ^ (1 + (n - 1)) := by congr 1; omega
      _ = _ := by rw [pow_add, pow_one]
  have hA : D (D a) = z ^ δ * U + z ^ (δ + 1) * ra := by
    have he := hDiff y extY (hAcc y extY hForceY)
    rw [ha, derivation_mul_horizontal_pow D hDz, derivation_mul_horizontal_pow D hDz,
      hy₀, hy₁, hv₀, hv₁, hv₂] at he
    apply mul_left_cancel₀ (pow_ne_zero (2 * s) hz)
    rw [he]
    calc
      _ = z ^ δ * (z ^ (2 * s) * U + (z ^ (2 * t) * z ^ (3 * ℓ)) *
          (a₀ * vinv 0 - a₁ * vinv 1) + z ^ (3 * s) * (extY 1 - extY 0)) := by
        dsimp only [U]
        ring
      _ = _ := by
        rw [hPowA, hPowExt, hxPow ℓ hℓ, hxPow s hs, pow_succ]
        dsimp only [ra]
        ring
  have hB : D (D b) = z ^ δ * V + z ^ (j + ℓ) * M + z ^ (δ + 1) * rb := by
    have he := hAcc x extX hForceX 2
    change D (D (x 2)) = z ^ δ * (-x 0 * v 0 - x 1 * v 1 - 2 * x 2 * v 3 + z ^ (3 * s) * extX 2) at he
    rw [hb, derivation_mul_horizontal_pow D hDz, derivation_mul_horizontal_pow D hDz, hv₀, hv₁, hv₃] at he
    apply mul_left_cancel₀ (pow_ne_zero (2 * s) hz)
    rw [he]
    calc
      _ = (z ^ δ * z ^ (3 * ℓ)) * M + z ^ δ * (z ^ (2 * s) * V + z ^ (3 * s) * extX 2) := by
        dsimp only [M, V]
        ring
      _ = _ := by
        rw [hPowB, hPowExt, hxPow s hs, pow_succ]
        dsimp only [rb]
        ring
  have hρv (i : Fin 4) : ρ (vinv i) = Q i := by simp only [vinv, Q, map_pow, map_units_inv]
  have hZero (n : ℕ) (hn : n ≠ 0) (a : A) : ρ (z ^ n * a) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow hn, zero_mul]
  refine ⟨H, W, U, V, M, ra, rb, hH, hW, hA, hB, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [H]
    rw [map_add, hZero _ (by omega), add_zero, map_add, hZero _ (by omega), add_zero]
    simp only [map_mul, map_neg, map_ofNat, hρv]
  · dsimp only [W]
    rw [map_add, hZero _ (by omega), add_zero, map_add, hZero _ (by omega), add_zero]
    simp only [map_mul, map_neg, map_ofNat, hρv]
  · simp only [U, map_mul, map_neg, map_ofNat, hρv]
  · simp only [V, map_mul, map_neg, map_ofNat, hρv]
  · simp only [M, map_mul, map_neg, map_sub, hρv]

end SaariVerification
