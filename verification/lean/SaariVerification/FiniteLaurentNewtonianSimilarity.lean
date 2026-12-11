import SaariVerification.FiniteLaurentNewtonianSystem
import SaariVerification.LaurentSimilarityTime

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4600 in
set_option maxHeartbeats 18500000 in
/-- Newtonian similarity and parameter rescaling preserve the exact
four-body equations and give the corresponding scaled invariants. -/
theorem exists_similarity_rescale {k K : Type*} [Field k] [Field K] [Algebra k K]
    (N : ℤ) (a : K) (h c p : Kˣ) (I J U : k) :
    let L := K⸨X⸩
    let A := K⟦X⟧
    let t : L := HahnSeries.single 1 1
    let b := (h : K) ^ 2
    let timeScale := ((h : K) ^ 3)⁻¹
    let a' := timeScale * (a * (c : K) ^ (-N))
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    let E := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a') (0 : Derivation K K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      ∃ T : FiniteLaurentNewtonianSystem K K E
          (b ^ 2 * algebraMap k K I) ((h : K) * algebraMap k K J) (b⁻¹ * algebraMap k K U),
        (∀ i, T.x i = (C K (p : K) : A) * rescale (c : K) (S.x i) ∧
          T.y i = C K (b ^ 2 / (p : K)) * rescale (c : K) (S.y i)) ∧
        ∀ i j, T.length i j = C K b * rescale (c : K) (S.length i j) := by
  intro L A t b timeScale a' D E S
  let B : K →+* L := HahnSeries.C
  let f : A →+* L := HahnSeries.ofPowerSeries ℤ K
  let φ : L →+* L := laurentParameterRescale c
  let γ : A →+* A := rescale (c : K)
  let q := b ^ 2 / (p : K)
  let changeColumn (r : K) (v : Fin 4 → A) (i : Fin 4) := C K r * γ (v i)
  let x := changeColumn (p : K) S.x
  let y := changeColumn q S.y
  let R (i j : Fin 4) := C K b * γ (S.length i j)
  have hA (r : K) : f (C K r) = B r := HahnSeries.ofPowerSeries_C (Γ := ℤ) r
  have hφ (r : K) : φ (B r) = B r := laurentParameterRescale_constant c r
  have hγ (v : A) : f (γ v) = φ (f v) := (laurentParameterRescale_powerSeries c v).symm
  have hs (r : K) (v : A) : f (C K r * γ v) = B r * φ (f v) := by rw [map_mul f, hA, hγ]
  have hx (i : Fin 4) : f (x i) = B (p : K) * φ (f (S.x i)) := hs _ _
  have hy (i : Fin 4) : f (y i) = B q * φ (f (S.y i)) := hs _ _
  have hr (i j : Fin 4) : f (R i j) = B b * φ (f (S.length i j)) := hs _ _
  have hb : b ≠ 0 := pow_ne_zero _ h.ne_zero
  have hPQ : (p : K) * q = b ^ 2 := by rw [show q = b ^ 2 / (p : K) from rfl]; field_simp
  have hTimeScaleSquare : timeScale ^ 2 = b⁻¹ ^ 3 := by
    dsimp only [timeScale, b]
    rw [← inv_pow, ← pow_mul, ← inv_pow, ← pow_mul]
  have hJScale : timeScale * ((p : K) * q) = (h : K) := by
    rw [hPQ]
    dsimp only [timeScale, b]
    field_simp [h.ne_zero]
    ring
  have hKScale : timeScale ^ 2 * ((p : K) * q) = b⁻¹ := by
    rw [hPQ, hTimeScaleSquare]
    field_simp [hb]
    ring
  have hSelf (r : K) : algebraMap K L r = B r := laurent_algebraMap_eq_hahn_constant r
  have hc (r : K) : E (B r) = 0 := by
    letI : Module K L := Algebra.toModule
    rw [← hSelf]
    exact E.map_algebraMap r
  have hE (v : L) : E (φ v) = B timeScale * φ (D v) := laurent_similarity_time_rescale N a timeScale c v
  have hFirst (r : K) (v : L) : E (B r * φ v) = (B r * B timeScale) * φ (D v) := by
    letI : Module K L := Algebra.toModule
    rw [E.leibniz, smul_eq_mul, smul_eq_mul, hc, mul_zero, add_zero, hE, mul_assoc]
  have hSecond (r : K) (v : L) : E (E (B r * φ v)) = B r * B (timeScale ^ 2) * φ (D (D v)) := by
    rw [hFirst, ← map_mul B r timeScale, hFirst, map_mul B r timeScale, map_pow B]
    ring
  have hConst (r : k) : φ (algebraMap k L r) = B (algebraMap k K r) := by
    rw [laurent_algebraMap_eq_hahn_constant]
    exact hφ _
  have hDiff (r : K) (v w : L) : B r * φ v - B r * φ w = B r * φ (v - w) := by
    rw [map_sub, mul_sub]
  have hRinv (i j : Fin 4) : (f (R i j))⁻¹ ^ 3 = B (timeScale ^ 2) * φ ((f (S.length i j))⁻¹ ^ 3) := by
    rw [hr, mul_inv_rev, mul_pow, map_pow φ, map_inv₀ φ, hTimeScaleSquare, map_pow B b⁻¹ 3, map_inv₀ B b]
    exact mul_comm _ _
  have hForce (v : Fin 4 → A) (r : K)
      (hv : ∀ i, D (D (f (v i))) = ∑ j, (f (v j) - f (v i)) * (f (S.length i j))⁻¹ ^ 3) (i : Fin 4) :
      E (E (f (changeColumn r v i))) =
        ∑ j, (f (changeColumn r v j) - f (changeColumn r v i)) * (f (R i j))⁻¹ ^ 3 := by
    simp only [changeColumn, hs]
    rw [hSecond, hv, map_sum φ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hDiff, hRinv, map_mul φ]
    ring
  have hCentered (v : Fin 4 → A) (r : K) (hv : (∑ i, v i) = 0) : (∑ i, changeColumn r v i) = 0 := by
    change (∑ i, C K r * γ (v i)) = 0
    rw [← Finset.mul_sum, ← map_sum γ, hv, map_zero, mul_zero]
  have hSym (i j : Fin 4) : R i j = R j i := by simp only [R, S.length_symm i j]
  have hNZ (i j : Fin 4) (hne : i ≠ j) : R i j ≠ 0 := by
    have h : f (R i j) ≠ 0 := by
      rw [hr]
      exact mul_ne_zero ((map_ne_zero_iff B B.injective).mpr hb)
        ((map_ne_zero_iff φ φ.injective).mpr ((map_ne_zero_iff f HahnSeries.ofPowerSeries_injective).mpr
          (S.length_ne_zero i j hne)))
    exact fun hz => h (by rw [hz, map_zero])
  have hSq (i j : Fin 4) : (x i - x j) * (y i - y j) = R i j ^ 2 := by
    change (C K (p : K) * γ (S.x i) - C K (p : K) * γ (S.x j)) *
      (C K q * γ (S.y i) - C K q * γ (S.y j)) = (C K b * γ (S.length i j)) ^ 2
    rw [← mul_sub, ← mul_sub, mul_mul_mul_comm, ← map_mul, hPQ,
      ← map_sub γ, ← map_sub γ, ← map_mul γ, S.length_sq, map_pow γ, mul_pow, map_pow]
  have hI : (∑ i, f (x i) * f (y i)) = algebraMap K L (b ^ 2 * algebraMap k K I) := by
    simp only [hx, hy, mul_mul_mul_comm (B (p : K)), ← map_mul B, hPQ, ← map_mul φ]
    rw [← Finset.mul_sum, ← map_sum φ, S.moment, hConst, ← map_mul B, hSelf]
  have hAngularTerm (i : Fin 4) : f (x i) * E (f (y i)) - E (f (x i)) * f (y i) =
      B (h : K) * φ (f (S.x i) * D (f (S.y i)) - D (f (S.x i)) * f (S.y i)) := by
    have h : B timeScale * (B (p : K) * B q) = B (h : K) := by rw [← map_mul B, ← map_mul B, hJScale]
    rw [hx, hy, hFirst, hFirst, map_sub φ, map_mul φ, map_mul φ, ← h]
    ring
  have hJ : (∑ i, (f (x i) * E (f (y i)) - E (f (x i)) * f (y i))) =
      algebraMap K L ((h : K) * algebraMap k K J) := by
    simp only [hAngularTerm]
    rw [← Finset.mul_sum, ← map_sum φ, S.angular, hConst, ← map_mul B, hSelf]
  have hKineticTerm (i : Fin 4) : E (f (x i)) * E (f (y i)) = B b⁻¹ * φ (D (f (S.x i)) * D (f (S.y i))) := by
    have h : (B timeScale) ^ 2 * (B (p : K) * B q) = B b⁻¹ := by
      rw [← map_pow B, ← map_mul B, ← map_mul B, hKScale]
    rw [hx, hy, hFirst, hFirst, map_mul φ, ← h]
    ring
  have hK : (∑ i, E (f (x i)) * E (f (y i))) = algebraMap K L (b⁻¹ * algebraMap k K U) := by
    simp only [hKineticTerm]
    rw [← Finset.mul_sum, ← map_sum φ, S.kinetic, hConst, ← map_mul B, hSelf]
  have hU : (∑ i : Fin 6, (f (R (fourPairs i).1 (fourPairs i).2))⁻¹) =
      algebraMap K L (b⁻¹ * algebraMap k K U) := by
    simp only [hr, mul_inv, ← map_inv₀ B, ← map_inv₀ φ]
    rw [← Finset.mul_sum, ← map_sum φ, S.potential, hConst, ← map_mul B, hSelf]
  exact ⟨⟨x, y, R, hSym, hNZ, hSq, hForce S.x (p : K) S.acceleration_x, hForce S.y q S.acceleration_y,
    hCentered S.x (p : K) S.centered_x, hCentered S.y q S.centered_y, hI, hJ, hK, hU⟩,
    fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
