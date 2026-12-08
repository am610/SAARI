import SaariVerification.FiniteLaurentNewtonianSimilarity
import SaariVerification.TriangleSimilarityScales

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries

set_option maxRecDepth 4100 in
set_option maxHeartbeats 12000000 in
/-- Time-order-two triangular data can be standardized without changing
the ratio of any two limiting exterior signed lengths. -/
theorem exists_standardized_triangle {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K] (a : K) (ha : a ≠ 0) (I J U : k) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let E := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation K K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      coeff K 1 (S.length 1 2) ≠ 0 → ρ (S.x 2) - ρ (S.x 1) ≠ 0 →
      ∃ (h c p : Kˣ) (T : FiniteLaurentNewtonianSystem K K E
            (((h : K) ^ 2) ^ 2 * algebraMap k K I) ((h : K) * algebraMap k K J)
            (((h : K) ^ 2)⁻¹ * algebraMap k K U)),
          coeff K 1 (T.length 1 2) = 1 ∧ ρ (T.x 2) - ρ (T.x 1) = 1 ∧
          (∀ i, ρ (T.x i) = (p : K) * ρ (S.x i) ∧ ρ (T.y i) = ((h : K) ^ 2) ^ 2 / (p : K) * ρ (S.y i)) ∧
          ∀ i j m, coeff K m (T.length i j) = (h : K) ^ 2 * (c : K) ^ m * coeff K m (S.length i j) := by
  intro L t ρ D E S hβ hd
  let β := coeff K 1 (S.length 1 2)
  let d := ρ (S.x 2) - ρ (S.x 1)
  have hChoice : ∃ h c p : Kˣ, (h : K) ^ 2 * (c : K) * β = 1 ∧ (p : K) * d = 1 ∧
      ((h : K) ^ 3)⁻¹ * (a * (c : K) ^ (-(2 : ℤ))) = (1 / 2 : K) :=
    exists_triangle_similarity_scales a β d ha hβ hd
  let h := Classical.choose hChoice
  have hh := Classical.choose_spec hChoice
  let c := Classical.choose hh
  have hc := Classical.choose_spec hh
  let p := Classical.choose hc
  have hp := Classical.choose_spec hc
  have hLength : (h : K) ^ 2 * (c : K) * β = 1 := hp.1
  have hPlus : (p : K) * d = 1 := hp.2.1
  have hTime : ((h : K) ^ 3)⁻¹ * (a * (c : K) ^ (-(2 : ℤ))) = (1 / 2 : K) := hp.2.2
  let b := (h : K) ^ 2
  let Data (r : K) := ∃ T : FiniteLaurentNewtonianSystem K K
        (scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C r) (0 : Derivation K K K))
        (b ^ 2 * algebraMap k K I) ((h : K) * algebraMap k K J) (b⁻¹ * algebraMap k K U),
      (∀ i, T.x i = C K (p : K) * rescale (c : K) (S.x i) ∧
        T.y i = C K (b ^ 2 / (p : K)) * rescale (c : K) (S.y i)) ∧
      ∀ i j, T.length i j = C K b * rescale (c : K) (S.length i j)
  have hRaw : Data (((h : K) ^ 3)⁻¹ * (a * (c : K) ^ (-(2 : ℤ)))) :=
    exists_similarity_rescale (k := k) 2 a h c p I J U S
  have hMain : Data (1 / 2) := Eq.mp (congrArg Data hTime) hRaw
  let T := Classical.choose hMain
  have hT := Classical.choose_spec hMain
  have hXY := hT.1
  have hR := hT.2
  have hCoeff (r : K) (v : K⟦X⟧) (m : ℕ) : coeff K m (C K r * rescale (c : K) v) =
      r * (c : K) ^ m * coeff K m v := by
    rw [coeff_C_mul, coeff_rescale, mul_assoc]
  have hResidue (r : K) (v : K⟦X⟧) : ρ (C K r * rescale (c : K) v) = r * ρ v := by
    simpa only [coeff_zero_eq_constantCoeff_apply, pow_zero, mul_one] using hCoeff r v 0
  have hX (i : Fin 4) : ρ (T.x i) = (p : K) * ρ (S.x i) := by rw [(hXY i).1, hResidue]
  have hY (i : Fin 4) : ρ (T.y i) = b ^ 2 / (p : K) * ρ (S.y i) := by rw [(hXY i).2, hResidue]
  have hFinalR (i j : Fin 4) (m : ℕ) : coeff K m (T.length i j) = b * (c : K) ^ m * coeff K m (S.length i j) := by
    rw [hR, hCoeff]
  refine Exists.intro h (Exists.intro c (Exists.intro p (Exists.intro T ?_)))
  refine ⟨?_, ?_, fun i => ⟨hX i, hY i⟩, hFinalR⟩
  · rw [hFinalR, pow_one]
    exact hLength
  · rw [hX, hX, ← mul_sub]
    exact hPlus

end

end SaariVerification.FiniteLaurentNewtonianSystem
