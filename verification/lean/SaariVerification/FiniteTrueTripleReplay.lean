import SaariVerification.FiniteTrueTripleCartesianSeed
import SaariVerification.FiniteTrueTripleCoefficientTable
import SaariVerification.TrueTripleReplayField

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries TrueTripleCoefficientTable
open scoped PowerSeries LaurentSeries BigOperators

set_option maxRecDepth 4900 in
set_option maxHeartbeats 18000000 in
/-- The normalized true-triple chart yields the Cartesian seed of an
exact finite replay, and its replayed positive inertia coefficients vanish. -/
theorem CenteredTrueTriple.exists_cartesian_replay {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (a ι : K) (ha : a ^ 2 = 3 / 2) (hι : ι ^ 2 = -1) (I J U : k) (hI : algebraMap k K I = 3 / 4) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let ρ := constantCoeff K
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (T : CenteredTrueTriple S), T.m = 1 →
      ρ (T.u 0 : K⟦X⟧) = 1 → ρ (T.x 1) - ρ (T.x 0) = 1 → (∀ i, ρ (T.x i) = ρ (T.y i)) →
      ∃ A : CartesianSeed K, A.omega ^ 2 + A.omega + 1 = 0 ∧ A.imaginary = ι ∧
        A.offsetX ^ 2 + A.offsetY ^ 2 = 1 ∧ (∀ i, A.sign i = 1 ∨ A.sign i = -1) ∧
        (3 / 4 : K) * A.spin ^ 2 - (3 + (2 * A.omega + 1)) * A.alongSecond - (2 / 27 : K) * (∑ i, A.sign i) = 0 ∧
        (∀ n : ℕ, 0 < n → A.replayInertia (Rat.castHom K) n = 0) ∧
        (∀ i, A.sign i = (ρ (T.e i : K⟦X⟧))⁻¹ ^ 3) := by
  intro t D ρ S T hm hU hDiff hXY
  let ω := ρ (T.u 1 : K⟦X⟧)
  let p := 4 * ρ T.wPlus
  let q := 4 * ρ T.wMinus
  let V := 4 * coeff K 3 T.wPlus
  let W := 4 * coeff K 3 T.wMinus
  let X := (p + q) / 2
  let Y := (p - q) / (2 * ι)
  let spin := V / (ι * p)
  let v (i : Fin 3) := coeff K 2 (T.x i)
  let P := (v 0 + ω ^ 2 * v 1 + ω * v 2) / 3
  let Q := (v 0 + ω * v 1 + ω ^ 2 * v 2) / 3
  let ε (i : Fin 3) := (ρ (T.e i : K⟦X⟧))⁻¹ ^ 3
  let A : CartesianSeed K := ⟨ω, ι, X, Y, spin, P, Q, ε⟩
  let B := T.coefficientTable
  obtain ⟨hω, hUnit, hV, hW, hMode, hSix⟩ := CenteredTrueTriple.cartesian_seed a ι ha hι I J U hI S T hm hU hDiff hXY
  obtain ⟨_, hPhase, hLeading, hSigns, hOuter⟩ := T.normalized_residues hI hU hDiff (funext hXY)
  obtain ⟨_, hSecond⟩ := CenteredTrueTriple.first_parallel_coefficients a ha I J U S T hm hU hXY
  refine ⟨A, hω, rfl, hUnit, fun i => ?_, hSix, fun n hn => ?_, fun _ => rfl⟩
  · rcases hSigns i with hi | hi
    · left
      change ρ (T.e i : K⟦X⟧) = 1 at hi
      change (ρ (T.e i : K⟦X⟧))⁻¹ ^ 3 = 1
      simp only [hi, inv_one, one_pow]
    · right
      change ρ (T.e i : K⟦X⟧) = -1 at hi
      change (ρ (T.e i : K⟦X⟧))⁻¹ ^ 3 = -1
      norm_num [hi]
  · have hω' : ω ^ 2 + ω + 1 = 0 := hω
    have hInv : (ω - 1)⁻¹ = -(ω + 2) / 3 := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination -hω' / 3
    have hx (i : Fin 3) : B.x i 0 = -(A.omega + 2) / 3 * A.phase i := by
      change coeff K 0 (T.x i) = -(ω + 2) / 3 * A.phase i
      have h := (hLeading i).1
      change ρ (T.x i) = (fun j => ρ (T.u j : K⟦X⟧)) i / (ω - 1) at h
      rw [coeff_zero_eq_constantCoeff_apply, h, hPhase]
      change A.phase i / (ω - 1) = _
      rw [div_eq_mul_inv, hInv, mul_comm]
    have hy (i : Fin 3) : B.y i 0 = -(A.omega + 2) / 3 * A.phase i := by
      change coeff K 0 (T.y i) = -(ω + 2) / 3 * A.phase i
      rw [coeff_zero_eq_constantCoeff_apply, ← hXY i, ← coeff_zero_eq_constantCoeff_apply]
      exact hx i
    have hY : 2 * ι * Y = p - q := by
      have hι₀ : ι ≠ 0 := by intro h; rw [h, zero_pow (by decide : 2 ≠ (0 : ℕ))] at hι; norm_num at hι
      dsimp only [Y]
      exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hι₀)
    have hp : (X + ι * Y) * (1 / 4 : K) = B.p 0 := by
      change _ = coeff K 0 T.wPlus
      rw [coeff_zero_eq_constantCoeff_apply]
      dsimp only [X, p] at hY ⊢
      linear_combination hY / 8
    have hq : (X - ι * Y) * (1 / 4 : K) = B.q 0 := by
      change _ = coeff K 0 T.wMinus
      rw [coeff_zero_eq_constantCoeff_apply]
      dsimp only [X, q] at hY ⊢
      linear_combination -hY / 8
    have hi (i : Fin 3) : B.innerCube i 0 = 1 := by
      have h := T.signed_cubes i
      change ρ (T.u i : K⟦X⟧) ^ 3 = ρ (T.u 0 : K⟦X⟧) ^ 3 at h
      rw [hU, one_pow] at h
      change coeff K 0 ((↑(T.u i)⁻¹ : K⟦X⟧) ^ 3) = 1
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, map_units_inv, inv_pow, h, inv_one]
    have he (i : Fin 3) : B.outerCube i 0 = ε i := by
      change coeff K 0 ((↑(T.e i)⁻¹ : K⟦X⟧) ^ 3) = _
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, map_units_inv]
    have hB : A.row (Rat.castHom K) = B.rowAt 0 := by
      simp only [CartesianSeed.row, rowAt, map_div₀, map_inv₀, map_one, map_ofNat,
        hx, hy, hi, he, div_eq_mul_inv, one_mul, A, CartesianSeed.phase, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      have hp' : (X + ι * Y) * (4 : K)⁻¹ = B.p 0 := by simpa only [one_div] using hp
      have hq' : (X - ι * Y) * (4 : K)⁻¹ = B.q 0 := by simpa only [one_div] using hq
      rw [hp', hq', mul_one]
      rfl
    have h₂ (i : Fin 3) : (A.resonance (Rat.castHom K)).x₂ i = B.x i 2 ∧
        (A.resonance (Rat.castHom K)).y₂ i = B.y i 2 := by
      change P * A.phase i + Q * A.phase i ^ 2 = coeff K 2 (T.x i) ∧
        P * A.phase i + Q * A.phase i ^ 2 = coeff K 2 (T.y i)
      have h' : v i = P * A.phase i + Q * A.phase i ^ 2 := hMode i
      exact ⟨h'.symm, h'.symm.trans (hSecond i)⟩
    have hVel := (div_eq_iff (mul_ne_zero two_ne_zero (show ι ≠ 0 by
      intro h; rw [h, zero_pow (by decide : 2 ≠ (0 : ℕ))] at hι; norm_num at hι))).mp hW
    change V - W = spin * X * (2 * ι) at hVel
    change (V + W) / 2 = -spin * Y at hV
    have h₃ : (A.resonance (Rat.castHom K)).p₃ = B.p 3 ∧ (A.resonance (Rat.castHom K)).q₃ = B.q 3 := by
      simp only [CartesianSeed.resonance, map_div₀, map_one, map_ofNat, A]
      change _ = coeff K 3 T.wPlus ∧ _ = coeff K 3 T.wMinus
      dsimp only [V, W] at hV hVel
      constructor
      · linear_combination -hV / 4 - hVel / 8
      · linear_combination -hV / 4 + hVel / 8
    have hOut : (4 * B.p 0) * (4 * B.q 0) = 1 := by
      change (4 * coeff K 0 T.wPlus) * (4 * coeff K 0 T.wMinus) = 1
      simpa only [coeff_zero_eq_constantCoeff_apply] using hOuter
    have hRec := CenteredTrueTriple.coefficientTable_recurrence a ha I J U S T hm hU hXY
    rw [← CartesianSeed.inertiaCoeff_eq_replay A B hRec hω hx hy hOut hB h₂ h₃]
    exact T.coefficientTable_inertia_zero hm n hn

end

end SaariVerification.FiniteLaurentNewtonianSystem
