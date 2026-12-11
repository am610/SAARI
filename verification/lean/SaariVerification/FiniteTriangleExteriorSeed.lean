import SaariVerification.FiniteTransverseTriangleJetEquations
import SaariVerification.FiniteTransverseTriangleOuterVelocity

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4400 in
set_option maxHeartbeats 14700000 in
/-- The two exterior velocity coefficients in the normalized triangle
are determined by the leading center separation and angular momentum. -/
theorem CenteredTriangle.exterior_seed {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K] (I J U : k) (hI : I ≠ 0) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let a := 4 * ρ P.wPlus
      let b := 4 * ρ P.wMinus
      let ℓ := -(algebraMap k K J) / 2
      let B := ∑ i, ρ (P.x i) * ρ (P.y i)
      a ≠ 0 ∧ b ≠ 0 ∧ (3 / 4 : K) * a * b = algebraMap k K I ∧
        coeff K 2 P.wPlus = ℓ / (3 * b) ∧ coeff K 2 P.wMinus = (-ℓ - B) / (3 * a) := by
  intro A L t ρ D S P hn a b ℓ B
  let z := (PowerSeries.X : A)
  let f : A →+* L := HahnSeries.ofPowerSeries ℤ K
  let X := Fin.cons (α := fun _ => L) (3 * f P.wPlus) (fun i => f (P.x i) - f P.wPlus)
  let Y := Fin.cons (α := fun _ => L) (3 * f P.wMinus) (fun i => f (z ^ 2 * P.y i) - f P.wMinus)
  let ePlus := -(algebraMap k A (3 : k)⁻¹ * (∑ j, (4 * P.wPlus - P.x j) * (↑(P.e j)⁻¹ : A) ^ 3))
  let eMinus := -(algebraMap k A (3 : k)⁻¹ * (∑ j, (4 * P.wMinus - z ^ 2 * P.y j) * (↑(P.e j)⁻¹ : A) ^ 3))
  have hOrder : 2 * P.n = 2 := by simp only [hn, Nat.mul_one]
  have hX (i : Fin 4) : f (S.x i) = X i := by
    rw [P.position_x]
    refine Fin.cases ?_ (fun j => ?_) i
    · change f (3 * P.wPlus) = 3 * f P.wPlus
      rw [map_mul, map_ofNat]
    · change f (P.x j - P.wPlus) = f (P.x j) - f P.wPlus
      rw [map_sub]
  have hYrep : S.y = Fin.cons (α := fun _ => A) (3 * P.wMinus) (fun i => z ^ 2 * P.y i - P.wMinus) := by
    have h := P.position_y
    rw [hOrder] at h
    exact h
  have hY (i : Fin 4) : f (S.y i) = Y i := by
    rw [hYrep]
    refine Fin.cases ?_ (fun j => ?_) i
    · change f (3 * P.wMinus) = 3 * f P.wMinus
      rw [map_mul, map_ofNat]
    · change f (z ^ 2 * P.y j - P.wMinus) = f (z ^ 2 * P.y j) - f P.wMinus
      rw [map_sub]
  have hInertia : (∑ i, X i * Y i) = algebraMap k L I := by
    have h : (∑ i, f (S.x i) * f (S.y i)) = algebraMap k L I := S.moment
    simpa only [hX, hY] using h
  have hAngular : (∑ i, (X i * D (Y i) - D (X i) * Y i)) = algebraMap k L J := by
    have h : (∑ i, (f (S.x i) * D (f (S.y i)) - D (f (S.x i)) * f (S.y i))) = algebraMap k L J := S.angular
    simpa only [hX, hY] using h
  have hWP : f ePlus = D (D (f P.wPlus)) := P.force_outer_plus.symm
  have hWM : f eMinus = D (D (f P.wMinus)) := by
    have h := P.force_outer_minus
    rw [hOrder] at h
    exact h.symm
  obtain ⟨vPlus, vMinus, _, _, hVP, hVM, hA, hB⟩ := finite_transverse_triangle_outer_velocity (k := k)
    2 (1 / 2 : K) (by norm_num) P.x P.y P.wPlus P.wMinus ePlus eMinus P.centered_x P.centered_y I J
    hInertia hAngular hWP hWM
  have hHalf : (1 / 2 : K) * ((2 : ℕ) : K) = 1 := by norm_num
  rw [hHalf, one_mul] at hVP hVM
  rw [hVP] at hA
  rw [hVM, hHalf, one_mul] at hB
  have hLeading := (CenteredTriangle.jet_equations (1 / 2 : K) I J U S P hn).2.2.2.2.1 0
  norm_num [coeff_zero_eq_constantCoeff_apply, map_mul] at hLeading
  have hLeading' : 12 * (ρ P.wPlus * ρ P.wMinus) = algebraMap k K I := hLeading
  have hMoment : (3 / 4 : K) * a * b = algebraMap k K I := by
    dsimp only [a, b]
    linear_combination hLeading'
  have hAB : (3 / 4 : K) * a * b ≠ 0 := hMoment.trans_ne ((map_ne_zero_iff (algebraMap k K) (algebraMap k K).injective).mpr hI)
  have ha : a ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hAB)
  have hb : b ≠ 0 := right_ne_zero_of_mul hAB
  refine ⟨ha, hb, hMoment, (eq_div_iff (mul_ne_zero (by norm_num) hb)).mpr ?_,
    (eq_div_iff (mul_ne_zero (by norm_num) ha)).mpr ?_⟩
  · dsimp only [b, ℓ]
    linear_combination hA
  · dsimp only [a, ℓ, B]
    linear_combination hB

end

end SaariVerification.FiniteLaurentNewtonianSystem
