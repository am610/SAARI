import SaariVerification.FiniteTransverseCenteredTriangle
import SaariVerification.FiniteTriangleJetForceRecurrence
import SaariVerification.FiniteTriangleJetInertia
import SaariVerification.FiniteTrianglePotentialPowerSeries

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4200 in
set_option maxHeartbeats 12200000 in
/-- The exact time-order-two centered system supplies the force
recurrences and both conserved power-series coefficient equations. -/
theorem CenteredTriangle.jet_equations {k K : Type*}
    [Field k] [Field K] [Algebra k K] (a : K) (I J U : k) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let z := (PowerSeries.X : A)
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let cPlus (i : Fin 3) := 4 * P.wPlus - P.x i
      let cMinus (i : Fin 3) := 4 * P.wMinus - z ^ 2 * P.y i
      let G (c : Fin 3 → A) := -(algebraMap k A (3 : k)⁻¹ * (∑ i, c i * (↑(P.e i)⁻¹ : A) ^ 3))
      (∀ (i : Fin 3) (j : ℕ), 0 < j →
        a ^ 2 * (j : K) * ((j : K) - 2) * coeff K j (P.x i) =
          coeff K (j - 1) (triangleLiftedForce P.u P.x i) +
            (if 4 ≤ j then coeff K (j - 4) (triangleCenteredExteriorForce (k := k) P.e cPlus i) else 0)) ∧
      (∀ (i : Fin 3) (j : ℕ), 0 < j →
        a ^ 2 * ((j : K) + 2) * (j : K) * coeff K j (P.y i) =
          coeff K (j - 1) (triangleLiftedForce P.u P.y i) +
            (if 2 ≤ j then coeff K (j - 2) (triangleCenteredExteriorForce (k := k) P.e cMinus i) else 0)) ∧
      (∀ j : ℕ, a ^ 2 * (j : K) * ((j : K) - 2) * coeff K j P.wPlus =
        if 4 ≤ j then coeff K (j - 4) (G cPlus) else 0) ∧
      (∀ j : ℕ, a ^ 2 * (j : K) * ((j : K) - 2) * coeff K j P.wMinus =
        if 4 ≤ j then coeff K (j - 4) (G cMinus) else 0) ∧
      (∀ j : ℕ, 12 * coeff K j (P.wPlus * P.wMinus) +
        (if 2 ≤ j then ∑ i, coeff K (j - 2) (P.x i * P.y i) else 0) =
        if j = 0 then algebraMap k K I else 0) ∧
      (∀ j : ℕ, 0 < j → (∑ i, coeff K (j + 1) (↑(P.u i)⁻¹ : A)) +
        (∑ i, coeff K j (↑(P.e i)⁻¹ : A)) = 0) := by
  intro A L t z D S P hn cPlus cMinus G
  let f : A →+* L := HahnSeries.ofPowerSeries ℤ K
  have hTime : 2 * P.n = 2 := by simp only [hn, Nat.mul_one]
  have hOrder : 3 * P.n = 3 := by simp only [hn, Nat.mul_one]
  have hForcePlus (i : Fin 3) : D (D (f (z ^ 0 * P.x i))) = (t ^ 3)⁻¹ * f (triangleLiftedForce P.u P.x i) +
      f (triangleCenteredExteriorForce (k := k) P.e cPlus i) := by
    have h := P.force_x i
    rw [hOrder] at h
    simpa only [pow_zero, one_mul] using h
  have hForceMinus (i : Fin 3) : D (D (f (z ^ 2 * P.y i))) = (t ^ 1)⁻¹ * f (triangleLiftedForce P.u P.y i) +
      f (triangleCenteredExteriorForce (k := k) P.e cMinus i) := by
    have h := P.force_y i
    rw [hn] at h
    exact h
  have hOuterMinus : D (D (f P.wMinus)) = f (G cMinus) := by
    have h := P.force_outer_minus
    rw [hTime] at h
    exact h
  have hY : S.y = Fin.cons (α := fun _ => A) (3 * P.wMinus) (fun i => z ^ 2 * P.y i - P.wMinus) := by
    have h := P.position_y
    rw [hTime] at h
    exact h
  have hMoment := S.moment
  rw [P.position_x, hY] at hMoment
  have hI := finite_triangle_inertia_powerSeries (k := k) 2 P.x P.y P.wPlus P.wMinus
    P.centered_x P.centered_y I hMoment
  have hU : (∑ i, (f (z * (P.u i : A)))⁻¹) + (∑ i, (f (P.e i : A))⁻¹) = algebraMap k L U := by
    have h := P.potential
    rw [hn] at h
    simpa only [pow_one] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hj
    have h := finite_triangle_inner_jet_force_recurrence (k := k) 3 0 (by decide) a (P.x i)
      (triangleLiftedForce P.u P.x i) (triangleCenteredExteriorForce (k := k) P.e cPlus i) (hForcePlus i) j hj
    simpa only [Nat.cast_zero, add_zero] using h
  · intro i j hj
    have h := finite_triangle_inner_jet_force_recurrence (k := k) 1 2 (by decide) a (P.y i)
      (triangleLiftedForce P.u P.y i) (triangleCenteredExteriorForce (k := k) P.e cMinus i) (hForceMinus i) j hj
    simpa only [Nat.cast_ofNat, add_sub_cancel_right] using h
  · exact finite_triangle_outer_jet_force_recurrence (k := k) a P.wPlus (G cPlus) P.force_outer_plus
  · exact finite_triangle_outer_jet_force_recurrence (k := k) a P.wMinus (G cMinus) hOuterMinus
  · intro j
    exact finite_triangle_inertia_powerSeries_coeff 2 j P.x P.y P.wPlus P.wMinus I hI
  · intro j hj
    exact finite_triangle_potential_positive_coeff P.u P.e U j hj hU

end

end SaariVerification.FiniteLaurentNewtonianSystem
