import SaariVerification.FiniteTrueTripleCentered

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxRecDepth 4500 in
set_option maxHeartbeats 10400000 in
/-- The divided true-triple Newton equations keep both exterior
circular forces at degree zero and shift the inner forces by four times
the time uniformizer's ramification. -/
theorem CenteredTrueTriple.force_equations {k K : Type*}
    [Field k] [CharZero k] [Field K] [Algebra k K] (a : K) (N : ℕ) (I J U : k) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let z := (PowerSeries.X : A)
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTrueTriple S),
      let cPlus (i : Fin 3) := 4 * P.wPlus - z ^ (2 * P.m) * P.x i
      let cMinus (i : Fin 3) := 4 * P.wMinus - z ^ (2 * P.m) * P.y i
      let G (c : Fin 3 → A) := -(algebraMap k A (3 : k)⁻¹ * (∑ i, c i * (↑(P.e i)⁻¹ : A) ^ 3))
      D (D (f P.wPlus)) = f (G cPlus) ∧ D (D (f P.wMinus)) = f (G cMinus) ∧
        (∀ i, f (triangleLiftedForce P.u P.x i + z ^ (4 * P.m) *
          triangleCenteredExteriorForce (k := k) P.e cPlus i) =
          t ^ (4 * P.m) * D (D (f (z ^ (2 * P.m) * P.x i)))) ∧
        (∀ i, f (triangleLiftedForce P.u P.y i + z ^ (4 * P.m) *
          triangleCenteredExteriorForce (k := k) P.e cMinus i) =
          t ^ (4 * P.m) * D (D (f (z ^ (2 * P.m) * P.y i)))) := by
  intro A L f t z D S P cPlus cMinus G
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have hz : f z = t := PowerSeries.coe_X
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let W (i j : Fin 4) := (f (S.length i j))⁻¹
  have hSym (i j : Fin 4) : W i j = W j i :=
    congrArg (fun u : A => (f u)⁻¹) (S.length_symm i j)
  have hExt (i : Fin 3) : W 0 i.succ = (g (P.e i : A))⁻¹ := by
    rw [P.outer_length]
    rfl
  let Q (i : Fin 3) := (g z ^ (2 * P.m) * g (P.u i : A))⁻¹
  have hInner (i : Fin 3) : (f ((![S.length 1 2, S.length 2 3, S.length 3 1] : Fin 3 → A) i))⁻¹ = Q i := by
    rw [P.inner_length i, map_mul f, map_pow f]
    rfl
  have hI₀ : W (Fin.succ 0) (Fin.succ 1) = Q 0 := hInner 0
  have hI₁ : W (Fin.succ 1) (Fin.succ 2) = Q 1 := hInner 1
  have hI₂ : W (Fin.succ 2) (Fin.succ 0) = Q 2 := hInner 2
  have hF (C : Fin 4 → A) (v : Fin 3 → A) (w : A)
      (hPos : C = Fin.cons (α := fun _ => A) (3 * w) (fun i => z ^ (2 * P.m) * v i - w))
      (hForce : ∀ i, D (D (f (C i))) = ∑ j, (f (C j) - f (C i)) * W i j ^ 3) :
      let u (i : Fin 3) := 4 * w - z ^ (2 * P.m) * v i
      D (D (f w)) = f (G u) ∧
        ∀ i, f (triangleLiftedForce P.u v i + z ^ (4 * P.m) *
          triangleCenteredExteriorForce (k := k) P.e u i) =
          t ^ (4 * P.m) * D (D (f (z ^ (2 * P.m) * v i))) := by
    intro u
    have hgz : g z ≠ 0 := hz.symm ▸ ht
    have hOrder : 3 * (2 * P.m) - 2 * P.m = 4 * P.m := by omega
    obtain ⟨hW, hv⟩ := finite_nontrue_triangle_centered_acceleration g D hgz
      (2 * P.m) (2 * P.m) (by omega) P.u P.e C v w hPos W hSym hExt hI₀ hI₁ hI₂ hForce
    refine ⟨?_, fun i => ?_⟩
    · change D (D (g w)) = g (G u)
      exact hW.trans (by simp only [G, map_neg g, map_mul g, map_sum g, g.commutes]; rfl)
    · have h := hv i
      rw [hOrder] at h
      change D (D (f z ^ (2 * P.m) * f (v i))) = (f z ^ (4 * P.m))⁻¹ * f (triangleLiftedForce P.u v i) +
        f (triangleCenteredExteriorForce (k := k) P.e u i) at h
      rw [hz] at h
      simp only [map_add f, map_mul f, map_pow f, hz, h, mul_add, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ ht), one_mul]
  obtain ⟨hWP, hXP⟩ := hF S.x P.x P.wPlus P.position_x S.acceleration_x
  obtain ⟨hWM, hYP⟩ := hF S.y P.y P.wMinus P.position_y S.acceleration_y
  exact ⟨hWP, hWM, hXP, hYP⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
