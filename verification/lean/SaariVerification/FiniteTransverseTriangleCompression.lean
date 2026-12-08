import SaariVerification.FiniteLaurentNewtonianCompression
import SaariVerification.FiniteTransverseCenteredTriangle
import SaariVerification.FiniteTransverseTriangleRamification

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

/-- Transport an exact finite system across an equality of time derivations. -/
theorem exists_same_columns_of_derivation_eq {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    {D E : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule} {I J U : k}
    (h : D = E) (S : FiniteLaurentNewtonianSystem k K D I J U) :
    ∃ T : FiniteLaurentNewtonianSystem k K E I J U,
      T.x = S.x ∧ T.y = S.y ∧ T.length = S.length := by
  subst E
  exact ⟨S, rfl, rfl, rfl⟩

set_option maxRecDepth 4200 in
set_option maxHeartbeats 12500000 in
/-- The exact centered triangle data give support on the signed-length
order for the three original columns of the four-body system. -/
theorem CenteredTriangle.supported_system {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (I J U : k) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), 2 * P.n = N →
      let B := supportedPowerSeries K P.n
      (∀ i, S.x i ∈ B) ∧ (∀ i, S.y i ∈ B) ∧ ∀ i j, S.length i j ∈ B := by
  intro L t D S P hN B
  let A := K⟦X⟧
  let n := P.n
  let z := (PowerSeries.X : A)
  let f : A →+* L := HahnSeries.ofPowerSeries ℤ K
  let E := scaledLaurentEuler (t ^ (-((2 * n : ℕ) : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
  have hED : E = D := by dsimp only [E, D, n]; rw [hN]
  let cPlus (i : Fin 3) := 4 * P.wPlus - P.x i
  let cMinus (i : Fin 3) := 4 * P.wMinus - z ^ (2 * n) * P.y i
  let G (c : Fin 3 → A) := -(algebraMap k A (3 : k)⁻¹ * (∑ i, c i * (↑(P.e i)⁻¹ : A) ^ 3))
  have hFX (i : Fin 3) : E (E (f (P.x i))) = (t ^ (3 * n))⁻¹ * f (triangleLiftedForce P.u P.x i) +
      f (triangleCenteredExteriorForce (k := k) P.e cPlus i) := by
    rw [hED]
    exact P.force_x i
  have hFY (i : Fin 3) : E (E (f (z ^ (2 * n) * P.y i))) = (t ^ n)⁻¹ * f (triangleLiftedForce P.u P.y i) +
      f (triangleCenteredExteriorForce (k := k) P.e cMinus i) := by
    rw [hED]
    exact P.force_y i
  have hWP : E (E (f P.wPlus)) = f (G cPlus) := by rw [hED]; exact P.force_outer_plus
  have hWM : E (E (f P.wMinus)) = f (G cMinus) := by rw [hED]; exact P.force_outer_minus
  have hS (j : ℕ) :
      let T := supportedPowerSeriesThrough K n j
      (∀ i, P.x i ∈ T) ∧ (∀ i, P.y i ∈ T) ∧ P.wPlus ∈ T ∧ P.wMinus ∈ T ∧
      (∀ i, (P.u i : A) ∈ T) ∧ (∀ i, (↑(P.u i)⁻¹ : A) ∈ T) ∧
        (∀ i, (P.e i : A) ∈ T) ∧ (∀ i, (↑(P.e i)⁻¹ : A) ∈ T) :=
    finite_transverse_triangle_powerSeries_supported (k := k) n P.positive_order a ha
      P.u P.e P.x P.y P.wPlus P.wMinus P.inner_square P.outer_square hFX hFY hWP hWM j
  have hx (i : Fin 3) : P.x i ∈ B := Subring.mem_iInf.mpr (fun j => (hS j).1 i)
  have hy (i : Fin 3) : P.y i ∈ B := Subring.mem_iInf.mpr (fun j => (hS j).2.1 i)
  have hwP : P.wPlus ∈ B := Subring.mem_iInf.mpr (fun j => (hS j).2.2.1)
  have hwM : P.wMinus ∈ B := Subring.mem_iInf.mpr (fun j => (hS j).2.2.2.1)
  have hu (i : Fin 3) : (P.u i : A) ∈ B := Subring.mem_iInf.mpr (fun j => (hS j).2.2.2.2.1 i)
  have he (i : Fin 3) : S.length 0 i.succ ∈ B := by
    rw [← P.outer_length i]
    exact Subring.mem_iInf.mpr (fun j => (hS j).2.2.2.2.2.2.1 i)
  have hr (i : Fin 3) : (![S.length 1 2, S.length 2 3, S.length 3 1] : Fin 3 → A) i ∈ B := by
    rw [P.inner_length i]
    exact B.mul_mem (powerSeries_X_pow_mem_supported n n (dvd_refl n)) (hu i)
  have hX (i : Fin 4) : S.x i ∈ B := by
    rw [P.position_x]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact B.mul_mem (ofNat_mem B 3) hwP
    · exact B.sub_mem (hx j) hwP
  have hY (i : Fin 4) : S.y i ∈ B := by
    rw [P.position_y]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact B.mul_mem (ofNat_mem B 3) hwM
    · exact B.sub_mem (B.mul_mem (powerSeries_X_pow_mem_supported n (2 * n) ⟨2, by omega⟩) (hy j)) hwM
  have hDiag (i : Fin 4) : S.length i i ∈ B := by
    have ht := S.length_sq i i
    rw [sub_self, zero_mul] at ht
    rw [pow_eq_zero ht.symm]
    exact B.zero_mem
  refine ⟨hX, hY, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact hDiag 0
  · exact he 0
  · exact he 1
  · exact he 2
  · rw [S.length_symm]; exact he 0
  · exact hDiag 1
  · exact hr 0
  · rw [S.length_symm]; exact hr 2
  · rw [S.length_symm]; exact he 1
  · rw [S.length_symm]; exact hr 0
  · exact hDiag 2
  · exact hr 1
  · rw [S.length_symm]; exact he 2
  · exact hr 2
  · rw [S.length_symm]; exact hr 1
  · exact hDiag 3

set_option maxRecDepth 3900 in
set_option maxHeartbeats 8500000 in
/-- A finite isolated transverse triangle descends to time order two,
preserving the coefficients at multiples of the original length order. -/
theorem exists_compressed_triangle {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (I J U : k) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      (∀ i j : Fin 3, i ≠ j → IsUnit (S.x i.succ - S.x j.succ)) →
      (∀ i j : Fin 3, i ≠ j → ρ (S.length i.succ j.succ) = 0) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      ∃ P : CenteredTriangle S, 2 * P.n = N ∧
        ∃ T : FiniteLaurentNewtonianSystem k K
          (scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (a * (P.n : K))) (0 : Derivation k K K)) I J U,
          (∀ i j, coeff K j (T.x i) = coeff K (P.n * j) (S.x i) ∧
            coeff K j (T.y i) = coeff K (P.n * j) (S.y i)) ∧
          ∀ i j l, coeff K l (T.length i j) = coeff K (P.n * l) (S.length i j) := by
  intro L t ρ D S hLarge hZero hExterior
  obtain ⟨P, hN⟩ := exists_centered_triangle N a ha I J U S hLarge hZero hExterior
  obtain ⟨hx, hy, hr⟩ := CenteredTriangle.supported_system N a ha I J U S P hN
  have hN₀ : ((2 * P.n : ℕ) : ℤ) = (N : ℤ) := congrArg (fun l : ℕ => (l : ℤ)) hN
  have hN' : (N : ℤ) = (P.n : ℤ) * 2 := hN₀.symm.trans (by push_cast; ring)
  have hD : D = scaledLaurentEuler (t ^ (-((P.n : ℤ) * 2)) * HahnSeries.C a) (0 : Derivation k K K) :=
    congrArg (fun l : ℤ => scaledLaurentEuler (t ^ (-l) * HahnSeries.C a) (0 : Derivation k K K)) hN'
  obtain ⟨Q, hqx, hqy, hqr⟩ := exists_same_columns_of_derivation_eq hD S
  obtain ⟨C, hc, hR⟩ := exists_compressed P.n P.positive_order a I J U Q
    (by rw [hqx]; exact hx) (by rw [hqy]; exact hy) (by rw [hqr]; exact hr)
  exact ⟨P, hN, C, by simpa only [hqx, hqy] using hc, by simpa only [hqr] using hR⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
