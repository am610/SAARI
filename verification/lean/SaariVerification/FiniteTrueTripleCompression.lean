import SaariVerification.FiniteTrueTripleRamification
import SaariVerification.FiniteTransverseTriangleCompression

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxRecDepth 4400 in
set_option maxHeartbeats 10500000 in
/-- The support of a divided true triple determines the support of
the original four-body positions and signed lengths. -/
theorem CenteredTrueTriple.supported_system {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (a : K) (ha : a ≠ 0) (N : ℕ) (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTrueTriple S), 3 * P.m = N →
      let B := supportedPowerSeries K P.m
      (∀ i, S.x i ∈ B) ∧ (∀ i, S.y i ∈ B) ∧ (∀ i j, S.length i j ∈ B) := by
  intro t D S P hN B
  let A := K⟦X⟧
  let z := (PowerSeries.X : A)
  have h := CenteredTrueTriple.divided_supported a ha N I J U S P hN
  have hx (i : Fin 3) : P.x i ∈ B := Subring.mem_iInf.mpr (fun j => (h j).1 i)
  have hy (i : Fin 3) : P.y i ∈ B := Subring.mem_iInf.mpr (fun j => (h j).2.1 i)
  have hwP : P.wPlus ∈ B := Subring.mem_iInf.mpr (fun j => (h j).2.2.1)
  have hwM : P.wMinus ∈ B := Subring.mem_iInf.mpr (fun j => (h j).2.2.2.1)
  have hu (i : Fin 3) : (P.u i : A) ∈ B := Subring.mem_iInf.mpr (fun j => (h j).2.2.2.2.1 i)
  have he (i : Fin 3) : S.length 0 i.succ ∈ B := by
    rw [← P.outer_length i]
    exact Subring.mem_iInf.mpr (fun j => (h j).2.2.2.2.2.2.1 i)
  have hz : z ^ (2 * P.m) ∈ B := powerSeries_X_pow_mem_supported P.m (2 * P.m) ⟨2, by omega⟩
  have hr (i : Fin 3) : (![S.length 1 2, S.length 2 3, S.length 3 1] : Fin 3 → A) i ∈ B := by
    rw [P.inner_length i]
    exact B.mul_mem hz (hu i)
  have hPos (v : Fin 4 → A) (p : Fin 3 → A) (w : A)
      (heq : v = Fin.cons (α := fun _ => A) (3 * w) (fun i => z ^ (2 * P.m) * p i - w))
      (hp : ∀ i, p i ∈ B) (hw : w ∈ B) (i : Fin 4) : v i ∈ B := by
    rw [heq]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact B.mul_mem (ofNat_mem B 3) hw
    · exact B.sub_mem (B.mul_mem hz (hp j)) hw
  have hDiag (i : Fin 4) : S.length i i ∈ B := by
    have ht := S.length_sq i i
    rw [sub_self, zero_mul] at ht
    rw [pow_eq_zero ht.symm]
    exact B.zero_mem
  refine ⟨hPos S.x P.x P.wPlus P.position_x hx hwP, hPos S.y P.y P.wMinus P.position_y hy hwM, fun i j => ?_⟩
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

set_option maxRecDepth 4600 in
set_option maxHeartbeats 13500000 in
/-- The exact true triple descends to the cube root of physical
time with all its signed-length and position residues intact. -/
theorem exists_compressed_true_triple {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (hN : 0 < N) (a : K) (ha : a ≠ 0) (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      (∀ i : Fin 3, ρ (S.x i.succ) = ρ (S.x 1)) →
      (∀ i : Fin 3, ρ (S.y i.succ) = ρ (S.y 1)) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      ∃ (P : CenteredTrueTriple S) (T : FiniteLaurentNewtonianSystem k K
          (scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C (a * (P.m : K))) (0 : Derivation k K K)) I J U)
          (Q : CenteredTrueTriple T), 3 * P.m = N ∧ Q.m = 1 ∧
        (∀ i j, coeff K j (T.x i) = coeff K (P.m * j) (S.x i) ∧
          coeff K j (T.y i) = coeff K (P.m * j) (S.y i)) ∧
        ∀ i j l, coeff K l (T.length i j) = coeff K (P.m * l) (S.length i j) := by
  intro t ρ D S hX hY hE
  obtain ⟨P, hP⟩ := exists_centered_true_triple N hN a ha I J U S hX hY hE
  obtain ⟨hx, hy, hr⟩ := CenteredTrueTriple.supported_system a ha N I J U S P hP
  have hCast : (N : ℤ) = (P.m : ℤ) * 3 := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hP.symm
    push_cast at h
    omega
  have hD : D = scaledLaurentEuler (t ^ (-((P.m : ℤ) * 3)) * HahnSeries.C a) (0 : Derivation k K K) :=
    congrArg (fun n : ℤ => scaledLaurentEuler (t ^ (-n) * HahnSeries.C a) (0 : Derivation k K K)) hCast
  obtain ⟨S', hsx, hsy, hsr⟩ := exists_same_columns_of_derivation_eq hD S
  obtain ⟨T, hC, hR⟩ := exists_compressed_time P.m P.positive_order 3 a I J U S'
    (by rw [hsx]; exact hx) (by rw [hsy]; exact hy) (by rw [hsr]; exact hr)
  have hXT (i : Fin 4) : ρ (T.x i) = ρ (S.x i) := by
    simpa only [hsx, Nat.mul_zero, coeff_zero_eq_constantCoeff_apply] using (hC i 0).1
  have hYT (i : Fin 4) : ρ (T.y i) = ρ (S.y i) := by
    simpa only [hsy, Nat.mul_zero, coeff_zero_eq_constantCoeff_apply] using (hC i 0).2
  have hRT (i j : Fin 4) : ρ (T.length i j) = ρ (S.length i j) := by
    simpa only [hsr, Nat.mul_zero, coeff_zero_eq_constantCoeff_apply] using hR i j 0
  have hTunit (i : Fin 3) : IsUnit (T.length 0 i.succ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (ρ (T.length 0 i.succ))
    rw [hRT]
    exact PowerSeries.isUnit_iff_constantCoeff.mp (hE i)
  have ha' : a * (P.m : K) ≠ 0 := mul_ne_zero ha (Nat.cast_ne_zero.mpr P.positive_order.ne')
  obtain ⟨Q, hQ⟩ := exists_centered_true_triple 3 (by decide) (a * (P.m : K)) ha' I J U T
    (fun i => by rw [hXT, hXT, hX]) (fun i => by rw [hYT, hYT, hY]) hTunit
  exact ⟨P, T, Q, hP, by omega, by simpa only [hsx, hsy] using hC, by simpa only [hsr] using hR⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
