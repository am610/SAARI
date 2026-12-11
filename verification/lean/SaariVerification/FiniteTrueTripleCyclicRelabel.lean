import SaariVerification.FiniteTrueTripleNormalizedChart
import SaariVerification.FiniteLaurentNewtonianRelabel

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries

private def cycleTriangle (j : Fin 3) : Equiv.Perm (Fin 4) :=
  let cycle := (Equiv.swap (1 : Fin 4) 2).trans (Equiv.swap 1 3)
  ![Equiv.refl (Fin 4), cycle, cycle.trans cycle] j

private theorem cycleTriangle_zero (j : Fin 3) : cycleTriangle j 0 = 0 := by
  fin_cases j <;> decide

private theorem cycleTriangle_succ (j i : Fin 3) : cycleTriangle j i.succ = (i + j).succ := by
  fin_cases j <;> fin_cases i <;> decide

private theorem normalized_cyclic_edge {K : Type*} [Field K] [CharZero K]
    (w : K) (hω : w ^ 2 + w + 1 = 0) (i : Fin 3) :
    let ζ : Fin 3 → K := ![1, w, w ^ 2]
    ζ (i + 1) / (w - 1) - ζ i / (w - 1) = ζ i := by
  intro ζ
  have hω₁ : w - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hω
    norm_num at hω
  rw [← sub_div]
  apply (div_eq_iff hω₁).2
  fin_cases i
  · change w - 1 = 1 * (w - 1)
    ring
  · change w ^ 2 - w = w * (w - 1)
    ring
  · change 1 - w ^ 2 = w ^ 2 * (w - 1)
    linear_combination -(w - 1) * hω

set_option maxRecDepth 4900 in
set_option maxHeartbeats 16000000 in
/-- A cyclic permutation of the colliding bodies preserves the normalized
chart after a cube-root parameter change. Exterior signs are permuted exactly. -/
theorem exists_cyclic_normalized_true_triple {K : Type*} [Field K] [CharZero K]
    (a I J U : K) (hI : algebraMap K K I = 3 / 4) (ha : a ^ 2 = 3 / 2) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation K K K)
    ∀ (S : FiniteLaurentNewtonianSystem K K D I J U) (P : CenteredTrueTriple S), P.m = 1 →
      ρ (P.u 0 : A) = 1 → ρ (P.x 1) - ρ (P.x 0) = 1 → (∀ i, ρ (P.x i) = ρ (P.y i)) →
      ∀ j : Fin 3, ∃ (T : FiniteLaurentNewtonianSystem K K D I J U) (Q : CenteredTrueTriple T),
        Q.m = 1 ∧ ρ (Q.u 0 : A) = 1 ∧ ρ (Q.x 1) - ρ (Q.x 0) = 1 ∧
        (∀ i, ρ (Q.x i) = ρ (Q.y i)) ∧ ∀ i : Fin 3, ρ (Q.e i : A) = ρ (P.e (i + j) : A) := by
  intro A t ρ D S P hm hβ hDiff hXY j
  let π := cycleTriangle j
  let R := S.reindex π
  let c := (P.u j).map ρ.toMonoidHom
  have hCube : (c : K) ^ 3 = 1 := by
    have h := P.signed_cubes j
    change (c : K) ^ 3 = ρ (P.u 0 : A) ^ 3 at h
    rwa [hβ, one_pow] at h
  have hNorm : (c : K) ^ (-(3 : ℤ)) = 1 := by
    rw [zpow_neg]
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by decide, zpow_natCast, hCube, inv_one]
  have hSelf (x : K) : algebraMap K K x = x := rfl
  let Scaled (b I' J' U' : K) := ∃ T : FiniteLaurentNewtonianSystem K K
      (scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C b) (0 : Derivation K K K)) I' J' U',
      (∀ i, T.x i = rescale (c : K) (R.x i) ∧ T.y i = rescale (c : K) (R.y i)) ∧
      ∀ i k, T.length i k = rescale (c : K) (R.length i k)
  have hRaw : Scaled (((1 : K) ^ 3)⁻¹ * (a * (c : K) ^ (-(3 : ℤ))))
      ((((1 : K) ^ 2) ^ 2) * algebraMap K K I) (1 * algebraMap K K J) (((1 : K) ^ 2)⁻¹ * algebraMap K K U) := by
    obtain ⟨T, hT, hL⟩ := exists_similarity_rescale (3 : ℤ) a (1 : Kˣ) c (1 : Kˣ) I J U R
    refine ⟨T, fun i => ?_, fun i k => ?_⟩
    · simpa only [Units.val_one, one_pow, one_mul, div_one, map_one] using hT i
    · simpa only [Units.val_one, one_pow, one_mul, map_one] using hL i k
  have hSim : Scaled a I J U := by
    simpa only [one_pow, one_mul, inv_one, hNorm, mul_one, hSelf] using hRaw
  obtain ⟨T, hT, hL⟩ := hSim
  have hTX (i : Fin 4) : T.x i = rescale (c : K) (S.x (π i)) := (hT i).1
  have hTY (i : Fin 4) : T.y i = rescale (c : K) (S.y (π i)) := (hT i).2
  have hTL (i k : Fin 4) : T.length i k = rescale (c : K) (S.length (π i) (π k)) := hL i k
  have hρ (v : A) : ρ (rescale (c : K) v) = ρ v := by
    change constantCoeff K (rescale (c : K) v) = _
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply]
  have hPos (w : Fin 4 → A) (v : Fin 3 → A) (z : A)
      (h : w = Fin.cons (α := fun _ => A) (3 * z)
        (fun i => (PowerSeries.X : A) ^ (2 * P.m) * v i - z)) (i : Fin 3) : ρ (w i.succ) = -ρ z := by
    rw [h, Fin.cons_succ, hm, Nat.mul_one, map_sub ρ, map_mul ρ, map_pow ρ]
    change (constantCoeff K (PowerSeries.X : A)) ^ 2 * ρ (v i) - ρ z = _
    rw [constantCoeff_X, zero_pow (by decide : 2 ≠ (0 : ℕ)), zero_mul, zero_sub]
  have hX (i : Fin 3) : ρ (T.x i.succ) = ρ (T.x 1) := by
    rw [hTX, hTX, hρ, hρ, show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      cycleTriangle_succ, cycleTriangle_succ, hPos _ _ _ P.position_x, hPos _ _ _ P.position_x]
  have hY (i : Fin 3) : ρ (T.y i.succ) = ρ (T.y 1) := by
    rw [hTY, hTY, hρ, hρ, show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      cycleTriangle_succ, cycleTriangle_succ, hPos _ _ _ P.position_y, hPos _ _ _ P.position_y]
  have hE (i : Fin 3) : IsUnit (T.length 0 i.succ) := by
    rw [hTL, cycleTriangle_zero, cycleTriangle_succ, ← P.outer_length]
    exact (P.e (i + j)).isUnit.map (rescale (c : K))
  have ha₀ : a ≠ 0 := by intro h; rw [h, zero_pow (by decide : 2 ≠ (0 : ℕ))] at ha; norm_num at ha
  obtain ⟨Q, hQ⟩ := exists_centered_true_triple 3 (by decide) a ha₀ I J U T hX hY hE
  have hQm : Q.m = 1 := by omega
  have hPedge : S.length j.succ (j + 1).succ = (PowerSeries.X : A) ^ 2 * (P.u j : A) := by
    have h := P.inner_length j
    rw [hm, Nat.mul_one] at h
    fin_cases j <;> exact h
  have hQu : ρ (Q.u 0 : A) = 1 := by
    have h := Q.inner_length 0
    change T.length 1 2 = (PowerSeries.X : A) ^ (2 * Q.m) * (Q.u 0 : A) at h
    rw [hQm, Nat.mul_one] at h
    have he := congrArg (coeff K 2) h
    rw [coeff_X_pow_mul', if_pos (le_refl 2), Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at he
    change coeff K 2 (T.length (0 : Fin 3).succ (1 : Fin 3).succ) = ρ (Q.u 0 : A) at he
    rw [hTL, cycleTriangle_succ, cycleTriangle_succ, zero_add, add_comm (1 : Fin 3) j, hPedge,
      coeff_rescale, coeff_X_pow_mul', if_pos (le_refl 2), Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at he
    change (c : K) ^ 2 * (c : K) = ρ (Q.u 0 : A) at he
    rw [← pow_succ, hCube] at he
    exact he.symm
  have hDifference (W : Fin 4 → A) (x : Fin 3 → A) (z : A) (m : ℕ) (h : m = 1)
      (hW : W = Fin.cons (α := fun _ => A) (3 * z)
        (fun i => (PowerSeries.X : A) ^ (2 * m) * x i - z)) (i l : Fin 3) :
      coeff K 2 (W l.succ) - coeff K 2 (W i.succ) = ρ (x l) - ρ (x i) := by
    rw [← map_sub (coeff K 2), hW, Fin.cons_succ, Fin.cons_succ, sub_sub_sub_cancel_right, ← mul_sub, h,
      Nat.mul_one, coeff_X_pow_mul', if_pos (le_refl 2), Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_sub ρ]
  obtain ⟨hω, hB, hC, _, _⟩ := P.normalized_residues hI hβ hDiff (funext hXY)
  have hOld : ρ (P.x (j + 1)) - ρ (P.x j) = (c : K) := by
    have he := normalized_cyclic_edge (ρ (P.u 1 : A)) hω j
    have hX₁ := (hC (j + 1)).1
    have hX₀ := (hC j).1
    simp only [Function.comp_apply] at hX₁ hX₀
    change ρ (P.x (j + 1)) - ρ (P.x j) = ρ (P.u j : A)
    rw [hX₁, hX₀]
    exact (congrArg (fun β : Fin 3 → K => β (j + 1) / (ρ (P.u 1 : A) - 1) -
      β j / (ρ (P.u 1 : A) - 1)) hB).trans (he.trans (congrFun hB j).symm)
  have hQx : ρ (Q.x 1) - ρ (Q.x 0) = 1 := by
    rw [← hDifference T.x Q.x Q.wPlus Q.m hQm Q.position_x 0 1, hTX, hTX, cycleTriangle_succ, cycleTriangle_succ,
      zero_add, add_comm (1 : Fin 3) j, coeff_rescale, coeff_rescale, ← mul_sub,
      hDifference S.x P.x P.wPlus P.m hm P.position_x j (j + 1), hOld, ← pow_succ, hCube]
  have hQy : ρ (Q.y 1) - ρ (Q.y 0) = 1 := by
    have h := congrArg ρ (Q.inner_square 0)
    change ρ ((Q.u 0 : A) ^ 2) = ρ ((Q.x 1 - Q.x 0) * (Q.y 1 - Q.y 0)) at h
    rw [map_pow ρ, map_mul ρ, map_sub ρ, map_sub ρ, hQu, hQx, one_pow, one_mul] at h
    exact h.symm
  obtain ⟨g, _, hg⟩ := Q.proportional_columns
  have hg₁ : g = 1 := by rw [hg 1, hg 0, ← mul_sub, hQx, mul_one] at hQy; exact hQy
  refine ⟨T, Q, hQm, hQu, hQx, fun i => (by simpa only [hg₁, one_mul] using (hg i).symm), fun i => ?_⟩
  rw [Q.outer_length, hTL, cycleTriangle_zero, cycleTriangle_succ, hρ, P.outer_length]

end

end SaariVerification.FiniteLaurentNewtonianSystem
