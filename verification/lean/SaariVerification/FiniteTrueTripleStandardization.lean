import SaariVerification.FiniteTrueTripleCompression
import SaariVerification.FiniteLaurentNewtonianSimilarity
import SaariVerification.TrueTripleSimilarityScales

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

private theorem true_triple_first_length_coefficient {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    {D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule} {I J U : k}
    (V : FiniteLaurentNewtonianSystem k K D I J U) (W : CenteredTrueTriple V) (hn : W.m = 1) :
    coeff K 2 (V.length 1 2) = constantCoeff K (W.u 0 : K⟦X⟧) := by
  have h := W.inner_length 0
  change V.length 1 2 = (PowerSeries.X : K⟦X⟧) ^ (2 * W.m) * (W.u 0 : K⟦X⟧) at h
  rw [h, hn, Nat.mul_one]
  simpa only [zero_add, coeff_zero_eq_constantCoeff_apply] using coeff_X_pow_mul (W.u 0 : K⟦X⟧) 2 0

set_option maxRecDepth 4500 in
set_option maxHeartbeats 13700000 in
/-- An exact true-triple chart in the cube root of time admits a
Newtonian similarity with normalized inertia, inner length, and
coincident leading circular columns. -/
theorem exists_standardized_true_triple {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [IsAlgClosed K] [Algebra k K]
    (a : K) (I J U : k) (hI : I ≠ 0) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTrueTriple S), P.m = 1 →
      ∃ (h : Kˣ) (a' : K) (T : FiniteLaurentNewtonianSystem K K
          (scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a') (0 : Derivation K K K))
          (((h : K) ^ 2) ^ 2 * algebraMap k K I) ((h : K) * algebraMap k K J)
          (((h : K) ^ 2)⁻¹ * algebraMap k K U)) (Q : CenteredTrueTriple T),
        ((h : K) ^ 2) ^ 2 * algebraMap k K I = 3 / 4 ∧ a' ^ 2 = 3 / 2 ∧ Q.m = 1 ∧
        ρ (Q.u 0 : A) = 1 ∧ ρ (Q.x 1) - ρ (Q.x 0) = 1 ∧
        ∀ i, ρ (Q.x i) = ρ (Q.y i) := by
  intro A t ρ D S P hP
  let β := ρ (P.u 0 : A)
  let δ := ρ (P.x 1) - ρ (P.x 0)
  have hβ : β ≠ 0 := ((P.u 0).map ρ.toMonoidHom).ne_zero
  have hEdge : β ^ 2 = δ * (ρ (P.y 1) - ρ (P.y 0)) := by
    have h := congrArg ρ (P.inner_square 0)
    change ρ ((P.u 0 : A) ^ 2) = ρ ((P.x 1 - P.x 0) * (P.y 1 - P.y 0)) at h
    simpa only [map_pow ρ, map_mul ρ, map_sub ρ] using h
  have hδ : δ ≠ 0 := left_ne_zero_of_mul (hEdge.symm.trans_ne (pow_ne_zero 2 hβ))
  have hLeading := CenteredTrueTriple.leading_inverse_cube a 3 I J U S P (by omega)
  change β⁻¹ ^ 3 = (2 / 3 : K) * a ^ 2 * (P.m : K) ^ 2 at hLeading
  rw [hP, Nat.cast_one, one_pow, mul_one, inv_pow] at hLeading
  have hA : a ^ 2 * β ^ 3 = 3 / 2 := by
    have h := inv_mul_cancel₀ (pow_ne_zero 3 hβ)
    linear_combination (3 / 2 : K) * h - (3 / 2 : K) * β ^ 3 * hLeading
  have hIo : algebraMap k K I ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hI
  obtain ⟨h, c, p, hI', hL, hX, hTime⟩ := exists_true_triple_similarity_scales (algebraMap k K I)
    a β δ hIo hβ hδ hA
  let a' := ((h : K) ^ 3)⁻¹ * (a * (c : K) ^ (-(3 : ℤ)))
  obtain ⟨T, hXY, hR⟩ := exists_similarity_rescale 3 a h c p I J U S
  have ha' : a' ≠ 0 := by
    intro hz
    have h := hTime
    change a' ^ 2 = (3 / 2 : K) at h
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact (by norm_num : (3 / 2 : K) ≠ 0) h.symm
  have hC (r : K) (v : A) (j : ℕ) :
      coeff K j (C K r * rescale (c : K) v) = r * (c : K) ^ j * coeff K j v := by
    rw [coeff_C_mul, coeff_rescale, mul_assoc]
  have hC₀ (r : K) (v : A) : ρ (C K r * rescale (c : K) v) = r * ρ v := by
    simpa only [coeff_zero_eq_constantCoeff_apply, pow_zero, mul_one] using hC r v 0
  have hInnerResidue (w : Fin 4 → A) (v : Fin 3 → A) (q : A)
      (h : w = Fin.cons (α := fun _ => A) (3 * q) (fun i => (PowerSeries.X : A) ^ (2 * P.m) * v i - q))
      (i : Fin 3) : ρ (w i.succ) = -ρ q := by
    have hZero : ρ ((PowerSeries.X : A) ^ (2 * P.m)) = 0 := by
      rw [hP, Nat.mul_one, map_pow ρ]
      change (constantCoeff K (PowerSeries.X : A)) ^ 2 = _
      rw [constantCoeff_X, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [h, Fin.cons_succ, map_sub ρ, map_mul ρ, hZero, zero_mul, zero_sub]
  have hTX (i : Fin 3) : ρ (T.x i.succ) = ρ (T.x 1) := by
    rw [(hXY i.succ).1, (hXY 1).1, hC₀, hC₀, hInnerResidue S.x P.x P.wPlus P.position_x i]
    have h := hInnerResidue S.x P.x P.wPlus P.position_x 0
    exact congrArg (fun q : K => (p : K) * q) h.symm
  have hTY (i : Fin 3) : ρ (T.y i.succ) = ρ (T.y 1) := by
    rw [(hXY i.succ).2, (hXY 1).2, hC₀, hC₀, hInnerResidue S.y P.y P.wMinus P.position_y i]
    have hY := hInnerResidue S.y P.y P.wMinus P.position_y 0
    exact congrArg (fun q : K => ((h : K) ^ 2) ^ 2 / (p : K) * q) hY.symm
  have hTE (i : Fin 3) : IsUnit (T.length 0 i.succ) := by
    have he : IsUnit (S.length 0 i.succ) := P.outer_length i ▸ (P.e i).isUnit
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [isUnit_iff_ne_zero, hR, hC₀]
    exact mul_ne_zero (pow_ne_zero 2 h.ne_zero) (isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp he))
  obtain ⟨Q, hQ⟩ := exists_centered_true_triple 3 (by decide) a' ha' _ _ _ T hTX hTY hTE
  have hQ₁ : Q.m = 1 := by omega
  have hQβ : ρ (Q.u 0 : A) = 1 := by
    rw [← true_triple_first_length_coefficient T Q hQ₁, hR, hC, true_triple_first_length_coefficient S P hP]
    exact hL
  have hDiff (w : Fin 4 → A) (v : Fin 3 → A) (q : A) (n : ℕ)
      (h : w = Fin.cons (α := fun _ => A) (3 * q) (fun i => (PowerSeries.X : A) ^ (2 * n) * v i - q))
      (hn : n = 1) :
      coeff K 2 (w 2) - coeff K 2 (w 1) = ρ (v 1) - ρ (v 0) := by
    rw [← map_sub (coeff K 2), h]
    change coeff K 2 ((PowerSeries.X : A) ^ (2 * n) * v 1 - q -
      ((PowerSeries.X : A) ^ (2 * n) * v 0 - q)) = _
    rw [sub_sub_sub_cancel_right, ← mul_sub, hn, Nat.mul_one]
    simpa only [zero_add, coeff_zero_eq_constantCoeff_apply, map_sub] using
      coeff_X_pow_mul (v 1 - v 0) 2 0
  have hQδ : ρ (Q.x 1) - ρ (Q.x 0) = 1 := by
    rw [← hDiff T.x Q.x Q.wPlus Q.m Q.position_x hQ₁, (hXY 2).1, (hXY 1).1, hC, hC, ← mul_sub,
      hDiff S.x P.x P.wPlus P.m P.position_x hP]
    exact hX
  have hQε : ρ (Q.y 1) - ρ (Q.y 0) = 1 := by
    have h := congrArg ρ (Q.inner_square 0)
    change ρ ((Q.u 0 : A) ^ 2) = ρ ((Q.x 1 - Q.x 0) * (Q.y 1 - Q.y 0)) at h
    rw [map_pow ρ, map_mul ρ, map_sub ρ, map_sub ρ, hQβ, hQδ, one_pow, one_mul] at h
    exact h.symm
  obtain ⟨g, _, hg⟩ := Q.proportional_columns
  have hg₁ : g = 1 := by
    rw [hg 1, hg 0, ← mul_sub, hQδ, mul_one] at hQε
    exact hQε
  exact ⟨h, a', T, Q, hI', hTime, hQ₁, hQβ, hQδ, fun i => ((hg i).trans (by rw [hg₁, one_mul])).symm⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
