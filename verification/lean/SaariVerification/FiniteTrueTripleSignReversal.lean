import SaariVerification.FiniteTrueTripleCanonicalSigns

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries

set_option maxRecDepth 4700 in
set_option maxHeartbeats 15500000 in
/-- A normalized true triple admits a similarity that reverses all three
exterior signed residues while leaving the inner leading data normalized. -/
theorem exists_sign_reversed_normalized_true_triple {K : Type*} [Field K] [CharZero K]
    (a I J U : K) (h : Kˣ) (hh : (h : K) ^ 2 = -1) (ha : a ^ 2 = 3 / 2) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation K K K)
    ∀ (S : FiniteLaurentNewtonianSystem K K D I J U) (P : CenteredTrueTriple S), P.m = 1 →
      ρ (P.u 0 : A) = 1 → ρ (P.x 1) - ρ (P.x 0) = 1 →
      ∃ (T : FiniteLaurentNewtonianSystem K K D I ((h : K) * J) (-U)) (Q : CenteredTrueTriple T),
        Q.m = 1 ∧ ρ (Q.u 0 : A) = 1 ∧ ρ (Q.x 1) - ρ (Q.x 0) = 1 ∧ (∀ i, ρ (Q.x i) = ρ (Q.y i)) ∧
        ∀ i : Fin 3, ρ (Q.e i : A) = -ρ (P.e i : A) := by
  intro A t ρ D S P hm hβ hDiff
  let c := h⁻¹
  let s : Kˣ := Units.mk0 (-1) (neg_ne_zero.mpr one_ne_zero)
  have hcVal : (c : K) = (h : K)⁻¹ := map_units_inv (RingHom.id K) h
  have hc : (c : K) ^ 2 = -1 := by
    rw [hcVal, inv_pow, hh, inv_neg, inv_one]
  have hTime : ((h : K) ^ 3)⁻¹ * (a * (c : K) ^ (-(3 : ℤ))) = a := by
    have he : (c : K) ^ (-(3 : ℤ)) = (h : K) ^ 3 := by
      rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by decide, zpow_natCast]
      rw [hcVal, inv_pow, inv_inv]
    rw [he, ← mul_assoc, mul_comm _ a, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 h.ne_zero), mul_one]
  let Scaled (a' I' J' U' : K) := ∃ T : FiniteLaurentNewtonianSystem K K
      (scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a') (0 : Derivation K K K)) I' J' U',
      (∀ i, T.x i = -rescale (c : K) (S.x i) ∧ T.y i = -rescale (c : K) (S.y i)) ∧
      ∀ i j, T.length i j = -rescale (c : K) (S.length i j)
  have hRaw : Scaled (((h : K) ^ 3)⁻¹ * (a * (c : K) ^ (-(3 : ℤ))))
      ((((h : K) ^ 2) ^ 2) * algebraMap K K I) ((h : K) * algebraMap K K J) (((h : K) ^ 2)⁻¹ * algebraMap K K U) := by
    obtain ⟨T, hT, hL⟩ := exists_similarity_rescale (3 : ℤ) a h c s I J U S
    refine ⟨T, fun i => ?_, fun i j => ?_⟩
    · have hs : (s : K) = -1 := rfl
      have hScalar : (((h : K) ^ 2) ^ 2 / (s : K)) = -1 := by rw [hh, hs]; norm_num
      refine ⟨?_, ?_⟩
      · simpa only [hs, map_neg, map_one, neg_one_mul] using (hT i).1
      · have he := (hT i).2
        rw [hScalar] at he
        simpa only [map_neg, map_one, neg_one_mul] using he
    · simpa only [hh, map_neg, map_one, neg_one_mul] using hL i j
  have hSelf (x : K) : algebraMap K K x = x := rfl
  have hSim : Scaled a I ((h : K) * J) (-U) := by
    simpa only [hTime, hh, neg_sq, one_pow, one_mul, inv_neg, inv_one, neg_one_mul, hSelf] using hRaw
  obtain ⟨T, hT, hLength⟩ := hSim
  have hρ (v : A) : ρ (-rescale (c : K) v) = -ρ v := by
    change constantCoeff K (-rescale (c : K) v) = _
    rw [map_neg, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply]
  have hPosition (w : Fin 4 → A) (v : Fin 3 → A) (p : A)
      (hp : w = Fin.cons (α := fun _ => A) (3 * p) (fun i => (PowerSeries.X : A) ^ (2 * P.m) * v i - p))
      (i : Fin 3) : ρ (w i.succ) = -ρ p := by
    rw [hp, Fin.cons_succ, hm, Nat.mul_one, map_sub ρ, map_mul ρ, map_pow ρ]
    change (constantCoeff K (PowerSeries.X : A)) ^ 2 * ρ (v i) - ρ p = _
    rw [constantCoeff_X, zero_pow (by decide : 2 ≠ (0 : ℕ)), zero_mul, zero_sub]
  have hTX (i : Fin 3) : ρ (T.x i.succ) = ρ (T.x 1) := by
    rw [(hT i.succ).1, (hT 1).1, hρ, hρ, show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      hPosition _ _ _ P.position_x, hPosition _ _ _ P.position_x]
  have hTY (i : Fin 3) : ρ (T.y i.succ) = ρ (T.y 1) := by
    rw [(hT i.succ).2, (hT 1).2, hρ, hρ, show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      hPosition _ _ _ P.position_y, hPosition _ _ _ P.position_y]
  have hE (i : Fin 3) : IsUnit (T.length 0 i.succ) := by
    rw [hLength, ← P.outer_length]
    exact ((P.e i).isUnit.map (rescale (c : K))).neg
  have ha₀ : a ≠ 0 := by intro he; rw [he, zero_pow (by decide : 2 ≠ (0 : ℕ))] at ha; norm_num at ha
  obtain ⟨Q, hQ⟩ := exists_centered_true_triple 3 (by decide) a ha₀ I ((h : K) * J) (-U) T hTX hTY hE
  have hQm : Q.m = 1 := by omega
  have hLength₂ := Q.inner_length 0
  change T.length 1 2 = (PowerSeries.X : A) ^ (2 * Q.m) * (Q.u 0 : A) at hLength₂
  have hPedge := P.inner_length 0
  change S.length 1 2 = (PowerSeries.X : A) ^ (2 * P.m) * (P.u 0 : A) at hPedge
  have hQu : ρ (Q.u 0 : A) = 1 := by
    have he := congrArg (coeff K 2) hLength₂
    rw [hQm, Nat.mul_one, coeff_X_pow_mul', if_pos (le_refl 2), Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      hLength, map_neg, coeff_rescale, hc, hPedge, hm, Nat.mul_one, coeff_X_pow_mul', if_pos (le_refl 2),
      Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hβ, mul_one, neg_neg] at he
    exact he.symm
  have hDiff₂ (w : Fin 4 → A) (v : Fin 3 → A) (p : A) (m : ℕ) (hn : m = 1)
      (hp : w = Fin.cons (α := fun _ => A) (3 * p) (fun i => (PowerSeries.X : A) ^ (2 * m) * v i - p)) :
      coeff K 2 (w 2) - coeff K 2 (w 1) = ρ (v 1) - ρ (v 0) := by
    rw [← map_sub (coeff K 2), hp]
    change coeff K 2 ((PowerSeries.X : A) ^ (2 * m) * v 1 - p -
      ((PowerSeries.X : A) ^ (2 * m) * v 0 - p)) = _
    rw [sub_sub_sub_cancel_right, ← mul_sub, hn, Nat.mul_one, coeff_X_pow_mul', if_pos (le_refl 2),
      Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_sub ρ]
  have hQx : ρ (Q.x 1) - ρ (Q.x 0) = 1 := by
    rw [← hDiff₂ T.x Q.x Q.wPlus Q.m hQm Q.position_x, (hT 2).1, (hT 1).1, map_neg, map_neg, coeff_rescale,
      coeff_rescale, hc, neg_one_mul, neg_one_mul, neg_neg, neg_neg, hDiff₂ S.x P.x P.wPlus P.m hm P.position_x, hDiff]
  have hQy : ρ (Q.y 1) - ρ (Q.y 0) = 1 := by
    have he := congrArg ρ (Q.inner_square 0)
    change ρ ((Q.u 0 : A) ^ 2) = ρ ((Q.x 1 - Q.x 0) * (Q.y 1 - Q.y 0)) at he
    rw [map_pow ρ, map_mul ρ, map_sub ρ, map_sub ρ, hQu, hQx, one_pow, one_mul] at he
    exact he.symm
  obtain ⟨g, _, hg⟩ := Q.proportional_columns
  have hg₁ : g = 1 := by rw [hg 1, hg 0, ← mul_sub, hQx, mul_one] at hQy; exact hQy
  refine ⟨T, Q, hQm, hQu, hQx, fun i => (by simpa only [hg₁, one_mul] using (hg i).symm), fun i => ?_⟩
  rw [Q.outer_length, hLength, hρ, P.outer_length]

end

end SaariVerification.FiniteLaurentNewtonianSystem
