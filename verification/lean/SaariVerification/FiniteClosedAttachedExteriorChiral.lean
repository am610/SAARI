import SaariVerification.LaurentSignedReciprocalDefect
import SaariVerification.MonomialTimeVelocityTerms

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxRecDepth 4200 in
set_option maxHeartbeats 12500000 in
/-- At the critical attached triangle the exterior plus center has
no early displacement. Its chiral pairing has a first nonconstant
coefficient fixed by the signed attachment reciprocal. -/
theorem closed_attached_critical_exterior_chiral {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s d : ℤ) (hd : 0 < d) (hInner : 3 * d = s) (hTime : 2 * N = 3 * s)
    (a : K) (ha : a ≠ 0) (p q : K⸨X⸩) (A B β : K) (hβ : β ≠ 0) (hSq : A * B = β ^ 2)
    (hp : LaurentTermAt p 0 (p.coeff 0)) (hq : LaurentTermAt q 0 (B / 4)) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    let G := 12 * (D p * q)
    LaurentTermAt (D (D p)) (-d) (-(A * β⁻¹ ^ 3) / 3) →
    LaurentTermAt (D (D q)) (-s) (-(B * β⁻¹ ^ 3) / 3) →
    LaurentTermAt (p - HahnSeries.single 0 (p.coeff 0)) (2 * d + 1) (p.coeff (2 * d + 1)) ∧
      LaurentTermAt (G - HahnSeries.single 0 (G.coeff 0)) (N - d) (-(β⁻¹ / (a * ((N - d : ℤ) : K)))) := by
  intro t D G hP hQ
  have hBounds : 1 < d := by omega
  have hb : 0 < N - d := by omega
  have hb' : 0 < N - d + 1 := by omega
  have hD (b : ℤ) (h₀ : 0 < b) (h₁ : b < N) (p : K⸨X⸩) (v : K)
      (hReg : LaurentTermAt p 0 (p.coeff 0)) (hAcc : LaurentTermAt (D (D p)) (b - 2 * N) v) :=
    monomial_time_position_term_minus_constant (k := k) N b h₀ h₁ a ha p v hReg hAcc
  have hp' := hD (2 * d + 1) (by omega) (by omega) p 0 hp (hP.earlier (by omega))
  have hq' := hD (N - d + 1) hb' (by omega) q 0 ⟨hq.lower, rfl⟩ (hQ.earlier (by omega))
  have hV := monomial_time_velocity_term_minus_constant (k := k) N (N - d) hb.ne' a ha p
    (-(A * β⁻¹ ^ 3) / 3) (by simpa only [show N - d - N = -d by omega] using hP)
  let c := (D p).coeff 0
  let w := HahnSeries.single (0 : ℤ) c
  let u := HahnSeries.single (0 : ℤ) (B / 4)
  let m : K⸨X⸩ := HahnSeries.single 0 (12 * (c * (B / 4)))
  have hw : LaurentTermAt w 0 c := LaurentTermAt.const c
  have hq₁ : LaurentTermAt (q - u) (N - d + 1) (q.coeff (N - d + 1)) := by
    rwa [hq.coeff] at hq'
  have hA := hV.mul hq
  have hB := (hw.mul hq₁).earlier (by omega : N - d < 0 + (N - d + 1))
  have hSum : LaurentTermAt ((D p - w) * q + w * (q - u)) (N - d)
      (((-(A * β⁻¹ ^ 3) / 3) / (a * ((N - d : ℤ) : K))) * (B / 4)) := by
    have hA' : LaurentTermAt ((D p - w) * q) (N - d)
        (((-(A * β⁻¹ ^ 3) / 3) / (a * ((N - d : ℤ) : K))) * (B / 4)) := by
      simpa only [add_zero] using hA
    simpa only [add_zero] using hA'.add hB
  have h12 : LaurentTermAt (12 : K⸨X⸩) 0 (12 : K) := by
    simpa only [← HahnSeries.C_apply, map_ofNat] using LaurentTermAt.const (12 : K)
  have hm : (12 : K⸨X⸩) * (w * u) = m := by
    have h : (12 : K⸨X⸩) = HahnSeries.single 0 (12 : K) := by rw [← HahnSeries.C_apply, map_ofNat]
    rw [h]
    dsimp only [w, u, m]
    simp only [HahnSeries.single_mul_single, add_zero]
  have he : G - m = 12 * ((D p - w) * q + w * (q - u)) := by
    rw [← hm]
    dsimp only [G]
    ring
  have hCoeff : (12 : K) * (((-(A * β⁻¹ ^ 3) / 3) / (a * ((N - d : ℤ) : K))) * (B / 4)) =
      -(β⁻¹ / (a * ((N - d : ℤ) : K))) := by
    have hProd : A * β⁻¹ ^ 3 * B = β⁻¹ := by
      rw [mul_right_comm, hSq]
      field_simp [hβ] <;> ring
    calc
      _ = -(A * β⁻¹ ^ 3 * B / (a * ((N - d : ℤ) : K))) := by ring
      _ = _ := by rw [hProd]
  have hTerm : LaurentTermAt (G - m) (N - d) (-(β⁻¹ / (a * ((N - d : ℤ) : K)))) := by
    rw [he, ← hCoeff]
    simpa only [zero_add] using h12.mul hSum
  have h0 := (hTerm.earlier hb).coeff
  change (G - HahnSeries.single 0 (12 * (c * (B / 4)))).coeff 0 = 0 at h0
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same] at h0
  refine ⟨hp', ?_⟩
  rw [sub_eq_zero.mp h0]
  exact hTerm

end

end SaariVerification
