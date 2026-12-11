import SaariVerification.PolynomialPackBivariate

namespace SaariVerification

open Polynomial

theorem eval_packBivariate (step : ℕ) (b : ℤ) (p : ℤ[X][X]) :
    (packBivariate step p).eval b = p.eval₂ (evalRingHom (b ^ step)) b := by
  have H : (evalRingHom b).comp (packBivariate step) =
      (eval₂RingHom (evalRingHom (b ^ step)) b : ℤ[X][X] →+* ℤ) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, packBivariate, coe_eval₂RingHom, eval₂_C, coe_evalRingHom,
        AlgHom.coe_toRingHom]
      rw [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X]
    · change (packBivariate step (X : ℤ[X][X])).eval b = _
      simp [packBivariate]
  exact RingHom.congr_fun H p

/-- Replay at an encoded integer point with sufficient separation both
between ratio exponents and between integer coefficient digits. -/
theorem bivariate_eq_of_packed_eval (step : ℕ) (hs : 0 < step) (b : ℤ) (hb : b ≠ 0)
    (p q : ℤ[X][X]) (hp : p.natDegree < step) (hq : q.natDegree < step)
    (hBound : coefficientAbsSum (packBivariate step p) +
      coefficientAbsSum (packBivariate step q) < b.natAbs)
    (he : p.eval₂ (evalRingHom (b ^ step)) b = q.eval₂ (evalRingHom (b ^ step)) b) : p = q := by
  apply packBivariate_injective_on_degree hs hp hq
  exact intPolynomial_eq_of_absSum_eval hb _ _ hBound (by simpa only [eval_packBivariate] using he)

end SaariVerification
