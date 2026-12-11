import SaariVerification.LocalDerivation
import Mathlib.Tactic

namespace SaariVerification

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Rescaling time and positions in a rotating circular frame gives the
weighted acceleration identity with the logarithmic parameter correction. -/
theorem scaled_circular_acceleration
    (D : Derivation k F F) (z : F) (hz : z ≠ 0) (m n : ℤ) (ω x : F) :
    let ell := D z / z
    let Δ := z ^ m • D
    let ω' := z ^ m * (ω - (n : F) * ell)
    let γ := z ^ m * (m : F) * ell
    let P (v : F) := D v + ω * v
    let T (v : F) := Δ v + ω' * v
    T (T (z ^ n * x)) - γ * T (z ^ n * x) = z ^ (2 * m + n) * P (P x) := by
  intro ell Δ ω' γ P T
  have hPower (p : ℤ) : D (z ^ p) = (p : F) * ell * z ^ p := by
    rw [D.leibniz_zpow, zpow_sub₀ hz, zpow_one]
    simp only [zsmul_eq_mul, smul_eq_mul, ell, div_eq_mul_inv]
    ring
  have hDelta (v : F) : Δ v = z ^ m * D v := rfl
  have hLift (v : F) : T (z ^ n * v) = z ^ m * (z ^ n * P v) := by
    change Δ (z ^ n * v) + ω' * (z ^ n * v) = _
    rw [hDelta, D.leibniz, smul_eq_mul, smul_eq_mul, hPower]
    dsimp only [ω', P]
    ring
  have hProd (v w : F) : T (v * w) = Δ v * w + v * T w := by
    change Δ (v * w) + ω' * (v * w) = Δ v * w + v * (Δ w + ω' * w)
    rw [Δ.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hγ : Δ (z ^ m) = γ * z ^ m := by
    rw [hDelta, hPower]
    dsimp only [γ]
    ring
  rw [hLift x, hProd, hγ, hLift]
  have hExp : z ^ (2 * m + n) = z ^ m * (z ^ m * z ^ n) := by
    rw [show 2 * m + n = m + (m + n) by omega, zpow_add₀ hz, zpow_add₀ hz]
  rw [hExp]
  ring

end SaariVerification
