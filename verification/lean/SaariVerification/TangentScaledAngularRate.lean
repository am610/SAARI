import SaariVerification.ScaledCircularAcceleration
import SaariVerification.TangentCircularForceOrder

namespace SaariVerification

set_option maxHeartbeats 5200000 in
/-- In a tangent chart, a strict gap between two force orders makes the
scaled angular rate regular whenever both scaled positions are units. -/
theorem tangent_scaled_angular_rate_regular
    {k A F : Type*} [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m n : ℤ) (ω : F)
    (x y : Aˣ) (p q : ℤ) (hpq : p < q) :
    let f := algebraMap A F
    let Z := f z
    let Δ := Z ^ m • D
    let P (a : F) := D a + ω * a
    (∀ a, Δ (f a) ∈ f.range) → Δ Z / Z ∈ f.range →
    HasUniformizerOrder f z (P (P (Z ^ (-n) * f (x : A)))) p →
    Z ^ (-q) * P (P (Z ^ (-n) * f (y : A))) ∈ f.range → Z ^ m * ω ∈ f.range := by
  intro f Z Δ P hReg hLog hx hy
  have hz₀ : Z ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective A F)).mpr hz.ne_zero
  let ell := D Z / Z
  let ω' := Z ^ m * (ω - (n : F) * ell)
  let γ := Z ^ m * (m : F) * ell
  let T (a : F) := Δ a + ω' * a
  let acc (a : F) := T (T a) - γ * T a
  let e := 2 * m + n
  have hLog' : Z ^ m * ell ∈ f.range := by
    change Z ^ m * D Z / Z ∈ f.range at hLog
    simpa only [ell, mul_div_assoc] using hLog
  have hInt (a : ℤ) : (a : F) ∈ f.range := ⟨(a : A), map_intCast f a⟩
  have hγ : γ ∈ f.range := by
    have he : γ = (m : F) * (Z ^ m * ell) := by dsimp only [γ]; ring
    rw [he]
    exact f.range.mul_mem (hInt m) hLog'
  have hAcc (v : A) : acc (f v) = Z ^ e * P (P (Z ^ (-n) * f v)) := by
    have he := scaled_circular_acceleration D Z hz₀ m n ω (Z ^ (-n) * f v)
    change acc (Z ^ n * (Z ^ (-n) * f v)) = _ at he
    rw [← mul_assoc, ← zpow_add₀ hz₀, add_neg_cancel, zpow_zero, one_mul] at he
    exact he
  have hStrong : HasUniformizerOrder f z (acc (f (x : A))) (e + p) := by
    rw [hAcc]
    exact hx.scale hz₀ e
  have hWeak : Z ^ (-(e + q)) * acc (f (y : A)) ∈ f.range := by
    rw [hAcc, ← mul_assoc, ← zpow_add₀ hz₀, show -(e + q) + e = -q by omega]
    exact hy
  have hω := tangent_circular_rate_regular_of_force_orders hz Δ ω' γ x y (e + p) (e + q)
    (by omega) hReg hLog hγ hStrong hWeak
  have he : Z ^ m * ω = ω' + (n : F) * (Z ^ m * ell) := by dsimp only [ω']; ring
  rw [he]
  exact f.range.add_mem hω (f.range.mul_mem (hInt n) hLog')

end SaariVerification
