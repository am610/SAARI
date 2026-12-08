import SaariVerification.DVRUniformizerOrder

/-!
An isolated nontrue binary zero at a transverse finite boundary has
physical-time length order one half. Its two circular components have
orders zero and twice the signed-length order. The relative acceleration
of the pair is singular and the exterior acceleration is regular.
-/
namespace SaariVerification

variable {k A K : Type*} [Field k] [CharZero k] [CommRing A] [IsLocalRing A]
  [Field K] [Algebra k A] [Algebra k K] [Algebra A K]

set_option maxHeartbeats 1300000 in
/-- At an isolated nontrue binary zero the signed length has order
    `ρ` in the transverse parameter and physical time has order `m + 1`.
    The Newtonian binary equations force `2 * ρ = m + 1`.
    A regular angular-rate error is allowed in the circular equations. -/
theorem transverse_nontrue_binary_length_order (D : Derivation k K K)
    (hf : Function.Injective (algebraMap A K))
    (hRegular : ∀ a, D (algebraMap A K a) ∈ (algebraMap A K).range)
    (z : A) (hz₀ : algebraMap A K z ≠ 0) (hz : z ∈ IsLocalRing.maximalIdeal A)
    {d : A} (hd : IsUnit d) (hD : D (algebraMap A K z) = algebraMap A K d)
    (m ρ : ℤ) (hρ : 0 < ρ) (r X Y V W εX εY EX EY : K)
    (hR : HasUniformizerOrder (algebraMap A K) z r ρ)
    (hX : HasUniformizerOrder (algebraMap A K) z X 0)
    (hY : HasUniformizerOrder (algebraMap A K) z Y (2 * ρ))
    (hεX : εX ∈ (algebraMap A K).range) (hεY : εY ∈ (algebraMap A K).range)
    (hEX : EX ∈ (algebraMap A K).range) (hEY : EY ∈ (algebraMap A K).range)
    (hKinX : D X = (algebraMap A K z) ^ m * V + εX * X)
    (hKinY : D Y = (algebraMap A K z) ^ m * W + εY * Y)
    (hAccX : D V = (algebraMap A K z) ^ m * (-(2 : K) * X * (r⁻¹) ^ 3 + EX) + εX * V)
    (hAccY : D W = (algebraMap A K z) ^ m * (-(2 : K) * Y * (r⁻¹) ^ 3 + EY) + εY * W) :
    2 * ρ = m + 1 := by
  classical
  let f := algebraMap A K
  let Z := f z
  let T := f.range
  let FX := -(2 : K) * X * (r⁻¹) ^ 3 + EX
  let FY := -(2 : K) * Y * (r⁻¹) ^ 3 + EY
  have hRegular' (a : A) : ∃ b : A, D (f a) = f b := by
    obtain ⟨b, hb⟩ := hRegular a
    exact ⟨b, hb.symm⟩
  have hTwoA : IsUnit (-(2 : A)) := by
    rw [← map_ofNat (algebraMap k A) 2, ← map_neg]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : -(2 : k) ≠ 0)).map _
  have hTwo : HasUniformizerOrder f z (-(2 : K)) 0 := by
    have h := HasUniformizerOrder.of_unit (f := f) (z := z) hTwoA.unit
    simpa only [hTwoA.unit_spec, map_neg, map_ofNat] using h
  have hForce {x ext : K} {v : ℤ} (hx : HasUniformizerOrder f z x v) (hv : v < 3 * ρ)
      (he : ext ∈ T) : HasUniformizerOrder f z (-(2 : K) * x * (r⁻¹) ^ 3 + ext) (v - 3 * ρ) := by
    have hRaw := (hTwo.mul hz₀ hx).mul hz₀ ((hR.inv hz₀).pow hz₀ 3)
    have hOrd : HasUniformizerOrder f z (-(2 : K) * x * (r⁻¹) ^ 3) (v - 3 * ρ) := by
      convert hRaw using 1
      omega
    exact hOrd.add_regular hz₀ hz (by omega) he
  have hFX : HasUniformizerOrder f z FX (0 - 3 * ρ) := hForce hX (by omega) hEX
  have hFY : HasUniformizerOrder f z FY (2 * ρ - 3 * ρ) := hForce hY (by omega) hEY
  have hXreg : X ∈ T := (hX.regular_iff hf hz₀ hz).mpr le_rfl
  have hDXreg : D X ∈ T := by
    obtain ⟨a, ha⟩ := hXreg
    rw [← ha]
    exact hRegular a
  have hVreg : Z ^ m * V ∈ T := by
    have h := T.sub_mem hDXreg (T.mul_mem hεX hXreg)
    rw [hKinX, add_sub_cancel_right] at h
    exact h
  have hErrorV : Z ^ (m + 1) * (εX * V) ∈ T := by
    rw [zpow_add₀ hz₀, zpow_one,
      show Z ^ m * Z * (εX * V) = (Z * εX) * (Z ^ m * V) by ring]
    exact T.mul_mem (T.mul_mem ⟨z, rfl⟩ hεX) hVreg
  have hXV : D V - εX * V = Z ^ m * FX := by rw [hAccX, add_sub_cancel_right]
  have hBound : Z ^ (m + 1) * (Z ^ m * FX) ∈ T := by
    rw [← hXV, mul_sub]
    exact T.sub_mem (derivative_regular_scaled_pow D f hRegular hz₀ m hVreg) hErrorV
  have hBoundOrder := (hFX.scale hz₀ m).scale hz₀ (m + 1)
  have hIneq := (hBoundOrder.regular_iff hf hz₀ hz).mp hBound
  have hDY := hY.derivation D hRegular' hz₀ hz hd hD (by omega)
  have hCY := hDY.add_regular_mul_of_lt hz₀ hz hY (by omega) (T.neg_mem hεY)
  have hKin : D Y + (-εY) * Y = Z ^ m * W := by rw [hKinY]; ring
  rw [hKin] at hCY
  have hWord : HasUniformizerOrder f z W (2 * ρ - 1 - m) := by
    have h := hCY.scale hz₀ (-m)
    rw [← mul_assoc, ← zpow_add₀ hz₀, neg_add_cancel, zpow_zero, one_mul] at h
    convert h using 1
    omega
  by_contra hClaim
  have hW_ne : 2 * ρ - 1 - m ≠ 0 := by
    intro h
    exact hClaim (by omega)
  have hDW := hWord.derivation D hRegular' hz₀ hz hd hD hW_ne
  have hCW := hDW.add_regular_mul_of_lt hz₀ hz hWord (by omega) (T.neg_mem hεY)
  have hAcc : D W + (-εY) * W = Z ^ m * FY := by
    change D W + (-εY) * W = _
    rw [hAccY]
    dsimp only [FY, Z]
    ring
  rw [hAcc] at hCW
  have hEqual := hCW.order_unique hf hz₀ hz (hFY.scale hz₀ m)
  omega

end SaariVerification
