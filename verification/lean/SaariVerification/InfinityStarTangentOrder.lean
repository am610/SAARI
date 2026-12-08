import SaariVerification.ScaledCircularAcceleration
import SaariVerification.TangentCircularForceOrder
import SaariVerification.InfinityStarStrongForce

namespace SaariVerification

set_option maxHeartbeats 5100000 in
/-- The force on a tangent star's inner separation has a pole relative
to its position, whereas the center separation is weakly forced.
The comparison applies to either weight of the inner circular column. -/
theorem infinity_star_tangent_force_time_order {k A F : Type*}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m a : ℤ) (n s : ℕ) (hs : 0 < s)
    (ω : F) (x w : Aˣ) :
    let f := algebraMap A F
    let Z := f z
    let Δ : Derivation k F F := Z ^ m • D
    let P (v : F) := D v + ω * v
    (∀ v, Δ (f v) ∈ f.range) → Δ Z / Z ∈ f.range →
    HasUniformizerOrder f z (P (P (Z ^ a * f (x : A)))) (a - 3 * (s : ℤ)) →
    Z ^ (-(n : ℤ)) * P (P (f (w : A))) ∈ f.range →
    Z ^ m * ω ∈ f.range ∧ 3 * (s : ℤ) ≤ 2 * m := by
  intro f Z Δ P hReg hLog hForce hCenter
  have hf := IsFractionRing.injective A F
  have hz₀ : Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z
  let ell := D Z / Z
  let b := Δ Z / Z
  let ω₀ := Z ^ m * ω
  let ω' (r : ℤ) := ω₀ + (r : F) * b
  let γ := Z ^ m * (m : F) * ell
  let T (θ v : F) := Δ v + θ * v
  let acc (θ v : F) := T θ (T θ v) - γ * T θ v
  have hb : b = Z ^ m * ell := by
    change (Z ^ m * D Z) / Z = Z ^ m * (D Z / Z)
    rw [mul_div_assoc]
  have hInt (r : ℤ) : (r : F) ∈ f.range := ⟨(r : A), map_intCast f r⟩
  have hTime : γ ∈ f.range := by
    have h : γ = (m : F) * b := by rw [hb]; dsimp only [γ]; ring
    rw [h]
    exact f.range.mul_mem (hInt m) hLog
  have hShift (r : ℤ) :
      Z ^ m * (ω - ((-r : ℤ) : F) * ell) = ω' r := by
    rw [Int.cast_neg, show ω' r = ω₀ + (r : F) * b from rfl, hb]
    dsimp only [ω₀]
    ring
  have hAcc (r : ℤ) (v : A) :
      acc (ω' r) (f v) = Z ^ (2 * m + -r) * P (P (Z ^ r * f v)) := by
    have he := scaled_circular_acceleration D Z hz₀ m (-r) ω (Z ^ r * f v)
    change acc (Z ^ m * (ω - ((-r : ℤ) : F) * ell))
      (Z ^ (-r) * (Z ^ r * f v)) = _ at he
    rwa [hShift, ← mul_assoc, ← zpow_add₀ hz₀, neg_add_cancel, zpow_zero, one_mul] at he
  have hStrong : HasUniformizerOrder f z (acc (ω' a) (f (x : A))) (2 * m - 3 * (s : ℤ)) := by
    rw [hAcc, show 2 * m - 3 * (s : ℤ) = (2 * m + -a) + (a - 3 * (s : ℤ)) by omega]
    exact hForce.scale hz₀ _
  have hWeak : Z ^ (-(2 * m + (n : ℤ))) * acc ω₀ (f (w : A)) ∈ f.range := by
    have hω₀ : ω' 0 = ω₀ := by simp [ω']
    rw [← hω₀, hAcc, neg_zero, add_zero, zpow_zero, one_mul,
      ← mul_assoc, ← zpow_add₀ hz₀, show -(2 * m + (n : ℤ)) + 2 * m = -(n : ℤ) by omega]
    exact hCenter
  have hTerm : (a : F) * b ∈ f.range := f.range.mul_mem (hInt a) hLog
  have hω : ω₀ ∈ f.range := by
    by_contra h
    have hω₀ : ω₀ ≠ 0 := fun he => h (he ▸ f.range.zero_mem)
    obtain ⟨p, u, hp⟩ := discrete_valuation_fraction_unit_power hz hω₀
    have hOrd : HasUniformizerOrder f z ω₀ p := ⟨u, hp⟩
    have hp₀ : p < 0 := lt_of_not_ge (fun hp' => h ((hOrd.regular_iff hf hz₀ hzM).mpr hp'))
    have hOrd' : HasUniformizerOrder f z (ω' a) p := hOrd.add_regular hz₀ hzM hp₀ hTerm
    have hX := tangent_circular_acceleration_singular_order hz Δ (ω' a) γ p hp₀ x hReg hLog hTime hOrd'
    have hW := tangent_circular_acceleration_singular_order hz Δ ω₀ γ p hp₀ w hReg hLog hTime hOrd
    have hEq := HasUniformizerOrder.order_unique hf hz₀ hzM hStrong hX
    have hGe := ((hW.scale hz₀ (-(2 * m + (n : ℤ)))).regular_iff hf hz₀ hzM).mp hWeak
    omega
  have hω' : ω' a ∈ f.range := f.range.add_mem hω hTerm
  have hAccReg : acc (ω' a) (f (x : A)) ∈ f.range := by
    simpa only [zpow_zero, neg_zero, one_mul] using
      tangent_circular_acceleration_preserves_order hz Δ (ω' a) γ 0 (x : A) hReg hLog hω' hTime
  have hOrder := (hStrong.regular_iff hf hz₀ hzM).mp hAccReg
  exact ⟨hω, by omega⟩

set_option maxHeartbeats 4400000 in
/-- The divided Newtonian forces on a tangent star determine regularity
of rotation and the lower bound on the pole order of physical time. -/
theorem infinity_star_tangent_time_order_of_force_equations {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (f : A →ₐ[k] F) (hf : f.toRingHom = algebraMap A F)
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (n s : ℕ) (hs : 0 < s)
    (ω : F) (p q : Aˣ) (u : Fin 3 → Aˣ) (x y ex ey : Fin 3 → A)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i) :
    let Z := f z
    let Δ : Derivation k F F := Z ^ m • D
    let T (θ : F) : F →ₗ[k] F := D.toLinearMap + θ • LinearMap.id
    (∀ v, Δ (f v) ∈ f.toRingHom.range) → Δ Z / Z ∈ f.toRingHom.range →
    (∀ i, T ω (T ω (Z ^ (-(2 * (n : ℤ))) * f (x i))) =
      Z ^ (-(2 * (n : ℤ))) * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u x i)) + Z ^ (n : ℤ) * f (ex i)) →
    (∀ i, T (-ω) (T (-ω) (Z ^ (2 * ((n : ℤ) + (s : ℤ))) * f (y i))) =
      Z ^ (2 * ((n : ℤ) + (s : ℤ))) * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u y i)) +
        Z ^ (3 * (n : ℤ)) * f (ey i)) →
    Z ^ (-(n : ℤ)) * T ω (T ω (f (p : A))) ∈ f.toRingHom.range →
    Z ^ (-(3 * (n : ℤ))) * T (-ω) (T (-ω) (f (q : A))) ∈ f.toRingHom.range →
    Z ^ m * ω ∈ f.toRingHom.range ∧ 3 * (s : ℤ) ≤ 2 * m := by
  intro Z Δ T hReg hLog hX hY hP hQ
  have hfInj : Function.Injective f := by
    change Function.Injective f.toRingHom
    rw [hf]
    exact IsFractionRing.injective A F
  have hz₀ : Z ≠ 0 := (map_ne_zero_iff f.toRingHom hfInj).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z
  have hReg' (v : A) : (algebraMap A F z) ^ m * D (algebraMap A F v) ∈ (algebraMap A F).range := by
    have h := hReg v
    change f.toRingHom z ^ m * D (f.toRingHom v) ∈ f.toRingHom.range at h
    rwa [hf] at h
  have hLog' : ((algebraMap A F z) ^ m * D (algebraMap A F z)) / algebraMap A F z ∈
      (algebraMap A F).range := by
    change (f.toRingHom z ^ m * D (f.toRingHom z)) / f.toRingHom z ∈ f.toRingHom.range at hLog
    rwa [hf] at hLog
  have hRun (θ : F) (w : Aˣ) (a : ℤ) (N : ℕ) (v e : Fin 3 → A)
      (hPrior : a - 3 * (s : ℤ) < N)
      (hLift : ∀ i, T θ (T θ (Z ^ a * f (v i))) =
        Z ^ a * ((Z ^ (3 * s))⁻¹ * f (triangleLiftedForce u v i)) + Z ^ (N : ℤ) * f (e i))
      (hWeak : Z ^ (-(N : ℤ)) * T θ (T θ (f (w : A))) ∈ f.toRingHom.range)
      (i j : Fin 3) (hV : IsUnit (v i - v j))
      (hUnit : IsUnit (triangleLiftedForce u v i - triangleLiftedForce u v j)) :
      Z ^ m * θ ∈ f.toRingHom.range ∧ 3 * (s : ℤ) ≤ 2 * m := by
    have hLead := infinity_star_strong_acceleration_order f (T θ) hz₀ hzM a N s hPrior v e u i j hUnit hLift
    change HasUniformizerOrder f.toRingHom z (T θ (T θ (f.toRingHom z ^ a * f.toRingHom (v i - v j)))) _ at hLead
    rw [← hV.unit_spec, hf] at hLead
    change f.toRingHom z ^ (-(N : ℤ)) * T θ (T θ (f.toRingHom (w : A))) ∈ f.toRingHom.range at hWeak
    rw [hf] at hWeak
    have h := infinity_star_tangent_force_time_order D hz m a N s hs θ hV.unit w
      hReg' hLog' hLead hWeak
    change f.toRingHom z ^ m * θ ∈ f.toRingHom.range ∧ _
    rw [hf]
    exact h
  rcases infinity_star_inner_force_separation (k := k) u x y hSq with ⟨i, j, hij, hF⟩ | ⟨i, j, hij, hF⟩
  · exact hRun ω p (-(2 * (n : ℤ))) n x ex (by omega) hX hP i j hij hF
  · have h := hRun (-ω) q (2 * ((n : ℤ) + (s : ℤ))) (3 * n) y ey (by push_cast; omega)
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hY)
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hQ) i j hij hF
    refine ⟨?_, h.2⟩
    have he := f.toRingHom.range.neg_mem h.1
    simpa only [mul_neg, neg_neg] using he

end SaariVerification
