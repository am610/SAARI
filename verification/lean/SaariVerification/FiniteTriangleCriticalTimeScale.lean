import SaariVerification.LocalDifferentialOrder

/-!
The kinetic determinant and constant cross pairings fix the local
orders of the two circular scales and of the physical-time derivative.
-/
namespace SaariVerification

private theorem triangle_local_log_derivative_regular {A F : Type*}
    [CommRing A] [Field F] (f : A →+* F) (p t K s : A) (v g : Aˣ) (q : F)
    (h : f p * f t = f (v : A) * (f (g : A) * q + f K * f s)) : q ∈ f.range := by
  have hv : f (v : A) ≠ 0 := (v.map f.toMonoidHom).ne_zero
  have hg : f (g : A) ≠ 0 := (g.map f.toMonoidHom).ne_zero
  refine ⟨(↑g⁻¹ : A) * ((↑v⁻¹ : A) * (p * t) - K * s), ?_⟩
  apply mul_left_cancel₀ hg
  simp only [map_mul, map_sub, map_units_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hg, one_mul]
  apply mul_left_cancel₀ hv
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hv, one_mul, h]
  ring

set_option maxHeartbeats 3500000 in
/-- The first two circular scales are units at the zero of the signed
    length ratio. The physical derivative is transverse and drops order
    by twice the order of the ratio parameter. -/
theorem critical_triangle_scales_regular_and_time_order {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D δ : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * δ (algebraMap A F a) ∈ (algebraMap A F).range)
    (d : Aˣ) (hTransverse : algebraMap A F z ^ m * δ (algebraMap A F z) = algebraMap A F (d : A))
    (t X Y : A) (ht : ¬IsUnit t) (hδ : δ (algebraMap A F t) = 1)
    (hTime : ∀ x, D x = D (algebraMap A F t) * δ x)
    (uX uY : Aˣ)
    (hX : δ (algebraMap A F X) = algebraMap A F t * algebraMap A F (uX : A))
    (hY : δ (algebraMap A F Y) = algebraMap A F t * algebraMap A F (uY : A))
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (G : Aˣ) (CX CY P R : A) (hC : IsUnit (-3 * P * R))
    (hP : algebraMap A F P = D a * b * algebraMap A F (G : A) +
      a * b * algebraMap A F CY * D (algebraMap A F X))
    (hR : algebraMap A F R = a * D b * algebraMap A F (G : A) +
      a * b * algebraMap A F CX * D (algebraMap A F Y))
    (hK : (a * b) ^ 2 * D (algebraMap A F X) * D (algebraMap A F Y) = algebraMap A F (-3 * P * R)) :
    let e := m + 1
    ∃ (ut ua ub c : Aˣ), t = z ^ e * (ut : A) ∧ a = algebraMap A F (ua : A) ∧ b = algebraMap A F (ub : A) ∧
      (∀ x : A, algebraMap A F z ^ (m + e) * D (algebraMap A F x) ∈ (algebraMap A F).range) ∧
      algebraMap A F z ^ (m + e) * D (algebraMap A F z) = algebraMap A F (c : A) := by
  let f := algebraMap A F
  let Z := f z
  let e := m + 1
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hδ' : δ (f t) = f (↑(1 : Aˣ) : A) := by simp [hδ, f]
  obtain ⟨ut, hut⟩ := transverse_parameter_unit_determines_order hf δ hz m hRegular d.isUnit hTransverse
    t ht 1 hδ'
  let V := (a * b) * D (f t) * f t
  have hX' : δ (f X) = f t * f (uX : A) := hX
  have hY' : δ (f Y) = f t * f (uY : A) := hY
  have hTime' (x : F) : D x = D (f t) * δ x := hTime x
  have hK' : (a * b) ^ 2 * D (f X) * D (f Y) = f (-3 * P * R) := hK
  have hSquare : V ^ 2 * f (↑(uX * uY) : A) = f (-3 * P * R) := by
    calc
      _ = (a * b) ^ 2 * D (f X) * D (f Y) := by
        rw [Units.val_mul, map_mul, hTime' (f X), hTime' (f Y), hX', hY']
        dsimp only [V]
        ring
      _ = _ := hK'
  have hXY : f (↑(uX * uY) : A) ≠ 0 := ((uX * uY).map f.toMonoidHom).ne_zero
  have hV : V ^ 2 = f (↑(hC.unit * (uX * uY)⁻¹) : A) := by
    rw [Units.val_mul, map_mul, hC.unit_spec, map_units_inv]
    exact (eq_div_iff hXY).mpr hSquare |>.trans (div_eq_mul_inv _ _)
  obtain ⟨v, hv⟩ := discrete_valuation_unit_of_square_unit hz V _ hV
  have hP' : f P = (a * b) * D (f t) * (f (G : A) * (δ a / a) + f CY * f (t * (uX : A))) := by
    change f P = D a * b * f (G : A) + a * b * f CY * D (f X) at hP
    rw [hP, hTime' a, hTime' (f X), hX', map_mul f t (uX : A)]
    field_simp [ha]
    ring
  have hR' : f R = (a * b) * D (f t) * (f (G : A) * (δ b / b) + f CX * f (t * (uY : A))) := by
    change f R = a * D b * f (G : A) + a * b * f CX * D (f Y) at hR
    rw [hR, hTime' b, hTime' (f Y), hY', map_mul f t (uY : A)]
    field_simp [hb]
    ring
  have hPa : f P * f t = f (v : A) * (f (G : A) * (δ a / a) + f CY * f (t * (uX : A))) := by
    rw [hP', ← hv]
    dsimp only [V]
    ring
  have hRb : f R * f t = f (v : A) * (f (G : A) * (δ b / b) + f CX * f (t * (uY : A))) := by
    rw [hR', ← hv]
    dsimp only [V]
    ring
  obtain ⟨ua, hua⟩ := transverse_unit_of_regular_log_derivative δ hz m hRegular d.isUnit hTransverse ha
    (triangle_local_log_derivative_regular f P t CY (t * (uX : A)) v G _ hPa)
  obtain ⟨ub, hub⟩ := transverse_unit_of_regular_log_derivative δ hz m hRegular d.isUnit hTransverse hb
    (triangle_local_log_derivative_regular f R t CX (t * (uY : A)) v G _ hRb)
  let w := ua * ub * ut
  let c := v * w⁻¹
  have hw : f (w : A) ≠ 0 := (w.map f.toMonoidHom).ne_zero
  have htF : f t = Z ^ e * f (ut : A) := by
    rw [hut, map_mul, map_pow]
  have hDval : Z ^ e * D (f t) = f (c : A) := by
    apply mul_right_cancel₀ hw
    have he : Z ^ e * D (f t) * f (w : A) = V := by
      rw [show V = (a * b) * D (f t) * f t from rfl, hua, hub, htF]
      simp only [w, Units.val_mul, map_mul]
      ring
    rw [he, hv]
    simp only [c, Units.val_mul, map_mul, map_units_inv]
    rw [mul_assoc, inv_mul_cancel₀ hw, mul_one]
  have hScale (x : F) : Z ^ (m + e) * D x = f (c : A) * (Z ^ m * δ x) := by
    rw [pow_add, hTime' x, ← hDval]
    ring
  refine ⟨ut, ua, ub, c * d, hut, hua, hub, ?_, ?_⟩
  · intro x
    change Z ^ (m + e) * D (f x) ∈ f.range
    rw [hScale]
    exact f.range.mul_mem ⟨(c : A), rfl⟩ (hRegular x)
  · have hDelta : Z ^ m * δ (f z) = f (d : A) := hTransverse
    change Z ^ (m + e) * D (f z) = f (↑(c * d) : A)
    rw [hScale, hDelta, Units.val_mul c d, map_mul f (c : A) (d : A)]

end SaariVerification
