import SaariVerification.FiniteAlternatingPathRationalCertificate

namespace SaariVerification

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 8600000 in
/-- The rational factor connecting the divided middle and end components
in the zero-sum branch forces the incompatible logarithmic equations. -/
theorem critical_path_rational_factor_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (x scale f a C₀ : F) (hx : x ≠ 0) (hx₁ : x + 1 ≠ 0) (hx₂ : x ^ 2 + 1 ≠ 0)
    (hScale : scale ≠ 0) (hScaleD : D scale = 0) (ha : a ≠ 0) (hC : C₀ ≠ 0) (hConst : D C₀ = 0)
    (hDx : D x = (x ^ 2 + 1) ^ 2 / (2 * x))
    (hfForm : f = scale * x ^ 2 / ((x ^ 2 + 1) * (x + 1) ^ 2))
    (hLinear : D (D (f * a)) = -f * D (D a))
    (hSquare : D (D a) ^ 2 * (f * a) ^ 3 = C₀) : False := by
  have hf : f ≠ 0 := by
    rw [hfForm]
    exact div_ne_zero (mul_ne_zero hScale (pow_ne_zero 2 hx)) (mul_ne_zero hx₂ (pow_ne_zero 2 hx₁))
  let g := D f / f
  let H := D (D f) / (2 * f)
  let g₀ := -(x - 1) * (x ^ 2 + 1) * (x ^ 2 + x + 1) / (x ^ 2 * (x + 1))
  let H₀ := -3 * (x ^ 2 + 1) ^ 4 / (4 * x ^ 3 * (x + 1) ^ 2)
  have hg : g = g₀ := by
    change D f / f = g₀
    rw [hfForm, D.leibniz_div]
    simp only [D.leibniz, D.leibniz_pow, hScaleD, map_add, D.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul, add_zero, zero_add, hDx, g₀]
    field_simp [hScale, hx, hx₁, hx₂]
    ring
  have hSlope : D g + g ^ 2 = 2 * H₀ := by
    rw [hg]
    dsimp only [g₀, H₀]
    rw [D.leibniz_div]
    simp only [D.leibniz, D.leibniz_pow, map_sub, map_add, map_neg, D.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_zero, add_zero, hDx]
    field_simp [hx, hx₁]
    ring
  have hdf : D f = f * g := by change D f = f * (D f / f); field_simp [hf]
  have hdf₂ : D (D f) = f * (D g + g ^ 2) := by
    calc
      _ = D (f * g) := congrArg D hdf
      _ = _ := by rw [D.leibniz, smul_eq_mul, smul_eq_mul, hdf]; ring
  have hH : H = H₀ := by
    change D (D f) / (2 * f) = H₀
    rw [hdf₂, hSlope]
    field_simp [hf]
    ring
  obtain ⟨hRiccati, hQuad⟩ := critical_path_logarithmic_equations D f a C₀ hf ha hC hConst hLinear hSquare
  exact critical_path_rational_logarithmic_system_false D x g H (D a / a)
    hx hx₁ hx₂ hDx hg hH hRiccati hQuad

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 13500000 in
/-- The critical alternating path has no branch on which the sum of the
two divided end components is identically zero. -/
theorem critical_alternating_path_zero_sum_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (p h q a b c u v w : F) (hp : p ≠ 0) (hh : h ≠ 0)
    (hMove : D p ≠ 0) (hAffine : D (D p) = 0) (hH : D h = 0)
    (hGap : q - p ≠ 0) (hGapD : D (q - p) = 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hU : u ^ 2 = p * a) (hV : v ^ 2 = h * b) (hW : w ^ 2 = q * c)
    (hPot : u⁻¹ + v⁻¹ + w⁻¹ = 0)
    (hForceA : D (D a) = -h * v⁻¹ ^ 3)
    (hForceB : D (D b) = -p * u⁻¹ ^ 3 + q * w⁻¹ ^ 3)
    (hZero : a + c = 0) : False := by
  let gap := q - p
  let σ := gap / D p
  have hσ : σ ≠ 0 := div_ne_zero hGap hMove
  have hσD : D σ = 0 := by
    change D (gap / D p) = 0
    rw [D.leibniz_div_const _ _ hAffine, hGapD, smul_zero]
  let δ : Derivation k F F := σ • D
  have hδ (y : F) : δ y = σ * D y := rfl
  have hδ₂ (y : F) : δ (δ y) = σ ^ 2 * D (D y) := by
    rw [hδ, hδ, D.leibniz, hσD]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring
  have hSpeed : δ p = gap := by
    rw [hδ]
    change gap / D p * D p = gap
    exact div_mul_cancel₀ _ hMove
  have ha : a ≠ 0 := fun he => pow_ne_zero 2 hu (hU.trans (by rw [he, mul_zero]))
  have hc : c = -a := eq_neg_of_add_eq_zero_right hZero
  let x := w / u
  let r := v / u
  have hx : x ≠ 0 := div_ne_zero hw hu
  have hr : r ≠ 0 := div_ne_zero hv hu
  have hW' : w = x * u := (div_mul_cancel₀ w hu).symm
  have hV' : v = r * u := (div_mul_cancel₀ v hu).symm
  have hXSquare : x ^ 2 * p = -q := by
    apply mul_right_cancel₀ ha
    have he := hW
    rw [hc, hW', mul_pow, hU] at he
    linear_combination he
  have hR : r * (x + 1) = -x := by
    have he : u * w + v * (u + w) = 0 := by
      field_simp [hu, hv, hw] at hPot
      linear_combination hPot
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    calc
      u ^ 2 * (r * (x + 1)) = v * (u + w) := by rw [hV', hW']; ring
      _ = -(u * w) := eq_neg_of_add_eq_zero_right he
      _ = u ^ 2 * (-x) := by rw [hW']; ring
  have hx₁ : x + 1 ≠ 0 := by
    intro he
    rw [he, mul_zero] at hR
    exact hx (neg_eq_zero.mp hR.symm)
  have hRFormula : r = -x / (x + 1) := (eq_div_iff hx₁).mpr hR
  have hRow : (x ^ 2 + 1) * p = -gap := by
    dsimp only [gap]
    linear_combination hXSquare
  have hx₂ : x ^ 2 + 1 ≠ 0 := by
    intro he
    rw [he, zero_mul] at hRow
    exact hGap (neg_eq_zero.mp hRow.symm)
  have hGapδ : δ gap = 0 := by rw [hδ, hGapD, mul_zero]
  have hEta : δ x = (x ^ 2 + 1) ^ 2 / (2 * x) := by
    have he := congrArg δ hRow
    rw [δ.leibniz, map_add, δ.leibniz_pow, δ.map_one_eq_zero, map_neg, hGapδ, hSpeed] at he
    simp only [smul_eq_mul, nsmul_eq_mul, add_zero, neg_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
    have hTwo : (2 : F) ≠ 0 := by norm_num
    apply (eq_div_iff (mul_ne_zero hTwo hx)).mpr
    apply mul_right_cancel₀ hp
    linear_combination he - (x ^ 2 + 1) * hRow
  let scale := -gap / h
  have hScale : scale ≠ 0 := div_ne_zero (neg_ne_zero.mpr hGap) hh
  have hScaleδ : δ scale = 0 := by
    change δ (-gap / h) = 0
    have he : δ h = 0 := by rw [hδ, hH, mul_zero]
    rw [δ.leibniz_div_const _ _ he, map_neg, hGapδ, neg_zero, smul_zero]
  let f := p * r ^ 2 / h
  have hf : f = scale * x ^ 2 / ((x ^ 2 + 1) * (x + 1) ^ 2) := by
    have hP := (eq_div_iff hx₂).mpr (mul_comm p (x ^ 2 + 1) ▸ hRow)
    dsimp only [f, scale]
    rw [hRFormula, hP]
    field_simp [hh, hx₁, hx₂]
    ring_nf
    simp
  have hMid : b = f * a := by
    apply mul_left_cancel₀ hh
    have he := hV
    rw [hV', mul_pow, hU] at he
    dsimp only [f]
    field_simp [hh]
    linear_combination -he
  have hForce : D (D b) = -f * D (D a) := by
    have hXinv : x⁻¹ + 1 = -r⁻¹ := by
      apply mul_left_cancel₀ (mul_ne_zero hr hx)
      calc
        r * x * (x⁻¹ + 1) = r * (x + 1) := by
          rw [mul_assoc, mul_add, mul_inv_cancel₀ hx, mul_one, add_comm]
        _ = -x := hR
        _ = r * x * (-r⁻¹) := by rw [mul_neg, mul_right_comm, mul_inv_cancel₀ hr, one_mul]
    rw [hForceA, hForceB, hV', hW']
    calc
      _ = (-p + q * x⁻¹ ^ 3) * u⁻¹ ^ 3 := by rw [mul_inv_rev, mul_pow]; ring
      _ = (-p - p * x⁻¹) * u⁻¹ ^ 3 := by
        have hq : q = -(x ^ 2 * p) := eq_neg_of_add_eq_zero_right (by linear_combination hXSquare)
        rw [hq]
        field_simp [hx]
        ring
      _ = p * r⁻¹ * u⁻¹ ^ 3 := by
        have he : -p - p * x⁻¹ = p * r⁻¹ := by linear_combination -p * hXinv
        rw [he]
      _ = _ := by
        dsimp only [f]
        field_simp [hh, hr, hu]
        ring
  have hLinear : δ (δ (f * a)) = -f * δ (δ a) := by
    rw [← hMid, hδ₂, hδ₂, hForce]
    ring
  have hSigned : v⁻¹ ^ 6 * b ^ 3 = (h ^ 3)⁻¹ := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hh)
    rw [mul_inv_cancel₀ (pow_ne_zero 3 hh)]
    calc
      _ = v⁻¹ ^ 6 * (h * b) ^ 3 := by rw [mul_pow]; ring
      _ = v⁻¹ ^ 6 * (v ^ 2) ^ 3 := by rw [← hV]
      _ = 1 := by rw [← pow_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 6 hv)]
  let C₀ := σ ^ 4 / h
  have hConst : δ C₀ = 0 := by
    rw [hδ]
    change σ * D (σ ^ 4 / h) = 0
    simp only [D.leibniz_div_const _ _ hH, D.leibniz_pow, hσD, smul_zero, mul_zero]
  have hSquare : δ (δ a) ^ 2 * (f * a) ^ 3 = C₀ := by
    rw [← hMid, hδ₂, hForceA]
    change (σ ^ 2 * (-h * v⁻¹ ^ 3)) ^ 2 * b ^ 3 = σ ^ 4 / h
    calc
      _ = (σ ^ 4 * h ^ 2) * (v⁻¹ ^ 6 * b ^ 3) := by ring
      _ = _ := by rw [hSigned]; field_simp [hh]; ring
  exact critical_path_rational_factor_false δ x scale f a C₀ hx hx₁ hx₂ hScale hScaleδ ha
    (div_ne_zero (pow_ne_zero 4 hσ) hh) hConst hEta hf hLinear hSquare

end SaariVerification
