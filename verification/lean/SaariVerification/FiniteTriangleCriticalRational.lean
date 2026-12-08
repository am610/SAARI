import SaariVerification.FiniteTriangleCriticalIntegrals

/-!
Rational formulas for the large column scalar on the critical conic.
-/
namespace SaariVerification

private theorem derivation_div_eq_zero_of_scaled_derivatives {k K : Type*}
    [CommRing k] [Field K] [Algebra k K] (D : Derivation k K K) (r s x y : K)
    (hr : r ≠ 0) (hx : r * D x = s * x) (hy : r * D y = s * y) : D (x / y) = 0 := by
  have hCross : y * D x - x * D y = 0 := by
    apply mul_left_cancel₀ hr
    linear_combination y * hx - x * hy
  simp only [D.leibniz_div, smul_eq_mul, hCross, mul_zero]

/-- If the common signed scale varies, the large circular scalar is an
    explicit rational function of the conic coordinates up to a nonzero
    differential constant. The two factors handle both conic components. -/
theorem critical_triangle_scalar_rational_form {k K : Type*} [CommRing k] [Field K] [CharZero K]
    [Algebra k K] (D : Derivation k K K) (h l u c : K) (hu : u ≠ 0)
    (hc : D c = 0) (hSquare : u ^ 2 = h * l)
    (hForce : D (D h) = c / u ^ 3 * h) (lForce : D (D l) = c / u ^ 3 * l) :
    let ω := h * D l - D h * l
    let C := D h * D l + 2 * c / u
    let v := D (h * l)
    let p := v + ω - (4 * c / ω) * u
    let q := v - ω + (4 * c / ω) * u
    (ω = 0 → ∃ a, a ≠ 0 ∧ D a = 0 ∧ h = a * u) ∧
    (ω ≠ 0 → v ≠ 0 →
      (p ≠ 0 ∧ ∃ a, a ≠ 0 ∧ D a = 0 ∧ h = a * p) ∨
      (p = 0 ∧ 4 * C = (4 * c / ω) ^ 2 ∧ q ≠ 0 ∧
        ∃ a, a ≠ 0 ∧ D a = 0 ∧ h = a * (u ^ 2 / q))) := by
  dsimp only
  let ω := h * D l - D h * l
  let C := D h * D l + 2 * c / u
  let v := D (h * l)
  let p := v + ω - (4 * c / ω) * u
  let q := v - ω + (4 * c / ω) * u
  change (ω = 0 → ∃ a, a ≠ 0 ∧ D a = 0 ∧ h = a * u) ∧
    (ω ≠ 0 → v ≠ 0 →
      (p ≠ 0 ∧ ∃ a, a ≠ 0 ∧ D a = 0 ∧ h = a * p) ∨
      (p = 0 ∧ 4 * C = (4 * c / ω) ^ 2 ∧ q ≠ 0 ∧
        ∃ a, a ≠ 0 ∧ D a = 0 ∧ h = a * (u ^ 2 / q)))
  have hh : h ≠ 0 := fun he => (pow_ne_zero 2 hu) (by rw [hSquare, he, zero_mul])
  have hl : l ≠ 0 := fun he => (pow_ne_zero 2 hu) (by rw [hSquare, he, mul_zero])
  have hr : 2 * u ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
  obtain ⟨hWedge, hEnergy, hConic, hScale, -⟩ :=
    critical_triangle_scalar_integrals D h l u c hu hc hSquare hForce lForce
  change v = 2 * u * D u at hScale
  change v ^ 2 = 4 * C * u ^ 2 - 8 * c * u + ω ^ 2 at hConic
  have hH : 2 * u ^ 2 * D h = (v - ω) * h := by
    simp only [v, ω, D.leibniz, smul_eq_mul]
    linear_combination 2 * D h * hSquare
  have hL : 2 * u ^ 2 * D l = (v + ω) * l := by
    simp only [v, ω, D.leibniz, smul_eq_mul]
    linear_combination 2 * D l * hSquare
  constructor
  · intro hω
    have huD : 2 * u ^ 2 * D u = (v - ω) * u := by
      rw [hω, sub_zero, hScale]
      ring
    exact ⟨h / u, div_ne_zero hh hu,
      derivation_div_eq_zero_of_scaled_derivatives D _ _ h u hr hH huD,
      (div_mul_cancel₀ h hu).symm⟩
  · intro hω hv
    obtain ⟨hNonzero, hp, hq⟩ :=
      critical_triangle_conic_linear_factors D u v c C ω hv hω hc hEnergy hWedge hScale hConic
    by_cases hp₀ : p = 0
    · have hq₀ : q ≠ 0 := hNonzero.resolve_left (not_not_intro hp₀)
      have hb : (4 * c / ω) * ω = 4 * c := div_mul_cancel₀ _ hω
      have hPair : p * q = (4 * C - (4 * c / ω) ^ 2) * u ^ 2 := by
        dsimp only [p, q]
        linear_combination hConic + 2 * u * hb
      rw [hp₀, zero_mul, eq_comm, mul_eq_zero] at hPair
      have hLine := sub_eq_zero.mp (hPair.resolve_right (pow_ne_zero 2 hu))
      refine Or.inr ⟨hp₀, hLine, hq₀, (l / q)⁻¹, inv_ne_zero (div_ne_zero hl hq₀), ?_, ?_⟩
      · rw [D.leibniz_inv, derivation_div_eq_zero_of_scaled_derivatives D _ _ l q hr hL hq, smul_zero]
      · rw [hSquare, inv_div]
        field_simp [hl, hq₀]
        ring
    · exact Or.inl ⟨hp₀, h / p, div_ne_zero hh hp₀,
        derivation_div_eq_zero_of_scaled_derivatives D _ _ h p hr hH hp,
        (div_mul_cancel₀ h hp₀).symm⟩

/-- At constant nonzero scale, the large circular scalar has a nonzero
    constant logarithmic derivative. -/
theorem critical_triangle_constant_scale_log_derivative {k K : Type*}
    [CommRing k] [Field K] [CharZero K] [Algebra k K]
    (D : Derivation k K K) (h l u c : K) (hu : u ≠ 0) (hc₀ : c ≠ 0)
    (hc : D c = 0) (hSquare : u ^ 2 = h * l)
    (hForce : D (D h) = c / u ^ 3 * h) (lForce : D (D l) = c / u ^ 3 * l)
    (huD : D u = 0) : ∃ r, r ≠ 0 ∧ D r = 0 ∧ D h = r * h := by
  have hh : h ≠ 0 := fun he => (pow_ne_zero 2 hu) (by rw [hSquare, he, zero_mul])
  obtain ⟨hWedge, -, -, hScale, hLog⟩ :=
    critical_triangle_scalar_integrals D h l u c hu hc hSquare hForce lForce
  rw [huD, mul_zero] at hScale
  rw [hScale, zero_sub] at hLog
  let r := D h / h
  have hr : r ≠ 0 := by
    intro he
    change D h / h = 0 at he
    have hd := (div_eq_zero_iff.mp he).resolve_right hh
    rw [hd, map_zero] at hForce
    exact (mul_ne_zero (div_ne_zero hc₀ (pow_ne_zero 3 hu)) hh) hForce.symm
  refine ⟨r, hr, ?_, (div_mul_cancel₀ (D h) hh).symm⟩
  change D (D h / h) = 0
  have hTwo : D (2 : K) = 0 := D.map_natCast 2
  rw [hLog, D.leibniz_div]
  simp only [D.leibniz, map_neg, smul_eq_mul, D.leibniz_pow, huD, hTwo, hWedge,
    smul_zero, mul_zero, add_zero, neg_zero, sub_zero]

end SaariVerification
