import SaariVerification.DifferentialFunctionField
import SaariVerification.FiniteTriangleCriticalParameters
import SaariVerification.FiniteTriangleCriticalRational
import SaariVerification.FiniteTriangleCriticalSpecialization
import SaariVerification.RationalParameterLocalUnit

/-!
The critical scalar equations give a rational chart over the ground
constants with a simple target for the large circular scalar.
-/
namespace SaariVerification

open Polynomial

universe u

set_option maxHeartbeats 3300000 in
/-- Over a one-dimensional differential function field, the critical
    scalar equations give a rational model of the large circular scalar
    with one simple target among any three distinct nonzero values. The
    internal scale and the parameter derivative are units at that target. -/
theorem critical_triangle_scalar_rational_chart_with_local_units {k F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F]
    (D : Derivation k F F) (h l u c : F) (hu : u ≠ 0) (hc₀ : c ≠ 0)
    (hc : D c = 0) (hSquare : u ^ 2 = h * l)
    (hForce : D (D h) = c / u ^ 3 * h) (lForce : D (D l) = c / u ^ 3 * l)
    (hDim : Algebra.trdeg k F ≤ 1) (t : Fin 3 → k) (ht : Function.Injective t)
    (ht₀ : ∀ i, t i ≠ 0) :
    ∃ (x : F) (num den : k[X]), D x ≠ 0 ∧ (aeval x den : F) ≠ 0 ∧
      h = aeval x num / aeval x den ∧ ∃ (i : Fin 3) (a : k), a ≠ 0 ∧
        CriticalTriangleSimpleTargetAt num den (t i) a ∧ RationalUnitAt x a u ∧ RationalUnitAt x a (D x) := by
  letI : CharZero F := Algebra.charZero_of_charZero k F
  have hh : h ≠ 0 := fun he => (pow_ne_zero 2 hu) (by rw [hSquare, he, zero_mul])
  have hD : D ≠ 0 := by
    intro he
    rw [he, Derivation.zero_apply] at hForce
    exact (mul_ne_zero (div_ne_zero hc₀ (pow_ne_zero 3 hu)) hh) hForce.symm
  have hConstant {f : F} (hf : D f = 0) : ∃ z : k, algebraMap k F z = f :=
    derivation_constants_of_trdeg_le_one D hD hDim hf
  have hGroundNonzero {a : k} {f : F} (he : algebraMap k F a = f) (hf : f ≠ 0) : a ≠ 0 := by
    intro ha
    rw [ha, map_zero] at he
    exact hf he.symm
  have hScaled (a : k) (ha : a ≠ 0) :
      Function.Injective (fun i => t i / a) ∧ ∀ i, t i / a ≠ 0 := by
    refine ⟨?_, fun i => div_ne_zero (ht₀ i) ha⟩
    intro i j he
    apply ht
    have hMul := congrArg (· * a) he
    simpa only [div_mul_cancel₀ _ ha] using hMul
  let ω := h * D l - D h * l
  let E := D h * D l + 2 * c / u
  let v := D (h * l)
  obtain ⟨hWedge, hE, hConic, hScale, -⟩ :=
    critical_triangle_scalar_integrals D h l u c hu hc hSquare hForce lForce
  change D ω = 0 at hWedge
  change D E = 0 at hE
  change v ^ 2 = 4 * E * u ^ 2 - 8 * c * u + ω ^ 2 at hConic
  change v = 2 * u * D u at hScale
  have hTwo : (2 : F) ≠ 0 := by norm_num
  have hTwoAt (x : F) (a : k) : RationalUnitAt x a (2 : F) := by
    simpa only [map_ofNat] using RationalUnitAt.constant (x := x) (a := a) (2 : k) (by norm_num)
  by_cases hv : v = 0
  · have huD := (mul_eq_zero.mp (hScale.symm.trans hv)).resolve_left (mul_ne_zero hTwo hu)
    obtain ⟨r, hr, hrD, hLog⟩ :=
      critical_triangle_constant_scale_log_derivative D h l u c hu hc₀ hc hSquare hForce lForce huD
    obtain ⟨i, a, ha, hAt⟩ := critical_triangle_constant_scale_simple_target t (ht₀ 0)
    obtain ⟨u₀, hu₀⟩ := hConstant huD
    obtain ⟨r₀, hr₀⟩ := hConstant hrD
    refine ⟨h, X, 1, by rw [hLog]; exact mul_ne_zero hr hh, by simp, by simp, i, a, ha, hAt, ?_, ?_⟩
    · rw [← hu₀]
      exact RationalUnitAt.constant u₀ (hGroundNonzero hu₀ hu)
    · rw [hLog, ← hr₀]
      exact (RationalUnitAt.constant r₀ (hGroundNonzero hr₀ hr)).mul (RationalUnitAt.parameter ha)
  obtain ⟨c₀, hC₀⟩ := hConstant hc
  obtain ⟨E₀, hE₀⟩ := hConstant hE
  have hc₀' := hGroundNonzero hC₀ hc₀
  have hRational := critical_triangle_scalar_rational_form D h l u c hu hc hSquare hForce lForce
  by_cases hω : ω = 0
  · obtain ⟨a, ha, haD, hForm⟩ := hRational.1 hω
    obtain ⟨a₀, ha₀⟩ := hConstant haD
    have ha₀' := hGroundNonzero ha₀ ha
    have hConic₀ : v ^ 2 = 4 * E * u ^ 2 - 8 * c * u := by rw [hConic, hω, zero_pow (by decide : 2 ≠ 0), add_zero]
    let x := v / u
    let num : k[X] := C (8 * c₀)
    let den : k[X] := C (4 * E₀) - X ^ 2
    obtain ⟨hDen, hU, -, hDx⟩ := critical_triangle_zero_wedge_parameter D u v c E hu hv hc₀ hc hE hScale hConic₀
    change 4 * E - x ^ 2 ≠ 0 at hDen
    change u = 8 * c / (4 * E - x ^ 2) at hU
    change u ^ 2 * D x = 2 * c at hDx
    have hEvalDen : aeval x den = 4 * E - x ^ 2 := by
      simp only [den, map_sub, map_pow, aeval_X, aeval_C, map_mul, map_ofNat, hE₀]
    have hEvalNum : aeval x num = 8 * c := by simp only [num, aeval_C, map_mul, map_ofNat, hC₀]
    refine ⟨x, C a₀ * num, den, ?_, by rw [hEvalDen]; exact hDen, ?_, ?_⟩
    · intro he
      rw [he, mul_zero] at hDx
      exact (mul_ne_zero hTwo hc₀) hDx.symm
    · rw [map_mul, aeval_C, ha₀, hEvalNum, hEvalDen, hForm, hU, ← mul_div_assoc a]
    · obtain ⟨i, a, ha, hAt⟩ := critical_triangle_simple_target_mul a₀ ha₀' num den t
        (critical_triangle_zero_wedge_simple_target c₀ E₀ hc₀' _ (hScaled a₀ ha₀').1 (hScaled a₀ ha₀').2)
      have hUnitU : RationalUnitAt x a u := by
        refine ⟨num, den, ?_, hAt.1, ?_⟩
        · simpa only [num, eval_C] using mul_ne_zero (by norm_num : (8 : k) ≠ 0) hc₀'
        · rw [hEvalNum, hEvalDen]; exact hU
      have hNumer : RationalUnitAt x a (2 * c) := by
        simpa only [map_mul, map_ofNat, hC₀] using RationalUnitAt.constant (x := x) (a := a)
          (2 * c₀) (mul_ne_zero (by norm_num) hc₀')
      have hDerivative : D x = (2 * c) / u ^ 2 := (eq_div_iff (pow_ne_zero 2 hu)).2 (by
        rw [mul_comm]; exact hDx)
      refine ⟨i, a, ha, hAt, hUnitU, ?_⟩
      rw [hDerivative]
      exact hNumer.div (hUnitU.pow 2)
  obtain ⟨ω₀, hω₀⟩ := hConstant hWedge
  have hω₀' := hGroundNonzero hω₀ hω
  let b := 4 * c / ω
  let b₀ := 4 * c₀ / ω₀
  let p := v + ω - b * u
  let q := v - ω + b * u
  have hB : algebraMap k F b₀ = b := by simp only [b₀, b, map_div₀, map_mul, map_ofNat, hC₀, hω₀]
  rcases hRational.2 hω hv with ⟨hp, a, ha, haD, hForm⟩ | ⟨hp, hLine, hq, a, ha, haD, hForm⟩
  · obtain ⟨a₀, ha₀⟩ := hConstant haD
    have ha₀' := hGroundNonzero ha₀ ha
    have hP := (critical_triangle_conic_linear_factors D u v c E ω hv hω hc hE hWedge hScale hConic).2.1
    let x := u / p
    let B := (b ^ 2 - 4 * E) * x ^ 2 + 2 * b * x + 1
    let num : k[X] := C (2 * ω₀)
    let den : k[X] := C (b₀ ^ 2 - 4 * E₀) * X ^ 2 + C (2 * b₀) * X + 1
    obtain ⟨hDen, hValue, hU, -, hDx⟩ :=
      critical_triangle_first_factor_parameter D u v c E ω hu hω hConic hScale hp hP
    change B ≠ 0 at hDen
    change p = 2 * ω / B at hValue
    change u = x * p at hU
    change 2 * u * p * D x = ω at hDx
    change h = a * p at hForm
    have hEvalDen : aeval x den = B := by
      simp only [den, B, map_add, map_one, map_mul, map_pow, aeval_X, aeval_C, map_sub,
        map_ofNat, hB, hE₀]
    have hEvalNum : aeval x num = 2 * ω := by simp only [num, aeval_C, map_mul, map_ofNat, hω₀]
    refine ⟨x, C a₀ * num, den, ?_, by rw [hEvalDen]; exact hDen, ?_, ?_⟩
    · intro he
      rw [he, mul_zero] at hDx
      exact hω hDx.symm
    · rw [map_mul, aeval_C, ha₀, hEvalNum, hEvalDen, hForm, hValue, ← mul_div_assoc a]
    · obtain ⟨i, a, ha, hAt⟩ := critical_triangle_simple_target_mul a₀ ha₀' num den t
        (critical_triangle_first_factor_simple_target c₀ E₀ ω₀ hc₀' hω₀' _ (hScaled a₀ ha₀').1 (hScaled a₀ ha₀').2)
      have hUnitP : RationalUnitAt x a p := by
        refine ⟨num, den, ?_, hAt.1, ?_⟩
        · simpa only [num, eval_C] using mul_ne_zero (by norm_num : (2 : k) ≠ 0) hω₀'
        · rw [hEvalNum, hEvalDen]; exact hValue
      have hUnitU : RationalUnitAt x a u := by
        rw [hU]
        exact (RationalUnitAt.parameter ha).mul hUnitP
      have hDerivative : D x = ω / (2 * u * p) :=
        (eq_div_iff (mul_ne_zero (mul_ne_zero hTwo hu) hp)).2 (by rw [mul_comm]; exact hDx)
      refine ⟨i, a, ha, hAt, hUnitU, ?_⟩
      rw [hDerivative, ← hω₀]
      exact (RationalUnitAt.constant ω₀ hω₀').div (((hTwoAt x a).mul hUnitU).mul hUnitP)
  · obtain ⟨a₀, ha₀⟩ := hConstant haD
    have ha₀' := hGroundNonzero ha₀ ha
    change p = 0 at hp
    change h = a * (u ^ 2 / q) at hForm
    have hQ : 2 * (b * u - ω) = q := by
      dsimp only [q, p] at hp ⊢
      linear_combination -hp
    have hSplit : 4 * E₀ = b₀ ^ 2 := by
      apply (algebraMap k F).injective
      simpa only [map_mul, map_pow, map_ofNat, hE₀, hB] using hLine
    let den : k[X] := C 2 * (C b₀ * X - C ω₀)
    have hEvalDen : aeval u den = q := by
      simpa only [den, map_mul, map_sub, aeval_C, aeval_X, map_ofNat, hB, hω₀] using hQ
    refine ⟨u, C a₀ * X ^ 2, den, ?_, by rw [hEvalDen]; exact hq, ?_, ?_⟩
    · intro he
      rw [he, mul_zero] at hScale
      exact hv hScale
    · rw [map_mul, aeval_C, ha₀, map_pow, aeval_X, hEvalDen, hForm, mul_div_assoc]
    · obtain ⟨i, a, ha, hAt⟩ := critical_triangle_simple_target_mul a₀ ha₀' (X ^ 2) den t
        (critical_triangle_second_factor_simple_target c₀ E₀ ω₀ hc₀' hω₀' hSplit _
          (hScaled a₀ ha₀').1 (hScaled a₀ ha₀').2)
      have hUnitU := RationalUnitAt.parameter (x := u) ha
      have hUnitQ : RationalUnitAt u a q := by
        rw [← hEvalDen]
        exact RationalUnitAt.polynomial den hAt.1
      have hV : v = q / 2 := (eq_div_iff hTwo).2 (by
        dsimp only [q, p] at hp ⊢
        linear_combination hp)
      have hDerivative : D u = v / (2 * u) :=
        (eq_div_iff (mul_ne_zero hTwo hu)).2 (by rw [mul_comm]; exact hScale.symm)
      refine ⟨i, a, ha, hAt, hUnitU, ?_⟩
      rw [hDerivative, hV]
      exact (hUnitQ.div (hTwoAt u a)).div ((hTwoAt u a).mul hUnitU)

/-- The rational chart with a selected simple target, forgetting the unit data. -/
theorem critical_triangle_scalar_rational_chart {k F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F]
    (D : Derivation k F F) (h l u c : F) (hu : u ≠ 0) (hc₀ : c ≠ 0)
    (hc : D c = 0) (hSquare : u ^ 2 = h * l)
    (hForce : D (D h) = c / u ^ 3 * h) (lForce : D (D l) = c / u ^ 3 * l)
    (hDim : Algebra.trdeg k F ≤ 1) (t : Fin 3 → k) (ht : Function.Injective t) (ht₀ : ∀ i, t i ≠ 0) :
    ∃ (x : F) (num den : k[X]), D x ≠ 0 ∧ (aeval x den : F) ≠ 0 ∧
      h = aeval x num / aeval x den ∧ CriticalTriangleSimpleTarget num den t := by
  obtain ⟨x, num, den, hx, hDen, hFraction, i, a, ha, hAt, -, -⟩ :=
    critical_triangle_scalar_rational_chart_with_local_units D h l u c hu hc₀ hc hSquare hForce lForce
      hDim t ht ht₀
  exact ⟨x, num, den, hx, hDen, hFraction, i, a, ha, hAt⟩

end SaariVerification
