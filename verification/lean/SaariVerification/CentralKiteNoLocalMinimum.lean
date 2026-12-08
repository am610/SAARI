import SaariVerification.CentralKiteHessianSign
import SaariVerification.CentralKiteForceEquation
import SaariVerification.PotentialNoLocalMaximum

namespace SaariVerification

open scoped BigOperators

private theorem inverseEdgeSecondVariation_scale {r : ℝ} (hr : 0 < r) (x y u v k : ℝ) :
    r * inverseEdgeSecondVariation (r * x) (r * y) (r * u) (r * v) k =
      inverseEdgeSecondVariation x y u v k := by
  have hR : Real.sqrt ((r * x) ^ 2 + (r * y) ^ 2) = r * Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [show (r * x) ^ 2 + (r * y) ^ 2 = r ^ 2 * (x ^ 2 + y ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  simp only [inverseEdgeSecondVariation, hR]
  simp only [mul_pow, div_eq_mul_inv, mul_inv]
  have hCanc (n : ℕ) : r ^ n * (r ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hr.ne')
  calc
    _ = (r * r⁻¹) * (k * (Real.sqrt (x ^ 2 + y ^ 2))⁻¹) -
        (r ^ 3 * (r ^ 3)⁻¹) * ((u ^ 2 + v ^ 2) * (Real.sqrt (x ^ 2 + y ^ 2) ^ 3)⁻¹) +
        (r ^ 5 * (r ^ 5)⁻¹) * (3 * (x * u + y * v) ^ 2 * (Real.sqrt (x ^ 2 + y ^ 2) ^ 5)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hr.ne', hCanc, hCanc]; ring

private theorem central_force_virial (x y : Fin 4 → ℝ) (lam : ℝ)
    (hAx : ∀ i, newtonAcceleration x y x i = -lam * x i)
    (hAy : ∀ i, newtonAcceleration x y y i = -lam * y i) :
    newtonPotential x y = lam * inertia x y := by
  have h := newton_virial_force x y
  simp only [hAx, hAy] at h
  have hS : (∑ i, (x i * (-lam * x i) + y i * (-lam * y i))) = -lam * inertia x y := by
    unfold inertia
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [h, hS]

section Coordinates

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.head_cons Matrix.tail_cons

private noncomputable def kiteTangent (z : ℝ) : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  (![0, 0, -z⁻¹, z⁻¹], ![1, -1, 0, 0])

private theorem kiteTangent_speed (z : ℝ) :
    speedSquared (kiteTangent z).1 (kiteTangent z).2 = 2 * (1 + z⁻¹ ^ 2) := by
  simp only [kiteTangent, speedSquared, Fin.sum_univ_four]
  norm_num
  ring

private theorem centeredKite_sideDistances (z t : ℝ) :
    let p := centeredKiteCoordinates z t
    let b := newtonDistance p.1 p.2 0 2
    let d := newtonDistance p.1 p.2 1 2
    newtonDistance p.1 p.2 0 3 = b ∧ newtonDistance p.1 p.2 1 3 = d ∧
      4 * b ^ 2 = z ^ 2 + (1 - t) ^ 2 ∧ 4 * d ^ 2 = z ^ 2 + (1 + t) ^ 2 := by
  intro p b d
  refine ⟨?_, ?_, ?_, ?_⟩
  · change newtonDistance p.1 p.2 0 3 = newtonDistance p.1 p.2 0 2
    unfold newtonDistance
    congr 1
    norm_num [p, centeredKiteCoordinates, squaredDistance] <;> ring
  · change newtonDistance p.1 p.2 1 3 = newtonDistance p.1 p.2 1 2
    unfold newtonDistance
    congr 1
    norm_num [p, centeredKiteCoordinates, squaredDistance] <;> ring
  · change 4 * newtonDistance p.1 p.2 0 2 ^ 2 = _
    rw [newtonDistance_sq]
    norm_num [p, centeredKiteCoordinates, squaredDistance] <;> ring
  · change 4 * newtonDistance p.1 p.2 1 2 ^ 2 = _
    rw [newtonDistance_sq]
    norm_num [p, centeredKiteCoordinates, squaredDistance] <;> ring

private theorem centeredKite_variation_formula (z t : ℝ) (hz : 0 < z) (lam k : ℝ)
    (hAx : let p := centeredKiteCoordinates z t; ∀ i, newtonAcceleration p.1 p.2 p.1 i = -lam * p.1 i)
    (hAy : let p := centeredKiteCoordinates z t; ∀ i, newtonAcceleration p.1 p.2 p.2 i = -lam * p.2 i)
    (hk : let p := centeredKiteCoordinates z t; k * newtonPotential p.1 p.2 = lam * (2 * (1 + z⁻¹ ^ 2))) :
    let p := centeredKiteCoordinates z t
    let w := kiteTangent z
    (∑ i, inverseEdgeSecondVariation (edgeDifference p.1 i) (edgeDifference p.2 i)
      (edgeDifference w.1 i) (edgeDifference w.2 i) k) =
      centralKiteHessianValue z t (newtonDistance p.1 p.2 0 2) (newtonDistance p.1 p.2 1 2) := by
  intro p w
  let x := p.1
  let y := p.2
  let u := w.1
  let v := w.2
  let b := newtonDistance x y 0 2
  let d := newtonDistance x y 1 2
  have h01 : newtonDistance x y 0 1 = 1 := by
    have hh : squaredDistance (x 0, y 0) (x 1, y 1) = 1 := by
      simp only [x, y, p, centeredKiteCoordinates, squaredDistance, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      ring
    simp only [newtonDistance, hh, Real.sqrt_one]
  have h23 : newtonDistance x y 2 3 = z := by
    have hh : squaredDistance (x 2, y 2) (x 3, y 3) = z ^ 2 := by
      norm_num [x, y, p, centeredKiteCoordinates, squaredDistance]
      ring
    simp only [newtonDistance, hh, Real.sqrt_sq hz.le]
  obtain ⟨h03, h13, _, _⟩ := centeredKite_sideDistances z t
  change newtonDistance x y 0 3 = b at h03
  change newtonDistance x y 1 3 = d at h13
  let L : Fin 6 → ℝ := ![1, b, b, d, d, z]
  have hR (i : Fin 6) : fourShapeDistance x y i = L i := by
    fin_cases i
    · exact h01
    · rfl
    · exact h03
    · rfl
    · exact h13
    · exact h23
  let S (i : Fin 6) := edgeDifference u i ^ 2 + edgeDifference v i ^ 2
  let T (i : Fin 6) := edgeDifference x i * edgeDifference u i + edgeDifference y i * edgeDifference v i
  have hSS : (∑ i, S i / L i ^ 3) =
      4 + 4 * z⁻¹ ^ 2 * (z ^ 3)⁻¹ +
        2 * (1 + z⁻¹ ^ 2) * ((b ^ 3)⁻¹ + (d ^ 3)⁻¹) := by
    norm_num [Fin.sum_univ_succ, L, S, u, v, w, kiteTangent, edgeDifference, fourPairs, div_eq_mul_inv]
    ring
  have hTT : (∑ i, 3 * T i ^ 2 / L i ^ 5) =
      (3 / (2 * z ^ 2)) * ((t - 1 - z ^ 2) ^ 2 / b ^ 5 + (t + 1 + z ^ 2) ^ 2 / d ^ 5) := by
    norm_num [Fin.sum_univ_succ, L, T, x, y, u, v, p, w, kiteTangent, centeredKiteCoordinates,
      edgeDifference, fourPairs, div_eq_mul_inv]
    field_simp [hz.ne']
    have he : z ^ 2 * z⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hz.ne', one_pow]
    linear_combination
      (3 * ((t - 1 - z ^ 2) ^ 2 * b⁻¹ ^ 5 + (t + 1 + z ^ 2) ^ 2 * d⁻¹ ^ 5)) * he
  obtain ⟨κ, _, hD⟩ := centeredKite_dziobek_coefficients z t hz lam hAx hAy
  have hb := hD 0 2 (by decide)
  have hc := hD 1 2 (by decide)
  have hf := hD 2 3 (by decide)
  change (b ^ 3)⁻¹ - lam / 4 = κ * (-t - 1) * 1 at hb
  change (d ^ 3)⁻¹ - lam / 4 = κ * (t - 1) * 1 at hc
  change (newtonDistance x y 2 3 ^ 3)⁻¹ - lam / 4 = κ * 1 * 1 at hf
  rw [h23] at hf
  change k * newtonPotential x y = _ at hk
  have hBase :
      k * newtonPotential x y - (4 + 4 * z⁻¹ ^ 2 * (z ^ 3)⁻¹ +
        2 * (1 + z⁻¹ ^ 2) * ((b ^ 3)⁻¹ + (d ^ 3)⁻¹)) = 4 * ((z ^ 3)⁻¹ - 1) := by
    linear_combination hk - 4 * (1 + z⁻¹ ^ 2) * hf - 2 * (1 + z⁻¹ ^ 2) * (hb + hc)
  simp only [inverseEdgeSecondVariation, show ∀ i, Real.sqrt (edgeDifference x i ^ 2 +
    edgeDifference y i ^ 2) = fourShapeDistance x y i from fun _ => rfl]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change (∑ i, k / fourShapeDistance x y i) - (∑ i, S i / fourShapeDistance x y i ^ 3) +
    (∑ i, 3 * T i ^ 2 / fourShapeDistance x y i ^ 5) = _
  rw [show (∑ i, k / fourShapeDistance x y i) = k * newtonPotential x y by
        simp only [div_eq_mul_inv, ← Finset.mul_sum, fourShapeDistance_inv]]
  simp only [hR, hSS, hTT, hBase]
  rfl

/-- A central kite with nonzero offset is not a local minimum after
positive scaling to unit inertia. -/
theorem centralKite_unit_no_localMin (z t r lam : ℝ) (hz : 0 < z) (hr : 0 < r)
    (hLam : 0 < lam) (ht : t ≠ 0)
    (hAx : let p := centeredKiteCoordinates z t; ∀ i, newtonAcceleration p.1 p.2 p.1 i = -lam * p.1 i)
    (hAy : let p := centeredKiteCoordinates z t; ∀ i, newtonAcceleration p.1 p.2 p.2 i = -lam * p.2 i)
    (hShape : let p := centeredKiteCoordinates z t
      ((fun i => r * p.1 i), (fun i => r * p.2 i)) ∈ centeredUnitShapeSet (Fin 4)) :
    let p := centeredKiteCoordinates z t
    ¬IsLocalMinOn (fun p => newtonPotential p.1 p.2) (centeredUnitShapeSet (Fin 4))
      ((fun i => r * p.1 i), (fun i => r * p.2 i)) := by
  intro p hMin
  let x := p.1
  let y := p.2
  let w := kiteTangent z
  let u := w.1
  let v := w.2
  let X (i : Fin 4) := r * x i
  let Y (i : Fin 4) := r * y i
  let U (i : Fin 4) := r * u i
  let V (i : Fin 4) := r * v i
  have hU : ∑ i, U i = 0 := by norm_num [Fin.sum_univ_four, U, u, w, kiteTangent]
  have hV : ∑ i, V i = 0 := by norm_num [Fin.sum_univ_four, V, v, w, kiteTangent]
  have hT : ∑ i, (X i * U i + Y i * V i) = 0 := by
    norm_num [Fin.sum_univ_four, X, Y, U, V, p, x, y, u, v, w, kiteTangent, centeredKiteCoordinates]
  have hVar := unitShape_potential_secondVariation_nonneg X Y U V hShape hMin hU hV hT
  let k := speedSquared U V
  have hI : inertia X Y = 1 := hShape.2.2.1
  have hI' : r ^ 2 * inertia x y = 1 := (inertia_coordinate_scale x y r).symm.trans hI
  have hK : k = r ^ 2 * (2 * (1 + z⁻¹ ^ 2)) := by
    change inertia U V = _
    rw [show inertia U V = r ^ 2 * inertia u v from inertia_coordinate_scale u v r]
    exact congrArg (r ^ 2 * ·) (kiteTangent_speed z)
  have hLam' := central_force_virial x y lam hAx hAy
  have hk : k * newtonPotential x y = lam * (2 * (1 + z⁻¹ ^ 2)) := by
    rw [hK, hLam']
    linear_combination (lam * (2 * (1 + z⁻¹ ^ 2))) * hI'
  let b := newtonDistance x y 0 2
  let d := newtonDistance x y 1 2
  have hScale (a : Fin 4 → ℝ) (i : Fin 6) :
      edgeDifference (fun j => r * a j) i = r * edgeDifference a i := by
    simp only [edgeDifference, mul_sub]
  have hSecond (i : Fin 6) :
      r * inverseEdgeSecondVariation (edgeDifference X i) (edgeDifference Y i)
        (edgeDifference U i) (edgeDifference V i) k =
      inverseEdgeSecondVariation (edgeDifference x i) (edgeDifference y i)
        (edgeDifference u i) (edgeDifference v i) k := by
    change r * inverseEdgeSecondVariation (edgeDifference (fun j => r * x j) i)
      (edgeDifference (fun j => r * y j) i) (edgeDifference (fun j => r * u j) i)
      (edgeDifference (fun j => r * v j) i) k = _
    simp only [hScale, inverseEdgeSecondVariation_scale hr]
  have hCalculated :
      r * (∑ i, inverseEdgeSecondVariation (edgeDifference X i) (edgeDifference Y i)
        (edgeDifference U i) (edgeDifference V i) k) = centralKiteHessianValue z t b d := by
    rw [Finset.mul_sum]
    simp only [hSecond]
    exact centeredKite_variation_formula z t hz lam k hAx hAy hk
  have hz1 : 1 < z := (centeredKite_separation_relation z t hz hLam hAx hAy).resolve_left
    (fun he => ht he.1) |>.2
  have hEq := centralKite_equations_of_centeredKite z t hz lam hAx hAy
  have hBox := centralKite_parameter_boxes hz1 ht hEq.1 hEq.2
  obtain ⟨_, _, hb2, hd2⟩ := centeredKite_sideDistances z t
  have hb : 0 < b := newtonDistance_pos x y 0 2 (by
    intro he
    have e := congrArg Prod.snd he
    norm_num [y, p, centeredKiteCoordinates] at e
    linarith only [e, hz])
  have hd : 0 < d := newtonDistance_pos x y 1 2 (by
    intro he
    have e := congrArg Prod.snd he
    norm_num [y, p, centeredKiteCoordinates] at e
    linarith only [e, hz])
  have hNeg := centralKite_hessian_value_neg hz hb hd hb2 hd2 hBox
  have hNonneg := mul_nonneg hr.le hVar
  rw [show speedSquared U V = k from rfl, hCalculated] at hNonneg
  exact (not_le.mpr hNeg) hNonneg

end Coordinates

end SaariVerification
