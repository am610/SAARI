import SaariVerification.RectangleSymbolicInertia
import SaariVerification.RectangleCoefficientCorrectness
import SaariVerification.ReducedRectangleVelocity
import SaariVerification.NewtonianTaylorInertia

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators PowerSeries

private def pairDot {R : Type*} [CommRing R] (x y : RectanglePositionLayer R)
    (i j : Fin 4) : R :=
  ∑ a : Fin 2, (x a i - x a j) * (y a i - y a j)

private def pairAcceleration {R : Type*} [CommRing R] (x : RectanglePositionLayer R)
    (w : RectanglePairLayer R) : RectanglePositionLayer R := fun a i =>
  ∑ j, (x a j - x a i) * w i j ^ 3

private def pairJerk {R : Type*} [CommRing R] (x v : RectanglePositionLayer R)
    (w : RectanglePairLayer R) : RectanglePositionLayer R := fun a i =>
  ∑ j, ((v a j - v a i) * w i j ^ 3 - 3 * (x a j - x a i) * pairDot x v i j * w i j ^ 5)

private def secondReciprocal {R : Type*} [CommRing R] (x v : RectanglePositionLayer R)
    (w : RectanglePairLayer R) (i j : Fin 4) : R :=
  -(pairDot v v i j + pairDot x (pairAcceleration x w) i j) * w i j ^ 3 +
    3 * pairDot x v i j ^ 2 * w i j ^ 5

/-- The third reciprocal derivative in a unit-force Newtonian jet. -/
def thirdReciprocal {R : Type*} [CommRing R] (x v : RectanglePositionLayer R)
    (w : RectanglePairLayer R) (i j : Fin 4) : R :=
  let a := pairAcceleration x w
  let jerk := pairJerk x v w
  let A := pairDot x v i j
  let B := pairDot v v i j + pairDot x a i j
  let C := 3 * pairDot v a i j + pairDot x jerk i j
  (-C) * w i j ^ 3 + 9 * A * B * w i j ^ 5 - 15 * A ^ 3 * w i j ^ 7

/-- The third derivative of the ordered reciprocal sum on the
four-mode rectangle is a product of three linear velocity forms
after imposing the horizontal and vertical length identities. -/
theorem rectangle_thirdReciprocal_sum {R : Type*} [CommRing R] (a b B C P Q h k g : R) :
    let x := rectangleInitialPosition a b
    let v := rectangleInitialVelocity a b B C P Q
    let w (i j : Fin 4) := rectangleReciprocal h k g (i, j)
    (∑ i, ∑ j, thirdReciprocal x v w i j) =
      1152 * P * Q * (B * k ^ 5 * b ^ 2 + C * h ^ 5 * a ^ 2) := by
  dsimp only
  simp [Fin.sum_univ_four, Fin.sum_univ_two, thirdReciprocal, pairDot, pairAcceleration,
    pairJerk, rectangleInitialPosition, rectangleInitialVelocity, rectangleReciprocal,
    rectangleX, rectangleY, rectangleSign]
  ring

private theorem rectangle_secondReciprocal_sum {R : Type*} [CommRing R] (a b B C P Q h k g : R) :
    let x := rectangleInitialPosition a b
    let v := rectangleInitialVelocity a b B C P Q
    let w (i j : Fin 4) := rectangleReciprocal h k g (i, j)
    (∑ i, ∑ j, secondReciprocal x v w i j) =
      16 * b ^ 2 * (12 * g ^ 5 * a ^ 2 - g ^ 3 - k ^ 3) * B ^ 2 +
      384 * g ^ 5 * a ^ 2 * b ^ 2 * B * C +
      16 * a ^ 2 * (12 * g ^ 5 * b ^ 2 - g ^ 3 - h ^ 3) * C ^ 2 +
      16 * (12 * h ^ 5 * a ^ 2 - h ^ 3 - k ^ 3) * P ^ 2 +
      16 * (12 * k ^ 5 * b ^ 2 - h ^ 3 - k ^ 3) * Q ^ 2 +
      32 * (a ^ 2 * (h ^ 3 + g ^ 3) ^ 2 + b ^ 2 * (k ^ 3 + g ^ 3) ^ 2) := by
  dsimp only
  simp [Fin.sum_univ_four, Fin.sum_univ_two, secondReciprocal, pairDot, pairAcceleration,
    rectangleInitialPosition, rectangleInitialVelocity, rectangleReciprocal,
    rectangleX, rectangleY, rectangleSign]
  ring

noncomputable section

local notation "D" => PowerSeries.derivative ℂ

private theorem pairDot_symm {R : Type*} [CommRing R] (x y : RectanglePositionLayer R) (i j : Fin 4) :
    pairDot x y i j = pairDot y x i j := by
  unfold pairDot
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm]

private theorem pairDot_derivative (x y : RectanglePositionLayer ℂ⟦X⟧) (i j : Fin 4) :
    D (pairDot x y i j) =
      pairDot (fun a k => D (x a k)) y i j + pairDot x (fun a k => D (y a k)) i j := by
  simp only [pairDot, map_sum, Derivation.leibniz, smul_eq_mul, map_sub, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem derivative_pow (f : ℂ⟦X⟧) (n : ℕ) : D (f ^ n) = (n : ℂ⟦X⟧) * f ^ (n - 1) * D f := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]

private theorem secondReciprocal_eq_derivative (x v : RectanglePositionLayer ℂ⟦X⟧)
    (w : RectanglePairLayer ℂ⟦X⟧)
    (hX : ∀ a i, D (x a i) = v a i)
    (hV : ∀ a i, D (v a i) = pairAcceleration x w a i)
    (hW : ∀ i j, D (w i j) = -pairDot x v i j * w i j ^ 3) (i j : Fin 4) :
    D (D (w i j)) = secondReciprocal x v w i j := by
  rw [hW]
  simp only [secondReciprocal, Derivation.leibniz, smul_eq_mul, map_neg, pairDot_derivative,
    hX, hV, derivative_pow, hW]
  norm_num
  ring

private theorem thirdReciprocal_eq_derivative (x v : RectanglePositionLayer ℂ⟦X⟧)
    (w : RectanglePairLayer ℂ⟦X⟧)
    (hX : ∀ a i, D (x a i) = v a i)
    (hV : ∀ a i, D (v a i) = pairAcceleration x w a i)
    (hW : ∀ i j, D (w i j) = -pairDot x v i j * w i j ^ 3) (i j : Fin 4) :
    D (D (D (w i j))) = thirdReciprocal x v w i j := by
  let a := pairAcceleration x w
  let jerk := pairJerk x v w
  let A := pairDot x v i j
  let B := pairDot v v i j + pairDot x a i j
  let C := 3 * pairDot v a i j + pairDot x jerk i j
  have hV' (a₀ k) : D (v a₀ k) = a a₀ k := hV a₀ k
  have hJ (a₀ k) : D (a a₀ k) = jerk a₀ k := by
    simp only [a, jerk, pairAcceleration, pairJerk, map_sum, Derivation.leibniz, smul_eq_mul,
      derivative_pow, hW, map_sub, hX]
    apply Finset.sum_congr rfl
    intro l _
    norm_num
    ring
  have hA : D A = B := by
    simp only [A, B, pairDot_derivative, hX, hV, a]
  have hB : D B = C := by
    simp only [B, C, map_add, pairDot_derivative, hX, hV', hJ]
    rw [pairDot_symm a v i j]
    ring
  have hW' : D (w i j) = -A * w i j ^ 3 := hW i j
  have hD₂ : D (D (w i j)) = -B * w i j ^ 3 + 3 * A ^ 2 * w i j ^ 5 :=
    secondReciprocal_eq_derivative x v w hX hV hW i j
  have hThree : D (3 : ℂ⟦X⟧) = 0 := by
    rw [show (3 : ℂ⟦X⟧) = 1 + 1 + 1 by norm_num]
    simp only [map_add, Derivation.map_one_eq_zero, add_zero]
  rw [hD₂]
  change D (-B * w i j ^ 3 + 3 * A ^ 2 * w i j ^ 5) =
    -C * w i j ^ 3 + 9 * A * B * w i j ^ 5 - 15 * A ^ 3 * w i j ^ 7
  simp only [map_add, Derivation.leibniz, smul_eq_mul, map_neg, hA, hB, derivative_pow, hW', hThree]
  norm_num
  ring

private theorem map_thirdReciprocal {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x v : RectanglePositionLayer R) (w : RectanglePairLayer R) (i j : Fin 4) :
    f (thirdReciprocal x v w i j) =
      thirdReciprocal (fun a k => f (x a k)) (fun a k => f (v a k)) (fun k l => f (w k l)) i j := by
  simp only [thirdReciprocal, pairDot, pairAcceleration, pairJerk, map_add, map_sub, map_mul,
    map_neg, map_pow, map_sum, map_ofNat]

private theorem map_secondReciprocal {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x v : RectanglePositionLayer R) (w : RectanglePairLayer R) (i j : Fin 4) :
    f (secondReciprocal x v w i j) =
      secondReciprocal (fun a k => f (x a k)) (fun a k => f (v a k)) (fun k l => f (w k l)) i j := by
  simp only [secondReciprocal, pairDot, pairAcceleration, map_add, map_sub, map_mul,
    map_neg, map_pow, map_sum, map_ofNat]

set_option maxHeartbeats 4000000 in
private theorem realShapeTaylor_inertia_two_four_five (x₀ y₀ : Fin 4 → ℝ) (u v : Fin 4 → ℂ)
    (hDistinct : ∀ i j, i ≠ j → (x₀ i, y₀ i) ≠ (x₀ j, y₀ j)) :
    let s := realShapeVelocityPhaseValue x₀ y₀ u v 1
    let T := polynomialTaylorFlow scaledPhaseVectorField s
    let I := ∑ i : Fin 4, (T (some (.inl (0, i))) ^ 2 + T (some (.inl (1, i))) ^ 2)
    let x (a : Fin 2) (i : Fin 4) : ℂ := if a = 0 then (x₀ i : ℂ) else (y₀ i : ℂ)
    let vel (a : Fin 2) (i : Fin 4) := if a = 0 then u i else v i
    let w (i j : Fin 4) : ℂ := ((newtonDistance x₀ y₀ i j)⁻¹ : ℝ)
    (2 * PowerSeries.coeff ℂ 2 I = 2 * (∑ i, (u i ^ 2 + v i ^ 2)) - ∑ i, ∑ j, w i j) ∧
    (24 * PowerSeries.coeff ℂ 4 I = ∑ i, ∑ j, secondReciprocal x vel w i j) ∧
    (120 * PowerSeries.coeff ℂ 5 I = ∑ i, ∑ j, thirdReciprocal x vel w i j) := by
  intro s T I x vel w
  let X (a : Fin 2) (i : Fin 4) := T (some (.inl (a.castLE (by decide : 2 ≤ 4), i)))
  let V (a : Fin 2) (i : Fin 4) := D (X a i)
  let W (i j : Fin 4) := T (some (.inr (i, j)))
  let e := PowerSeries.constantCoeff ℂ
  have hForce : T none = 1 := by
    rw [show T none = PowerSeries.C ℂ (s none) from scaledNewtonianTaylor_force s]
    simp only [s, realShapeVelocityPhaseValue, map_one]
  have hX (a i) : e (X a i) = x a i := by
    change PowerSeries.constantCoeff ℂ (polynomialTaylorFlow scaledPhaseVectorField s _) = _
    rw [polynomialTaylorFlow_constantCoeff]
    fin_cases a <;> rfl
  have hV (a i) : e (V a i) = vel a i := by
    change PowerSeries.constantCoeff ℂ (D (polynomialTaylorFlow scaledPhaseVectorField s _)) = _
    rw [polynomialTaylorFlow_derivative]
    fin_cases a
    · change PowerSeries.constantCoeff ℂ (MvPolynomial.aeval T (scaledPhaseVectorField (some (.inl (0, i))))) = u i
      rw [(scaledPhaseVectorField_position i).1, MvPolynomial.aeval_X, polynomialTaylorFlow_constantCoeff]
      rfl
    · change PowerSeries.constantCoeff ℂ (MvPolynomial.aeval T (scaledPhaseVectorField (some (.inl (1, i))))) = v i
      rw [(scaledPhaseVectorField_position i).2, MvPolynomial.aeval_X, polynomialTaylorFlow_constantCoeff]
      rfl
  have hW (i j) : e (W i j) = w i j := polynomialTaylorFlow_constantCoeff _ _ _
  have hA (a i) : D (V a i) = pairAcceleration X W a i := by
    obtain ⟨h₁, h₂⟩ := scaledNewtonianTaylor_acceleration s i
    fin_cases a
    · change D (D (X 0 i)) = T none * pairAcceleration X W 0 i at h₁
      simpa only [hForce, one_mul] using h₁
    · change D (D (X 1 i)) = T none * pairAcceleration X W 1 i at h₂
      simpa only [hForce, one_mul] using h₂
  have hRec (i j) : D (W i j) = -pairDot X V i j * W i j ^ 3 := by
    have h := scaledNewtonianTaylor_reciprocal s i j
    change D (W i j) = -((X 0 i - X 0 j) * D (X 0 i - X 0 j) +
      (X 1 i - X 1 j) * D (X 1 i - X 1 j)) * W i j ^ 3 at h
    simpa only [pairDot, Fin.sum_univ_two, V, map_sub] using h
  let S := ∑ i, ∑ j, W i j
  obtain ⟨_, hI₂, hI⟩ := realShapeTaylor_inertia_equations x₀ y₀ u v hDistinct
  have hI₂' : 2 * PowerSeries.coeff ℂ 2 I = 2 * (∑ i, (u i ^ 2 + v i ^ 2)) - ∑ i, ∑ j, w i j := by
    change D (D I) = 2 * (∑ i, (V 0 i ^ 2 + V 1 i ^ 2)) - S at hI₂
    have h := congrArg (PowerSeries.coeff ℂ 0) hI₂
    simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_zero_eq_constantCoeff,
      map_sub, map_mul, map_ofNat, map_add, map_pow, map_sum,
      show PowerSeries.constantCoeff ℂ = e from rfl, hV, hW, vel, if_pos rfl,
      show (1 : Fin 2) ≠ 0 by decide, if_false, S] at h
    norm_num at h
    convert h using 1
    ring
  have hI₄' : 24 * PowerSeries.coeff ℂ 4 I = ∑ i, ∑ j, secondReciprocal x vel w i j := by
    change D (D (D I)) = D S at hI
    have h := congrArg (fun f => PowerSeries.coeff ℂ 0 (D f)) hI
    have hSum : D (D S) = ∑ i, ∑ j, secondReciprocal X V W i j := by
      simp only [S, map_sum, secondReciprocal_eq_derivative X V W (fun _ _ => rfl) hA hRec]
    change PowerSeries.coeff ℂ 0 (D (D (D (D I)))) = PowerSeries.coeff ℂ 0 (D (D S)) at h
    rw [hSum] at h
    simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_zero_eq_constantCoeff,
      map_sum, map_secondReciprocal, show PowerSeries.constantCoeff ℂ = e from rfl, hX, hV, hW] at h
    norm_num at h
    convert h using 1
    ring
  refine ⟨hI₂', hI₄', ?_⟩
  have hI₅ := congrArg (fun f => PowerSeries.coeff ℂ 0 (D (D f))) hI
  have hSum : D (D (D S)) = ∑ i, ∑ j, thirdReciprocal X V W i j := by
    simp only [S, map_sum, thirdReciprocal_eq_derivative X V W (fun _ _ => rfl) hA hRec]
  change PowerSeries.coeff ℂ 0 (D (D (D (D (D I))))) = PowerSeries.coeff ℂ 0 (D (D (D S))) at hI₅
  rw [hSum] at hI₅
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_zero_eq_constantCoeff,
    map_sum, map_thirdReciprocal, show PowerSeries.constantCoeff ℂ = e from rfl, hX, hV, hW] at hI₅
  norm_num at hI₅
  convert hI₅ using 1
  ring

/-- The fifth formal inertia coefficient, multiplied by $5!$, is
the sum of the initial third derivatives of the ordered reciprocals. -/
theorem realShapeTaylor_fifth_inertia (x₀ y₀ : Fin 4 → ℝ) (u v : Fin 4 → ℂ)
    (hDistinct : ∀ i j, i ≠ j → (x₀ i, y₀ i) ≠ (x₀ j, y₀ j)) :
    let s := realShapeVelocityPhaseValue x₀ y₀ u v 1
    let T := polynomialTaylorFlow scaledPhaseVectorField s
    let I := ∑ i : Fin 4, (T (some (.inl (0, i))) ^ 2 + T (some (.inl (1, i))) ^ 2)
    let x (a : Fin 2) (i : Fin 4) : ℂ := if a = 0 then (x₀ i : ℂ) else (y₀ i : ℂ)
    let vel (a : Fin 2) (i : Fin 4) := if a = 0 then u i else v i
    let w (i j : Fin 4) : ℂ := ((newtonDistance x₀ y₀ i j)⁻¹ : ℝ)
    120 * PowerSeries.coeff ℂ 5 I = ∑ i, ∑ j, thirdReciprocal x vel w i j :=
  (realShapeTaylor_inertia_two_four_five x₀ y₀ u v hDistinct).2.2

set_option maxHeartbeats 4200000 in
/-- The initial even-order rows and the factored fifth-order row of
the velocity equations, expressed in unnormalized derivative units. -/
theorem rectangle_inertia_two_four_five (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (m : Fin 4 → ℂ) :
    let h := (2 * (a : ℂ))⁻¹
    let k := (2 * (b : ℂ))⁻¹
    let g := (2 * (Real.sqrt (a ^ 2 + b ^ 2) : ℂ))⁻¹
    let I (n : ℕ) := MvPolynomial.eval m
      (rectangleInertiaPolynomial (a : ℂ) (b : ℂ) (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) n)
    (2 * I 2 = 8 * ((b : ℂ) ^ 2 * m 0 ^ 2 + (a : ℂ) ^ 2 * m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2) -
      4 * (h + k + g)) ∧
    (24 * I 4 = 16 * (b : ℂ) ^ 2 * (12 * g ^ 5 * (a : ℂ) ^ 2 - g ^ 3 - k ^ 3) * m 0 ^ 2 +
      384 * g ^ 5 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * m 0 * m 1 +
      16 * (a : ℂ) ^ 2 * (12 * g ^ 5 * (b : ℂ) ^ 2 - g ^ 3 - h ^ 3) * m 1 ^ 2 +
      16 * (12 * h ^ 5 * (a : ℂ) ^ 2 - h ^ 3 - k ^ 3) * m 2 ^ 2 +
      16 * (12 * k ^ 5 * (b : ℂ) ^ 2 - h ^ 3 - k ^ 3) * m 3 ^ 2 +
      32 * ((a : ℂ) ^ 2 * (h ^ 3 + g ^ 3) ^ 2 + (b : ℂ) ^ 2 * (k ^ 3 + g ^ 3) ^ 2)) ∧
    (120 * I 5 = 288 * m 2 * m 3 * (m 0 * k ^ 3 + m 1 * h ^ 3)) := by
  intro h k g I
  let u (i : Fin 4) := m 0 * rectangleY (b : ℂ) i + m 2 * rectangleSign i
  let v (i : Fin 4) := m 1 * rectangleX (a : ℂ) i + m 3 * rectangleSign i
  let d : ℂ := Real.sqrt (a ^ 2 + b ^ 2)
  let x := rectangleInitialPosition (a : ℂ) (b : ℂ)
  let vel := rectangleInitialVelocity (a : ℂ) (b : ℂ) (m 0) (m 1) (m 2) (m 3)
  have hP : (fun j i => if j = (0 : Fin 2) then ((rectangleX a i : ℝ) : ℂ)
      else ((rectangleY b i : ℝ) : ℂ)) = x := by
    funext j i
    fin_cases j <;> fin_cases i <;> simp [x, rectangleInitialPosition, rectangleX, rectangleY]
  have hV : (fun j i => if j = (0 : Fin 2) then u i else v i) = vel := by
    funext j i
    fin_cases j <;> rfl
  have hR : (fun i j => (newtonDistance (rectangleX a) (rectangleY b) i j : ℂ)) =
      fun i j => rectangleReciprocal (2 * (a : ℂ)) (2 * (b : ℂ)) (2 * d) (i, j) := by
    funext i j
    rw [rectangle_cartesian_distances ha hb (i, j)]
    fin_cases i <;> fin_cases j <;> simp [rectangleReciprocal, d]
  have hW : (fun i j => (((newtonDistance (rectangleX a) (rectangleY b) i j)⁻¹ : ℝ) : ℂ)) =
      fun i j => rectangleReciprocal h k g (i, j) := by
    funext i j
    rw [Complex.ofReal_inv, congrFun (congrFun hR i) j]
    fin_cases i <;> fin_cases j <;> simp [rectangleReciprocal, h, k, g, d]
  have hDistinct := rectangle_cartesian_distinct ha hb
  have hCorrect (n : ℕ) := rectangleCoefficient_compute_correct (rectangleX a) (rectangleY b) u v hDistinct n
  have hTaylor := realShapeTaylor_inertia_two_four_five (rectangleX a) (rectangleY b) u v hDistinct
  dsimp only at hCorrect hTaylor
  rw [hP, hV, hR] at hCorrect
  rw [hP, hV, hW] at hTaylor
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [I]
    rw [eval_rectangleInertiaPolynomial, hCorrect, hTaylor.1]
    simp_rw [fun i j => congrFun (congrFun hW i) j]
    simp [Fin.sum_univ_four, u, v, rectangleX, rectangleY, rectangleSign, rectangleReciprocal]
    ring
  · dsimp only [I]
    rw [eval_rectangleInertiaPolynomial, hCorrect, hTaylor.2.1, rectangle_secondReciprocal_sum]
  dsimp only [I]
  rw [eval_rectangleInertiaPolynomial, hCorrect, hTaylor.2.2, rectangle_thirdReciprocal_sum]
  have hh : (a : ℂ) ^ 2 * h ^ 2 = 1 / 4 := by
    have ha₀ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    dsimp only [h]
    field_simp
    ring
  have hk : (b : ℂ) ^ 2 * k ^ 2 = 1 / 4 := by
    have hb₀ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    dsimp only [k]
    field_simp
    ring
  have hNorm : m 0 * k ^ 5 * (b : ℂ) ^ 2 + m 1 * h ^ 5 * (a : ℂ) ^ 2 =
      (m 0 * k ^ 3 + m 1 * h ^ 3) / 4 := by
    calc
      _ = m 0 * k ^ 3 * ((b : ℂ) ^ 2 * k ^ 2) + m 1 * h ^ 3 * ((a : ℂ) ^ 2 * h ^ 2) := by ring
      _ = _ := by rw [hh, hk]; ring
  rw [hNorm]
  ring

/-- The fifth-order test at a physical rectangle forces one of the
three velocity factors to vanish. -/
theorem rectangle_fifth_inertia_cases (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (m : Fin 4 → ℂ)
    (h₅ : MvPolynomial.eval m
      (rectangleInertiaPolynomial (a : ℂ) (b : ℂ) (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) 5) = 0) :
    m 2 = 0 ∨ m 3 = 0 ∨ m 0 * ((2 * (b : ℂ))⁻¹) ^ 3 + m 1 * ((2 * (a : ℂ))⁻¹) ^ 3 = 0 := by
  have hTaylor := (rectangle_inertia_two_four_five a b ha hb m).2.2
  dsimp only at hTaylor
  rw [h₅, mul_zero] at hTaylor
  let h := (2 * (a : ℂ))⁻¹
  let k := (2 * (b : ℂ))⁻¹
  have hProduct : m 2 * m 3 * (m 0 * k ^ 3 + m 1 * h ^ 3) = 0 := by
    linear_combination -(1 / 288 : ℂ) * hTaylor
  simpa only [mul_eq_zero, or_assoc] using hProduct

end

end SaariVerification.NewtonianTrajectory
