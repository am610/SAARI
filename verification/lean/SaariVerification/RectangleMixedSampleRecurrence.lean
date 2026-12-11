import SaariVerification.RectangleCertificateCoefficientRing

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState RectangleCoefficientScalars

def mixedSampleB (i : Fin 4) : ℤ := if i = 1 then 2 else 1
def mixedSampleP (i : Fin 4) : ℤ := if i = 2 then 2 else 1
def mixedSampleQ (i : Fin 4) : ℤ := if i = 3 then 2 else 1

/-- Multiplying time by the vertical half side cubed clears the mixed
relation between the two linear modes before computing the seventh test. -/
def mixedClearedRecurrence {R : Type*} [CommRing R] (D a b B P Q : R) (c : RectangleCoefficientScalars R) (n : ℕ) : R :=
  let β := b ^ 3
  let x := rectangleInitialPosition a b
  let v := rectangleInitialVelocity a b (β * B) (-a ^ 3 * B) (β * P) (β * Q)
  let c' := scalarsWithForce c (β ^ 2)
  (computeClearedTable D x v c' n).toState.clearedInertiaCoefficient D n

def mixedSeventhRecurrence {R : Type*} [CommRing R] (D a b B P Q : R) (c : RectangleCoefficientScalars R) : R :=
  mixedClearedRecurrence D a b B P Q c 7

noncomputable def mixedSeventhSampleIntegerPolynomial (i : Fin 4) : ℤ[X] :=
  mixedSeventhRecurrence denominator (1 - X ^ 2) (2 * X)
    (mixedSampleB i) (mixedSampleP i) (mixedSampleQ i) integerClearedScalars

def mixedSeventhSampleAt (i : Fin 4) (t : ℤ) : ℤ :=
  mixedSeventhRecurrence ((Nat.factorial 11 : ℤ) * (2 * (1 - t ^ 2)) * (2 * (2 * t)) * (2 * (1 + t ^ 2)))
    (1 - t ^ 2) (2 * t) (mixedSampleB i) (mixedSampleP i) (mixedSampleQ i) (integerClearedScalarsAt t)

theorem mixedClearedRecurrence_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (D a b B P Q : R) (c : RectangleCoefficientScalars R) (n : ℕ) :
    f (mixedClearedRecurrence D a b B P Q c n) = mixedClearedRecurrence (f D) (f a) (f b) (f B) (f P) (f Q) (c.map f) n := by
  have hX : (fun j i => f (rectangleInitialPosition a b j i)) = rectangleInitialPosition (f a) (f b) := by
    funext j i
    fin_cases j <;> fin_cases i <;> simp [rectangleInitialPosition, rectangleX, rectangleY]
  have hV : (fun j i => f (rectangleInitialVelocity a b (b ^ 3 * B) (-a ^ 3 * B) (b ^ 3 * P) (b ^ 3 * Q) j i)) =
      rectangleInitialVelocity (f a) (f b) (f b ^ 3 * f B) (-(f a) ^ 3 * f B) (f b ^ 3 * f P) (f b ^ 3 * f Q) := by
    funext j i
    fin_cases j <;> fin_cases i <;> simp [rectangleInitialVelocity, rectangleSign, rectangleX, rectangleY]
  simp only [mixedClearedRecurrence, computeClearedTable_toState, clearedInertiaCoefficient_map, computeCleared_map,
    hX, hV, scalarsWithForce_map, map_pow]

theorem mixedSeventhRecurrence_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (D a b B P Q : R) (c : RectangleCoefficientScalars R) :
    f (mixedSeventhRecurrence D a b B P Q c) = mixedSeventhRecurrence (f D) (f a) (f b) (f B) (f P) (f Q) (c.map f) :=
  mixedClearedRecurrence_map f D a b B P Q c 7

theorem mixedSeventhSampleIntegerPolynomial_eval (i : Fin 4) (t : ℤ) :
    (mixedSeventhSampleIntegerPolynomial i).eval t = mixedSeventhSampleAt i t := by
  have h := mixedSeventhRecurrence_map (evalRingHom t) denominator (1 - X ^ 2) (2 * X)
    (mixedSampleB i : ℤ[X]) (mixedSampleP i : ℤ[X]) (mixedSampleQ i : ℤ[X]) integerClearedScalars
  have hD : denominator.eval t = (Nat.factorial 11 : ℤ) * (2 * (1 - t ^ 2)) *
      (2 * (2 * t)) * (2 * (1 + t ^ 2)) := eval₂_denominator (RingHom.id ℤ) t
  simpa only [mixedSeventhSampleIntegerPolynomial, mixedSeventhSampleAt, coe_evalRingHom, hD,
    eval_sub, eval_one, eval_pow, eval_mul, eval_ofNat, eval_X, eval_intCast, integerClearedScalars_eval] using h

set_option maxHeartbeats 2600000 in
theorem mixedSeventhSampleIntegerPolynomial_complex (i : Fin 4) (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    let u := (t : ℂ)
    let a := 1 - u ^ 2
    let b := 2 * u
    let ρ := -a ^ 3 / b ^ 3
    let e := eval₂RingHom (Int.castRingHom ℂ) u
    e (mixedSeventhSampleIntegerPolynomial i) = e denominator ^ 30 * b ^ 21 *
      MvPolynomial.eval (![(mixedSampleB i : ℂ), ρ * (mixedSampleB i : ℂ), (mixedSampleP i : ℂ), (mixedSampleQ i : ℂ)] : Fin 4 → ℂ)
        (rationalRectangleInertiaPolynomial u 7) := by
  intro u a b ρ e
  let B := (mixedSampleB i : ℂ)
  let P := (mixedSampleP i : ℂ)
  let Q := (mixedSampleQ i : ℂ)
  let β := b ^ 3
  let x := rectangleInitialPosition a b
  let r (j k : Fin 4) := rectangleReciprocal (2 * a) (2 * b) (2 * (1 + u ^ 2)) (j, k)
  let v := rectangleInitialVelocity a b B (ρ * B) P Q
  have hb : b ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ht.ne')
  have hρ : β * ρ = -a ^ 3 := by
    dsimp only [ρ, β]
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero 3 hb)]
  have hV : rectangleInitialVelocity a b (β * B) (-a ^ 3 * B) (β * P) (β * Q) = fun j k => β * v j k := by
    rw [← hρ]
    funext j k
    fin_cases j <;> simp [v, rectangleInitialVelocity, mul_assoc, mul_add]
  have hA : e (1 - X ^ 2) = a := by simp [e, a]
  have hB : e (2 * X) = b := by simp [e, b, eval₂_mul]
  simp only [mixedSeventhSampleIntegerPolynomial, mixedSeventhRecurrence_map, hA, hB, map_intCast]
  change mixedSeventhRecurrence (e denominator) a b B P Q (integerClearedScalars.map e) = _
  change (computeClearedTable (e denominator) x (rectangleInitialVelocity a b (β * B) (-a ^ 3 * B) (β * P) (β * Q))
    (scalarsWithForce (integerClearedScalars.map e) (β ^ 2)) 7).toState.clearedInertiaCoefficient (e denominator) 7 = _
  rw [hV, specialize_integerClearedInertiaWithForce (Int.castRingHom ℂ) u
    (denominator_ne_zero_of_physical t ht ht₁) 7 (by decide), inertiaCoefficient_compute_timeScale,
    rationalRectangleInertiaPolynomial, eval_rectangleInertiaPolynomial]
  change e denominator ^ 30 * (β ^ 7 * (compute x v (ofDistances r) 7).inertiaCoefficient 7) =
    e denominator ^ 30 * b ^ 21 * (compute x v (ofDistances r) 7).inertiaCoefficient 7
  rw [show β ^ 7 = b ^ 21 by dsimp only [β]; rw [← pow_mul]]
  ring

end SaariVerification.NewtonianTrajectory.RectangleCertificate
