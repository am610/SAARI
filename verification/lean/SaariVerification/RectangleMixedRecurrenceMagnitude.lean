import SaariVerification.RectangleMixedSampleRecurrence
import SaariVerification.RectangleRecurrenceBounds

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open RectangleCoefficientState

variable {R : Type*} [CommRing R]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem mixedClearedRecurrence_magnitude_le (M : CoefficientMagnitude R) (bounds : ScalarMagnitudeBounds)
    (D a b B P Q : R) (c : RectangleCoefficientScalars R) (V n : ℕ)
    (hD : M.size D ≤ bounds.denominator) (ha : M.size a ≤ 2) (hb : M.size b ≤ 2)
    (hB : M.size B ≤ V) (hP : M.size P ≤ V) (hQ : M.size Q ≤ V)
    (hInitial : ∀ i j, M.size ((b ^ 3) ^ 2 * c.initialInverseCube i j) ≤ bounds.initialCube)
    (hHalf : M.size c.half ≤ bounds.half) (hCube : ∀ n i j, M.size (c.inverseCubeStep n i j) ≤ bounds.cubeStep)
    (hStep : ∀ n, M.size (c.positionStep n) ≤ bounds.positionStep) :
    M.size (mixedClearedRecurrence D a b B P Q c n) ≤
      inertiaMagnitudeBound bounds.denominator (computeMagnitudeBounds bounds 2 (24 * V) n) n := by
  have hX (i : Fin 4) : M.size (rectangleX a i) ≤ 2 := by fin_cases i <;> simp [rectangleX, M.neg, ha]
  have hY (i : Fin 4) : M.size (rectangleY b i) ≤ 2 := by fin_cases i <;> simp [rectangleY, M.neg, hb]
  have hSign (i : Fin 4) : M.size (rectangleSign i) ≤ 1 := by fin_cases i <;> simp [rectangleSign, M.neg, M.one]
  have hPos (a' : Fin 2) (i : Fin 4) : M.size (rectangleInitialPosition a b a' i) ≤ 2 := by
    fin_cases a' <;> first | exact hX i | exact hY i
  have ha3 : M.size (-a ^ 3) ≤ 8 := by
    rw [M.neg]
    exact (M.pow_le a 3).trans (Nat.pow_le_pow_left ha 3)
  have hb3 : M.size (b ^ 3) ≤ 8 := (M.pow_le b 3).trans (Nat.pow_le_pow_left hb 3)
  have hTerm (x y z : R) (hx : M.size x ≤ 8) (hy : M.size y ≤ V) (hz : M.size z ≤ 2) :
      M.size (x * y * z) ≤ 16 * V := by
    apply (M.mul _ _).trans
    have hm := Nat.mul_le_mul ((M.mul _ _).trans (Nat.mul_le_mul hx hy)) hz
    exact hm.trans (by omega)
  have hSmall (x y z : R) (hx : M.size x ≤ 8) (hy : M.size y ≤ V) (hz : M.size z ≤ 1) :
      M.size (x * y * z) ≤ 8 * V := by
    apply (M.mul _ _).trans
    have hm := Nat.mul_le_mul ((M.mul _ _).trans (Nat.mul_le_mul hx hy)) hz
    simpa only [Nat.mul_one] using hm
  let v := rectangleInitialVelocity a b (b ^ 3 * B) (-a ^ 3 * B) (b ^ 3 * P) (b ^ 3 * Q)
  let c' := scalarsWithForce c ((b ^ 3) ^ 2)
  have hVel (j : Fin 2) (i : Fin 4) : M.size (v j i) ≤ 24 * V := by
    fin_cases j
    · change M.size ((b ^ 3 * B) * rectangleY b i + (b ^ 3 * P) * rectangleSign i) ≤ _
      exact (M.add _ _).trans ((Nat.add_le_add (hTerm _ _ _ hb3 hB (hY i)) (hSmall _ _ _ hb3 hP (hSign i))).trans (by omega))
    · change M.size ((-a ^ 3 * B) * rectangleX a i + (b ^ 3 * Q) * rectangleSign i) ≤ _
      exact (M.add _ _).trans ((Nat.add_le_add (hTerm _ _ _ ha3 hB (hX i)) (hSmall _ _ _ hb3 hQ (hSign i))).trans (by omega))
  change M.size ((computeClearedTable D (rectangleInitialPosition a b) v c' n).toState.clearedInertiaCoefficient D n) ≤ _
  rw [computeClearedTable_toState]
  exact clearedInertiaCoefficient_magnitude_le M bounds D _ v c' 2 (24 * V) hD hPos hVel hInitial hHalf hCube hStep n

end SaariVerification.NewtonianTrajectory.RectangleCertificate
