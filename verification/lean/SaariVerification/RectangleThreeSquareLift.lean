import SaariVerification.RectangleThreeSquareRecurrence
import SaariVerification.RectangleZeroModeEvenProjection

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open RectangleCoefficientState

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluate each of the three square generators at a root of its relation. -/
def threeSquareLift (f : R →+* S) {p q r : R} (x y z : S)
    (hx : x ^ 2 = f p) (hy : y ^ 2 = f q) (hz : z ^ 2 = f r) : ThreeSquareRing p q r →+* S :=
  let g₁ := SquareExtension.lift f x hx
  let g₂ := SquareExtension.lift g₁ y (show y ^ 2 = g₁ (SquareExtension.C q) by rw [SquareExtension.lift_C, hy])
  SquareExtension.lift g₂ z (show z ^ 2 = g₂ (twoSquareEmbed p q r) by
    change z ^ 2 = g₂ (SquareExtension.C (SquareExtension.C r))
    simp only [g₂, g₁, SquareExtension.lift_C, hz])

theorem threeSquareLift_embed (f : R →+* S) {p q r : R} (x y z : S)
    (hx : x ^ 2 = f p) (hy : y ^ 2 = f q) (hz : z ^ 2 = f r) (v : R) :
    threeSquareLift f x y z hx hy hz (threeSquareEmbed p q r v) = f v := by
  change threeSquareLift f x y z hx hy hz (SquareExtension.C (SquareExtension.C (SquareExtension.C v))) = _
  dsimp only [threeSquareLift]
  rw [SquareExtension.lift_C, SquareExtension.lift_C, SquareExtension.lift_C]

theorem threeSquareLift_roots (f : R →+* S) {p q r : R} (x y z : S)
    (hx : x ^ 2 = f p) (hy : y ^ 2 = f q) (hz : z ^ 2 = f r) :
    threeSquareLift f x y z hx hy hz firstSquareRoot = x ∧
      threeSquareLift f x y z hx hy hz secondSquareRoot = y ∧
      threeSquareLift f x y z hx hy hz thirdSquareRoot = z := by
  simp only [threeSquareLift, firstSquareRoot, secondSquareRoot, thirdSquareRoot, SquareExtension.lift_C,
    SquareExtension.lift_root, and_self]

set_option maxHeartbeats 280000 in
private theorem threeSquareRecurrence_apply (f : R →+* S) {p q r : R} (g : ThreeSquareRing p q r →+* S)
    (hE : ∀ v, g (threeSquareEmbed p q r v) = f v) (x y z : S)
    (h₁ : g firstSquareRoot = x) (h₂ : g secondSquareRoot = y) (h₃ : g thirdSquareRoot = z) (τ D a b : R)
    (c : RectangleCoefficientScalars R) (n : ℕ) :
    g (threeSquareRecurrence p q r τ D a b c n) =
      mixedClearedRecurrence (f D) (f a) (f b) x y z (scalarsWithForce (c.map f) ((f τ) ^ 2)) n := by
  let E := threeSquareEmbed p q r
  change ∀ v, g (E v) = f v at hE
  have hC : (c.map E).map g = c.map f := by
    cases c
    simp only [RectangleCoefficientScalars.map, hE]
  have h := mixedClearedRecurrence_map g (E D) (E a) (E b) firstSquareRoot secondSquareRoot thirdSquareRoot
    (scalarsWithForce (c.map E) (E τ ^ 2)) n
  simp only [hE, h₁, h₂, h₃, scalarsWithForce_map, map_pow, hC] at h
  exact h

theorem threeSquareRecurrence_lift (f : R →+* S) {p q r : R} (x y z : S)
    (hx : x ^ 2 = f p) (hy : y ^ 2 = f q) (hz : z ^ 2 = f r) (τ D a b : R)
    (c : RectangleCoefficientScalars R) (n : ℕ) :
    threeSquareLift f x y z hx hy hz (threeSquareRecurrence p q r τ D a b c n) =
      mixedClearedRecurrence (f D) (f a) (f b) x y z (scalarsWithForce (c.map f) ((f τ) ^ 2)) n := by
  obtain ⟨h₁, h₂, h₃⟩ := threeSquareLift_roots f x y z hx hy hz
  exact threeSquareRecurrence_apply f (threeSquareLift f x y z hx hy hz)
    (threeSquareLift_embed f x y z hx hy hz) x y z h₁ h₂ h₃ τ D a b c n

variable {K : Type*} [Field K] [CharZero K]

/-- Averaging the eight root evaluations removes every coefficient
except the constant term of the three-square algebra. -/
theorem threeSquare_constant_zero_of_eight_evaluations (f : R →+* K) {p q r : R} (x y z : K)
    (hx : x ^ 2 = f p) (hy : y ^ 2 = f q) (hz : z ^ 2 = f r) (v : ThreeSquareRing p q r)
    (hEval : ∀ x' y' z', (x' = x ∨ x' = -x) → (y' = y ∨ y' = -y) → (z' = z ∨ z' = -z) →
      ∀ (hx' : x' ^ 2 = f p) (hy' : y' ^ 2 = f q) (hz' : z' ^ 2 = f r),
        threeSquareLift f x' y' z' hx' hy' hz' v = 0) :
    f v.constant.constant.constant = 0 := by
  apply twoSquare_constant_zero_of_four_evaluations f x y hx hy
  intro x' y' hX hY hx' hy'
  have hPlus := hEval x' y' z hX hY (Or.inl rfl) hx' hy' hz
  have hMinus := hEval x' y' (-z) hX hY (Or.inr rfl) hx' hy' (by rw [neg_sq, hz])
  simp only [threeSquareLift, SquareExtension.lift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hPlus hMinus ⊢
  linear_combination (1 / 2 : K) * (hPlus + hMinus)

end SaariVerification.NewtonianTrajectory.RectangleCertificate
