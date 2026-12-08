import SaariVerification.RectangleCertificateCoefficientRing

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState

def twoVelocityModes {R : Type*} [Zero R] (i j : Fin 4) (v w : R) (k : Fin 4) : R :=
  if k = i then v else if k = j then w else 0

private theorem map_twoVelocityModes {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (i j : Fin 4) (v w : R) (k : Fin 4) :
    f (twoVelocityModes i j v w k) = twoVelocityModes i j (f v) (f w) k := by
  simp only [twoVelocityModes, apply_ite f, map_zero]

abbrev TwoSquareRing {R : Type*} [CommRing R] (p q : R) :=
  SquareExtension (SquareExtension R p) (SquareExtension.C q)

def twoSquareEmbed {R : Type*} [CommRing R] (p q : R) : R →+* TwoSquareRing p q :=
  SquareExtension.C.comp SquareExtension.C

def twoModeVelocity {R : Type*} [CommRing R] (a b v w : R) (i j : Fin 4) : RectanglePositionLayer R :=
  let m := twoVelocityModes i j v w
  rectangleInitialVelocity a b (m 0) (m 1) (m 2) (m 3)

def twoModeRecurrence {R : Type*} [CommRing R] (v w τ D a b : R)
    (c : RectangleCoefficientScalars R) (i j : Fin 4) (n : ℕ) : R :=
  let x := rectangleInitialPosition a b
  let c' := scalarsWithForce c (τ ^ 2)
  (computeClearedTable D x (twoModeVelocity a b v w i j) c' n).toState.clearedInertiaCoefficient D n

private def twoSquareRecurrence {R : Type*} [CommRing R] (p q τ D a b : R)
    (c : RectangleCoefficientScalars R) (i j : Fin 4) (n : ℕ) : TwoSquareRing p q :=
  let E := twoSquareEmbed p q
  twoModeRecurrence (SquareExtension.C SquareExtension.root) SquareExtension.root (E τ) (E D) (E a) (E b) (c.map E) i j n

/-- Run the denominator-cleared recurrence on the two selected velocity modes,
with prescribed squares and all other modes zero. -/
noncomputable def integerTwoSquareRemainder (p q τ : ℤ[X]) (i j : Fin 4) (n : ℕ) : TwoSquareRing p q :=
  twoSquareRecurrence p q τ denominator (1 - X ^ 2) (2 * X) integerClearedScalars i j n

/-- Evaluate both polynomial relations and the recurrence at an integer parameter. -/
def twoSquareRemainderAtInteger (p q τ t : ℤ) (i j : Fin 4) (n : ℕ) : TwoSquareRing p q :=
  twoSquareRecurrence p q τ ((Nat.factorial 11 : ℤ) * (2 * (1 - t ^ 2)) * (2 * (2 * t)) * (2 * (1 + t ^ 2)))
    (1 - t ^ 2) (2 * t) (integerClearedScalarsAt t) i j n

private theorem twoModeRecurrence_map {R S : Type*} [CommRing R] [CommRing S]
    (v w τ D a b : R) (f : R →+* S)
    (c : RectangleCoefficientScalars R) (i j : Fin 4) (n : ℕ) :
    f (twoModeRecurrence v w τ D a b c i j n) = twoModeRecurrence (f v) (f w) (f τ) (f D)
      (f a) (f b) (c.map f) i j n := by
  have hX : (fun k l => f (rectangleInitialPosition a b k l)) = rectangleInitialPosition (f a) (f b) := by
    funext k l
    fin_cases k <;> fin_cases l <;> simp [rectangleInitialPosition, rectangleX, rectangleY]
  have hV : (fun k l => f (twoModeVelocity a b v w i j k l)) = twoModeVelocity (f a) (f b) (f v) (f w) i j := by
    funext k l
    fin_cases k <;> fin_cases l <;>
      simp [twoModeVelocity, rectangleInitialVelocity, rectangleX, rectangleY, rectangleSign, map_twoVelocityModes]
  simp only [twoModeRecurrence, computeClearedTable_toState, clearedInertiaCoefficient_map, computeCleared_map,
    hX, hV, scalarsWithForce_map, map_pow]

private theorem twoSquareRecurrence_map {R S : Type*} [CommRing R] [CommRing S]
    (p q τ D a b : R) (f : R →+* S) (p' q' : S) (hp : f p = p') (hq : f q = q')
    (c : RectangleCoefficientScalars R) (i j : Fin 4) (n : ℕ) :
    let e₁ := SquareExtension.map f hp
    let e := SquareExtension.map e₁ (show e₁ (SquareExtension.C q) = SquareExtension.C q' by rw [SquareExtension.map_C, hq])
    e (twoSquareRecurrence p q τ D a b c i j n) = twoSquareRecurrence p' q' (f τ) (f D) (f a) (f b) (c.map f) i j n := by
  intro e₁ e
  have hE (x : R) : e (twoSquareEmbed p q x) = twoSquareEmbed p' q' (f x) := by
    simp [e, e₁, twoSquareEmbed]
  have hC : (c.map (twoSquareEmbed p q)).map e = (c.map f).map (twoSquareEmbed p' q') := by
    cases c
    simp only [RectangleCoefficientScalars.map, hE]
  change e (twoSquareRecurrence p q τ D a b c i j n) = _
  simp only [twoSquareRecurrence, twoModeRecurrence_map, hE, hC]
  simp only [e, e₁, SquareExtension.map_C, SquareExtension.map_root]

set_option maxHeartbeats 1100000 in
theorem twoSquareRemainder_integerEvaluation (p q τ : ℤ[X]) (t : ℤ) (p' q' τ' : ℤ)
    (hp : p.eval t = p') (hq : q.eval t = q') (hτ : τ.eval t = τ') (i j : Fin 4) (n : ℕ) :
    let e₁ := SquareExtension.map (evalRingHom t) hp
    let e := SquareExtension.map e₁ (show e₁ (SquareExtension.C q) = SquareExtension.C q' by rw [SquareExtension.map_C]; exact congrArg SquareExtension.C hq)
    e (integerTwoSquareRemainder p q τ i j n) = twoSquareRemainderAtInteger p' q' τ' t i j n := by
  intro e₁ e
  have h := twoSquareRecurrence_map p q τ denominator (1 - X ^ 2) (2 * X) (evalRingHom t)
    p' q' hp hq integerClearedScalars i j n
  have hD : denominator.eval t = (Nat.factorial 11 : ℤ) * (2 * (1 - t ^ 2)) *
      (2 * (2 * t)) * (2 * (1 + t ^ 2)) := eval₂_denominator (RingHom.id ℤ) t
  simpa only [integerTwoSquareRemainder, twoSquareRemainderAtInteger, hτ, coe_evalRingHom, hD,
    eval_sub, eval_one, eval_pow, eval_mul, eval_ofNat, eval_X, integerClearedScalars_eval] using h

set_option maxHeartbeats 3800000 in
/-- Physical inertia-test zeros give zeros of the integer recurrence
in any chart with two prescribed squared modes. -/
theorem integerTwoSquareRemainder_vanishes (p q τ : ℤ[X]) (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (i j : Fin 4) (v w : ℂ)
    (hp : (p.eval₂ (Int.castRingHom ℂ) (t : ℂ)) = ((τ.eval₂ (Int.castRingHom ℂ) (t : ℂ)) * v) ^ 2)
    (hq : (q.eval₂ (Int.castRingHom ℂ) (t : ℂ)) = ((τ.eval₂ (Int.castRingHom ℂ) (t : ℂ)) * w) ^ 2)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (twoVelocityModes i j v w)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    ∃ g : TwoSquareRing p q →+* ℂ,
      g.comp (twoSquareEmbed p q) = eval₂RingHom (Int.castRingHom ℂ) (t : ℂ) ∧
        ∀ n, 0 < n → n ≤ 10 → g (integerTwoSquareRemainder p q τ i j n) = 0 := by
  let u := (t : ℂ)
  let ev := eval₂RingHom (Int.castRingHom ℂ) u
  let F := ev τ
  let g₁ := SquareExtension.lift ev (F * v) hp.symm
  let g := SquareExtension.lift g₁ (F * w)
    (show (F * w) ^ 2 = g₁ (SquareExtension.C q) by simpa [g₁] using hq.symm)
  have hE (x : ℤ[X]) : g (twoSquareEmbed p q x) = ev x := by simp [g, g₁, twoSquareEmbed]
  refine ⟨g, RingHom.ext hE, ?_⟩
  intro n hn hn₁
  let a := 1 - u ^ 2
  let b := 2 * u
  let x := rectangleInitialPosition a b
  let r (k l : Fin 4) := rectangleReciprocal (2 * a) (2 * b) (2 * (1 + u ^ 2)) (k, l)
  let vel := twoModeVelocity a b v w i j
  have hA : ev (1 - X ^ 2) = a := by simp [ev, a]
  have hB : ev (2 * X) = b := by simp [ev, b, eval₂_mul]
  have hC : (integerClearedScalars.map (twoSquareEmbed p q)).map g = integerClearedScalars.map ev := by
    cases integerClearedScalars
    simp only [RectangleCoefficientScalars.map, hE]
  have hVR (k : Fin 4) : twoVelocityModes i j (F * v) (F * w) k = F * twoVelocityModes i j v w k := by
    unfold twoVelocityModes
    split_ifs <;> simp
  have hV : twoModeVelocity a b (F * v) (F * w) i j = fun k l => F * vel k l := by
    funext k l
    fin_cases k <;> simp [twoModeVelocity, rectangleInitialVelocity, hVR, vel] <;> ring
  have hP : g (SquareExtension.C SquareExtension.root) = F * v := by simp [g, g₁]
  have hQ : g SquareExtension.root = F * w := by simp [g]
  change g (integerTwoSquareRemainder p q τ i j n) = 0
  simp only [integerTwoSquareRemainder, twoSquareRecurrence, twoModeRecurrence_map, hP, hQ, hE, hA, hB, hC]
  have h0 := hTests n hn hn₁
  rw [rationalRectangleInertiaPolynomial, eval_rectangleInertiaPolynomial] at h0
  change (compute x vel (RectangleCoefficientScalars.ofDistances r) n).inertiaCoefficient n = 0 at h0
  simp only [twoModeRecurrence, hV]
  rw [specialize_integerClearedInertiaWithForce (Int.castRingHom ℂ) u (denominator_ne_zero_of_physical t ht ht₁) n hn₁,
    inertiaCoefficient_compute_timeScale]
  change (ev denominator) ^ (5 * (n - 1)) * (F ^ n * (compute x vel (RectangleCoefficientScalars.ofDistances r) n).inertiaCoefficient n) = 0
  rw [h0, mul_zero, mul_zero]

end SaariVerification.NewtonianTrajectory.RectangleCertificate
