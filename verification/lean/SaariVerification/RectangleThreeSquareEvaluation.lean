import SaariVerification.RectangleThreeSquareRecurrenceMap

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState

set_option maxHeartbeats 1400000 in
theorem threeSquareRemainder_integerEvaluation (p q r τ : ℤ[X]) (t p' q' r' τ' : ℤ)
    (hp : p.eval t = p') (hq : q.eval t = q') (hr : r.eval t = r') (hτ : τ.eval t = τ') (n : ℕ) :
    threeSquareMap (evalRingHom t) hp hq hr (integerThreeSquareRemainder p q r τ n) =
      threeSquareRemainderAtInteger p' q' r' τ' t n := by
  let f := evalRingHom t
  have hD : f denominator = (Nat.factorial 11 : ℤ) * (2 * (1 - t ^ 2)) *
      (2 * (2 * t)) * (2 * (1 + t ^ 2)) := eval₂_denominator (RingHom.id ℤ) t
  have ha : f (1 - X ^ 2) = 1 - t ^ 2 := by
    change (1 - X ^ 2 : ℤ[X]).eval t = _
    rw [eval_sub, eval_one, eval_pow, eval_X]
  have hb : f (2 * X) = 2 * t := by
    change (2 * X : ℤ[X]).eval t = _
    rw [eval_mul, eval_ofNat, eval_X]
  have hc : integerClearedScalars.map f = integerClearedScalarsAt t := integerClearedScalars_eval t
  have hτ' : f τ = τ' := hτ
  have hMap := threeSquareRecurrence_map f p q r τ denominator (1 - X ^ 2) (2 * X) integerClearedScalars n p' q' r' hp hq hr
  have hAt := threeSquareRemainderAtInteger_eq p' q' r' τ' t n
  have hData : (f τ, f denominator, f (1 - X ^ 2), f (2 * X), integerClearedScalars.map f) =
      (τ', (Nat.factorial 11 : ℤ) * (2 * (1 - t ^ 2)) * (2 * (2 * t)) * (2 * (1 + t ^ 2)),
        1 - t ^ 2, 2 * t, integerClearedScalarsAt t) := by
    exact Prod.ext hτ' (Prod.ext hD (Prod.ext ha (Prod.ext hb hc)))
  have hRec := congrArg (fun v : ℤ × ℤ × ℤ × ℤ × RectangleCoefficientScalars ℤ =>
    threeSquareRecurrence p' q' r' v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 n) hData
  change threeSquareRecurrence p' q' r' (f τ) (f denominator) (f (1 - X ^ 2)) (f (2 * X))
    (integerClearedScalars.map f) n =
      threeSquareRecurrence p' q' r' τ'
        ((Nat.factorial 11 : ℤ) * (2 * (1 - t ^ 2)) * (2 * (2 * t)) * (2 * (1 + t ^ 2)))
        (1 - t ^ 2) (2 * t) (integerClearedScalarsAt t) n at hRec
  change threeSquareMap f hp hq hr (threeSquareRecurrence p q r τ denominator (1 - X ^ 2) (2 * X)
    integerClearedScalars n) = threeSquareRemainderAtInteger p' q' r' τ' t n
  rw [hMap, hRec, ← hAt]

end SaariVerification.NewtonianTrajectory.RectangleCertificate
