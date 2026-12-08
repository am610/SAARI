import SaariVerification.FiniteTriangleQuarticJetReplay

namespace SaariVerification.NumeratorVanishing

open Polynomial QuadraticJetReplay

def eval2 {K : Type*} [Field K] (P Q S : K[X]) (h w : K) : K :=
  P.eval h*w^2 + Q.eval h*w + S.eval h

def eval4 {K : Type*} [Field K] (P Q S T U : K[X]) (h w : K) : K :=
  P.eval h*w^4 + Q.eval h*w^3 + S.eval h*w^2 + T.eval h*w + U.eval h

theorem pair22 {K : Type*} [Field K] (p q r s t u g : K[X]) (l m b h w : K)
    (hm : m ≠ 0) (hb : b ≠ 0)
    (hid : C l * quadratic p q r s t u = C (m*b) * g)
    (h2 : eval2 p q r h w = 0) (h3 : eval2 s t u h w = 0) : g.eval h = 0 := by
  have he := congrArg (Polynomial.eval h) hid
  have hz := quadratic_zero _ _ _ _ _ _ w h2 h3
  have hs : (quadratic p q r s t u).eval h =
      quadratic (p.eval h) (q.eval h) (r.eval h) (s.eval h) (t.eval h) (u.eval h) := by
    simp only [quadratic, eval_pow, eval_sub, eval_mul]
  simp only [eval_mul, eval_C, hs, hz, mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hm hb)

theorem pair24 {K : Type*} [Field K] (p q r s t u v z g : K[X]) (l m b h w : K)
    (hm : m ≠ 0) (hb : b ≠ 0)
    (hid : C l * QuarticJetReplay.quarticResultant p q r s t u v z = C (m*b^2) * g)
    (h2 : eval2 p q r h w = 0) (hj : eval4 s t u v z h w = 0) : g.eval h = 0 := by
  have he := congrArg (Polynomial.eval h) hid
  have hz := QuarticJetReplay.quartic_zero _ _ _ _ _ _ _ _ w h2 hj
  have hs : (QuarticJetReplay.quarticResultant p q r s t u v z).eval h =
      QuarticJetReplay.quarticResultant (p.eval h) (q.eval h) (r.eval h) (s.eval h)
        (t.eval h) (u.eval h) (v.eval h) (z.eval h) := by
    simp only [QuarticJetReplay.quarticResultant, eval_pow, eval_mul, eval_add, eval_sub]
  simp only [eval_mul, eval_C, hs, hz, mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hm (pow_ne_zero _ hb))

end SaariVerification.NumeratorVanishing
