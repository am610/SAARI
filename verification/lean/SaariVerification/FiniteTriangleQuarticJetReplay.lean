import SaariVerification.FiniteTriangleQuadraticJetReplay

namespace SaariVerification.QuarticJetReplay

open Polynomial BivariateIdentityExpr QuadraticJetReplay

set_option maxRecDepth 70000
set_option maxHeartbeats 12000000

def quarticResultant {R : Type*} [CommRing R] (a b c d e f g j : R) : R :=
  (((((((((((((((((((((((a^4)*(j^2))-((((a^3)*b)*g)*j))-(((((a^3)*c)*f)*j)+((((a^3)*c)*f)*j)))+(((a^3)*c)*(g^2)))+((((a^2)*(b^2))*f)*j))+(((((((a^2)*b)*c)*e)*j)+(((((a^2)*b)*c)*e)*j))+(((((a^2)*b)*c)*e)*j)))-(((((a^2)*b)*c)*f)*g))+(((((a^2)*(c^2))*d)*j)+((((a^2)*(c^2))*d)*j)))-(((((a^2)*(c^2))*e)*g)+((((a^2)*(c^2))*e)*g)))+(((a^2)*(c^2))*(f^2)))-(((a*(b^3))*e)*j))-(((((((a*(b^2))*c)*d)*j)+((((a*(b^2))*c)*d)*j))+((((a*(b^2))*c)*d)*j))+((((a*(b^2))*c)*d)*j)))+((((a*(b^2))*c)*e)*g))+((((((a*b)*(c^2))*d)*g)+((((a*b)*(c^2))*d)*g))+((((a*b)*(c^2))*d)*g)))-((((a*b)*(c^2))*e)*f))-((((a*(c^3))*d)*f)+(((a*(c^3))*d)*f)))+((a*(c^3))*(e^2)))+(((b^4)*d)*j))-((((b^3)*c)*d)*g))+((((b^2)*(c^2))*d)*f))-(((b*(c^3))*d)*e))+((c^4)*(d^2)))

def quarticExpr (a b c d e f g j : BivariateIdentityExpr) : BivariateIdentityExpr :=
  (.add (subExpr (.add (subExpr (.add (.add (subExpr (subExpr (.add (.add (subExpr (subExpr (.add (subExpr (.add (subExpr (.add (.add (.add (subExpr (subExpr (.mul (.pow a 4) (.pow j 2)) (.mul (.mul (.mul (.pow a 3) b) g) j)) (.add (.mul (.mul (.mul (.pow a 3) c) f) j) (.mul (.mul (.mul (.pow a 3) c) f) j))) (.mul (.mul (.pow a 3) c) (.pow g 2))) (.mul (.mul (.mul (.pow a 2) (.pow b 2)) f) j)) (.add (.add (.mul (.mul (.mul (.mul (.pow a 2) b) c) e) j) (.mul (.mul (.mul (.mul (.pow a 2) b) c) e) j)) (.mul (.mul (.mul (.mul (.pow a 2) b) c) e) j))) (.mul (.mul (.mul (.mul (.pow a 2) b) c) f) g)) (.add (.mul (.mul (.mul (.pow a 2) (.pow c 2)) d) j) (.mul (.mul (.mul (.pow a 2) (.pow c 2)) d) j))) (.add (.mul (.mul (.mul (.pow a 2) (.pow c 2)) e) g) (.mul (.mul (.mul (.pow a 2) (.pow c 2)) e) g))) (.mul (.mul (.pow a 2) (.pow c 2)) (.pow f 2))) (.mul (.mul (.mul a (.pow b 3)) e) j)) (.add (.add (.add (.mul (.mul (.mul (.mul a (.pow b 2)) c) d) j) (.mul (.mul (.mul (.mul a (.pow b 2)) c) d) j)) (.mul (.mul (.mul (.mul a (.pow b 2)) c) d) j)) (.mul (.mul (.mul (.mul a (.pow b 2)) c) d) j))) (.mul (.mul (.mul (.mul a (.pow b 2)) c) e) g)) (.add (.add (.mul (.mul (.mul (.mul a b) (.pow c 2)) d) g) (.mul (.mul (.mul (.mul a b) (.pow c 2)) d) g)) (.mul (.mul (.mul (.mul a b) (.pow c 2)) d) g))) (.mul (.mul (.mul (.mul a b) (.pow c 2)) e) f)) (.add (.mul (.mul (.mul a (.pow c 3)) d) f) (.mul (.mul (.mul a (.pow c 3)) d) f))) (.mul (.mul a (.pow c 3)) (.pow e 2))) (.mul (.mul (.pow b 4) d) j)) (.mul (.mul (.mul (.pow b 3) c) d) g)) (.mul (.mul (.mul (.pow b 2) (.pow c 2)) d) f)) (.mul (.mul (.mul b (.pow c 3)) d) e)) (.mul (.pow c 4) (.pow d 2)))

theorem value_quartic {K : Type*} [Field K] (r q : K) (a b c d e f g j : BivariateIdentityExpr) :
    value r q (quarticExpr a b c d e f g j) = quarticResultant (value r q a) (value r q b) (value r q c) (value r q d) (value r q e) (value r q f) (value r q g) (value r q j) := by
  simp only [quarticExpr, quarticResultant, subExpr, value_add, value_mul, value_pow, value_scalar,
    Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg]

theorem quartic_zero {K : Type*} [Field K] (a b c d e f g j w : K)
    (h2 : a*w^2+b*w+c = 0) (h4 : d*w^4+e*w^3+f*w^2+g*w+j = 0) :
    quarticResultant a b c d e f g j = 0 := by
  have hc : c = -(a*w^2+b*w) := by linear_combination h2
  have hj : j = -(d*w^4+e*w^3+f*w^2+g*w) := by linear_combination h4
  rw [hc, hj, quarticResultant]
  ring

theorem quartic_degree {K : Type*} [Field K] {a b c d e f g j : K[X]}
    (ha : a.natDegree ≤ 3)
    (hb : b.natDegree ≤ 3)
    (hc : c.natDegree ≤ 3)
    (hd : d.natDegree ≤ 5)
    (he : e.natDegree ≤ 5)
    (hf : f.natDegree ≤ 5)
    (hg : g.natDegree ≤ 5)
    (hj : j.natDegree ≤ 5) :
    (quarticResultant a b c d e f g j).natDegree ≤ 22 := by
  have t0 : (((a^4)*(j^2))).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 4 ha) (natDegree_pow_le_of_le 2 hj)))
  have t1 : (((((a^3)*b)*g)*j)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 3 ha) hb)) hg)) hj))
  have t2 : (((((a^3)*c)*f)*j)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 3 ha) hc)) hf)) hj))
  have t3 : ((((a^3)*c)*(g^2))).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 3 ha) hc)) (natDegree_pow_le_of_le 2 hg)))
  have t4 : (((((a^2)*(b^2))*f)*j)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 2 ha) (natDegree_pow_le_of_le 2 hb))) hf)) hj))
  have t5 : ((((((a^2)*b)*c)*e)*j)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 2 ha) hb)) hc)) he)) hj))
  have t6 : ((((((a^2)*b)*c)*f)*g)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 2 ha) hb)) hc)) hf)) hg))
  have t7 : (((((a^2)*(c^2))*d)*j)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 2 ha) (natDegree_pow_le_of_le 2 hc))) hd)) hj))
  have t8 : (((((a^2)*(c^2))*e)*g)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 2 ha) (natDegree_pow_le_of_le 2 hc))) he)) hg))
  have t9 : ((((a^2)*(c^2))*(f^2))).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 2 ha) (natDegree_pow_le_of_le 2 hc))) (natDegree_pow_le_of_le 2 hf)))
  have t10 : ((((a*(b^3))*e)*j)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add ha (natDegree_pow_le_of_le 3 hb))) he)) hj))
  have t11 : (((((a*(b^2))*c)*d)*j)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add ha (natDegree_pow_le_of_le 2 hb))) hc)) hd)) hj))
  have t12 : (((((a*(b^2))*c)*e)*g)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add ha (natDegree_pow_le_of_le 2 hb))) hc)) he)) hg))
  have t13 : (((((a*b)*(c^2))*d)*g)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add ha hb)) (natDegree_pow_le_of_le 2 hc))) hd)) hg))
  have t14 : (((((a*b)*(c^2))*e)*f)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add ha hb)) (natDegree_pow_le_of_le 2 hc))) he)) hf))
  have t15 : ((((a*(c^3))*d)*f)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add ha (natDegree_pow_le_of_le 3 hc))) hd)) hf))
  have t16 : (((a*(c^3))*(e^2))).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add ha (natDegree_pow_le_of_le 3 hc))) (natDegree_pow_le_of_le 2 he)))
  have t17 : ((((b^4)*d)*j)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 4 hb) hd)) hj))
  have t18 : (((((b^3)*c)*d)*g)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 3 hb) hc)) hd)) hg))
  have t19 : (((((b^2)*(c^2))*d)*f)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 2 hb) (natDegree_pow_le_of_le 2 hc))) hd)) hf))
  have t20 : ((((b*(c^3))*d)*e)).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add hb (natDegree_pow_le_of_le 3 hc))) hd)) he))
  have t21 : (((c^4)*(d^2))).natDegree ≤ 22 := (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le 4 hc) (natDegree_pow_le_of_le 2 hd)))
  exact ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le t0 t1)) ((natDegree_add_le _ _).trans (max_le t2 t2)))) t3)) t4)) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le t5 t5)) t5)))) t6)) ((natDegree_add_le _ _).trans (max_le t7 t7)))) ((natDegree_add_le _ _).trans (max_le t8 t8)))) t9)) t10)) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le t11 t11)) t11)) t11)))) t12)) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le t13 t13)) t13)))) t14)) ((natDegree_add_le _ _).trans (max_le t15 t15)))) t16)) t17)) t18)) t19)) t20)) t21))

theorem assemble24 {K : Type*} [Field K] [CharZero K] (r q : K) (a b c d e f g j recorded : List (List (List ℤ)))
    (boundary : List (List ℤ)) (L R : ℤ)
    (ha : a.length ≤ 4)
    (hb : b.length ≤ 4)
    (hc : c.length ≤ 4)
    (hd : d.length ≤ 6)
    (he : e.length ≤ 6)
    (hf : f.length ≤ 6)
    (hg : g.length ≤ 6)
    (hj : j.length ≤ 6) (hr : recorded.length ≤ 15)
    (hs : ∀ i : Fin 23, let h : ℤ := i.val
      value r q (.mul (.rows [[L]]) (quarticExpr (atScale h a) (atScale h b) (atScale h c) (atScale h d) (atScale h e) (atScale h f) (atScale h g) (atScale h j))) =
      value r q (.mul (.rows [[R]]) (.mul (.pow (.rows boundary) 2) (atScale h recorded)))) :
    C (L : K) * quarticResultant (QuadraticJetReplay.scalePolynomial r q a) (QuadraticJetReplay.scalePolynomial r q b) (QuadraticJetReplay.scalePolynomial r q c) (QuadraticJetReplay.scalePolynomial r q d) (QuadraticJetReplay.scalePolynomial r q e) (QuadraticJetReplay.scalePolynomial r q f) (QuadraticJetReplay.scalePolynomial r q g) (QuadraticJetReplay.scalePolynomial r q j) =
      C ((R : K) * (triangleAngularExactRow r boundary).eval q ^ 2) * QuadraticJetReplay.scalePolynomial r q recorded := by
  apply interpolate _ _ 22
  · apply (natDegree_C_mul_le _ _).trans
    exact quartic_degree (scale_degree _ _ _ 3 ha) (scale_degree _ _ _ 3 hb) (scale_degree _ _ _ 3 hc) (scale_degree _ _ _ 5 hd) (scale_degree _ _ _ 5 he) (scale_degree _ _ _ 5 hf) (scale_degree _ _ _ 5 hg) (scale_degree _ _ _ 5 hj)
  · exact (natDegree_C_mul_le _ _).trans ((scale_degree _ _ _ 14 hr).trans (by decide))
  · intro i
    have hh := hs i
    dsimp only at hh
    simp only [value_mul, value_quartic, atScale_value, value_scalar, value_pow, Int.cast_natCast] at hh
    rw [value_rows] at hh
    simpa only [quarticResultant, eval_pow, eval_mul, eval_add, eval_sub, eval_C, mul_assoc] using hh

end SaariVerification.QuarticJetReplay
