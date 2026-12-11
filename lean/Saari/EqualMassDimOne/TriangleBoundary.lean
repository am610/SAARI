import Saari.EqualMassDimOne.TrianglePrimes
import Saari.EqualMassDimOne.TriangleChart

open Polynomial
open scoped Polynomial

namespace Saari.EqualMass

/-- Product of the seven slope factors. The quartic records nonzero exterior
position. In the golden profile the first quadratic numerator splits further. -/
def triangleBoundary {R : Type*} [CommRing R] (s d k u : R) : R :=
  u * (u - s) * (u - d) * (u^2 - s*d) * (u^2 - 2*s*u + s*d) *
    (u^2 - 2*d*u + s*d) * ((u^2 - s*d)^2 - k*u*(u-s)*(u-d))

theorem triangleBoundary_rescale {R : Type*} [CommRing R] (s t k q : R) :
    triangleBoundary s (s*t) (s*k) (s*q) = s^13 * triangleBoundary 1 t k q := by
  unfold triangleBoundary
  simp only [one_mul, mul_one]
  ring

theorem triangleBoundary_monic {R : Type*} [CommRing R] [Nontrivial R] (s d k : R) :
    (triangleBoundary (C s) (C d) (C k) X).Monic := by
  unfold triangleBoundary
  monicity!

/-- A finite centered chart has no boundary zero. Here t is the inverse conic
ratio, d is the third minus the first plus coordinate, and U,V are signed
length ratios. -/
theorem triangleBoundary_chart_ne_zero {K : Type*} [Field K] [CharZero K]
    {q t U V a x₃ d : K}
    (hden : q^2 - t ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0) (hsep : U^2 - 1 ≠ 0)
    (ha : a ≠ 0) (hcu : U * (q^2-t) = q^2-2*q+t)
    (hcv : V * (q^2-t) = -(q^2-2*t*q+t))
    (hctr : 3*x₃ = d*(1+t)) (hpos : (a-x₃)*(U^2-1) = d) :
    triangleBoundary 1 t (4*(1+t)/3) q ≠ 0 := by
  have hnum : (U^2-1)*(q^2-t)^2 = -4*(q*(q-1)*(q-t)) := by
    linear_combination (U*(q^2-t) + (q^2-2*q+t))*hcu
  have hprod : q*(q-1)*(q-t) ≠ 0 := by
    intro hz
    exact mul_ne_zero hsep (pow_ne_zero 2 hden) (by rw [hnum, hz, mul_zero])
  have hf : d * ((q^2-t)^2 - (4*(1+t)/3)*q*(q-1)*(q-t)) =
      a * (U^2-1) * (q^2-t)^2 := by
    linear_combination -(q^2-t)^2*hpos - x₃*hnum + (4/3 : K)*(q*(q-1)*(q-t))*hctr
  have hquartic : (q^2-t)^2 - (4*(1+t)/3)*q*(q-1)*(q-t) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hf
    exact mul_ne_zero (mul_ne_zero ha hsep) (pow_ne_zero 2 hden) hf.symm
  have hu' : q^2-2*q+t ≠ 0 := hcu ▸ mul_ne_zero hU hden
  have hv' : q^2-2*t*q+t ≠ 0 := by
    intro h
    rw [h, neg_zero] at hcv
    exact mul_ne_zero hV hden hcv
  simpa only [triangleBoundary, one_mul, mul_one] using
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hprod hden) hu') hv') hquartic

/-- The boundary certificate applies to the actual finite distance chart,
including either sign for each exterior length. -/
theorem triangleBoundary_of_distances {K : Type*} [Field K] [CharZero K]
    {x₁ x₂ x₃ a b l₁ l₂ h : K}
    (hx₁₂ : x₁ ≠ x₂) (hx₃₁ : x₃ ≠ x₁) (hx₃₂ : x₃ ≠ x₂)
    (hx : x₁ + x₂ + x₃ = 0) (ha : a ≠ 0) (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (hh : h ≠ 0)
    (h₁ : (a-x₁)*b = l₁^2) (h₂ : (a-x₂)*b = l₂^2) (h₃ : (a-x₃)*b = h^2) :
    let t := (x₃-x₂)/(x₃-x₁)
    let q := (l₂/h-1)/(l₁/h-1)
    triangleBoundary 1 t (4*(1+t)/3) q ≠ 0 := by
  let d := x₃-x₁
  let c := d/(x₃-x₂)
  let t := (x₃-x₂)/d
  let U := l₁/h
  let V := l₂/h
  let q := (V-1)/(U-1)
  have hd : d ≠ 0 := sub_ne_zero.mpr hx₃₁
  have hb : b ≠ 0 := by intro h; rw [h, mul_zero] at h₃; exact pow_ne_zero 2 hh h₃.symm
  have hct : t*c = 1 := by dsimp [c,t]; field_simp [hd, sub_ne_zero.mpr hx₃₂]
  obtain ⟨_, _, _, hden, hU, hV, hbform, _⟩ :=
    exterior_distance_chart hx₁₂ hx₃₁ hx₃₂ hh h₁ h₂ h₃
  change 1-c*q^2 ≠ 0 at hden
  change U = _ / (1-c*q^2) at hU
  change V = _ / (1-c*q^2) at hV
  have hU' := (eq_div_iff hden).mp hU
  have hV' := (eq_div_iff hden).mp hV
  change b = h^2*(U^2-1)/d at hbform
  have hbd := (eq_div_iff hd).mp hbform
  apply triangleBoundary_chart_ne_zero (U := U) (V := V) (a := a) (x₃ := x₃) (d := d)
  · change q^2-t ≠ 0
    intro hz
    apply hden
    linear_combination -c*hz - hct
  · exact div_ne_zero hl₁ hh
  · exact div_ne_zero hl₂ hh
  · intro hz
    rw [hz, mul_zero] at hbd
    exact mul_ne_zero hb hd hbd
  · exact ha
  · change U*(q^2-t) = q^2-2*q+t
    linear_combination -t*hU' - (U*q^2 + 2*q-q^2)*hct
  · change V*(q^2-t) = -(q^2-2*t*q+t)
    linear_combination -t*hV' - (V*q^2+q^2)*hct
  · change 3*x₃ = d*(1+t)
    have ht : d*t = x₃-x₂ := by dsimp [t]; field_simp [hd]
    dsimp only [d] at ht ⊢
    linear_combination hx - ht
  · apply mul_right_cancel₀ hb
    linear_combination (U^2-1)*h₃ - hbd

/-- An integral representative of three times the inverse conic ratio. -/
def independentTriangleRatioNumerator {R : Type*} [CommRing R] (a : R) : R :=
  32*a^11 + 176*a^10 + 328*a^9 + 156*a^8 - 238*a^7 - 329*a^6 -
    250*a^5 - 317*a^4 + 6*a^3 + 317*a^2 + 250*a + 64

/-- Extract the slope ratio directly from the two leading edge products.
The common factor C₀ absorbs the two column normalizations. -/
theorem independentTriangle_ratio {K : Type*} [Field K] [CharZero K] {a x y C₀ : K}
    (hP : ((1+a+a^2)^3 - 4*a^2*(1+a)^2)^2 - 7*a^4*(1+a)^4 = 0)
    (hx : C₀ * (a^3-(-1-a)^3) * x = 1)
    (hy : C₀ * (a^2*a^3*((-1-a)^3-1)) * y = 1) :
    3*y = independentTriangleRatioNumerator a * (x+y) := by
  let N := a^3-(-1-a)^3
  let D := a^2*a^3*((-1-a)^3-1)
  let T := independentTriangleRatioNumerator a
  have h : T*(D+N) = 3*N := by
    dsimp only [T, independentTriangleRatioNumerator, D, N]
    linear_combination (-32*a^7-80*a^6-56*a^5-36*a^4+18*a^3+55*a^2+67*a+61)*hP
  change C₀*N*x = 1 at hx
  change C₀*D*y = 1 at hy
  have hC : C₀ ≠ 0 := by intro h; simp [h] at hx
  have hN : N ≠ 0 := by intro h; simp [h] at hx
  have hxy : D*y = N*x := mul_left_cancel₀ hC (by linear_combination hy - hx)
  apply mul_left_cancel₀ hN
  change N*(3*y) = N*(T*(x+y))
  linear_combination -y*h + T*hxy

/-- In the proportional case the third edge fixes the relative sign of the
first two plus differences. The signed ratio then equals a - 1. -/
theorem goldenTriangle_ratio {K : Type*} [Field K] [CharZero K] {a x y c : K}
    (hP : a^2-a-1 = 0) (hx : c*x^2*(1+a)^2 = 1) (hy : c*y^2*a^2 = 1)
    (hxy : c*(x+y)^2 = 1) : y = (a-1)*(x+y) := by
  have h₁ : (1+a)^2*(5-3*a) = 1 := by linear_combination (-3*a-4)*hP
  have h₂ : a^2*(2-a) = 1 := by linear_combination (1-a)*hP
  have hx' : c*x^2 = 5-3*a := by linear_combination (5-3*a)*hx - (c*x^2)*h₁
  have hy' : c*y^2 = 2-a := by linear_combination (2-a)*hy - (c*y^2)*h₂
  have hcross : 2*c*x*y = 4*a-6 := by linear_combination hxy - hx' - hy'
  have hc : c ≠ 0 := by intro h; simp [h] at hx
  have hxn : x ≠ 0 := by intro h; simp [h] at hx
  have hrel : y = a*x := by
    apply mul_left_cancel₀ (mul_ne_zero hc hxn)
    linear_combination (1/2 : K)*hcross - a*hx' + 3*hP
  rw [hrel]
  linear_combination -x*hP

/-- The golden numerator for the first exterior length has two linear factors. -/
theorem goldenTriangle_split_boundary_factor {R : Type*} [CommRing R] {a : R}
    (h : a^2-a-1 = 0) (u : R) :
    u^2 - 6*u + 9*(a-1) = (u - 3*a) * (u + 3*a - 6) := by
  linear_combination 9*h

/-- For the independent profile, u = 9q gives integer polynomial parameters
9, 3T, 4(3+T) even for the quartic boundary factor. -/
theorem independentTriangle_boundary_rescale {K : Type*} [Field K] [CharZero K]
    {a t : K} (ht : 3*t = independentTriangleRatioNumerator a) (q : K) :
    triangleBoundary 9 (3*independentTriangleRatioNumerator a)
        (4*(3+independentTriangleRatioNumerator a)) (9*q) =
      9^13 * triangleBoundary 1 t (4*(1+t)/3) q := by
  rw [← ht, ← triangleBoundary_rescale]
  congr 1 <;> ring

theorem goldenTriangle_boundary_rescale {K : Type*} [Field K] [CharZero K] (a q : K) :
    triangleBoundary 3 (3*(a-1)) (4*a) (3*q) =
      3^13 * triangleBoundary 1 (a-1) (4*(1+(a-1))/3) q := by
  rw [← triangleBoundary_rescale]
  congr 1 <;> ring

end Saari.EqualMass
