import Saari.EqualMassDimOne.TriangleElimGoldenHeavy3
import Saari.EqualMassDimOne.TriangleElimGoldenHeavy4
import Saari.EqualMassDimOne.TriangleElimGoldenHeavy5
import Saari.EqualMassDimOne.TriangleElimGoldenCDet
import Saari.EqualMassDimOne.TriangleNoDimOneCondCore

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass, item 3: the golden elimination link

`GoldenFVanish K → GoldenElimLink K`: if the march polynomials `F_2, …, F_5` vanish along every
golden-gauge `TriJet` (the march link), then every such jet yields a common root of the two
weighted Sylvester determinants `F, G ∈ ℤ[α][q]` with the packed reductions modulo `89`.
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
namespace GoldenData
open RP ElimDet

set_option maxRecDepth 1000000

theorem chkS_all : (prof.chkS 2 && prof.chkS 3 && prof.chkS 4 && prof.chkS 5) = true := by
  decide +kernel
theorem wok : ((prof.W 4).ok && (prof.W 5).ok) = true := by decide +kernel
theorem deg4 : prof.degChk 4 2304 = true := by decide +kernel
theorem deg5 : prof.degChk 5 2480 = true := by decide +kernel

end GoldenData

open RP ElimDet GoldenData FiniteInertialLaurentModel

section Link
variable (K : Type*) [Field K] [CharZero K]

/-- **Hypothesis (march link, golden).** The march polynomials `F_2, …, F_5 ∈ ℤ[α][q, h, w]`
(`GoldenData.prof.F m`, the polynomials `F_m(α, 3q, h, w)` of the march generator) vanish along
every golden-gauge `TriJet`. -/
def GoldenFVanish : Prop :=
  ∀ (T : TriJet K) (α : K), α ^ 2 - α - 1 = 0 → T.I = goldenInit α →
    ∀ m, 2 ≤ m → m ≤ 5 → litVal α T.q T.h T.w (prof.F m) = 0

variable {K}

/-- The boundary factors do not vanish along a golden-gauge `TriJet`. -/
theorem golden_boundary (T : TriJet K) (α : K) (hα : α ^ 2 - α - 1 = 0)
    (hI : T.I = goldenInit α) :
    ∀ i < prof.N, qval α T.q (prof.S i) ≠ 0 := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have hc : (cRatio T.I.X0)⁻¹ = α - 1 := by
    have h1 : cRatio T.I.X0 = α := by
      rw [hI]
      show ((1 + 2 * α) / 3 - (-2 * 1 - α) / 3) / ((1 + 2 * α) / 3 - (1 - α) / 3) = α
      rw [show (1 + 2 * α) / 3 - (1 - α) / 3 = α by ring,
        show (1 + 2 * α) / 3 - (-2 * 1 - α) / 3 = 1 + α by ring, div_eq_iff hα0]
      linear_combination -hα
    rw [h1]
    exact inv_eq_of_mul_eq_one_left (by linear_combination hα)
  have hb := T.hbound
  rw [hc] at hb
  intro i hi
  have hi' : i < 8 := hi
  interval_cases i
  · have hv : qval α T.q (prof.S 0) = T.q := by
      have e : prof.S 0 = [[0,1]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    apply hb
    unfold triangleBoundary
    linear_combination (T.q^12 - 13*T.q^11*α/3 + 22*T.q^10*α^2/3 + 4*T.q^10*α - 4*T.q^10 - 20*T.q^9*α^3/3 - 31*T.q^9*α^2/3 + 31*T.q^9*α/3 + 8*T.q^8*α^4/3 + 52*T.q^8*α^3/3 - 85*T.q^8*α^2/3 + 22*T.q^8*α - 11*T.q^8 - 12*T.q^7*α^4 + 22*T.q^7*α^3 - 20*T.q^7*α^2 + 10*T.q^7*α + 12*T.q^5*α^5 - 34*T.q^5*α^4 + 42*T.q^5*α^3 - 30*T.q^5*α^2 + 10*T.q^5*α - 8*T.q^4*α^6/3 - 12*T.q^4*α^5 + 181*T.q^4*α^4/3 - 96*T.q^4*α^3 + 250*T.q^4*α^2/3 - 44*T.q^4*α + 11*T.q^4 + 20*T.q^3*α^6/3 - 29*T.q^3*α^5/3 - 64*T.q^3*α^4/3 + 166*T.q^3*α^3/3 - 124*T.q^3*α^2/3 + 31*T.q^3*α/3 - 22*T.q^2*α^6/3 + 76*T.q^2*α^5/3 - 24*T.q^2*α^4 - 32*T.q^2*α^3/3 + 98*T.q^2*α^2/3 - 20*T.q^2*α + 4*T.q^2 + 13*T.q*α^6/3 - 65*T.q*α^5/3 + 130*T.q*α^4/3 - 130*T.q*α^3/3 + 65*T.q*α^2/3 - 13*T.q*α/3 - α^6 + 6*α^5 - 15*α^4 + 20*α^3 - 15*α^2 + 6*α - 1) * h0 + (0) * hα
  · have hv : qval α T.q (prof.S 1) = T.q - 1 := by
      have e : prof.S 1 = [[-1,1]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    apply hb
    unfold triangleBoundary
    linear_combination (T.q^12 - 13*T.q^11*α/3 + T.q^11 + 22*T.q^10*α^2/3 - T.q^10*α/3 - 3*T.q^10 - 20*T.q^9*α^3/3 - 3*T.q^9*α^2 + 10*T.q^9*α - 3*T.q^9 + 8*T.q^8*α^4/3 + 32*T.q^8*α^3/3 - 94*T.q^8*α^2/3 + 32*T.q^8*α - 14*T.q^8 - 28*T.q^7*α^4/3 + 98*T.q^7*α^3/3 - 154*T.q^7*α^2/3 + 42*T.q^7*α - 14*T.q^7 - 28*T.q^6*α^4/3 + 98*T.q^6*α^3/3 - 154*T.q^6*α^2/3 + 42*T.q^6*α - 14*T.q^6 + 12*T.q^5*α^5 - 130*T.q^5*α^4/3 + 224*T.q^5*α^3/3 - 244*T.q^5*α^2/3 + 52*T.q^5*α - 14*T.q^5 - 8*T.q^4*α^6/3 + 17*T.q^4*α^4 - 64*T.q^4*α^3/3 + 2*T.q^4*α^2 + 8*T.q^4*α - 3*T.q^4 + 4*T.q^3*α^6 - 29*T.q^3*α^5/3 - 13*T.q^3*α^4/3 + 34*T.q^3*α^3 - 118*T.q^3*α^2/3 + 55*T.q^3*α/3 - 3*T.q^3 - 10*T.q^2*α^6/3 + 47*T.q^2*α^5/3 - 85*T.q^2*α^4/3 + 70*T.q^2*α^3/3 - 20*T.q^2*α^2/3 - 5*T.q^2*α/3 + T.q^2 + T.q*α^6 - 6*T.q*α^5 + 15*T.q*α^4 - 20*T.q*α^3 + 15*T.q*α^2 - 6*T.q*α + T.q) * h0 + (0) * hα
  · have hv : qval α T.q (prof.S 2) = T.q - α := by
      have e : prof.S 2 = [[0,1],[-1]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    apply hb
    unfold triangleBoundary
    linear_combination (T.q^12 - 10*T.q^11*α/3 + 4*T.q^10*α^2 + 4*T.q^10*α - 4*T.q^10 - 8*T.q^9*α^3/3 - 19*T.q^9*α^2/3 + 19*T.q^9*α/3 + 11*T.q^8*α^3 - 22*T.q^8*α^2 + 22*T.q^8*α - 11*T.q^8 - T.q^7*α^4 + 2*T.q^7*α^2 - T.q^7*α - T.q^6*α^5 + 2*T.q^6*α^3 - T.q^6*α^2 - T.q^5*α^6 + 12*T.q^5*α^5 - 32*T.q^5*α^4 + 41*T.q^5*α^3 - 30*T.q^5*α^2 + 10*T.q^5*α - T.q^4*α^7 + 28*T.q^4*α^6/3 - 44*T.q^4*α^5 + 304*T.q^4*α^4/3 - 126*T.q^4*α^3 + 280*T.q^4*α^2/3 - 44*T.q^4*α + 11*T.q^4 - T.q^3*α^8 + 28*T.q^3*α^7/3 - 112*T.q^3*α^6/3 + 275*T.q^3*α^5/3 - 442*T.q^3*α^4/3 + 446*T.q^3*α^3/3 - 256*T.q^3*α^2/3 + 64*T.q^3*α/3 - T.q^2*α^9 + 28*T.q^2*α^8/3 - 112*T.q^2*α^7/3 + 253*T.q^2*α^6/3 - 122*T.q^2*α^5 + 374*T.q^2*α^4/3 - 96*T.q^2*α^3 + 54*T.q^2*α^2 - 20*T.q^2*α + 4*T.q^2 - T.q*α^10 + 28*T.q*α^9/3 - 112*T.q*α^8/3 + 253*T.q*α^7/3 - 353*T.q*α^6/3 + 103*T.q*α^5 - 158*T.q*α^4/3 + 32*T.q*α^3/3 + 5*T.q*α^2/3 - T.q*α/3 - α^11 + 28*α^10/3 - 112*α^9/3 + 253*α^8/3 - 353*α^7/3 + 102*α^6 - 140*α^5/3 - 13*α^4/3 + 65*α^3/3 - 46*α^2/3 + 6*α - 1) * h0 + (-α^10 + 25*α^9/3 - 30*α^8 + 188*α^7/3 - 85*α^6 + 239*α^5/3 - 52*α^4 + 70*α^3/3 - 7*α^2 + α) * hα
  · have hv : qval α T.q (prof.S 3) = T.q - α + 1 := by
      have e : prof.S 3 = [[1,1],[-1]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    apply hb
    unfold triangleBoundary
    linear_combination (T.q^12 - 10*T.q^11*α/3 - T.q^11 + 4*T.q^10*α^2 + 19*T.q^10*α/3 - 3*T.q^10 - 8*T.q^9*α^3/3 - 8*T.q^9*α^2 + T.q^9*α + 3*T.q^9 + 12*T.q^8*α^3 - 58*T.q^8*α^2/3 + 24*T.q^8*α - 14*T.q^8 - 28*T.q^7*α^3/3 + 70*T.q^7*α^2/3 - 28*T.q^7*α + 14*T.q^7 - 28*T.q^6*α^4/3 + 98*T.q^6*α^3/3 - 154*T.q^6*α^2/3 + 42*T.q^6*α - 14*T.q^6 + 8*T.q^5*α^5/3 + 8*T.q^5*α^4 - 42*T.q^5*α^3 + 190*T.q^5*α^2/3 - 46*T.q^5*α + 14*T.q^5 - 20*T.q^4*α^5/3 + 31*T.q^4*α^4/3 + 28*T.q^4*α^3/3 - 26*T.q^4*α^2 + 16*T.q^4*α - 3*T.q^4 + 22*T.q^3*α^5/3 - 67*T.q^3*α^4/3 + 20*T.q^3*α^3 + 2*T.q^3*α^2/3 - 26*T.q^3*α/3 + 3*T.q^3 - 13*T.q^2*α^5/3 + 55*T.q^2*α^4/3 - 30*T.q^2*α^3 + 70*T.q^2*α^2/3 - 25*T.q^2*α/3 + T.q^2 + T.q*α^5 - 5*T.q*α^4 + 10*T.q*α^3 - 10*T.q*α^2 + 5*T.q*α - T.q) * h0 + (0) * hα
  · have hv : qval α T.q (prof.S 4) = T.q + α - 2 := by
      have e : prof.S 4 = [[-2,1],[1]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    apply hb
    unfold triangleBoundary
    linear_combination (T.q^12 - 16*T.q^11*α/3 + 2*T.q^11 + 38*T.q^10*α^2/3 - 26*T.q^10*α/3 - 58*T.q^9*α^3/3 + 71*T.q^9*α^2/3 - 7*T.q^9*α + 22*T.q^8*α^4 - 45*T.q^8*α^3 + 26*T.q^8*α^2 + 8*T.q^8*α - 11*T.q^8 - 22*T.q^7*α^5 + 77*T.q^7*α^4 - 94*T.q^7*α^3 + 24*T.q^7*α^2 + 37*T.q^7*α - 22*T.q^7 + 22*T.q^6*α^6 - 121*T.q^6*α^5 + 248*T.q^6*α^4 - 212*T.q^6*α^3 + 11*T.q^6*α^2 + 96*T.q^6*α - 44*T.q^6 - 22*T.q^5*α^7 + 165*T.q^5*α^6 - 478*T.q^5*α^5 + 674*T.q^5*α^4 - 393*T.q^5*α^3 - 104*T.q^5*α^2 + 246*T.q^5*α - 88*T.q^5 + 22*T.q^4*α^8 - 209*T.q^4*α^7 + 2416*T.q^4*α^6/3 - 1642*T.q^4*α^5 + 5404*T.q^4*α^4/3 - 778*T.q^4*α^3 - 1112*T.q^4*α^2/3 + 536*T.q^4*α - 165*T.q^4 - 22*T.q^3*α^9 + 253*T.q^3*α^8 - 3670*T.q^3*α^7/3 + 9778*T.q^3*α^6/3 - 5095*T.q^3*α^5 + 13078*T.q^3*α^4/3 - 1130*T.q^3*α^3 - 3956*T.q^3*α^2/3 + 3742*T.q^3*α/3 - 330*T.q^3 + 22*T.q^2*α^10 - 297*T.q^2*α^9 + 5188*T.q^2*α^8/3 - 5706*T.q^2*α^7 + 34819*T.q^2*α^6/3 - 14524*T.q^2*α^5 + 29474*T.q^2*α^4/3 - 952*T.q^2*α^3 - 3852*T.q^2*α^2 + 8414*T.q^2*α/3 - 656*T.q^2 - 22*T.q*α^11 + 341*T.q*α^10 - 6970*T.q*α^9/3 + 27494*T.q*α^8/3 - 69055*T.q*α^7/3 + 37741*T.q*α^6 - 116683*T.q*α^5/3 + 61934*T.q*α^4/3 + 5714*T.q*α^3/3 - 10487*T.q*α^2 + 6261*T.q*α - 1312*T.q + 22*α^12 - 385*α^11 + 9016*α^10/3 - 41434*α^9/3 + 124043*α^8/3 - 251333*α^7/3 + 343126*α^6/3 - 295282*α^5/3 + 118109*α^4/3 + 42949*α^3/3 - 27250*α^2 + 13840*α - 2625) * h0 + (-22*α^11 + 407*α^10 - 10171*α^9/3 + 50516*α^8/3 - 55522*α^7 + 383369*α^6/3 - 209663*α^5 + 735914*α^4/3 - 601748*α^3/3 + 109145*α^2 - 35555*α + 5250) * hα
  · have hv : qval α T.q (prof.S 5) = T.q^2 - α + 1 := by
      have e : prof.S 5 = [[1,0,1],[-1]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    apply hb
    unfold triangleBoundary
    linear_combination (T.q^11 - 13*T.q^10*α/3 + 22*T.q^9*α^2/3 + 5*T.q^9*α - 5*T.q^9 - 20*T.q^8*α^3/3 - 44*T.q^8*α^2/3 + 44*T.q^8*α/3 + 8*T.q^7*α^4/3 + 74*T.q^7*α^3/3 - 92*T.q^7*α^2/3 + 12*T.q^7*α - 6*T.q^7 - 56*T.q^6*α^4/3 + 14*T.q^6*α^3 + 28*T.q^6*α^2/3 - 14*T.q^6*α/3 + 8*T.q^5*α^5/3 + 22*T.q^5*α^4 - 166*T.q^5*α^3/3 + 128*T.q^5*α^2/3 - 18*T.q^5*α + 6*T.q^5 - 20*T.q^4*α^5/3 - 4*T.q^4*α^4/3 + 112*T.q^4*α^3/3 - 44*T.q^4*α^2 + 44*T.q^4*α/3 + 22*T.q^3*α^5/3 - 17*T.q^3*α^4 + 2*T.q^3*α^3 + 68*T.q^3*α^2/3 - 20*T.q^3*α + 5*T.q^3 - 13*T.q^2*α^5/3 + 52*T.q^2*α^4/3 - 26*T.q^2*α^3 + 52*T.q^2*α^2/3 - 13*T.q^2*α/3 + T.q*α^5 - 5*T.q*α^4 + 10*T.q*α^3 - 10*T.q*α^2 + 5*T.q*α - T.q) * h0 + (0) * hα
  · have hv : qval α T.q (prof.S 6) = T.q^2 - 2*T.q*α + 2*T.q + α - 1 := by
      have e : prof.S 6 = [[-1,2,1],[1,-2]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    apply hb
    unfold triangleBoundary
    linear_combination (T.q^11 - 7*T.q^10*α/3 - 2*T.q^10 + 8*T.q^9*α^2/3 + 11*T.q^9*α/3 + T.q^9 - 4*T.q^8*α^3/3 - 6*T.q^8*α^2 + 14*T.q^8*α/3 - 4*T.q^8 + 16*T.q^7*α^3/3 - 8*T.q^7*α^2 + 22*T.q^7*α/3 - 2*T.q^7 - 16*T.q^5*α^4/3 + 40*T.q^5*α^3/3 - 46*T.q^5*α^2/3 + 28*T.q^5*α/3 - 2*T.q^5 + 4*T.q^4*α^5/3 + 10*T.q^4*α^4/3 - 46*T.q^4*α^3/3 + 58*T.q^4*α^2/3 - 38*T.q^4*α/3 + 4*T.q^4 - 8*T.q^3*α^5/3 + 13*T.q^3*α^4/3 + 2*T.q^3*α^3 - 16*T.q^3*α^2/3 + 2*T.q^3*α/3 + T.q^3 + 7*T.q^2*α^5/3 - 22*T.q^2*α^4/3 + 6*T.q^2*α^3 + 8*T.q^2*α^2/3 - 17*T.q^2*α/3 + 2*T.q^2 - T.q*α^5 + 5*T.q*α^4 - 10*T.q*α^3 + 10*T.q*α^2 - 5*T.q*α + T.q) * h0 + (0) * hα
  · have hv : qval α T.q (prof.S 7) = 3*T.q^4 - 4*T.q^3*α - 2*T.q^2*α + 10*T.q^2 - 4*T.q - 3*α + 6 := by
      have e : prof.S 7 = [[6,-4,10,0,3],[-3,0,-2,-4]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    apply hb
    unfold triangleBoundary
    linear_combination (T.q^9/3 - T.q^8*α + 10*T.q^7*α^2/9 + 14*T.q^7*α/9 - 22*T.q^7/9 - 20*T.q^6*α^3/27 - 55*T.q^6*α^2/27 + 95*T.q^6*α/27 + 4*T.q^6/9 - 8*T.q^5*α^4/81 + 308*T.q^5*α^3/81 - 601*T.q^5*α^2/81 + T.q^5*α/9 + 103*T.q^5/27 - 32*T.q^4*α^5/243 + 140*T.q^4*α^4/243 - 352*T.q^4*α^3/243 + 251*T.q^4*α^2/81 + 86*T.q^4*α/81 - 128*T.q^4/27 - 128*T.q^3*α^6/729 + 512*T.q^3*α^5/729 + 680*T.q^3*α^4/729 - 3248*T.q^3*α^3/243 + 1850*T.q^3*α^2/81 - 406*T.q^3*α/81 - 586*T.q^3/81 - 512*T.q^2*α^7/2187 + 1856*T.q^2*α^6/2187 + 13268*T.q^2*α^5/2187 - 2666*T.q^2*α^4/81 + 40723*T.q^2*α^3/729 - 2317*T.q^2*α^2/81 - 1576*T.q^2*α/81 + 20*T.q^2 - 2048*T.q*α^8/6561 + 6656*T.q*α^7/6561 + 54152*T.q*α^6/6561 - 109084*T.q*α^5/2187 + 191015*T.q*α^4/2187 - 19913*T.q*α^3/729 - 527*T.q*α^2/9 + 7021*T.q*α/243 + 3361*T.q/243 - 8192*α^9/19683 + 23552*α^8/19683 + 243104*α^7/19683 - 416180*α^6/6561 + 17701*α^5/243 + 223214*α^4/2187 - 605209*α^3/2187 + 96550*α^2/729 + 63079*α/729 - 16240/243) * h0 + (-32768*T.q^3*α^8/19683 + 16384*T.q^3*α^7/6561 + 363392*T.q^3*α^6/6561 - 46400*T.q^3*α^5/243 - 19870*T.q^3*α^4/729 + 24616*T.q^3*α^3/27 - 985510*T.q^3*α^2/729 + 147536*T.q^3*α/243 + 2650*T.q^3/243 - 16384*T.q^2*α^8/19683 + 112640*T.q^2*α^7/19683 + 102848*T.q^2*α^6/6561 - 483256*T.q^2*α^5/2187 + 455753*T.q^2*α^4/729 - 1041934*T.q^2*α^3/2187 - 486668*T.q^2*α^2/729 + 958345*T.q^2*α/729 - 146684*T.q^2/243 - 51200*T.q*α^7/19683 + 46592*T.q*α^6/6561 + 158728*T.q*α^5/2187 - 272797*T.q*α^4/729 + 1218244*T.q*α^3/2187 - 7267*T.q*α^2/243 - 416668*T.q*α/729 + 85369*T.q/243 - 8192*α^8/6561 + 31744*α^7/6561 + 73184*α^6/2187 - 164828*α^5/729 + 296329*α^4/729 + 36097*α^3/729 - 239737*α^2/243 + 272318*α/243 - 32480/81) * hα

lemma golden_root0 : (((prof.roots.getD 0 0 : ℤ)) : ZMod prof.p) = goldenTriangleRoots 0 := by
  show ((10 : ℤ) : ZMod 89) = goldenTriangleRoots 0
  simp [goldenTriangleRoots]

lemma golden_root1 : (((prof.roots.getD 1 0 : ℤ)) : ZMod prof.p) = goldenTriangleRoots 1 := by
  show ((80 : ℤ) : ZMod 89) = goldenTriangleRoots 1
  simp [goldenTriangleRoots]

lemma golden_unit (c lam : ℤ) (ρ : ZMod 89) (h : c * lam ≡ 1 [ZMOD ((89 : ℕ) : ℤ)]) :
    (C c : ℤ[X]).eval₂ (Int.castRingHom (ZMod prof.p)) ρ * ((lam : ℤ) : ZMod prof.p) = 1 := by
  show (C c : ℤ[X]).eval₂ (Int.castRingHom (ZMod 89)) ρ * ((lam : ℤ) : ZMod 89) = 1
  rw [eval₂_C, eq_intCast, ← Int.cast_mul, ← Int.cast_one (R := ZMod 89),
    ZMod.intCast_eq_intCast_iff]
  exact h

/-- **The golden elimination link** from the march link. -/
theorem goldenElimLink_of_FVanish (H : GoldenFVanish K) :
    FiniteInertialLaurentModel.GoldenElimLink K := by
  intro T α hα hI
  have hx : α ^ prof.P.length + lev α (prof.P.map (Int.cast : ℤ → K)) = 0 := by
    show α ^ 2 + lev α [((-1 : ℤ) : K), ((-1 : ℤ) : K)] = 0
    simp only [lev]
    push_cast
    linear_combination hα
  have hs := golden_boundary T α hα hI
  have hF := H T α hα hI
  have hS := chkS_all
  simp only [Bool.and_eq_true] at hS
  obtain ⟨⟨⟨hS2, hS3⟩, hS4⟩, hS5⟩ := hS
  have hW := wok
  rw [Bool.and_eq_true] at hW
  refine ⟨C (C 65) * prof.det 4, C (C 82) * prof.det 5, T.q,
    prof.natDegree_scaled_det_le 4 2304 _ deg4, prof.natDegree_scaled_det_le 5 2480 _ deg5,
    ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact prof.map_scaled_detS 4 0 (by decide) 2304 deg4 8 eMS 64 40 17 24 12 127 hints4
        (goldenCopF 0) 63 (C 65) (goldenTriangleRoots 0) golden_root0 heavy3 heavy4 dS4_0
        (golden_unit _ _ _ (by decide))
    · exact prof.map_scaled_detS 4 1 (by decide) 2304 deg4 8 eMS 64 40 17 24 12 127 hints4
        (goldenCopF 1) 63 (C 65) (goldenTriangleRoots 1) golden_root1 heavy3 heavy4 dS4_1
        (golden_unit _ _ _ (by decide))
  · intro i
    fin_cases i
    · exact prof.map_scaled_detS 5 0 (by decide) 2480 deg5 8 eMS 64 40 17 24 12 127 hints5
        (goldenCopG 0) 38 (C 82) (goldenTriangleRoots 0) golden_root0 heavy3 heavy5 dS5_0
        (golden_unit _ _ _ (by decide))
    · exact prof.map_scaled_detS 5 1 (by decide) 2480 deg5 8 eMS 64 40 17 24 12 127 hints5
        (goldenCopG 1) 38 (C 82) (goldenTriangleRoots 1) golden_root1 heavy3 heavy5 dS5_1
        (golden_unit _ _ _ (by decide))
  · exact prof.eval₂_scaled_det 4 _ α T.q
      (prof.det_eval_eq_zero α T.q T.h T.w hx 4 (by norm_num) (Or.inl (by decide)) hS2 hS3 hS4
        heavy3 heavy4 hW.1 (hF 2 le_rfl (by norm_num)) (hF 3 (by norm_num) (by norm_num))
        (hF 4 (by norm_num) (by norm_num)) hs)
  · exact prof.eval₂_scaled_det 5 _ α T.q
      (prof.det_eval_eq_zero α T.q T.h T.w hx 5 (by norm_num) (Or.inl (by decide)) hS2 hS3 hS5
        heavy3 heavy5 hW.2 (hF 2 le_rfl (by norm_num)) (hF 3 (by norm_num) (by norm_num))
        (hF 5 (by norm_num) le_rfl) hs)

end Link

end Elim
end Saari.EqualMass
