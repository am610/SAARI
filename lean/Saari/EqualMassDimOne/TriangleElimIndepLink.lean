import Saari.EqualMassDimOne.TriangleElimIndepData
import Saari.EqualMassDimOne.TriangleNoDimOneCondCore

/-!
# Equal-Mass, dimension one: the independent elimination link from its kernel checks

`indepElimLink_of_checks`: `IndepFVanish K → IndepElimLink K`, given the heavy kernel checks
(`prof.heavyI ix j`, `j = 3, 4, 5`) and the packed determinant checks at the 12 roots modulo `389`
(`DetI.dchk`).  Everything is in the variable `u = 9 q`; the two polynomials are the scaled weighted
Sylvester determinants `C (C c) * prof.detI ix j` over `ℤ[α][u]`.
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open RP ElimDet DetI

set_option maxRecDepth 1000000

/-- Parameters of the packed determinant checks (slot `2^480`, entries of at most `272` digits). -/
def dp (j : ℕ) : DP where
  p := 389
  L := 480
  n := 272
  tE := 9
  tw := 76
  tD := 475
  Ld := if j = 4 then 2305 else 2497
  ks := [64,37,23,16,13,11,10,9,9,9,9,9,9,9,9,9]
  eM := fun i => ([5,5,10,33,33,33,2] : List ℕ).getD i 0

theorem wOK_all : (prof.wOK 2 && prof.wOK 3 && prof.wOK 4 && prof.wOK 5) = true := by
  decide +kernel
theorem wok : ((prof.W 4).ok && (prof.W 5).ok) = true := by decide +kernel
theorem deg4 : prof.degChk 4 2304 = true := by decide +kernel
theorem deg5 : prof.degChk 5 2496 = true := by decide +kernel

end IndepData

open RP ElimDet DetI IndepData FiniteInertialLaurentModel

section Link
variable (K : Type*) [Field K] [CharZero K]

/-- **Hypothesis (march link, independent).** The march polynomials `F_2, …, F_5 ∈ ℤ[α][u, h, w]`
(`IndepData.prof.F m`, the shared literals `FDataIndep.F_m`, see `IndepData.prof_F`) vanish at
`(α, u, h, w) = (a, 9 q, h, w)` along every independent-gauge `TriJet`. -/
def IndepFVanish : Prop :=
  ∀ (T : TriJet K) (a : K),
    ((1+a+a^2)^3 - 4*a^2*(1+a)^2)^2 - 7*a^4*(1+a)^4 = 0 → T.I = indepInit a →
    ∀ m, 2 ≤ m → m ≤ 5 → litVal a (9 * T.q) T.h T.w (prof.F m) = 0

variable {K}

omit [CharZero K] in
lemma indep_cRatio_aux (R0 c : K) (hR0 : R0 ≠ 0) (hne : c ≠ 0) :
    (1 + R0 / c) / (R0 / c) = (R0 + c) / R0 := by
  field_simp
  ring

set_option maxHeartbeats 3200000 in
/-- The boundary factors (in `u = 9 q`) do not vanish along an independent-gauge `TriJet`. -/
theorem indep_boundary (T : TriJet K) (a : K)
    (ha : ((1+a+a^2)^3 - 4*a^2*(1+a)^2)^2 - 7*a^4*(1+a)^4 = 0) (hI : T.I = indepInit a) :
    ∀ i < prof.N, qval a (9 * T.q) (prof.S i) ≠ 0 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  have hR0 : (a^3 - (-1-a)^3) ≠ 0 := by
    intro h0
    have h9 : (9 : K) = 0 := by linear_combination (-2730*a^11 - 15015*a^10 - 27983*a^9 - 13311*a^8 + 20302*a^7 + 28070*a^6 + 21460*a^5 + 27491*a^4 - 95*a^3 - 27247*a^2 - 21870*a - 5452) * h0 + (5460*a^2 + 5460*a + 5461) * ha
    norm_num at h9
  have hR1 : (a^3*((-1-a)^3 - 1)) ≠ 0 := by
    intro h0
    have h9 : (9 : K) = 0 := by linear_combination (147*a^11 + 849*a^10 + 1717*a^9 + 1065*a^8 - 1013*a^7 - 1852*a^6 - 1466*a^5 - 1684*a^4 - 329*a^3 + 1577*a^2 + 1563*a + 488) * h0 + (147*a^5 + 408*a^4 + 346*a^3 + 207*a^2 - 54*a + 9) * ha
    norm_num at h9
  have hne : a^2 * (a^3*((-1-a)^3 - 1)) ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha0) hR1
  have hkey : (96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192) * ((a^3 - (-1-a)^3) + a^2 * (a^3*((-1-a)^3 - 1))) = 9 * (a^3 - (-1-a)^3) := by
    linear_combination (-96*a^7 - 240*a^6 - 168*a^5 - 108*a^4 + 54*a^3 + 165*a^2 + 201*a + 183) * ha
  have hden : (a^3 - (-1-a)^3) + a^2 * (a^3*((-1-a)^3 - 1)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hkey
    exact hR0 (by
      have h9 : (9 : K) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hkey.symm).resolve_left h9)
  have hc : (cRatio T.I.X0)⁻¹ = (96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192) / 9 := by
    have h1 : cRatio T.I.X0 = (indepDx a 0 + indepDx a 1) / indepDx a 1 := by
      rw [hI]
      show ((indepDx a 0 + 2 * indepDx a 1) / 3 - (-2 * indepDx a 0 - indepDx a 1) / 3) /
        ((indepDx a 0 + 2 * indepDx a 1) / 3 - (indepDx a 0 - indepDx a 1) / 3) = _
      congr 1 <;> ring
    have e0 : indepDx a 0 = 1 := by
      show ((1 : K)⁻¹) ^ 2 * (a^3 - (-1-a)^3) / (a^3 - (-1-a)^3) = 1
      field_simp
    have e1 : indepDx a 1 = (a^3 - (-1-a)^3) / (a^2 * (a^3*((-1-a)^3 - 1))) := by
      show (a⁻¹) ^ 2 * (a^3 - (-1-a)^3) / (a^3*((-1-a)^3 - 1)) = _
      field_simp
    rw [h1, e0, e1, indep_cRatio_aux _ _ hR0 hne, inv_div, div_eq_div_iff hden (by norm_num)]
    linear_combination -hkey
  have hb := T.hbound
  rw [hc] at hb
  intro i hi
  have hi' : i < 7 := hi
  interval_cases i
  · have hv : qval a (9 * T.q) (prof.S 0) = 9*T.q := by
      have e : prof.S 0 = [[0,1]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    have hf : T.q = 0 := by
      linear_combination (1/9 : K) * h0 + ((0)/9) * ha
    apply hb
    unfold triangleBoundary
    generalize (96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9 = d at hf ⊢
    linear_combination ((T.q-1)*(T.q-d)*(T.q^2-d)*(T.q^2-2*T.q+d)*(T.q^2-2*d*T.q+d)*((T.q^2-d)^2-(4*(1+d)/3)*T.q*(T.q-1)*(T.q-d))) * hf
  · have hv : qval a (9 * T.q) (prof.S 1) = 9*T.q - 9 := by
      have e : prof.S 1 = [[-9,1]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    have hf : (T.q-1) = 0 := by
      linear_combination (1/9 : K) * h0 + ((0)/9) * ha
    apply hb
    unfold triangleBoundary
    generalize (96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9 = d at hf ⊢
    linear_combination (T.q*(T.q-d)*(T.q^2-d)*(T.q^2-2*T.q+d)*(T.q^2-2*d*T.q+d)*((T.q^2-d)^2-(4*(1+d)/3)*T.q*(T.q-1)*(T.q-d))) * hf
  · have hv : qval a (9 * T.q) (prof.S 2) = -96*a^11 - 528*a^10 - 984*a^9 - 468*a^8 + 714*a^7 + 987*a^6 + 750*a^5 + 951*a^4 - 18*a^3 - 951*a^2 - 750*a + 9*T.q - 192 := by
      have e : prof.S 2 = [[-192,1],[-750],[-951],[-18],[951],[750],[987],[714],[-468],[-984],[-528],[-96]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    have hf : (T.q-((96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9)) = 0 := by
      linear_combination (1/9 : K) * h0 + ((0)/9) * ha
    apply hb
    unfold triangleBoundary
    generalize (96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9 = d at hf ⊢
    linear_combination (T.q*(T.q-1)*(T.q^2-d)*(T.q^2-2*T.q+d)*(T.q^2-2*d*T.q+d)*((T.q^2-d)^2-(4*(1+d)/3)*T.q*(T.q-1)*(T.q-d))) * hf
  · have hv : qval a (9 * T.q) (prof.S 3) = -864*a^11 - 4752*a^10 - 8856*a^9 - 4212*a^8 + 6426*a^7 + 8883*a^6 + 6750*a^5 + 8559*a^4 - 162*a^3 - 8559*a^2 - 6750*a + 81*T.q^2 - 1728 := by
      have e : prof.S 3 = [[-1728,0,1],[-6750],[-8559],[-162],[8559],[6750],[8883],[6426],[-4212],[-8856],[-4752],[-864]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    have hf : (T.q^2-((96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9)) = 0 := by
      linear_combination (1/81 : K) * h0 + ((0)/81) * ha
    apply hb
    unfold triangleBoundary
    generalize (96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9 = d at hf ⊢
    linear_combination (T.q*(T.q-1)*(T.q-d)*(T.q^2-2*T.q+d)*(T.q^2-2*d*T.q+d)*((T.q^2-d)^2-(4*(1+d)/3)*T.q*(T.q-1)*(T.q-d))) * hf
  · have hv : qval a (9 * T.q) (prof.S 4) = 864*a^11 + 4752*a^10 + 8856*a^9 + 4212*a^8 - 6426*a^7 - 8883*a^6 - 6750*a^5 - 8559*a^4 + 162*a^3 + 8559*a^2 + 6750*a + 81*T.q^2 - 162*T.q + 1728 := by
      have e : prof.S 4 = [[1728,-18,1],[6750],[8559],[162],[-8559],[-6750],[-8883],[-6426],[4212],[8856],[4752],[864]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    have hf : (T.q^2-2*T.q+((96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9)) = 0 := by
      linear_combination (1/81 : K) * h0 + ((0)/81) * ha
    apply hb
    unfold triangleBoundary
    generalize (96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9 = d at hf ⊢
    linear_combination (T.q*(T.q-1)*(T.q-d)*(T.q^2-d)*(T.q^2-2*d*T.q+d)*((T.q^2-d)^2-(4*(1+d)/3)*T.q*(T.q-1)*(T.q-d))) * hf
  · have hv : qval a (9 * T.q) (prof.S 5) = -1728*a^11*T.q + 864*a^11 - 9504*a^10*T.q + 4752*a^10 - 17712*a^9*T.q + 8856*a^9 - 8424*a^8*T.q + 4212*a^8 + 12852*a^7*T.q - 6426*a^7 + 17766*a^6*T.q - 8883*a^6 + 13500*a^5*T.q - 6750*a^5 + 17118*a^4*T.q - 8559*a^4 - 324*a^3*T.q + 162*a^3 - 17118*a^2*T.q + 8559*a^2 - 13500*a*T.q + 6750*a + 81*T.q^2 - 3456*T.q + 1728 := by
      have e : prof.S 5 = [[1728,-384,1],[6750,-1500],[8559,-1902],[162,-36],[-8559,1902],[-6750,1500],[-8883,1974],[-6426,1428],[4212,-936],[8856,-1968],[4752,-1056],[864,-192]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    have hf : (T.q^2-2*((96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9)*T.q+((96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9)) = 0 := by
      linear_combination (1/81 : K) * h0 + ((0)/81) * ha
    apply hb
    unfold triangleBoundary
    generalize (96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9 = d at hf ⊢
    linear_combination (T.q*(T.q-1)*(T.q-d)*(T.q^2-d)*(T.q^2-2*T.q+d)*((T.q^2-d)^2-(4*(1+d)/3)*T.q*(T.q-1)*(T.q-d))) * hf
  · have hv : qval a (9 * T.q) (prof.S 6) = -93312*a^11*T.q^3 + 192456*a^11*T.q^2 - 239112*a^11*T.q + 109350*a^11 - 513216*a^10*T.q^3 + 1058508*a^10*T.q^2 - 1315116*a^10*T.q + 601425*a^10 - 956448*a^9*T.q^3 + 1977048*a^9*T.q^2 - 2455272*a^9*T.q + 1124118*a^9 - 454896*a^8*T.q^3 + 962280*a^8*T.q^2 - 1189728*a^8*T.q + 551124*a^8 + 694008*a^7*T.q^3 - 1390932*a^7*T.q^2 + 1737936*a^7*T.q - 782946*a^7 + 959364*a^6*T.q^3 - 1981422*a^6*T.q^2 + 2461104*a^6*T.q - 1126305*a^6 + 729000*a^5*T.q^3 - 1583388*a^5*T.q^2 + 1947888*a^5*T.q - 914166*a^5 + 924372*a^4*T.q^3 - 1972674*a^4*T.q^2 + 2434860*a^4*T.q - 1132866*a^4 - 17496*a^3*T.q^3 + 61236*a^3*T.q^2 - 69984*a^3*T.q + 39366*a^3 - 924372*a^2*T.q^3 + 1946430*a^2*T.q^2 - 2408616*a^2*T.q + 1113183*a^2 - 729000*a*T.q^3 + 1513404*a*T.q^2 - 1877904*a*T.q + 861678*a + 6561*T.q^4 - 195372*T.q^3 + 384912*T.q^2 - 469476*T.q + 212139 := by
      have e : prof.S 6 = [[212139,-52164,4752,-268,1],[861678,-208656,18684,-1000],[1113183,-267624,24030,-1268],[39366,-7776,756,-24],[-1132866,270540,-24354,1268],[-914166,216432,-19548,1000],[-1126305,273456,-24462,1316],[-782946,193104,-17172,952],[551124,-132192,11880,-624],[1124118,-272808,24408,-1312],[601425,-146124,13068,-704],[109350,-26568,2376,-128]] := rfl
      rw [e]
      simp only [qval, lev, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    rw [hv]
    intro h0
    have hf : ((T.q^2-((96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9))^2-(4*(1+((96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9))/3)*T.q*(T.q-1)*(T.q-((96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9))) = 0 := by
      linear_combination (1/6561 : K) * h0 + ((995328*a^10*T.q^2 - 995328*a^10*T.q + 746496*a^10 + 4976640*a^9*T.q^2 - 4976640*a^9*T.q + 3732480*a^9 + 7713792*a^8*T.q^2 - 7713792*a^8*T.q + 5785344*a^8 + 995328*a^7*T.q^2 - 995328*a^7*T.q + 746496*a^7 - 7900416*a^6*T.q^2 + 7900416*a^6*T.q - 5925312*a^6 - 6283008*a^5*T.q^2 + 6283008*a^5*T.q - 4712256*a^5 - 4587840*a^4*T.q^2 + 4587840*a^4*T.q - 3440880*a^4 - 7402752*a^3*T.q^2 + 7402752*a^3*T.q - 5552064*a^3 + 4039632*a^2*T.q^2 - 4039632*a^2*T.q + 3029724*a^2 + 7764336*a*T.q^2 - 7764336*a*T.q + 5823252*a + 3698460*T.q^2 - 3698460*T.q + 2773845)/6561) * ha
    apply hb
    unfold triangleBoundary
    generalize (96*a^11 + 528*a^10 + 984*a^9 + 468*a^8 - 714*a^7 - 987*a^6 - 750*a^5 - 951*a^4 + 18*a^3 + 951*a^2 + 750*a + 192)/9 = d at hf ⊢
    linear_combination (T.q*(T.q-1)*(T.q-d)*(T.q^2-d)*(T.q^2-2*T.q+d)*(T.q^2-2*d*T.q+d)) * hf

lemma indep_root (t : Fin 12) :
    (((prof.roots.getD t.1 0 : ℤ)) : ZMod prof.p) = independentTriangleRoots t := by
  have h : ∀ t : Fin 12, (((([50,55,61,69,98,131,257,290,319,327,333,338] : List ℤ).getD t.1 0 : ℤ)) :
      ZMod 389) = independentTriangleRoots t := by
    intro t
    fin_cases t <;> simp [independentTriangleRoots]
  exact h t

lemma indep_unit (c lam : ℤ) (ρ : ZMod 389) (h : c * lam ≡ 1 [ZMOD ((389 : ℕ) : ℤ)]) :
    (C c : ℤ[X]).eval₂ (Int.castRingHom (ZMod prof.p)) ρ * ((lam : ℤ) : ZMod prof.p) = 1 := by
  show (C c : ℤ[X]).eval₂ (Int.castRingHom (ZMod 389)) ρ * ((lam : ℤ) : ZMod 389) = 1
  rw [eval₂_C, eq_intCast, ← Int.cast_mul, ← Int.cast_one (R := ZMod 389),
    ZMod.intCast_eq_intCast_iff]
  exact h

/-- **The independent elimination link** from the march link and the kernel checks. -/
theorem indepElimLink_of_checks (h3 : prof.heavyI ix 3 = true) (h4 : prof.heavyI ix 4 = true)
    (h5 : prof.heavyI ix 5 = true)
    (hd4 : ∀ t : Fin 12, dchk (prof.W 4) (dp 4) (prof.abar 3 t) (prof.abar 4 t) (prof.sbar t)
      ((indepCopF t).map (173 * ·)) = true)
    (hd5 : ∀ t : Fin 12, dchk (prof.W 5) (dp 5) (prof.abar 3 t) (prof.abar 5 t) (prof.sbar t)
      ((indepCopG t).map (382 * ·)) = true)
    (H : IndepFVanish K) : FiniteInertialLaurentModel.IndepElimLink K := by
  intro T a ha hI
  have hx : a ^ prof.P.length + lev a (prof.P.map (Int.cast : ℤ → K)) = 0 := by
    show a ^ 12 + lev a ([1, 6, 13, 10, -5, -14, -13, -14, -5, 10, 13, 6].map (Int.cast : ℤ → K)) = 0
    simp only [lev, List.map_cons, List.map_nil]
    push_cast
    linear_combination ha
  have hs := indep_boundary T a ha hI
  have hF := H T a ha hI
  have hS := wOK_all
  simp only [Bool.and_eq_true] at hS
  obtain ⟨⟨⟨hS2, hS3⟩, hS4⟩, hS5⟩ := hS
  have hW := wok
  rw [Bool.and_eq_true] at hW
  refine ⟨C (C 9) * prof.detI ix 4, C (C 111) * prof.detI ix 5, 9 * T.q,
    prof.natDegree_scaled_detI_le ix 4 2304 _ deg4, prof.natDegree_scaled_detI_le ix 5 2496 _ deg5,
    ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact prof.map_scaled_detI ix 4 0 (by decide) (dp 4) rfl (indepCopF 0) 173 (C 9)
        (independentTriangleRoots 0) (indep_root 0) h3 h4 (hd4 0) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 4 1 (by decide) (dp 4) rfl (indepCopF 1) 173 (C 9)
        (independentTriangleRoots 1) (indep_root 1) h3 h4 (hd4 1) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 4 2 (by decide) (dp 4) rfl (indepCopF 2) 173 (C 9)
        (independentTriangleRoots 2) (indep_root 2) h3 h4 (hd4 2) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 4 3 (by decide) (dp 4) rfl (indepCopF 3) 173 (C 9)
        (independentTriangleRoots 3) (indep_root 3) h3 h4 (hd4 3) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 4 4 (by decide) (dp 4) rfl (indepCopF 4) 173 (C 9)
        (independentTriangleRoots 4) (indep_root 4) h3 h4 (hd4 4) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 4 5 (by decide) (dp 4) rfl (indepCopF 5) 173 (C 9)
        (independentTriangleRoots 5) (indep_root 5) h3 h4 (hd4 5) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 4 6 (by decide) (dp 4) rfl (indepCopF 6) 173 (C 9)
        (independentTriangleRoots 6) (indep_root 6) h3 h4 (hd4 6) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 4 7 (by decide) (dp 4) rfl (indepCopF 7) 173 (C 9)
        (independentTriangleRoots 7) (indep_root 7) h3 h4 (hd4 7) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 4 8 (by decide) (dp 4) rfl (indepCopF 8) 173 (C 9)
        (independentTriangleRoots 8) (indep_root 8) h3 h4 (hd4 8) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 4 9 (by decide) (dp 4) rfl (indepCopF 9) 173 (C 9)
        (independentTriangleRoots 9) (indep_root 9) h3 h4 (hd4 9) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 4 10 (by decide) (dp 4) rfl (indepCopF 10) 173 (C 9)
        (independentTriangleRoots 10) (indep_root 10) h3 h4 (hd4 10) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 4 11 (by decide) (dp 4) rfl (indepCopF 11) 173 (C 9)
        (independentTriangleRoots 11) (indep_root 11) h3 h4 (hd4 11) (indep_unit _ _ _ (by decide))
  · intro i
    fin_cases i
    · exact prof.map_scaled_detI ix 5 0 (by decide) (dp 5) rfl (indepCopG 0) 382 (C 111)
        (independentTriangleRoots 0) (indep_root 0) h3 h5 (hd5 0) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 5 1 (by decide) (dp 5) rfl (indepCopG 1) 382 (C 111)
        (independentTriangleRoots 1) (indep_root 1) h3 h5 (hd5 1) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 5 2 (by decide) (dp 5) rfl (indepCopG 2) 382 (C 111)
        (independentTriangleRoots 2) (indep_root 2) h3 h5 (hd5 2) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 5 3 (by decide) (dp 5) rfl (indepCopG 3) 382 (C 111)
        (independentTriangleRoots 3) (indep_root 3) h3 h5 (hd5 3) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 5 4 (by decide) (dp 5) rfl (indepCopG 4) 382 (C 111)
        (independentTriangleRoots 4) (indep_root 4) h3 h5 (hd5 4) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 5 5 (by decide) (dp 5) rfl (indepCopG 5) 382 (C 111)
        (independentTriangleRoots 5) (indep_root 5) h3 h5 (hd5 5) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 5 6 (by decide) (dp 5) rfl (indepCopG 6) 382 (C 111)
        (independentTriangleRoots 6) (indep_root 6) h3 h5 (hd5 6) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 5 7 (by decide) (dp 5) rfl (indepCopG 7) 382 (C 111)
        (independentTriangleRoots 7) (indep_root 7) h3 h5 (hd5 7) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 5 8 (by decide) (dp 5) rfl (indepCopG 8) 382 (C 111)
        (independentTriangleRoots 8) (indep_root 8) h3 h5 (hd5 8) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 5 9 (by decide) (dp 5) rfl (indepCopG 9) 382 (C 111)
        (independentTriangleRoots 9) (indep_root 9) h3 h5 (hd5 9) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 5 10 (by decide) (dp 5) rfl (indepCopG 10) 382 (C 111)
        (independentTriangleRoots 10) (indep_root 10) h3 h5 (hd5 10) (indep_unit _ _ _ (by decide))
    · exact prof.map_scaled_detI ix 5 11 (by decide) (dp 5) rfl (indepCopG 11) 382 (C 111)
        (independentTriangleRoots 11) (indep_root 11) h3 h5 (hd5 11) (indep_unit _ _ _ (by decide))
  · exact prof.eval₂_scaled_detI ix 4 _ a (9 * T.q)
      (prof.detI_eval_eq_zero ix a (9 * T.q) T.h T.w hx 4 (by norm_num) (Or.inl (by decide)) hS2 hS3
        hS4 h3 h4 hW.1 (hF 2 le_rfl (by norm_num)) (hF 3 (by norm_num) (by norm_num))
        (hF 4 (by norm_num) (by norm_num)) hs)
  · exact prof.eval₂_scaled_detI ix 5 _ a (9 * T.q)
      (prof.detI_eval_eq_zero ix a (9 * T.q) T.h T.w hx 5 (by norm_num) (Or.inl (by decide)) hS2 hS3
        hS5 h3 h5 hW.2 (hF 2 le_rfl (by norm_num)) (hF 3 (by norm_num) (by norm_num))
        (hF 5 (by norm_num) le_rfl) hs)

end Link

end Elim
end Saari.EqualMass
