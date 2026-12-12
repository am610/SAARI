import Saari.EqualMassDimOne.TriangleInitial
import Saari.EqualMassDimOne.TriangleScaling

/-!
# Equal-Mass: Exterior Conic Chart of a Nontrue Triangle (`0 sorry`)

The uniform exterior conic chart of `saari_equal_mass.tex` (`A uniform exterior
conic chart`), in the gauge normalization of `verification/finite_triangle_elimination.py`:

* the three exterior signed lengths `(h*u, h*v, h)` with the third `h ≠ 0`,
* the slope `q = (v-1)/(u-1)` solving the conic `u^2 - 1 = c*(v^2 - 1)` with
  `c = (x_3 - x_1)/(x_3 - x_2)`,
* the exterior plus and minus leading columns `a, b` with
  `(a - x_i)*b = (h*r_i)^2`, `r = (u, v, 1)`,
* the three exterior leading reciprocals `(h*r_i)⁻¹`.

Everything is stated over an arbitrary characteristic-zero field; the
nonvanishing hypotheses identify the admissible chart points.  These are the
relations of `IsNontrueTriangle.exterior_chart` after the `(x, z)` gauge
normalization of `Saari.EqualMassDimOne.TriangleScaling`.
-/

namespace Saari.EqualMass

namespace FiniteInertialLaurentModel

variable {κ : Type*} [Field κ] [CharZero κ]

/-! ## The slope parametrization of the conic -/

/-- The first signed exterior length ratio `u = l_1 / l_3` in the slope chart. -/
def uPar (c q : κ) : κ := (2*c*q - c*q^2 - 1)/(1 - c*q^2)

/-- The second signed exterior length ratio `v = l_2 / l_3` in the slope chart. -/
def vPar (c q : κ) : κ := (1 + c*q^2 - 2*q)/(1 - c*q^2)

omit [CharZero κ] in
lemma uPar_sub_one (c q : κ) (hd : 1 - c*q^2 ≠ 0) :
    uPar c q - 1 = 2*(c*q - 1)/(1 - c*q^2) := by
  unfold uPar
  field_simp [hd]; ring

omit [CharZero κ] in
lemma uPar_add_one (c q : κ) (hd : 1 - c*q^2 ≠ 0) :
    uPar c q + 1 = 2*c*q*(1 - q)/(1 - c*q^2) := by
  unfold uPar
  field_simp [hd]; ring

omit [CharZero κ] in
lemma vPar_sub_one (c q : κ) (hd : 1 - c*q^2 ≠ 0) :
    vPar c q - 1 = 2*q*(c*q - 1)/(1 - c*q^2) := by
  unfold vPar
  field_simp [hd]; ring

omit [CharZero κ] in
lemma vPar_add_one (c q : κ) (hd : 1 - c*q^2 ≠ 0) :
    vPar c q + 1 = 2*(1 - q)/(1 - c*q^2) := by
  unfold vPar
  field_simp [hd]; ring

/-- The slope is recovered from the two ratios away from `u = 1`. -/
lemma slope_of_chart (c q : κ) (hd : 1 - c*q^2 ≠ 0) (h1 : c*q - 1 ≠ 0) :
    (vPar c q - 1)/(uPar c q - 1) = q := by
  have h2 : (2:κ)*(c*q - 1) ≠ 0 := mul_ne_zero (by norm_num) h1
  have h1' : q*c - 1 ≠ 0 := by rwa [mul_comm]
  have hd' : (1:κ) - q^2*c ≠ 0 := by
    rw [show q^2*c = c*q^2 by ring]; exact hd
  rw [uPar_sub_one c q hd, vPar_sub_one c q hd]
  field_simp [hd, h1']

/-- Away from the degenerate slope denominator the first ratio is not one. -/
lemma uPar_ne_one (c q : κ) (h1 : c*q - 1 ≠ 0) : uPar c q ≠ 1 := by
  intro h
  apply h1
  by_cases hd : 1 - c*q^2 = 0
  · unfold uPar at h
    rw [hd, div_zero] at h
    exact absurd h.symm one_ne_zero
  · have h0 : (uPar c q - 1)*(1 - c*q^2) = 2*(c*q - 1) := by
      rw [uPar_sub_one c q hd]
      field_simp [hd]
    rw [h, sub_self, zero_mul] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left two_ne_zero

omit [CharZero κ] in
/-- The slope chart solves the conic. -/
lemma conic_of_chart (c q : κ) (hd : 1 - c*q^2 ≠ 0) :
    uPar c q^2 - 1 = c*(vPar c q^2 - 1) := by
  unfold uPar vPar
  field_simp [hd]
  ring

/-! ## The chart columns -/

/-- The conic ratio of the three interior columns: `c = (x_3 - x_1)/(x_3 - x_2)`. -/
def cRatio (X : Fin 3 → κ) : κ := (X 2 - X 0)/(X 2 - X 1)

/-- The three exterior signed length ratios in the slope chart, in the cyclic
edge order `(u, v, 1)` of the three interior bodies. -/
def extRatio (c q : κ) : Fin 3 → κ := ![uPar c q, vPar c q, 1]

/-- The exterior minus leading column `b` in the chart:
`b = h^2*(u^2 - 1)/(x_3 - x_1)`. -/
def bChart (X : Fin 3 → κ) (q h : κ) : κ :=
  h^2*(uPar (cRatio X) q^2 - 1)/(X 2 - X 0)

/-- The exterior plus leading column `a` in the chart: `a = x_3 + h^2/b`. -/
def aChart (X : Fin 3 → κ) (q h : κ) : κ := X 2 + h^2/bChart X q h

/-- The three exterior leading reciprocals in the chart: `(h*r_i)⁻¹`. -/
def extLead (X : Fin 3 → κ) (q h : κ) (i : Fin 3) : κ :=
  (h*extRatio (cRatio X) q i)⁻¹

omit [CharZero κ] in
lemma bChart_eq (X : Fin 3 → κ) (q h : κ) (h30 : X 2 - X 0 ≠ 0) :
    (X 2 - X 0)*bChart X q h = h^2*(uPar (cRatio X) q^2 - 1) := by
  unfold bChart
  field_simp [h30]

omit [CharZero κ] in
lemma bChart_ne_zero_iff (X : Fin 3 → κ) (q h : κ) (h30 : X 2 - X 0 ≠ 0) (hh : h ≠ 0) :
    bChart X q h ≠ 0 ↔ uPar (cRatio X) q^2 - 1 ≠ 0 := by
  constructor
  · intro hb hz
    apply hb
    unfold bChart
    rw [hz, mul_zero, zero_div]
  · intro hz
    unfold bChart
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hh) hz) h30

/-- The three conic relations of the chart: the exterior squared length of the
edge to body `i` is the product of the two column differences. -/
lemma conic_edge (X : Fin 3 → κ) (q h : κ)
    (hb : bChart X q h ≠ 0) (h30 : X 2 - X 0 ≠ 0) (h31 : X 2 - X 1 ≠ 0)
    (hd : 1 - cRatio X*q^2 ≠ 0) (i : Fin 3) :
    (aChart X q h - X i)*bChart X q h = (h*extRatio (cRatio X) q i)^2 := by
  have hc : cRatio X ≠ 0 := div_ne_zero h30 h31
  have hu2 : uPar (cRatio X) q^2 - 1 = cRatio X*(vPar (cRatio X) q^2 - 1) :=
    conic_of_chart _ q hd
  have e : cRatio X*((X 2 - X 1)/(X 2 - X 0)) = 1 := by
    unfold cRatio
    field_simp [h30, h31]
  have hdm : h^2/bChart X q h*bChart X q h = h^2 := div_mul_cancel₀ _ hb
  have hb2 := bChart_eq X q h h30
  have step : (X 2 - X 1)*bChart X q h =
      ((X 2 - X 1)/(X 2 - X 0))*h^2*(uPar (cRatio X) q^2 - 1) := by
    unfold bChart
    by_cases hz : X 2 - X 0 = 0
    · exact absurd hz h30
    · field_simp [hz]
  fin_cases i
  · show (aChart X q h - X 0)*bChart X q h = (h*uPar (cRatio X) q)^2
    have h1 : aChart X q h - X 0 = (X 2 - X 0) + h^2/bChart X q h := by
      unfold aChart; ring
    rw [h1, right_distrib, hb2, hdm]
    ring
  · show (aChart X q h - X 1)*bChart X q h = (h*vPar (cRatio X) q)^2
    have h1 : aChart X q h - X 1 = (X 2 - X 1) + h^2/bChart X q h := by
      unfold aChart; ring
    rw [h1, right_distrib, step, hdm, hu2]
    rw [show ((X 2 - X 1)/(X 2 - X 0))*h^2*(cRatio X*(vPar (cRatio X) q^2 - 1))
        = h^2*(vPar (cRatio X) q^2 - 1)*(cRatio X*((X 2 - X 1)/(X 2 - X 0))) by ring]
    rw [e, mul_one]
    ring
  · show (aChart X q h - X 2)*bChart X q h = (h*(1:κ))^2
    have h1 : aChart X q h - X 2 = h^2/bChart X q h := by
      unfold aChart; ring
    rw [h1, hdm]
    ring


end FiniteInertialLaurentModel
end Saari.EqualMass
