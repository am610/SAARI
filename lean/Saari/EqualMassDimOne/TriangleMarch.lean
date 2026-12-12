import Saari.EqualMassDimOne.TriangleChart2

/-!
# Equal-Mass: Interior Initial Data of the Nontrue-Triangle March (`0 sorry`)

The interior initial data of the elimination march
(`finite_triangle_elimination.py`): the three leading
interior reciprocals `z = (z1, z2, z3)` on the cyclic edges `(0,1), (1,2), (2,0)`
and the two centered leading columns `X0, Y0` (the minus column shifted down by
two), together with

* the per-edge identity `z_e^2 * dx_e * dy_e = 1` (`r^2 ZL = 1` after the gauge),
* the two profile constructors `goldenInit` (`z = (-1-α, α, 1)`, proportional
  minus column) and `indepInit` (`z = (1, A, -1-A)`, independent columns),
* the order-zero interior force (`k`-matrix) driving the order-one columns.

Everything is stated over an arbitrary characteristic-zero field.
-/

namespace Saari.EqualMass

namespace FiniteInertialLaurentModel

variable {κ : Type*} [Field κ] [CharZero κ]

/-! ## Centered columns from cyclic differences -/

/-- The centered column whose cyclic differences on the edges `(0,1), (1,2)`
are `d0, d1` (the third difference is `-d0-d1`). -/
def centeredCol (d0 d1 : κ) : Fin 3 → κ :=
  ![(-2*d0 - d1)/3, (d0 - d1)/3, (d0 + 2*d1)/3]

lemma centeredCol_sum (d0 d1 : κ) :
    centeredCol d0 d1 0 + centeredCol d0 d1 1 + centeredCol d0 d1 2 = 0 := by
  show (-2*d0 - d1)/3 + (d0 - d1)/3 + (d0 + 2*d1)/3 = 0
  field_simp
  ring

lemma centeredCol_diff01 (d0 d1 : κ) :
    centeredCol d0 d1 1 - centeredCol d0 d1 0 = d0 := by
  show (d0 - d1)/3 - (-2*d0 - d1)/3 = d0
  field_simp
  ring

lemma centeredCol_diff12 (d0 d1 : κ) :
    centeredCol d0 d1 2 - centeredCol d0 d1 1 = d1 := by
  show (d0 + 2*d1)/3 - (d0 - d1)/3 = d1
  field_simp
  ring

lemma centeredCol_diff20 (d0 d1 : κ) :
    centeredCol d0 d1 0 - centeredCol d0 d1 2 = -d0 - d1 := by
  show (-2*d0 - d1)/3 - (d0 + 2*d1)/3 = -d0 - d1
  field_simp
  ring

/-! ## The interior initial data -/

/-- Interior initial data of a nontrue triangle: the three leading interior
reciprocals on the cyclic edges `(0,1), (1,2), (2,0)`, and the two centered
leading columns in the gauge of the elimination script (`X0` at order zero,
`Y0` at shifted order zero, i.e. minus order two). -/
structure TriInit (κ : Type*) [Field κ] where
  z1 : κ
  z2 : κ
  z3 : κ
  X0 : Fin 3 → κ
  Y0 : Fin 3 → κ

/-- The leading reciprocals indexed by the cyclic edge. -/
def TriInit.zOf (I : TriInit κ) : Fin 3 → κ := ![I.z1, I.z2, I.z3]

/-- The order-zero interior force on body `i`: the `k`-matrix with entries
`k_{01} = z1^3`, `k_{12} = z2^3`, `k_{02} = z3^3` applied to the column `V`. -/
def TriInit.kForce (I : TriInit κ) (V : Fin 3 → κ) (i : Fin 3) : κ :=
  match i with
  | 0 => I.z1^3 * (V 1 - V 0) + I.z3^3 * (V 2 - V 0)
  | 1 => I.z1^3 * (V 0 - V 1) + I.z2^3 * (V 2 - V 1)
  | _ => I.z3^3 * (V 0 - V 2) + I.z2^3 * (V 1 - V 2)

/-- The first conic parameter difference `d31 = X0 2 - X0 0`. -/
def TriInit.d31 (I : TriInit κ) : κ := I.X0 2 - I.X0 0

/-- The interior cross term `Σ X0 i * Y0 i` of the angular parameter. -/
def TriInit.BPair (I : TriInit κ) : κ := ∑ i, I.X0 i * I.Y0 i

/-- The three cyclic edge differences of the plus column. -/
def TriInit.dX (I : TriInit κ) : Fin 3 → κ :=
  ![I.X0 1 - I.X0 0, I.X0 2 - I.X0 1, I.X0 0 - I.X0 2]

/-- The three cyclic edge differences of the (shifted) minus column. -/
def TriInit.dY (I : TriInit κ) : Fin 3 → κ :=
  ![I.Y0 1 - I.Y0 0, I.Y0 2 - I.Y0 1, I.Y0 0 - I.Y0 2]

/-- The per-edge squared-length leading coefficient `dx_e * dy_e`; in the
gauge this is `1/z_e^2` (`r^2 ZL = 1`). -/
def TriInit.S0 (I : TriInit κ) (e : Fin 3) : κ := I.dX e * I.dY e

/-! ## The golden-ratio profile -/

/-- The golden-ratio profile initial data: `z = (-1-α, α, 1)` with
`α^2 - α - 1 = 0` and the proportional minus column
`dy = (1+α)^{-2} * dx`.  Here `(1+α)^{-2} = 5 - 3α`, `dx = (1, α, -1-α)`,
and `dy = (5-3α, 2α-3, α-2)`. -/
def goldenInit (α : κ) : TriInit κ where
  z1 := -1 - α
  z2 := α
  z3 := 1
  X0 := centeredCol 1 α
  Y0 := centeredCol (5 - 3*α) (2*α - 3)

omit [CharZero κ] in
lemma goldenInit_z_sum (α : κ) :
    (goldenInit α).z1 + (goldenInit α).z2 + (goldenInit α).z3 = 0 := by
  show (-1-α) + α + 1 = 0
  ring

omit [CharZero κ] in
lemma goldenInit_zOf_0 (α : κ) : (goldenInit α).zOf 0 = -1-α := rfl
omit [CharZero κ] in
lemma goldenInit_zOf_1 (α : κ) : (goldenInit α).zOf 1 = α := rfl
omit [CharZero κ] in
lemma goldenInit_zOf_2 (α : κ) : (goldenInit α).zOf 2 = 1 := rfl

lemma goldenInit_dX_0 (α : κ) : (goldenInit α).dX 0 = 1 := centeredCol_diff01 1 α
lemma goldenInit_dX_1 (α : κ) : (goldenInit α).dX 1 = α := centeredCol_diff12 1 α
lemma goldenInit_dX_2 (α : κ) : (goldenInit α).dX 2 = -1-α := centeredCol_diff20 1 α

lemma goldenInit_dY_0 (α : κ) : (goldenInit α).dY 0 = 5-3*α :=
  centeredCol_diff01 (5-3*α) (2*α-3)
lemma goldenInit_dY_1 (α : κ) : (goldenInit α).dY 1 = 2*α-3 :=
  centeredCol_diff12 (5-3*α) (2*α-3)
lemma goldenInit_dY_2 (α : κ) : (goldenInit α).dY 2 = α-2 := by
  show centeredCol (5-3*α) (2*α-3) 0 - centeredCol (5-3*α) (2*α-3) 2 = α-2
  have h := centeredCol_diff20 (5-3*α) (2*α-3)
  linear_combination h

lemma goldenInit_X0_diff21 (α : κ) :
    (goldenInit α).X0 2 - (goldenInit α).X0 1 = α :=
  centeredCol_diff12 1 α

lemma goldenInit_X0_diff20 (α : κ) :
    (goldenInit α).X0 2 - (goldenInit α).X0 0 = 1 + α := by
  show centeredCol 1 α 2 - centeredCol 1 α 0 = 1 + α
  have h := centeredCol_diff20 1 α
  linear_combination -h

lemma golden_alpha_ne_zero (α : κ) (hP : α^2 - α - 1 = 0) : α ≠ 0 := by
  intro h; simp [h] at hP

lemma golden_alpha_ne_neg_one (α : κ) (hP : α^2 - α - 1 = 0) : α ≠ -1 := by
  intro h; simp [h] at hP

/-- In the golden profile the minus column is proportional to the plus column
with factor `(1+α)^{-2} = 5 - 3α`. -/
lemma goldenInit_dy_prop (α : κ) (hP : α^2 - α - 1 = 0) (e : Fin 3) :
    (goldenInit α).dY e = (5-3*α) * (goldenInit α).dX e := by
  have h0 : (goldenInit α).dY 0 = (5-3*α) * (goldenInit α).dX 0 := by
    rw [goldenInit_dY_0, goldenInit_dX_0]; ring
  have h1 : (goldenInit α).dY 1 = (5-3*α) * (goldenInit α).dX 1 := by
    rw [goldenInit_dY_1, goldenInit_dX_1]; linear_combination 3*hP
  have h2 : (goldenInit α).dY 2 = (5-3*α) * (goldenInit α).dX 2 := by
    rw [goldenInit_dY_2, goldenInit_dX_2]; linear_combination (-3)*hP
  fin_cases e
  · exact h0
  · exact h1
  · exact h2

omit [CharZero κ] in
lemma golden_sq (α : κ) (hP : α^2 - α - 1 = 0) : (1+α)^2 * (5-3*α) = 1 := by
  linear_combination (-3*α-4)*hP

/-- The golden initial datum satisfies the per-edge identity `z^2 * S0 = 1`. -/
lemma goldenInit_zS0 (α : κ) (hP : α^2 - α - 1 = 0) (e : Fin 3) :
    (goldenInit α).zOf e ^ 2 * (goldenInit α).S0 e = 1 := by
  have h0 : (goldenInit α).zOf 0 ^ 2 * (goldenInit α).S0 0 = 1 := by
    have hd : (goldenInit α).dY 0 = (5-3*α) * (goldenInit α).dX 0 :=
      goldenInit_dy_prop α hP 0
    have hx : (goldenInit α).dX 0 = 1 := goldenInit_dX_0 α
    have hz : (goldenInit α).zOf 0 = -1-α := goldenInit_zOf_0 α
    have hs : (goldenInit α).S0 0 = (goldenInit α).dX 0 * (goldenInit α).dY 0 := rfl
    rw [hs, hd, hx, hz]
    linear_combination golden_sq α hP
  have h1 : (goldenInit α).zOf 1 ^ 2 * (goldenInit α).S0 1 = 1 := by
    have hd : (goldenInit α).dY 1 = (5-3*α) * (goldenInit α).dX 1 :=
      goldenInit_dy_prop α hP 1
    have hx : (goldenInit α).dX 1 = α := goldenInit_dX_1 α
    have hz : (goldenInit α).zOf 1 = α := goldenInit_zOf_1 α
    have hs : (goldenInit α).S0 1 = (goldenInit α).dX 1 * (goldenInit α).dY 1 := rfl
    rw [hs, hd, hx, hz]
    linear_combination (-3*α^3+2*α^2-α+1)*hP
  have h2 : (goldenInit α).zOf 2 ^ 2 * (goldenInit α).S0 2 = 1 := by
    have hd : (goldenInit α).dY 2 = (5-3*α) * (goldenInit α).dX 2 :=
      goldenInit_dy_prop α hP 2
    have hx : (goldenInit α).dX 2 = -1-α := goldenInit_dX_2 α
    have hz : (goldenInit α).zOf 2 = 1 := goldenInit_zOf_2 α
    have hs : (goldenInit α).S0 2 = (goldenInit α).dX 2 * (goldenInit α).dY 2 := rfl
    rw [hs, hd, hx, hz]
    linear_combination golden_sq α hP
  fin_cases e
  · exact h0
  · exact h1
  · exact h2

/-- In the golden profile the conic ratio of the plus column is the root
itself. -/
lemma goldenInit_cRatio (α : κ) (hP : α^2 - α - 1 = 0) :
    cRatio (goldenInit α).X0 = α := by
  have hα : α ≠ 0 := golden_alpha_ne_zero α hP
  unfold cRatio
  rw [goldenInit_X0_diff21 α, goldenInit_X0_diff20 α]
  exact (div_eq_iff hα).mpr (by linear_combination (-1)*hP)

lemma goldenInit_dY_ne_zero (α : κ) (hP : α^2 - α - 1 = 0) (e : Fin 3) :
    (goldenInit α).dY e ≠ 0 := by
  have h0 : (goldenInit α).dY 0 ≠ 0 := by
    intro h
    rw [goldenInit_dY_0] at h
    have h3 : (3:κ) = 0 := by linear_combination 27*hP + (6+9*α)*h
    exact absurd h3 (by norm_num)
  have h1 : (goldenInit α).dY 1 ≠ 0 := by
    intro h
    rw [goldenInit_dY_1] at h
    have h2 : (2:κ) = 0 := by linear_combination (4*α+2)*h - 8*hP
    exact absurd h2 (by norm_num)
  have h2 : (goldenInit α).dY 2 ≠ 0 := by
    intro h
    rw [goldenInit_dY_2] at h
    have h1' : (1:κ) = 0 := by linear_combination hP - (α+1)*h
    exact absurd h1' one_ne_zero
  fin_cases e
  · exact h0
  · exact h1
  · exact h2

/-- The golden initial datum is nondegenerate: the root, all column
differences, both conic denominator differences, and all `S0` are nonzero. -/
lemma goldenInit_ne_zero (α : κ) (hP : α^2 - α - 1 = 0) (e : Fin 3) :
    (goldenInit α).zOf e ≠ 0 ∧ (goldenInit α).dX e ≠ 0 ∧ (goldenInit α).dY e ≠ 0 ∧
      (goldenInit α).S0 e ≠ 0 ∧
      (goldenInit α).X0 2 - (goldenInit α).X0 1 ≠ 0 ∧
      (goldenInit α).X0 2 - (goldenInit α).X0 0 ≠ 0 := by
  have hα : α ≠ 0 := golden_alpha_ne_zero α hP
  have hαm : α ≠ -1 := golden_alpha_ne_neg_one α hP
  have hz0 : (goldenInit α).zOf 0 ≠ 0 := by
    intro h; rw [goldenInit_zOf_0] at h; exact hαm (by linear_combination -h)
  have hz1 : (goldenInit α).zOf 1 ≠ 0 := by
    intro h; rw [goldenInit_zOf_1] at h; exact hα h
  have hz2 : (goldenInit α).zOf 2 ≠ 0 := by
    intro h; rw [goldenInit_zOf_2] at h; exact one_ne_zero h
  have hd0 : (goldenInit α).dX 0 ≠ 0 := by
    intro h; rw [goldenInit_dX_0] at h; exact one_ne_zero h
  have hd1 : (goldenInit α).dX 1 ≠ 0 := by
    intro h; rw [goldenInit_dX_1] at h; exact hα h
  have hd2 : (goldenInit α).dX 2 ≠ 0 := by
    intro h; rw [goldenInit_dX_2] at h; exact hαm (by linear_combination -h)
  refine ⟨?_, ?_, goldenInit_dY_ne_zero α hP e, ?_, ?_, ?_⟩
  · fin_cases e
    · exact hz0
    · exact hz1
    · exact hz2
  · fin_cases e
    · exact hd0
    · exact hd1
    · exact hd2
  · intro h
    have hz := goldenInit_zS0 α hP e
    rw [h, mul_zero] at hz
    exact one_ne_zero hz.symm
  · rw [goldenInit_X0_diff21 α]; exact hα
  · rw [goldenInit_X0_diff20 α]; intro h; exact hαm (by linear_combination h)

/-! ## The independent-column profile -/

/-- The leading reciprocals of the independent profile `z = (1, A, -1-A)`. -/
def indepZ (a : κ) : Fin 3 → κ := ![1, a, -1-a]

/-- The raw minus-column differences `k_i (k_j - k_k)` of the independent
profile, where `k_i = z_i^3` on the cyclic edges. -/
def indepRawDy (a : κ) : Fin 3 → κ :=
  ![a^3 - (-1-a)^3, a^3*((-1-a)^3 - 1), (-1-a)^3*(1 - a^3)]

/-- The plus-column differences `dx_i = z_i^{-2} * rawDy_0 / rawDy_i` (the
script's `rawDx_i / sc`). -/
def indepDx (a : κ) (i : Fin 3) : κ :=
  ((indepZ a i)⁻¹)^2 * indepRawDy a 0 / indepRawDy a i

/-- The minus-column differences `dy_i = rawDy_i / rawDy_0` (the script's
`rawDy_i * sc`). -/
def indepDy (a : κ) (i : Fin 3) : κ :=
  indepRawDy a i / indepRawDy a 0

/-- The independent-column profile initial data.  The centered columns are
built from the first two cyclic differences; the model bridge derives the
third-difference consistency from its own `r^2 ZL = 1` relations. -/
def indepInit (a : κ) : TriInit κ where
  z1 := 1
  z2 := a
  z3 := -1 - a
  X0 := centeredCol (indepDx a 0) (indepDx a 1)
  Y0 := centeredCol (indepDy a 0) (indepDy a 1)

omit [CharZero κ] in
lemma indepInit_z_sum (a : κ) :
    (indepInit a).z1 + (indepInit a).z2 + (indepInit a).z3 = 0 := by
  show (1:κ) + a + (-1-a) = 0
  ring

omit [CharZero κ] in
lemma indepInit_zOf (a : κ) (i : Fin 3) : (indepInit a).zOf i = indepZ a i := rfl

lemma indepInit_dX (a : κ) (e : Fin 3) :
    (indepInit a).dX e =
      ![indepDx a 0, indepDx a 1, -(indepDx a 0) - indepDx a 1] e := by
  fin_cases e
  · exact centeredCol_diff01 (indepDx a 0) (indepDx a 1)
  · exact centeredCol_diff12 (indepDx a 0) (indepDx a 1)
  · exact centeredCol_diff20 (indepDx a 0) (indepDx a 1)

lemma indepInit_dY (a : κ) (e : Fin 3) :
    (indepInit a).dY e =
      ![indepDy a 0, indepDy a 1, -(indepDy a 0) - indepDy a 1] e := by
  fin_cases e
  · exact centeredCol_diff01 (indepDy a 0) (indepDy a 1)
  · exact centeredCol_diff12 (indepDy a 0) (indepDy a 1)
  · exact centeredCol_diff20 (indepDy a 0) (indepDy a 1)

/-- The first cyclic plus difference of the independent profile is one. -/
lemma indepInit_dX_0 (a : κ) (h0 : indepRawDy a 0 ≠ 0) : (indepInit a).dX 0 = 1 := by
  have h1 : (indepInit a).dX 0 = ((indepZ a 0)⁻¹)^2 * indepRawDy a 0 / indepRawDy a 0 :=
    centeredCol_diff01 (indepDx a 0) (indepDx a 1)
  have hz : (indepZ a 0)⁻¹ = (1:κ) := by
    show ((1:κ))⁻¹ = 1
    rw [inv_one]
  rw [h1, hz, one_pow, one_mul, div_self h0]

/-- On the zeroth cyclic edge the independent datum satisfies `z^2 * S0 = 1`
directly from the definitions. -/
lemma indepInit_zS0_0 (a : κ) (h0 : indepRawDy a 0 ≠ 0) :
    (indepInit a).zOf 0 ^ 2 * (indepInit a).S0 0 = 1 := by
  have hx : (indepInit a).dX 0 = ((indepZ a 0)⁻¹)^2 * indepRawDy a 0 / indepRawDy a 0 :=
    centeredCol_diff01 (indepDx a 0) (indepDx a 1)
  have hy : (indepInit a).dY 0 = indepRawDy a 0 / indepRawDy a 0 :=
    centeredCol_diff01 (indepDy a 0) (indepDy a 1)
  have hz : (indepInit a).zOf 0 = (1:κ) := rfl
  have hS : (indepInit a).S0 0 = (indepInit a).dX 0 * (indepInit a).dY 0 := rfl
  have hzz : (indepZ a 0) = (1:κ) := rfl
  rw [hS, hx, hy, hz, hzz]
  field_simp [h0]

/-- On the first cyclic edge the independent datum satisfies `z^2 * S0 = 1`
directly from the definitions. -/
lemma indepInit_zS0_1 (a : κ) (h0 : indepRawDy a 0 ≠ 0) (h1 : indepRawDy a 1 ≠ 0)
    (ha : a ≠ 0) : (indepInit a).zOf 1 ^ 2 * (indepInit a).S0 1 = 1 := by
  have hx : (indepInit a).dX 1 = ((indepZ a 1)⁻¹)^2 * indepRawDy a 0 / indepRawDy a 1 :=
    centeredCol_diff12 (indepDx a 0) (indepDx a 1)
  have hy : (indepInit a).dY 1 = indepRawDy a 1 / indepRawDy a 0 :=
    centeredCol_diff12 (indepDy a 0) (indepDy a 1)
  have hz : (indepInit a).zOf 1 = a := rfl
  have hzz : (indepZ a 1)⁻¹ = (a:κ)⁻¹ := rfl
  have hS : (indepInit a).S0 1 = (indepInit a).dX 1 * (indepInit a).dY 1 := rfl
  rw [hS, hx, hy, hz, hzz]
  field_simp [h0, h1, ha]

/-! ## The march jets and forces -/

/-- The head body of the cyclic edge `(0,1), (1,2), (2,0)`. -/
def edgeHi (e : Fin 3) : Fin 3 := ![1, 2, 0] e

/-- The tail body of the cyclic edge `(0,1), (1,2), (2,0)`. -/
def edgeLo (e : Fin 3) : Fin 3 := ![0, 1, 2] e

/-- The cyclic edge of an unordered pair of distinct bodies. -/
def pairEdge (i j : Fin 3) : Fin 3 :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else 2

/-- The interior squared-distance jet of the march: the convolution of the
two column differences over the cyclic edge `e`. -/
def SInt (X Y : Fin 3 → ℕ → κ) (e : Fin 3) : ℕ → κ :=
  cauchySeq (fun r => X (edgeHi e) r - X (edgeLo e) r)
    (fun r => Y (edgeHi e) r - Y (edgeLo e) r)

/-- The exterior plus-difference of body `i` at order `r`. -/
def dWp (X : Fin 3 → ℕ → κ) (Wp : ℕ → κ) (i : Fin 3) (r : ℕ) : κ :=
  Wp r - X i r

/-- The exterior minus-difference of body `i` at order `r`: the exterior
minus column against the interior minus column at the same natural order
(the interior column is shifted up by two). -/
def dWm (Y : Fin 3 → ℕ → κ) (Wm : ℕ → κ) (i : Fin 3) (r : ℕ) : κ :=
  Wm r - (if 2 ≤ r then Y i (r-2) else 0)

/-- The exterior squared-distance jet of the march at body `i`. -/
def SExt (X Y : Fin 3 → ℕ → κ) (Wp Wm : ℕ → κ) (i : Fin 3) : ℕ → κ :=
  cauchySeq (dWp X Wp i) (dWm Y Wm i)

/-- The interior reciprocal jet of the march on the cyclic edge `e`:
`triangleReciprocalJet` from the leading signed value and the
squared-distance jet. -/
def rIntJet (I : TriInit κ) (X Y : Fin 3 → ℕ → κ) (e : Fin 3) : ℕ → κ :=
  triangleReciprocalJet (I.zOf e) (SInt X Y e)

/-- The exterior reciprocal jet of the march at body `i`, in the natural
order (leading value at index zero). -/
def rExtJet (I : TriInit κ) (q h : κ) (X Y : Fin 3 → ℕ → κ) (Wp Wm : ℕ → κ)
    (i : Fin 3) : ℕ → κ :=
  triangleReciprocalJet (extLead I.X0 q h i) (SExt X Y Wp Wm i)

/-- The common (order-`-1`-shifted) reciprocal sequence of an exterior edge:
zero at index zero, then the natural jet. -/
def comExt (rExt : Fin 3 → ℕ → κ) (i : Fin 3) : ℕ → κ :=
  fun n => match n with
    | 0 => 0
    | (n+1) => rExt i n

/-- The cube of a reciprocal sequence (a three-fold convolution, matching
`triangleForceCoeff`'s `cauchySeq (cauchySeq R R) R`). -/
def rCubed (r : ℕ → κ) : ℕ → κ :=
  cauchySeq (cauchySeq r r) r

/-- The one-step shift of a sequence: zero at index zero. -/
def shiftSeq (s : ℕ → κ) : ℕ → κ :=
  fun n => match n with
    | 0 => 0
    | (n+1) => s n

omit [CharZero κ] in
lemma shiftSeq_zero (s : ℕ → κ) : shiftSeq s 0 = 0 := rfl
omit [CharZero κ] in
lemma shiftSeq_succ (s : ℕ → κ) (n : ℕ) : shiftSeq s (n+1) = s n := rfl

omit [CharZero κ] in
lemma comExt_eq_shiftSeq (rExt : Fin 3 → ℕ → κ) (i : Fin 3) :
    comExt rExt i = shiftSeq (rExt i) := rfl

omit [CharZero κ] in
/-- Shifting the second factor of a Cauchy sum shifts the index. -/
lemma cauchySeq_shift_right (a b : ℕ → κ) (d : ℕ) :
    cauchySeq a (shiftSeq b) (d+1) = cauchySeq a b d := by
  have h1 : ∀ m : ℕ, m ≤ d → shiftSeq b (d+1-m) = b (d-m) := fun m hm => by
    have h : d+1-m = (d-m)+1 := by omega
    rw [h, shiftSeq_succ]
  calc cauchySeq a (shiftSeq b) (d+1)
      = ∑ m ∈ Finset.range (d+2), a m * shiftSeq b (d+1-m) := by
        simp [cauchySeq, finSum_eq_sum_range]
    _ = ∑ m ∈ Finset.range (d+1), a m * shiftSeq b (d+1-m) + a (d+1) * shiftSeq b 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self]
    _ = ∑ m ∈ Finset.range (d+1), a m * shiftSeq b (d+1-m) := by
        rw [shiftSeq_zero, mul_zero, add_zero]
    _ = ∑ m ∈ Finset.range (d+1), a m * b (d-m) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [h1 m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    _ = cauchySeq a b d := by
        simp [cauchySeq, finSum_eq_sum_range]

omit [CharZero κ] in
/-- Shifting the first factor of a Cauchy sum shifts the index. -/
lemma cauchySeq_shift_left (a b : ℕ → κ) (d : ℕ) :
    cauchySeq (shiftSeq a) b (d+1) = cauchySeq a b d := by
  have e : ∀ m ∈ Finset.range (d+1), shiftSeq a (m+1) * b (d+1-(m+1)) = a m * b (d-m) := by
    intro m hm
    have h : d+1-(m+1) = d-m := by omega
    rw [h, shiftSeq_succ]
  calc cauchySeq (shiftSeq a) b (d+1)
      = ∑ m ∈ Finset.range (d+2), shiftSeq a m * b (d+1-m) := by
        simp [cauchySeq, finSum_eq_sum_range]
    _ = ∑ m ∈ Finset.range (d+1), shiftSeq a (m+1) * b (d+1-(m+1)) + shiftSeq a 0 * b (d+1) := by
        rw [Finset.sum_range_succ', Nat.sub_zero]
    _ = ∑ m ∈ Finset.range (d+1), a m * b (d-m) := by
        rw [shiftSeq_zero, zero_mul, add_zero]
        exact Finset.sum_congr rfl e
    _ = cauchySeq a b d := by
        simp [cauchySeq, finSum_eq_sum_range]

omit [CharZero κ] in
lemma cauchySeq_shift_shift (a b : ℕ → κ) (d : ℕ) :
    cauchySeq (shiftSeq a) (shiftSeq b) (d+2) = cauchySeq a b d := by
  show cauchySeq (shiftSeq a) (shiftSeq b) ((d+1)+1) = cauchySeq a b d
  rw [cauchySeq_shift_right, cauchySeq_shift_left]

omit [CharZero κ] in
/-- Shifting the second factor twice shifts the index down by two. -/
lemma cauchySeq_shift_shift_left (a b : ℕ → κ) (d : ℕ) (hd : 1 ≤ d) :
    cauchySeq a (shiftSeq (shiftSeq b)) (d+1) = cauchySeq a b (d-1) := by
  conv_lhs => rw [show d+1 = ((d-1)+1)+1 from by omega]
  rw [cauchySeq_shift_right, cauchySeq_shift_right]

omit [CharZero κ] in
/-- Negating the second factor negates the Cauchy sum. -/
lemma cauchySeq_neg_right (a b : ℕ → κ) (d : ℕ) :
    cauchySeq a (fun m => -b m) d = -cauchySeq a b d := by
  simp only [cauchySeq, finSum_eq_sum_range, mul_neg, Finset.sum_neg_distrib]

omit [CharZero κ] in
/-- The square of a shifted sequence is the double shift of the square. -/
lemma cauchySeq_sq_shift (r : ℕ → κ) :
    cauchySeq (shiftSeq r) (shiftSeq r) = shiftSeq (shiftSeq (cauchySeq r r)) := by
  funext j
  match j with
  | 0 => simp [cauchySeq, finSum, shiftSeq_zero]
  | 1 => simp [cauchySeq, finSum, shiftSeq_zero, shiftSeq_succ]
  | j+2 =>
      rw [cauchySeq_shift_shift]
      rfl

omit [CharZero κ] in
/-- The cube of a shifted sequence is the triple shift of the cube. -/
lemma rCubed_shiftSeq (r : ℕ → κ) (d : ℕ) :
    rCubed (shiftSeq r) (d+3) = rCubed r d := by
  have h : rCubed (shiftSeq r) =
      cauchySeq (cauchySeq (shiftSeq r) (shiftSeq r)) (shiftSeq r) := rfl
  rw [h, cauchySeq_sq_shift, cauchySeq_shift_right, cauchySeq_shift_left,
    cauchySeq_shift_left]
  rfl

omit [CharZero κ] in
lemma rCubed_comExt_succ (rExt : Fin 3 → ℕ → κ) (i : Fin 3) (d : ℕ) :
    rCubed (comExt rExt i) (d+3) = rCubed (rExt i) d := by
  rw [comExt_eq_shiftSeq, rCubed_shiftSeq]

omit [CharZero κ] in
/-- Below index three the cube of a shifted sequence vanishes. -/
lemma rCubed_shiftSeq_of_le_two (r : ℕ → κ) : ∀ j : ℕ, j ≤ 2 → rCubed (shiftSeq r) j = 0
  | 0, _ => by simp [rCubed, cauchySeq, finSum, shiftSeq_zero]
  | 1, _ => by
      show cauchySeq (cauchySeq (shiftSeq r) (shiftSeq r)) (shiftSeq r) 1 = 0
      simp [cauchySeq, finSum, shiftSeq_zero]
  | 2, _ => by
      have h2 := cauchySeq_sq_shift r
      show cauchySeq (cauchySeq (shiftSeq r) (shiftSeq r)) (shiftSeq r) 2 = 0
      rw [h2]
      simp [cauchySeq, finSum, shiftSeq_zero, shiftSeq_succ]

omit [CharZero κ] in
lemma rCubed_comExt_of_le_two (rExt : Fin 3 → ℕ → κ) (i : Fin 3) :
    ∀ j : ℕ, j ≤ 2 → rCubed (comExt rExt i) j = 0 := by
  intro j hj
  rw [comExt_eq_shiftSeq]
  exact rCubed_shiftSeq_of_le_two (rExt i) j hj

omit [CharZero κ] in
/-- A Cauchy sum vanishes when its first factor vanishes up to the index. -/
lemma cauchySeq_eq_zero_of_left (a b : ℕ → κ) (d : ℕ) (h : ∀ m ≤ d, a m = 0) :
    cauchySeq a b d = 0 := by
  simp only [cauchySeq, finSum_eq_sum_range]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [h m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  ring

/-- The interior force on body `i` at Newton index `d` for the plus column. -/
def FpInt (rInt : Fin 3 → ℕ → κ) (X : Fin 3 → ℕ → κ)
    (i : Fin 3) (d : ℕ) : κ :=
  ∑ j ∈ Finset.univ.erase i,
    cauchySeq (rCubed (rInt (pairEdge i j))) (fun r => X j r - X i r) d

/-- The interior force on body `i` at Newton index `d` for the minus column. -/
def FmInt (rInt : Fin 3 → ℕ → κ) (Y : Fin 3 → ℕ → κ)
    (i : Fin 3) (d : ℕ) : κ :=
  ∑ j ∈ Finset.univ.erase i,
    cauchySeq (rCubed (rInt (pairEdge i j))) (fun r => Y j r - Y i r) d

/-- The raw exterior plus-force sum (the script's `sp_tot`: the total
order-`d` exterior force on the fourth body, before the centering split). -/
def WpForce (rExt : Fin 3 → ℕ → κ) (X : Fin 3 → ℕ → κ) (Wp : ℕ → κ) (d : ℕ) : κ :=
  ∑ i, cauchySeq (rCubed (comExt rExt i)) (fun r => Wp r - X i r) d

/-- The raw exterior minus-force sum (the script's `sm_tot`). -/
def WmForce (rExt : Fin 3 → ℕ → κ) (Y : Fin 3 → ℕ → κ) (Wm : ℕ → κ) (d : ℕ) : κ :=
  ∑ i, cauchySeq (rCubed (comExt rExt i)) (dWm Y Wm i) d

/-- The exterior force on interior body `i` at Newton index `d` for the plus
column: the direct edge force minus the third of the total (the script's
`F_ext_p[m][i] = Fp_i - sp_tot/3`; the model's `force i + force 3/3`). -/
def FpExt (rExt : Fin 3 → ℕ → κ) (X : Fin 3 → ℕ → κ) (Wp : ℕ → κ)
    (i : Fin 3) (d : ℕ) : κ :=
  cauchySeq (rCubed (comExt rExt i)) (fun r => Wp r - X i r) d
    - (1/3) * WpForce rExt X Wp d

/-- The exterior force on interior body `i` at Newton index `d` for the minus
column: the direct edge force minus the third of the total. -/
def FmExt (rExt : Fin 3 → ℕ → κ) (Y : Fin 3 → ℕ → κ) (Wm : ℕ → κ)
    (i : Fin 3) (d : ℕ) : κ :=
  cauchySeq (rCubed (comExt rExt i)) (dWm Y Wm i) d
    - (1/3) * WmForce rExt Y Wm d

/-- The interior potential offset of the march on a cyclic edge:
the order-one reciprocal offset with only the first two plus coefficients. -/
def mOffset (I : TriInit κ) (X Y : Fin 3 → ℕ → κ) (e : Fin 3) : κ :=
  -(1/2) * (I.zOf e)^3 *
      ((X (edgeHi e) 0 - X (edgeLo e) 0) * (Y (edgeHi e) 2 - Y (edgeLo e) 2)
        + (X (edgeHi e) 1 - X (edgeLo e) 1) * (Y (edgeHi e) 1 - Y (edgeLo e) 1))
    + (3/8) * (I.zOf e)^5 *
        ((X (edgeHi e) 0 - X (edgeLo e) 0) * (Y (edgeHi e) 1 - Y (edgeLo e) 1)
          + (X (edgeHi e) 1 - X (edgeLo e) 1) * (Y (edgeHi e) 0 - Y (edgeLo e) 0))^2

/-! ## The nontrue-triangle jet -/

/-- The gauge-normalized nontrue-triangle jet: the columns of a Branch B
model at a finite end in the `(x, z)` gauge of the elimination script,
together with the march relations.  The reciprocal jets are derived from the
columns (`rIntJet`, `rExtJet`); the exterior forces below Newton index three
vanish automatically through `comExt`. -/
structure TriJet (κ : Type*) [Field κ] [CharZero κ] where
  /-- Interior initial data (reciprocal roots and leading columns). -/
  I : TriInit κ
  /-- Exterior conic slope. -/
  q : κ
  /-- Third exterior signed length. -/
  h : κ
  /-- Angular parameter. -/
  w : κ
  /-- Interior plus column, natural order. -/
  X : Fin 3 → ℕ → κ
  /-- Interior minus column, shifted (index `m` is order `m+2`). -/
  Y : Fin 3 → ℕ → κ
  /-- Exterior plus column, natural order. -/
  Wp : ℕ → κ
  /-- Exterior minus column, natural order. -/
  Wm : ℕ → κ
  /-- Nondegeneracy of the interior datum. -/
  hz : ∀ e, I.zOf e ≠ 0
  hdX : ∀ e, I.dX e ≠ 0
  hdY : ∀ e, I.dY e ≠ 0
  hS0 : ∀ e, I.S0 e ≠ 0
  /-- The per-edge leading reciprocal relation `r^2 ZL = 1` (the script's
  `invS0 = z^2`). -/
  hzS0 : ∀ e, (I.zOf e)^2 * I.S0 e = 1
  hd31 : I.X0 2 - I.X0 1 ≠ 0
  hd30 : I.X0 2 - I.X0 0 ≠ 0
  /-- Nondegeneracy of the chart. -/
  hh : h ≠ 0
  hb : bChart I.X0 q h ≠ 0
  ha : aChart I.X0 q h ≠ 0
  hdChart : 1 - cRatio I.X0 * q^2 ≠ 0
  h1Chart : cRatio I.X0 * q - 1 ≠ 0
  /-- Nonvanishing of the boundary product (the seven slope factors of
  `triangleBoundary`, the hidden denominators of the elimination). -/
  hbound : triangleBoundary 1 (cRatio I.X0)⁻¹ (4*(1+(cRatio I.X0)⁻¹)/3) q ≠ 0
  /-- Nonvanishing leading exterior squared lengths (the exterior edges have
  order zero). -/
  hSext0 : ∀ i, SExt X Y Wp Wm i 0 ≠ 0
  /-- Initial columns. -/
  hX0f : ∀ i, X i 0 = I.X0 i
  hX1 : ∀ i, X i 1 = -4 * I.kForce I.X0 i
  hY0f : ∀ i, Y i 0 = I.Y0 i
  hY1 : ∀ i, Y i 1 = (4/3) * I.kForce I.Y0 i
  /-- Exterior chart and velocity columns. -/
  hWp0 : Wp 0 = aChart I.X0 q h
  hWm0 : Wm 0 = bChart I.X0 q h
  hWp1 : Wp 1 = 0
  hWm1 : Wm 1 = 0
  hWp2 : (3/4) * Wm 0 * Wp 2 = w
  hWm2 : (3/4) * Wp 0 * Wm 2 = -(∑ i, X i 0 * Y i 0) - w
  /-- Newton relations; the exterior forces vanish below Newton index three
  through the common shift, so no index guards are needed. -/
  hXk : ∀ i, ∀ k : ℕ, 3 ≤ k →
    ((k:κ)*((k:κ)-2)/4) * X i k =
      FpInt (rIntJet I X Y) X i (k-1) + FpExt (rExtJet I q h X Y Wp Wm) X Wp i (k-1)
  hYk : ∀ i, ∀ k : ℕ, 2 ≤ k →
    (((k:κ)+2)*(k:κ)/4) * Y i k =
      FmInt (rIntJet I X Y) Y i (k-1) + FmExt (rExtJet I q h X Y Wp Wm) Y Wm i (k+1)
  hWpk : ∀ k : ℕ, 3 ≤ k →
    ((k:κ)*((k:κ)-2)/4) * Wp k =
      -(4/3) * WpForce (rExtJet I q h X Y Wp Wm) X Wp (k-1)
  hWmk : ∀ k : ℕ, 3 ≤ k →
    ((k:κ)*((k:κ)-2)/4) * Wm k =
      -(4/3) * WmForce (rExtJet I q h X Y Wp Wm) Y Wm (k-1)
  /-- The order-two plus column is centered (the third value is fixed by the
  first two); together with the two conservation rows below and the nonzero
  Cramer determinant this determines the whole order-two plus column. -/
  hX2c : ∑ i, X i 2 = 0
  /-- The order-two plus column is fixed by the two conservation rows
  (inertia four and potential one), with the Cramer determinant nonzero. -/
  hdet : triangleInitialDet (I.z1^3) (I.z2^3) (I.z3^3) (I.dY 0) (I.dY 1) ≠ 0
  hinertia : (∑ i, X i 2 * Y i 0) =
    -(∑ i, (X i 0 * Y i 2 + X i 1 * Y i 1)) - (3/4) * cauchySeq Wp Wm 4
  hpotential1 : (1/2) * (I.z1^3 * I.dY 0 * (X 1 2 - X 0 2)
      + I.z2^3 * I.dY 1 * (X 2 2 - X 1 2)
      + I.z3^3 * I.dY 2 * (X 0 2 - X 2 2)) =
    (∑ e, mOffset I X Y e) + (∑ i, rExtJet I q h X Y Wp Wm i 1)
  /-- The potential rows: the four necessary conditions `F_2..F_5 = 0` are
  these rows at orders two through five. -/
  hpot : ∀ m : ℕ, 0 < m →
    (∑ e, rIntJet I X Y e (m+1)) + (∑ i, rExtJet I q h X Y Wp Wm i m) = 0

/-! ## First consequences of the march relations -/

omit [CharZero κ] in
/-- The raw exterior plus-force sum vanishes below Newton index three. -/
lemma WpForce_eq_zero_of_le_two (rExt : Fin 3 → ℕ → κ) (X : Fin 3 → ℕ → κ) (Wp : ℕ → κ) :
    ∀ d : ℕ, d ≤ 2 → WpForce rExt X Wp d = 0 := by
  intro d hd
  refine Finset.sum_eq_zero fun i _ => ?_
  exact cauchySeq_eq_zero_of_left _ _ d
    (fun m hm => rCubed_comExt_of_le_two rExt i m (hm.trans hd))

omit [CharZero κ] in
/-- The raw exterior minus-force sum vanishes below Newton index three. -/
lemma WmForce_eq_zero_of_le_two (rExt : Fin 3 → ℕ → κ) (Y : Fin 3 → ℕ → κ) (Wm : ℕ → κ) :
    ∀ d : ℕ, d ≤ 2 → WmForce rExt Y Wm d = 0 := by
  intro d hd
  refine Finset.sum_eq_zero fun i _ => ?_
  exact cauchySeq_eq_zero_of_left _ _ d
    (fun m hm => rCubed_comExt_of_le_two rExt i m (hm.trans hd))

omit [CharZero κ] in
/-- The exterior plus force vanishes below Newton index three. -/
lemma FpExt_eq_zero_of_le_two (rExt : Fin 3 → ℕ → κ) (X : Fin 3 → ℕ → κ) (Wp : ℕ → κ)
    (i : Fin 3) : ∀ d : ℕ, d ≤ 2 → FpExt rExt X Wp i d = 0 := by
  intro d hd
  show cauchySeq (rCubed (comExt rExt i)) (fun r => Wp r - X i r) d
    - (1/3) * WpForce rExt X Wp d = 0
  rw [cauchySeq_eq_zero_of_left _ _ d
      (fun m hm => rCubed_comExt_of_le_two rExt i m (hm.trans hd)),
    WpForce_eq_zero_of_le_two rExt X Wp d hd, mul_zero, sub_zero]

omit [CharZero κ] in
/-- The exterior minus force vanishes below Newton index three. -/
lemma FmExt_eq_zero_of_le_two (rExt : Fin 3 → ℕ → κ) (Y : Fin 3 → ℕ → κ) (Wm : ℕ → κ)
    (i : Fin 3) : ∀ d : ℕ, d ≤ 2 → FmExt rExt Y Wm i d = 0 := by
  intro d hd
  show cauchySeq (rCubed (comExt rExt i)) (dWm Y Wm i) d
    - (1/3) * WmForce rExt Y Wm d = 0
  rw [cauchySeq_eq_zero_of_left _ _ d
      (fun m hm => rCubed_comExt_of_le_two rExt i m (hm.trans hd)),
    WmForce_eq_zero_of_le_two rExt Y Wm d hd, mul_zero, sub_zero]

/-- A nonzero natural casts to a nonzero field element. -/
lemma natCast_ne_zero (k : ℕ) (hk : k ≠ 0) : (k:κ) ≠ 0 := fun h =>
  absurd (Nat.cast_injective (h.trans (Nat.cast_zero).symm)) hk

/-- The Newton factor of the plus-column and exterior relations is nonzero. -/
lemma factorWp_ne_zero (k : ℕ) (hk : 3 ≤ k) : ((k:κ)*((k:κ)-2)/4) ≠ 0 := by
  have hk0 : (k:κ) ≠ 0 := natCast_ne_zero k (by omega)
  have hk2 : ((k:κ)-2) ≠ 0 := by
    intro h
    have h2 : (k:κ) = ((2:ℕ):κ) := by
      rw [Nat.cast_two]; linear_combination h
    have h0 : k = 2 := Nat.cast_injective h2
    omega
  exact div_ne_zero (mul_ne_zero hk0 hk2) (natCast_ne_zero 4 (by norm_num))

/-- The Newton factor of the minus-column relation is nonzero. -/
lemma factorYm_ne_zero (k : ℕ) (hk : 2 ≤ k) : (((k:κ)+2)*(k:κ)/4) ≠ 0 := by
  have hk0 : (k:κ) ≠ 0 := natCast_ne_zero k (by omega)
  have h2 : ((k:κ)+2) ≠ 0 := by
    intro h
    have hc : ((k+2:ℕ):κ) = (k:κ)+2 := by rw [Nat.cast_add, Nat.cast_two]
    rw [← hc] at h
    have h0 : k+2 = 0 := Nat.cast_injective (h.trans (Nat.cast_zero).symm)
    omega
  exact div_ne_zero (mul_ne_zero h2 hk0) (natCast_ne_zero 4 (by norm_num))

/-- The exterior columns vanish at order three. -/
lemma TriJet.Wp_three (T : TriJet κ) : T.Wp 3 = 0 := by
  have h := T.hWpk 3 (by norm_num)
  rw [show (3:ℕ)-1 = 2 from rfl,
    WpForce_eq_zero_of_le_two (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.X T.Wp 2
      (by norm_num), mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (factorWp_ne_zero 3 (by norm_num))

lemma TriJet.Wm_three (T : TriJet κ) : T.Wm 3 = 0 := by
  have h := T.hWmk 3 (by norm_num)
  rw [show (3:ℕ)-1 = 2 from rfl,
    WmForce_eq_zero_of_le_two (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.Y T.Wm 2
      (by norm_num), mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (factorWp_ne_zero 3 (by norm_num))

/-- The interior cross term in the angular rows is the initial cross term. -/
lemma TriJet.BPair_eq (T : TriJet κ) : ∑ i, T.X i 0 * T.Y i 0 = T.I.BPair := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T.hX0f i, T.hY0f i]

/-- The exterior velocity columns at order two, solved from the angular rows. -/
lemma TriJet.Wp_two (T : TriJet κ) : T.Wp 2 = (4/3) * T.w / T.Wm 0 := by
  have hW : T.Wm 0 ≠ 0 := by rw [T.hWm0]; exact T.hb
  apply (eq_div_iff hW).mpr
  linear_combination (4/3) * T.hWp2

lemma TriJet.Wm_two (T : TriJet κ) :
    T.Wm 2 = (4/3) * (-(∑ i, T.X i 0 * T.Y i 0) - T.w) / T.Wp 0 := by
  have hA : T.Wp 0 ≠ 0 := by rw [T.hWp0]; exact T.ha
  apply (eq_div_iff hA).mpr
  linear_combination (4/3) * T.hWm2

end FiniteInertialLaurentModel
end Saari.EqualMass
