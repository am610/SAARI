import Saari.EqualMassDimOne.TriangleBridge

/-!
# Equal-Mass: The Gauge Dilation of a Nontrue-Triangle Jet (`0 sorry`)

The elimination script's normalization is the gauge

* `b = (z⁻¹)^3` (the time-rescaling parameter),
* interior reciprocals scaled by `z⁻¹`,
* plus column scaled by `x⁻¹·bⁿ`,
* shifted minus column scaled by `x·z²·bⁿ` (`= x·z⁸·b^(n+2)`),
* exterior minus column scaled by `x·z⁸·bⁿ`,
* exterior scale `h ↦ z⁴·h`, angular parameter `w ↦ z²·w`.

This module proves that every `TriJet` relation is covariant under the gauge.
-/

open scoped LaurentSeries

namespace Saari.EqualMass
namespace FiniteInertialLaurentModel

variable {K : Type*} [Field K] [CharZero K]

/-! ## Pointwise dilation algebra -/

omit [CharZero K] in
lemma triangleDilation_zero (a b : K) :
    triangleDilation a b (fun _ => 0) = fun _ => 0 := by
  funext n; simp [triangleDilation]

omit [CharZero K] in
lemma triangleDilation_add (a b : K) (f g : ℕ → K) :
    triangleDilation a b f + triangleDilation a b g = triangleDilation a b (f + g) := by
  funext n; simp [triangleDilation, mul_add]

omit [CharZero K] in
lemma triangleDilation_sub (a b : K) (f g : ℕ → K) :
    triangleDilation a b f - triangleDilation a b g = triangleDilation a b (f - g) := by
  funext n; simp [triangleDilation, mul_sub]

omit [CharZero K] in
lemma triangleDilation_neg (a b : K) (f : ℕ → K) :
    -(triangleDilation a b f) = triangleDilation (-a) b f := by
  funext n; simp [triangleDilation, neg_mul]

omit [CharZero K] in
lemma cauchySeq_dil (a c b : K) (f g : ℕ → K) :
    cauchySeq (triangleDilation a b f) (triangleDilation c b g) =
      triangleDilation (a*c) b (cauchySeq f g) :=
  funext fun n => triangleDilation_cauchy a c b f g n

omit [CharZero K] in
theorem rCubed_dil (a b : K) (r : ℕ → K) :
    rCubed (triangleDilation a b r) = triangleDilation (a^3) b (rCubed r) := by
  show cauchySeq (cauchySeq (triangleDilation a b r) (triangleDilation a b r))
    (triangleDilation a b r) = _
  rw [cauchySeq_dil, cauchySeq_dil, show (a*a)*a = a^3 from by ring]
  rfl

omit [CharZero K] in
theorem comExt_dil (a b : K) (hb : b ≠ 0) (i : Fin 3) (r : Fin 3 → ℕ → K) :
    comExt (fun i n => triangleDilation a b (r i) n) i =
      triangleDilation (a/b) b (comExt r i) := by
  funext n
  match n with
  | 0 =>
      show (0:K) = triangleDilation (a/b) b (comExt r i) 0
      simp only [triangleDilation, comExt, pow_zero, mul_one, mul_zero]
  | n+1 =>
      show triangleDilation a b (r i) n = triangleDilation (a/b) b (comExt r i) (n+1)
      simp only [comExt, triangleDilation]
      field_simp [hb]
      rw [pow_succ]; ring

omit [CharZero K] in
theorem SInt_dil (a cb b : K) (X Y : Fin 3 → ℕ → K) (e : Fin 3) :
    SInt (fun i n => triangleDilation a b (X i) n)
        (fun i n => triangleDilation cb b (Y i) n) e =
      triangleDilation (a*cb) b (SInt X Y e) := by
  show cauchySeq (triangleDilation a b (X (edgeHi e)) - triangleDilation a b (X (edgeLo e)))
    (triangleDilation cb b (Y (edgeHi e)) - triangleDilation cb b (Y (edgeLo e))) = _
  rw [triangleDilation_sub, triangleDilation_sub]
  exact cauchySeq_dil a cb b _ _

omit [CharZero K] in
theorem dWp_dil (a b : K) (X : Fin 3 → ℕ → K) (Wp : ℕ → K) (i : Fin 3) :
    dWp (fun i n => triangleDilation a b (X i) n) (triangleDilation a b Wp) i =
      triangleDilation a b (dWp X Wp i) := by
  show (triangleDilation a b Wp - triangleDilation a b (X i)) = _
  rw [triangleDilation_sub]
  rfl

omit [CharZero K] in
theorem dWm_dil (c b : K) (_hb : b ≠ 0) (Y : Fin 3 → ℕ → K) (Wm : ℕ → K) (i : Fin 3) :
    dWm (fun i n => triangleDilation (c*b^2) b (Y i) n) (triangleDilation c b Wm) i =
      triangleDilation c b (dWm Y Wm i) := by
  funext r
  by_cases hr : 2 ≤ r
  · have hkey : b^2 * b^(r-2) = b^r := by
      rw [← pow_add, show 2+(r-2) = r from by omega]
    simp only [dWm, triangleDilation]
    rw [ite_eq_left hr, ite_eq_left hr, mul_assoc c (b^2) (b^(r-2)), hkey]
    ring
  · simp only [dWm, triangleDilation]
    rw [ite_eq_right hr, ite_eq_right hr]
    ring

omit [CharZero K] in
theorem SExt_dil (a c _e b : K) (X Y : Fin 3 → ℕ → K) (Wp Wm : ℕ → K) (i : Fin 3)
    (hb : b ≠ 0) :
    SExt (fun i n => triangleDilation a b (X i) n)
        (fun i n => triangleDilation (c*b^2) b (Y i) n)
        (triangleDilation a b Wp) (triangleDilation c b Wm) i =
      triangleDilation (a*c) b (SExt X Y Wp Wm i) := by
  show cauchySeq (dWp (fun i n => triangleDilation a b (X i) n) (triangleDilation a b Wp) i)
    (dWm (fun i n => triangleDilation (c*b^2) b (Y i) n) (triangleDilation c b Wm) i) = _
  rw [dWp_dil, dWm_dil c b hb]
  exact cauchySeq_dil a c b _ _

theorem rIntJet_dil (I I' : TriInit K) (X X' Y Y' : Fin 3 → ℕ → K) (z b : K)
    (hz : z ≠ 0) (hI : ∀ e, I'.zOf e = z⁻¹ * I.zOf e) (e : Fin 3)
    (hS0 : SInt X Y e 0 ≠ 0) (hS : SInt X' Y' e = triangleDilation (z^2) b (SInt X Y e)) :
    rIntJet I' X' Y' e = triangleDilation z⁻¹ b (rIntJet I X Y e) := by
  funext n
  show triangleReciprocalJet (I'.zOf e) (SInt X' Y' e) n
    = triangleDilation z⁻¹ b (triangleReciprocalJet (I.zOf e) (SInt X Y e)) n
  rw [hI e, hS]
  exact triangleReciprocalJet_dilation hS0 hz (I.zOf e) b n

theorem rExtJet_dil (I I' : TriInit K) (q h q' h' : K) (X X' Y Y' : Fin 3 → ℕ → K)
    (Wp Wp' Wm Wm' : ℕ → K) (z b : K) (hz : z ≠ 0)
    (_hI : ∀ e, I'.zOf e = z⁻¹ * I.zOf e) (i : Fin 3)
    (hL : extLead I'.X0 q' h' i = z⁻¹ * extLead I.X0 q h i)
    (hS0 : SExt X Y Wp Wm i 0 ≠ 0)
    (hS : SExt X' Y' Wp' Wm' i = triangleDilation (z^2) b (SExt X Y Wp Wm i)) :
    rExtJet I' q' h' X' Y' Wp' Wm' i = triangleDilation z⁻¹ b (rExtJet I q h X Y Wp Wm i) := by
  funext n
  show triangleReciprocalJet (extLead I'.X0 q' h' i) (SExt X' Y' Wp' Wm' i) n
    = triangleDilation z⁻¹ b
        (triangleReciprocalJet (extLead I.X0 q h i) (SExt X Y Wp Wm i)) n
  rw [hL, hS]
  exact triangleReciprocalJet_dilation hS0 hz (extLead I.X0 q h i) b n

/-! ## Initial-data and force dilations -/

theorem kForce_dil (I I' : TriInit K) (V : Fin 3 → K) (a z : K)
    (hz1 : I'.z1 = z⁻¹ * I.z1) (hz2 : I'.z2 = z⁻¹ * I.z2) (hz3 : I'.z3 = z⁻¹ * I.z3)
    (i : Fin 3) :
    I'.kForce (fun i => a * V i) i = (z⁻¹)^3 * a * I.kForce V i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl | rfl | rfl
  · show I'.z1^3 * (a * V 1 - a * V 0) + I'.z3^3 * (a * V 2 - a * V 0)
      = (z⁻¹)^3 * a * (I.z1^3 * (V 1 - V 0) + I.z3^3 * (V 2 - V 0))
    rw [hz1, hz3]
    ring
  · show I'.z1^3 * (a * V 0 - a * V 1) + I'.z2^3 * (a * V 2 - a * V 1)
      = (z⁻¹)^3 * a * (I.z1^3 * (V 0 - V 1) + I.z2^3 * (V 2 - V 1))
    rw [hz1, hz2]
    ring
  · show I'.z3^3 * (a * V 0 - a * V 2) + I'.z2^3 * (a * V 1 - a * V 2)
      = (z⁻¹)^3 * a * (I.z3^3 * (V 0 - V 2) + I.z2^3 * (V 1 - V 2))
    rw [hz3, hz2]
    ring

omit [CharZero K] in
lemma triangleDilation_finset_sum {ι : Type*} (s : Finset ι) (c b : K) (f : ι → ℕ → K) :
    (∑ i ∈ s, triangleDilation c b (f i)) = triangleDilation c b (∑ i ∈ s, f i) := by
  funext n
  simp only [triangleDilation, Finset.sum_apply]
  rw [Finset.mul_sum]

omit [CharZero K] in
lemma triangleDilation_sum_apply {ι : Type*} (s : Finset ι) (c b : K) (f : ι → ℕ → K)
    (d : ℕ) :
    (∑ i ∈ s, triangleDilation c b (f i) d) =
      triangleDilation c b (fun n => ∑ i ∈ s, f i n) d := by
  simp only [triangleDilation]
  rw [Finset.mul_sum]

omit [CharZero K] in
theorem FpInt_dil (a x b : K) (rInt : Fin 3 → ℕ → K) (X : Fin 3 → ℕ → K)
    (i : Fin 3) (d : ℕ) :
    FpInt (fun e => triangleDilation a b (rInt e))
        (fun i n => triangleDilation x b (X i) n) i d
      = triangleDilation (a^3 * x) b (fun n => FpInt rInt X i n) d := by
  show (∑ j ∈ Finset.univ.erase i,
      cauchySeq (rCubed (triangleDilation a b (rInt (pairEdge i j))))
        (triangleDilation x b (X j) - triangleDilation x b (X i)) d) = _
  unfold FpInt
  simp only [rCubed_dil, triangleDilation_sub, cauchySeq_dil]
  rw [triangleDilation_sum_apply]
  congr 1

omit [CharZero K] in
theorem FmInt_dil (a x b : K) (rInt : Fin 3 → ℕ → K) (Y : Fin 3 → ℕ → K)
    (i : Fin 3) (d : ℕ) :
    FmInt (fun e => triangleDilation a b (rInt e))
        (fun i n => triangleDilation (x*b^2) b (Y i) n) i d
      = triangleDilation (a^3 * x * b^2) b (fun n => FmInt rInt Y i n) d := by
  show (∑ j ∈ Finset.univ.erase i,
      cauchySeq (rCubed (triangleDilation a b (rInt (pairEdge i j))))
        (triangleDilation (x*b^2) b (Y j) - triangleDilation (x*b^2) b (Y i)) d) = _
  unfold FmInt
  simp only [rCubed_dil, triangleDilation_sub, cauchySeq_dil]
  rw [triangleDilation_sum_apply]
  congr 1
  ring

omit [CharZero K] in
theorem WpForce_dil (a x b : K) (hb : b ≠ 0) (rExt : Fin 3 → ℕ → K)
    (X : Fin 3 → ℕ → K) (Wp : ℕ → K) (d : ℕ) :
    WpForce (fun i n => triangleDilation a b (rExt i) n)
        (fun i n => triangleDilation x b (X i) n) (triangleDilation x b Wp) d
      = triangleDilation ((a/b)^3 * x) b (fun n => WpForce rExt X Wp n) d := by
  have hcom : ∀ i, comExt (fun i n => triangleDilation a b (rExt i) n) i
      = triangleDilation (a / b) b (comExt rExt i) := fun i => comExt_dil a b hb i rExt
  show (∑ i, cauchySeq (rCubed (comExt (fun i n => triangleDilation a b (rExt i) n) i))
      (triangleDilation x b Wp - triangleDilation x b (X i)) d) = _
  unfold WpForce
  simp only [hcom, rCubed_dil, triangleDilation_sub, cauchySeq_dil]
  rw [triangleDilation_sum_apply]
  rfl

omit [CharZero K] in
theorem WmForce_dil (a x b : K) (hb : b ≠ 0) (rExt : Fin 3 → ℕ → K)
    (Y : Fin 3 → ℕ → K) (Wm : ℕ → K) (d : ℕ) :
    WmForce (fun i n => triangleDilation a b (rExt i) n)
        (fun i n => triangleDilation (x*b^2) b (Y i) n) (triangleDilation x b Wm) d
      = triangleDilation ((a/b)^3 * x) b (fun n => WmForce rExt Y Wm n) d := by
  have hcom : ∀ i, comExt (fun i n => triangleDilation a b (rExt i) n) i
      = triangleDilation (a / b) b (comExt rExt i) := fun i => comExt_dil a b hb i rExt
  have hdW : ∀ i, dWm (fun i n => triangleDilation (x*b^2) b (Y i) n)
      (triangleDilation x b Wm) i = triangleDilation x b (dWm Y Wm i) :=
    fun i => dWm_dil x b hb Y Wm i
  show (∑ i, cauchySeq (rCubed (comExt (fun i n => triangleDilation a b (rExt i) n) i))
      (dWm (fun i n => triangleDilation (x*b^2) b (Y i) n) (triangleDilation x b Wm) i) d) = _
  unfold WmForce
  simp only [hcom, hdW, rCubed_dil, cauchySeq_dil]
  rw [triangleDilation_sum_apply]

theorem FpExt_dil (a x b : K) (hb : b ≠ 0) (rExt : Fin 3 → ℕ → K)
    (X : Fin 3 → ℕ → K) (Wp : ℕ → K) (i : Fin 3) (d : ℕ) :
    FpExt (fun i n => triangleDilation a b (rExt i) n)
        (fun i n => triangleDilation x b (X i) n) (triangleDilation x b Wp) i d
      = triangleDilation ((a/b)^3 * x) b (fun n => FpExt rExt X Wp i n) d := by
  have hcom : comExt (fun i n => triangleDilation a b (rExt i) n) i
      = triangleDilation (a / b) b (comExt rExt i) := comExt_dil a b hb i rExt
  have hW := WpForce_dil a x b hb rExt X Wp d
  have hmain : cauchySeq (rCubed (comExt (fun i n => triangleDilation a b (rExt i) n) i))
      (triangleDilation x b Wp - triangleDilation x b (X i)) d
      = triangleDilation ((a/b)^3 * x) b (fun n => cauchySeq (rCubed (comExt rExt i)) (dWp X Wp i) n) d := by
    rw [hcom, rCubed_dil, triangleDilation_sub, cauchySeq_dil]
    rfl
  show cauchySeq (rCubed (comExt (fun i n => triangleDilation a b (rExt i) n) i))
      (triangleDilation x b Wp - triangleDilation x b (X i)) d
      - (1/3) * WpForce (fun i n => triangleDilation a b (rExt i) n)
        (fun i n => triangleDilation x b (X i) n) (triangleDilation x b Wp) d
      = triangleDilation ((a/b)^3 * x) b (fun n => FpExt rExt X Wp i n) d
  rw [hmain, hW]
  unfold FpExt dWp
  simp only [triangleDilation]
  ring

theorem FmExt_dil (a x b : K) (hb : b ≠ 0) (rExt : Fin 3 → ℕ → K)
    (Y : Fin 3 → ℕ → K) (Wm : ℕ → K) (i : Fin 3) (d : ℕ) :
    FmExt (fun i n => triangleDilation a b (rExt i) n)
        (fun i n => triangleDilation (x*b^2) b (Y i) n) (triangleDilation x b Wm) i d
      = triangleDilation ((a/b)^3 * x) b (fun n => FmExt rExt Y Wm i n) d := by
  have hcom : comExt (fun i n => triangleDilation a b (rExt i) n) i
      = triangleDilation (a / b) b (comExt rExt i) := comExt_dil a b hb i rExt
  have hdW : dWm (fun i n => triangleDilation (x*b^2) b (Y i) n) (triangleDilation x b Wm) i
      = triangleDilation x b (dWm Y Wm i) := dWm_dil x b hb Y Wm i
  have hW := WmForce_dil a x b hb rExt Y Wm d
  have hmain : cauchySeq (rCubed (comExt (fun i n => triangleDilation a b (rExt i) n) i))
      (dWm (fun i n => triangleDilation (x*b^2) b (Y i) n) (triangleDilation x b Wm) i) d
      = triangleDilation ((a/b)^3 * x) b (fun n => cauchySeq (rCubed (comExt rExt i)) (dWm Y Wm i) n) d := by
    rw [hcom, hdW, rCubed_dil, cauchySeq_dil]
  show cauchySeq (rCubed (comExt (fun i n => triangleDilation a b (rExt i) n) i))
      (dWm (fun i n => triangleDilation (x*b^2) b (Y i) n) (triangleDilation x b Wm) i) d
      - (1/3) * WmForce (fun i n => triangleDilation a b (rExt i) n)
        (fun i n => triangleDilation (x*b^2) b (Y i) n) (triangleDilation x b Wm) d
      = triangleDilation ((a/b)^3 * x) b (fun n => FmExt rExt Y Wm i n) d
  rw [hmain, hW]
  unfold FmExt dWm
  simp only [triangleDilation]
  ring

end FiniteInertialLaurentModel
end Saari.EqualMass
