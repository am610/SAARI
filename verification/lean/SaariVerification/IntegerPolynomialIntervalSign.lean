import SaariVerification.CoefficientListArithmetic

namespace SaariVerification.CoefficientList

theorem intEval_scale (x : ℝ) (a : ℤ) (cs : List ℤ) :
    intEval x (cs.map (a * ·)) = (a : ℝ) * intEval x cs := by
  induction cs with
  | nil => simp [intEval, hornerCoefficients]
  | cons c cs ih =>
    simp only [List.map_cons, intEval, hornerCoefficients, Int.cast_mul] at ih ⊢
    rw [ih]
    ring

/-- Numerator and accumulated denominator for composition with a
fractional linear function. All operations on coefficients are exact. -/
def homogenize (num den : List ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | c :: cs =>
    let (n, d) := homogenize num den cs
    (intAdd (d.map (c * ·)) (intMul num n), intMul den d)

theorem intEval_homogenize (num den cs : List ℤ) (v : ℝ) (hd : intEval v den ≠ 0) :
    intEval v (homogenize num den cs).1 * intEval v den =
      intEval v (homogenize num den cs).2 * intEval (intEval v num / intEval v den) cs ∧
    intEval v (homogenize num den cs).2 = intEval v den ^ cs.length := by
  induction cs with
  | nil => simp [homogenize, intEval, hornerCoefficients]
  | cons c cs ih =>
    let C := intEval v den
    let D := intEval v num
    let d := intEval v (homogenize num den cs).2
    let n := intEval v (homogenize num den cs).1
    have hE : intEval (D / C) (c :: cs) = (c : ℝ) + (D / C) * intEval (D / C) cs := rfl
    constructor
    · simp only [homogenize, intEval_add, intEval_scale, intEval_mul]
      change ((c : ℝ) * d + D * n) * C = C * d * intEval (D / C) (c :: cs)
      rw [hE]
      have h := ih.1
      change n * C = d * intEval (D / C) cs at h
      calc
        _ = (c : ℝ) * d * C + D * (n * C) := by ring
        _ = (c : ℝ) * d * C + D * (d * intEval (D / C) cs) := by rw [h]
        _ = _ := by field_simp [show C ≠ 0 from hd]; ring
    · simp only [homogenize, intEval_mul, ih.2, List.length_cons]
      rw [pow_succ, mul_comm]

private theorem intEval_nonneg_of_nonneg (v : ℝ) (hv : 0 ≤ v) (cs : List ℤ)
    (hs : ∀ c ∈ cs, 0 ≤ c) : 0 ≤ intEval v cs := by
  induction cs with
  | nil => simp [intEval, hornerCoefficients]
  | cons c cs ih =>
    change 0 ≤ (c : ℝ) + v * intEval v cs
    exact add_nonneg (Int.cast_nonneg.mpr (hs c (List.mem_cons_self))) (mul_nonneg hv
      (ih fun a haa => hs a (List.mem_cons_of_mem _ haa)))

private theorem intEval_pos_of_coeffs (v : ℝ) (hv : 0 ≤ v) (cs : List ℤ)
    (h0 : 0 < cs.headD 0) (hs : ∀ c ∈ cs, 0 ≤ c) : 0 < intEval v cs := by
  cases cs with
  | nil => simp at h0
  | cons c cs =>
    change 0 < (c : ℝ) + v * intEval v cs
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr h0) (mul_nonneg hv
      (intEval_nonneg_of_nonneg v hv cs fun a haa => hs a (List.mem_cons_of_mem _ haa)))

/-- The signs of the transformed coefficients certify positivity at
every nonnegative argument of the homography. -/
theorem intEval_pos_of_homogenize (num den cs : List ℤ) (v : ℝ) (hv : 0 ≤ v)
    (hd : 0 < intEval v den) (h0 : 0 < (homogenize num den cs).1.headD 0)
    (hs : ((homogenize num den cs).1.all fun c => decide (0 ≤ c)) = true) :
    0 < intEval (intEval v num / intEval v den) cs := by
  have hn := intEval_pos_of_coeffs v hv (homogenize num den cs).1 h0
    (fun c hc => of_decide_eq_true ((List.all_eq_true.mp hs) c hc))
  have he := intEval_homogenize num den cs v hd.ne'
  have hp : 0 < intEval v (homogenize num den cs).2 := by rw [he.2]; exact pow_pos hd _
  exact pos_of_mul_pos_right (he.1 ▸ mul_pos hn hd) hp.le

/-- The coefficient check applies on the interval from a/c up to b/c. -/
theorem intEval_pos_on_interval (cs : List ℤ) (a b c : ℤ) {x : ℝ} (hc : 0 < c)
    (ha : (a : ℝ) ≤ (c : ℝ) * x) (hb : (c : ℝ) * x < (b : ℝ))
    (h0 : 0 < (homogenize [a, b] [c, c] cs).1.headD 0)
    (hs : ((homogenize [a, b] [c, c] cs).1.all fun t => decide (0 ≤ t)) = true) :
    0 < intEval x cs := by
  let v := ((c : ℝ) * x - a) / (b - (c : ℝ) * x)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hb).le
  have hC : 0 < intEval v [c, c] := by
    change 0 < (c : ℝ) + v * ((c : ℝ) + v * 0)
    have hc' : 0 < (c : ℝ) := Int.cast_pos.mpr hc
    positivity
  have hrep : intEval v [a, b] / intEval v [c, c] = x := by
    apply (div_eq_iff hC.ne').mpr
    change (a : ℝ) + v * ((b : ℝ) + v * 0) = x * ((c : ℝ) + v * ((c : ℝ) + v * 0))
    dsimp only [v]
    rw [mul_zero, add_zero, add_zero]
    field_simp [(sub_pos.mpr hb).ne']
    ring
  exact hrep ▸ intEval_pos_of_homogenize [a, b] [c, c] cs v hv hC h0 hs

theorem intEval_pos_on_halfLine (cs : List ℤ) (a c : ℤ) {x : ℝ} (hc : 0 < c)
    (ha : (a : ℝ) ≤ (c : ℝ) * x)
    (h0 : 0 < (homogenize [a, 1] [c] cs).1.headD 0)
    (hs : ((homogenize [a, 1] [c] cs).1.all fun t => decide (0 ≤ t)) = true) :
    0 < intEval x cs := by
  let v := (c : ℝ) * x - a
  have hc' : 0 < (c : ℝ) := Int.cast_pos.mpr hc
  have hd : intEval v [c] = (c : ℝ) := by
    change (c : ℝ) + v * 0 = c
    ring
  have hrep : intEval v [a, 1] / intEval v [c] = x := by
    rw [hd]
    apply (div_eq_iff hc'.ne').mpr
    change (a : ℝ) + v * ((1 : ℤ) + v * 0) = x * (c : ℝ)
    dsimp only [v]
    push_cast
    ring
  exact hrep ▸ intEval_pos_of_homogenize [a, 1] [c] cs v (sub_nonneg.mpr ha) (hd.symm ▸ hc') h0 hs

end SaariVerification.CoefficientList
