import Saari.EqualMassDimOne.TriangleNewton

open scoped BigOperators

namespace Saari.EqualMass

variable {K : Type*} [Field K]

/-- Coefficients after a scalar change of coordinates and a rescaling of
the local parameter. -/
def triangleDilation (a b : K) (f : ℕ → K) (n : ℕ) : K :=
  a*b^n*f n

theorem triangleDilation_cauchy (a c b : K) (f g : ℕ → K) (n : ℕ) :
    cauchySeq (triangleDilation a b f) (triangleDilation c b g) n =
      triangleDilation (a*c) b (cauchySeq f g) n := by
  simp only [cauchySeq,finSum_eq_sum_range,triangleDilation,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j+(n-j) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hp : b^j*b^(n-j) = b^n := by rw [← pow_add,h]
  rw [← hp]
  ring

private theorem triangleDilation_cauchy_fun (a c b : K) (f g : ℕ → K) :
    cauchySeq (triangleDilation a b f) (triangleDilation c b g) =
      triangleDilation (a*c) b (cauchySeq f g) :=
  funext (triangleDilation_cauchy a c b f g)

theorem triangleReciprocalJet_dilation [CharZero K] {S : ℕ → K}
    (hs : S 0 ≠ 0) {s : K} (hs' : s ≠ 0) (r b : K) (n : ℕ) :
    triangleReciprocalJet (s⁻¹*r) (triangleDilation (s^2) b S) n =
      triangleDilation s⁻¹ b (triangleReciprocalJet r S) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [triangleReciprocalJet,triangleDilation]
    | succ n =>
      simp only [triangleReciprocalJet.eq_2]
      conv_rhs => rw [triangleDilation,triangleReciprocalJet.eq_2]
      have he : (∑ j : Fin (n+1), (((n+1:ℕ):K)+(j.val:K)) *
        triangleReciprocalJet (s⁻¹*r) (triangleDilation (s^2) b S) j.val *
          triangleDilation (s^2) b S (n+1-j.val)) =
          (s*b^(n+1))*∑ j : Fin (n+1), (((n+1:ℕ):K)+(j.val:K)) *
            triangleReciprocalJet r S j.val * S (n+1-j.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [ih j.val j.isLt]
        simp only [triangleDilation]
        have hp : b^j.val*b^(n+1-j.val) = b^(n+1) := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.isLt)]
        rw [← hp]
        field_simp [hs']
      rw [he]
      simp only [triangleDilation,pow_zero,mul_one]
      have hn : ((n+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hs,hs',hn]

open scoped LaurentSeries

namespace FiniteInertialLaurentModel

variable [CharZero K] [Algebra ℂ K] {M : FiniteInertialLaurentModel K}

/-- The Newton recurrences survive the common dilation of time and both
circular coordinates. Reciprocals here all use the shift by minus one. -/
theorem IsNontrueTriangle.scaled_newton (h : M.IsNontrueTriangle)
    {q : Fin 4 → LaurentSeries K} (hq : q ∈ [M.qP,M.qM])
    (a c : K) (i : Fin 4) (d : ℕ) :
    let b := c^3
    let Q := fun j => triangleDilation a b (fun n => (q j).coeff (n:ℤ))
    let R := fun e => triangleDilation c b (fun n => (M.r e).coeff (-1+(n:ℤ)))
    let F := fun j =>
      let r := R (edgeOfPair i j)
      cauchySeq (cauchySeq (cauchySeq r r) r) (fun n => Q j n - Q i n) d
    (((d:K)+1)*((d:K)-1)/4)*Q i (d+1) = ∑ j ∈ Finset.univ.erase i, F j := by
  let b := c^3
  dsimp only
  have he (j : Fin 4) : (fun n =>
      triangleDilation a b (fun n => (q j).coeff (n:ℤ)) n -
      triangleDilation a b (fun n => (q i).coeff (n:ℤ)) n) =
      triangleDilation a b (fun n => (q j).coeff (n:ℤ) - (q i).coeff (n:ℤ)) := by
    funext n
    simp only [triangleDilation, mul_sub]
  have hn := h.newton_coeff i d q hq
  calc
    _ = (a*b^(d+1))*∑ j ∈ Finset.univ.erase i, M.triangleForceCoeff q i j d := by
      rw [← hn]
      simp only [Nat.cast_succ, triangleDilation, b]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      let r := fun n : ℕ => (M.r (edgeOfPair i j)).coeff (-1+(n:ℤ))
      change _ = cauchySeq (cauchySeq (cauchySeq (triangleDilation c b r)
        (triangleDilation c b r)) (triangleDilation c b r)) _ d
      rw [he j]
      simp only [triangleDilation_cauchy_fun,triangleDilation,triangleForceCoeff,pow_succ]
      dsimp only [b,r]
      ring

/-- Rescaling multiplies each positive-order potential coefficient by a common
factor, even when the exterior reciprocals start one order later. -/
theorem scaled_potential (M : FiniteInertialLaurentModel K) (c : K) (m : ℕ) (hm : 0 < m) :
    (∑ e : Fin 6, triangleDilation c (c^3) (fun n => (M.r e).coeff (-1+(n:ℤ))) (m+1)) = 0 := by
  have hc := congrArg (fun f : LaurentSeries K => f.coeff (m:ℤ)) M.hr_sum
  have hn : (m:ℤ) ≠ 0 := by omega
  simp only [HahnSeries.coeff_sum,HahnSeries.C_apply,HahnSeries.coeff_single_of_ne hn] at hc
  simp only [triangleDilation,Nat.cast_succ, show -(1:ℤ)+(m+1) = m by omega,
    ← Finset.mul_sum, hc, mul_zero]

/-- The normalized squared-distance jet and its signed reciprocal. The shift
of the minus column enters the scale by one factor of the parameter
dilation per shifted index. -/
theorem IsNontrueTriangle.scaled_reciprocal (h : M.IsNontrueTriangle)
    (e : Fin 6) (k : ℕ) (hk : (M.d e).order = (k:ℤ))
    (a t b s : K) (hs : s ≠ 0) (hscale : a*t*b^(2*k) = s^2) (m : ℕ) :
    let ij := sqDistPair e
    let P := triangleDilation a b (fun n => (M.qP ij.2 - M.qP ij.1).coeff (n:ℤ))
    let Q := triangleDilation t b (fun n => (M.qM ij.2 - M.qM ij.1).coeff (n:ℤ))
    triangleReciprocalJet (s⁻¹*(M.r e).coeff (-(k:ℤ)))
      (cauchySeq P (fun n => Q (2*k+n))) m =
      triangleDilation s⁻¹ b (fun n => (M.r e).coeff (-(k:ℤ)+(n:ℤ))) m := by
  let ij := sqDistPair e
  let f := fun n : ℕ => (M.qP ij.2 - M.qP ij.1).coeff (n:ℤ)
  let g := fun n : ℕ => (M.qM ij.2 - M.qM ij.1).coeff (n:ℤ)
  let S := M.triangleSquaredJet e (k:ℤ)
  have hQ : (fun n => triangleDilation t b g (2*k+n)) =
      triangleDilation (t*b^(2*k)) b (fun n => g (2*k+n)) := by
    funext n
    simp only [triangleDilation,pow_add]
    ring
  have hS : cauchySeq f (fun n => g (2*k+n)) = S := by
    unfold S triangleSquaredJet
    simp only [f,g,ij,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,HahnSeries.coeff_sub]
  have hz : S 0 ≠ 0 := by
    have hh := h.squared_jet e 0
    rw [hk,Nat.cast_zero,add_zero,← ((M.order_ZL_and_coeff e).1.trans (congrArg (2 * ·) hk))] at hh
    unfold S
    rw [← hh]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.ZL_ne_zero e)
  have hj (j : ℕ) : (M.ZL e).coeff (2*(k:ℤ)+(j:ℤ)) = S j := by
    simpa only [hk,S] using h.squared_jet e j
  have hr := M.signed_reciprocal_eq_jet e m
  dsimp only at hr
  rw [hk] at hr
  simp_rw [hj] at hr
  change triangleReciprocalJet _ (cauchySeq (triangleDilation a b f)
    (fun n => triangleDilation t b g (2*k+n))) m = _
  have hh := triangleDilation_cauchy_fun a (t*b^(2*k)) b f (fun n => g (2*k+n))
  rw [hQ,hh,← mul_assoc,hscale,hS,
    triangleReciprocalJet_dilation hz hs,triangleDilation,← hr]
  rfl

/-- Gauge with leading reciprocal scale z and first plus difference x.
The common reciprocal sequence used by Newton is indexed one later
than the natural sequence on each exterior edge. -/
theorem IsNontrueTriangle.normalized_reciprocal (h : M.IsNontrueTriangle)
    (e : Fin 6) (k : ℕ) (hk : (M.d e).order = (k:ℤ)) (hle : k ≤ 1)
    {x z : K} (hx : x ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    let c := z⁻¹
    let b := c^3
    let ij := sqDistPair e
    let P := triangleDilation x⁻¹ b (fun n => (M.qP ij.2 - M.qP ij.1).coeff (n:ℤ))
    let Q := triangleDilation (x*z^8) b (fun n => (M.qM ij.2 - M.qM ij.1).coeff (n:ℤ))
    let R := triangleDilation c b (fun n => (M.r e).coeff (-1+(n:ℤ)))
    triangleReciprocalJet (R (1-k)) (cauchySeq P (fun n => Q (2*k+n))) m =
      R (m+(1-k)) := by
  let s := z^(4-3*k)
  have hs : s ≠ 0 := pow_ne_zero _ hz
  have he : x⁻¹*(x*z^8)*(z⁻¹^3)^(2*k) = s^2 := by
    dsimp only [s]
    interval_cases k <;> norm_num <;> field_simp [hx,hz]
  have hr (j : ℕ) :
      triangleDilation z⁻¹ (z⁻¹^3) (fun n => (M.r e).coeff (-1+(n:ℤ))) (j+(1-k)) =
        triangleDilation s⁻¹ (z⁻¹^3) (fun n => (M.r e).coeff (-(k:ℤ)+(n:ℤ))) j := by
    have hi : (-1 : ℤ)+((j+(1-k):ℕ):ℤ) = -(k:ℤ)+j := by omega
    simp only [triangleDilation,hi,pow_add]
    dsimp only [s]
    interval_cases k
    · norm_num only [Nat.reduceSub,Nat.reduceMul,pow_one]
      have hc : z⁻¹*(z⁻¹)^3 = (z^4)⁻¹ := by field_simp [hz]
      rw [← hc]
      ring
    · norm_num only [Nat.reduceSub,Nat.reduceMul,pow_zero,pow_one,mul_one]
  dsimp only
  rw [hr m, ← zero_add (1-k), hr 0]
  simp only [triangleDilation,pow_zero,mul_one,Nat.cast_zero,add_zero]
  exact h.scaled_reciprocal e k hk _ _ _ s hs he m

end FiniteInertialLaurentModel
end Saari.EqualMass
