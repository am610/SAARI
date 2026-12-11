import Saari.EqualMassDimOne.TriangleSeeds
import Saari.EqualMassDimOne.TriangleNewton

open scoped LaurentSeries

namespace Saari.EqualMass

variable {K : Type*} [Field K] [CharZero K]

/-- Determinant of the first two cyclic differences of the minus column and
its leading internal acceleration. -/
def triangleInitialDet (k₁ k₂ k₃ y₁ y₂ : K) : K :=
  (k₁-k₃)*y₁^2 + 2*(k₁-k₂)*y₁*y₂ + (k₃-k₂)*y₂^2

theorem triangleInitialDet_golden {a z y : K}
    (ha : a^2-a-1 = 0) (hz : z ≠ 0) (hy : y ≠ 0) :
    triangleInitialDet (((-1-a)*z)^3) ((a*z)^3) (z^3) y (a*y) ≠ 0 := by
  have hm : triangleInitialDet (((-1-a)*z)^3) ((a*z)^3) (z^3) y (a*y) =
      z^3*y^2*(-44*a-28) := by
    unfold triangleInitialDet
    linear_combination z^3*y^2*(-a^3-5*a^2-13*a-26)*ha
  have hf : -44*a-28 ≠ 0 := by
    intro h
    have he : a = -(7/11 : K) := by linear_combination (-1/44 : K)*h
    rw [he] at ha
    norm_num at ha
  rw [hm]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ hy)) hf

theorem triangleInitialDet_independent {a z c : K}
    (ha : ((1+a+a^2)^3-4*a^2*(1+a)^2)^2-7*a^4*(1+a)^4 = 0)
    (hz : z ≠ 0) (hc : c ≠ 0) (ha₀ : a ≠ 0) (ha₁ : 1+a ≠ 0)
    (h₁₂ : z^3-(a*z)^3 ≠ 0) (h₁₃ : z^3-((-1-a)*z)^3 ≠ 0)
    (h₂₃ : (a*z)^3-((-1-a)*z)^3 ≠ 0) :
    let k₁ := z^3
    let k₂ := (a*z)^3
    let k₃ := ((-1-a)*z)^3
    triangleInitialDet k₁ k₂ k₃ (c*k₁*(k₂-k₃)) (c*k₂*(k₃-k₁)) ≠ 0 := by
  dsimp only
  let k₁ := z^3
  let k₂ := (a*z)^3
  let k₃ := ((-1-a)*z)^3
  change triangleInitialDet k₁ k₂ k₃ (c*k₁*(k₂-k₃)) (c*k₂*(k₃-k₁)) ≠ 0
  have hfactor : triangleInitialDet k₁ k₂ k₃ (c*k₁*(k₂-k₃)) (c*k₂*(k₃-k₁)) =
      -(c^2*(k₁-k₂)*(k₁-k₃)*(k₂-k₃)*(k₁*k₂+k₁*k₃+k₂*k₃)) := by
    unfold triangleInitialDet
    ring
  have hpair : k₁*k₂+k₁*k₃+k₂*k₃ ≠ 0 := by
    let s := a^2*(1+a)^2
    let Q := (1+a+a^2)^3
    have hs : s ≠ 0 := mul_ne_zero (pow_ne_zero _ ha₀) (pow_ne_zero _ ha₁)
    have he : k₁*k₂+k₁*k₃+k₂*k₃ = z^6*(3*s-Q) := by
      dsimp [k₁,k₂,k₃,s,Q]; ring
    intro h
    rw [he] at h
    have hh := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)
    have hQ : Q = 3*s := by linear_combination -hh
    have hp : (Q-4*s)^2 - 7*s^2 = 0 := by
      dsimp [Q,s]; linear_combination ha
    rw [hQ] at hp
    have hs' : (-6 : K)*s^2 = 0 := by linear_combination hp
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hs) hs'
  rw [hfactor, neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) h₁₂) h₁₃) h₂₃) hpair

omit [CharZero K] in
/-- Cramer's rule for the two initial conservation equations. The second row
uses half of the minus acceleration differences. -/
theorem triangleInitial_solve {y₁ y₂ d₁ d₂ x₁ x₂ I U : K}
    (hd : y₁*d₂-y₂*d₁ ≠ 0)
    (hi : y₁*x₁+y₂*x₂ = I) (hu : d₁*x₁+d₂*x₂ = U) :
    x₁ = (I*d₂-y₂*U)/(y₁*d₂-y₂*d₁) ∧
    x₂ = (y₁*U-I*d₁)/(y₁*d₂-y₂*d₁) := by
  constructor
  · apply (eq_div_iff hd).2
    linear_combination d₂*hi-y₂*hu
  · apply (eq_div_iff hd).2
    linear_combination y₁*hu-d₁*hi

namespace FiniteInertialLaurentModel

variable [Algebra ℂ K] {M : FiniteInertialLaurentModel K}

theorem IsNontrueTriangle.initialDet_golden (h : M.IsNontrueTriangle) {a : K}
    (ha : a^2-a-1 = 0) (hz₁ : M.ntZ1 = (-1-a)*M.ntZ3) (hz₂ : M.ntZ2 = a*M.ntZ3)
    (hW : M.ntY1*M.ntX2-M.ntX1*M.ntY2 = 0) :
    triangleInitialDet (M.ntZ1^3) (M.ntZ2^3) (M.ntZ3^3) M.ntY1 M.ntY2 ≠ 0 := by
  obtain ⟨hx,_,_,hy,_,_,_,_,hz⟩ := h.leading_nonzero
  have ht := (h.golden_boundary ha hz₁ hz₂ hW).1
  have he : M.ntX2/(M.ntX1+M.ntX2) = a-1 := by
    dsimp only [inverseConicRatio, ntX1, ntX2] at ht ⊢
    simp only [HahnSeries.coeff_sub] at ht ⊢
    convert ht using 2; ring
  have hs : M.ntX1+M.ntX2 ≠ 0 := by
    obtain ⟨h₀,_,_⟩ := h.leading_relations
    have h₃ := h.leading_nonzero.2.2.1
    intro hz
    apply h₃
    linear_combination h₀ - hz
  have hk := (div_eq_iff hs).mp he
  have hx₂ : M.ntX2 = a*M.ntX1 := by
    linear_combination (a+1)*hk + (M.ntX1+M.ntX2)*ha
  have hy₂ : M.ntY2 = a*M.ntY1 := by
    apply mul_left_cancel₀ hx
    linear_combination -hW + M.ntY1*hx₂
  rw [hz₁,hz₂,hy₂]
  exact triangleInitialDet_golden ha hz hy

theorem IsNontrueTriangle.initialDet_independent (h : M.IsNontrueTriangle) {a c : K}
    (ha : ((1+a+a^2)^3-4*a^2*(1+a)^2)^2-7*a^4*(1+a)^4 = 0)
    (hz₂ : M.ntZ2 = a*M.ntZ1) (hz₃ : M.ntZ3 = (-1-a)*M.ntZ1)
    (h₁₂ : M.ntZ1^3-M.ntZ2^3 ≠ 0) (h₃₁ : M.ntZ3^3-M.ntZ1^3 ≠ 0)
    (h₂₃ : M.ntZ2^3-M.ntZ3^3 ≠ 0)
    (hc : c ≠ 0) (hy₁ : M.ntY1 = c*M.ntZ1^3*(M.ntZ2^3-M.ntZ3^3))
    (hy₂ : M.ntY2 = c*M.ntZ2^3*(M.ntZ3^3-M.ntZ1^3)) :
    triangleInitialDet (M.ntZ1^3) (M.ntZ2^3) (M.ntZ3^3) M.ntY1 M.ntY2 ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,hz₁,hz₂n,hz₃n⟩ := h.leading_nonzero
  have hn : a ≠ 0 := by intro he; simp [he] at hz₂; exact hz₂n hz₂
  have hn' : 1+a ≠ 0 := by
    intro he
    have he' : -1-a = 0 := by linear_combination -he
    rw [he',zero_mul] at hz₃
    exact hz₃n hz₃
  have h₁₃ := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h₃₁))
  rw [hy₁,hy₂,hz₂,hz₃]
  simp only [hz₂,hz₃] at h₁₂ h₁₃ h₂₃
  exact triangleInitialDet_independent ha hz₁ hc hn hn' h₁₂ h₁₃ h₂₃

/-- Coefficient of body i in the centered internal column. -/
noncomputable def triangleInternalCoeff (q : Fin 4 → LaurentSeries K) (i : Fin 3) (n : ℕ) : K :=
  (q i.castSucc).coeff (n : ℤ) + (q 3).coeff (n : ℤ)/3

/-- Coefficient of the exterior displacement from the internal center. -/
noncomputable def triangleExteriorCoeff (q : Fin 4 → LaurentSeries K) (n : ℕ) : K :=
  4*(q 3).coeff (n : ℤ)/3

omit [Algebra ℂ K] in
private theorem triangle_centered_pair (p q : Fin 4 → K)
    (hp : p 0+p 1+p 2+p 3 = 0) (hq : q 0+q 1+q 2+q 3 = 0) :
    p 0*q 0+p 1*q 1+p 2*q 2+p 3*q 3 =
      (p 0+p 3/3)*(q 0+q 3/3)+(p 1+p 3/3)*(q 1+q 3/3)+(p 2+p 3/3)*(q 2+q 3/3)
      + (3/4 : K)*((4*p 3/3)*(4*q 3/3)) := by
  linear_combination -(q 3/3)*hp - (p 3/3)*hq

omit [CharZero K] [Algebra ℂ K] in
private theorem triangle_q_coeff_sum {q : Fin 4 → LaurentSeries K}
    (hq : ∑ i, q i = 0) (n : ℤ) :
    (q 0).coeff n+(q 1).coeff n+(q 2).coeff n+(q 3).coeff n = 0 := by
  rw [Fin.sum_univ_four] at hq
  have h := congrArg (fun f : LaurentSeries K => f.coeff n) hq
  simpa only [HahnSeries.coeff_add,HahnSeries.coeff_zero] using h

private theorem triangle_minus_low (h : M.IsNontrueTriangle) (n : ℕ) (hn : n < 2) (i : Fin 3) :
    triangleInternalCoeff M.qM i n = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h₀,_,h₂⟩ := h.leading_relations
  have hlt : ((n : ℤ) : WithTop ℤ) < (2 : ℤ) := WithTop.coe_lt_coe.mpr (by omega)
  have h₁ := HahnSeries.coeff_eq_zero_of_lt_orderTop (hlt.trans_le h₀)
  have h₂' := HahnSeries.coeff_eq_zero_of_lt_orderTop (hlt.trans_le h₂)
  simp only [HahnSeries.coeff_sub] at h₁ h₂'
  have hs := triangle_q_coeff_sum M.sum_qM_eq_zero (n : ℤ)
  rcases (show i=0 ∨ i=1 ∨ i=2 from (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i) with rfl | rfl | rfl
  · change (M.qM 0).coeff _+(M.qM 3).coeff _/3 = 0
    linear_combination (1/3 : K)*(hs-h₁+h₂')
  · change (M.qM 1).coeff _+(M.qM 3).coeff _/3 = 0
    linear_combination (1/3 : K)*(hs+2*h₁+h₂')
  · change (M.qM 2).coeff _+(M.qM 3).coeff _/3 = 0
    linear_combination (1/3 : K)*(hs-h₁-2*h₂')

/-- The exact coefficient of inertia in the centered columns. -/
theorem triangle_inertia_coeff (M : FiniteInertialLaurentModel K) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1),
      ((∑ i : Fin 3, triangleInternalCoeff M.qP i j * triangleInternalCoeff M.qM i (n-j)) +
       (3/4 : K)*(triangleExteriorCoeff M.qP j * triangleExteriorCoeff M.qM (n-j)))) =
      if n = 0 then 1 else 0 := by
  have h := congrArg (fun f : LaurentSeries K => f.coeff (n:ℤ)) M.sum_qP_mul_qM_eq_one
  have hp (i : Fin 4) := coeff_mul_of_orderTop_ge (a := 0) (b := 0)
    (M.qP_orderTop_nonneg i) (M.qM_orderTop_nonneg i) n
  have h1 : (1 : LaurentSeries K).coeff (n:ℤ) = if n=0 then 1 else 0 := by
    rw [← map_one (HahnSeries.C : K →+* LaurentSeries K), HahnSeries.C_apply]
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero, HahnSeries.coeff_single_same, ↓reduceIte]
    · simp only [hn, ite_false]
      exact HahnSeries.coeff_single_of_ne (by exact_mod_cast hn)
  simp only [HahnSeries.coeff_sum,h1,zero_add] at h hp
  simp_rw [hp] at h
  rw [← h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, triangleInternalCoeff, triangleExteriorCoeff]
  exact (triangle_centered_pair (fun i => (M.qP i).coeff (j:ℤ))
    (fun i => (M.qM i).coeff ((n-j:ℕ):ℤ)) (triangle_q_coeff_sum M.sum_qP_eq_zero (j:ℤ))
    (triangle_q_coeff_sum M.sum_qM_eq_zero ((n-j:ℕ):ℤ))).symm

/-- The order-four inertia row is linear in the centered plus coefficient of order two. -/
theorem IsNontrueTriangle.initial_inertia (h : M.IsNontrueTriangle) :
    let X := triangleInternalCoeff M.qP
    let Y := fun i n => triangleInternalCoeff M.qM i (n+2)
    let A := triangleExteriorCoeff M.qP
    let B := triangleExteriorCoeff M.qM
    (∑ i : Fin 3, X i 2*Y i 0) =
      -(∑ i : Fin 3, (X i 0*Y i 2 + X i 1*Y i 1)) -
       (3/4 : K)*cauchySeq A B 4 := by
  dsimp only
  have hi := M.triangle_inertia_coeff 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.reduceAdd, triangle_minus_low h 0 (by decide), triangle_minus_low h 1 (by decide),
    mul_zero, Fin.sum_univ_three, Nat.reduceEqDiff, ite_false] at hi
  simp only [Fin.sum_univ_three, cauchySeq, finSum, Nat.reduceSub, Nat.reduceAdd]
  linear_combination hi

/-- The part of the second shifted reciprocal coefficient that uses the
plus coefficients only through orders zero and one. -/
noncomputable def trianglePotentialOffset (M : FiniteInertialLaurentModel K) (e : Fin 6) : K :=
  let ij := sqDistPair e
  let p := fun (n : ℤ) => (M.qP ij.2 - M.qP ij.1).coeff n
  let q := fun (n : ℤ) => (M.qM ij.2 - M.qM ij.1).coeff n
  let z := (M.r e).coeff (-1)
  (-1/2 : K)*z^3*(p 0*q 4+p 1*q 3) +
    (3/8 : K)*z^5*(p 0*q 3+p 1*q 2)^2

private theorem IsNontrueTriangle.initial_reciprocal (h : M.IsNontrueTriangle)
    (e : Fin 6) (he : (M.d e).order = 1) :
    let ij := sqDistPair e
    (M.r e).coeff 1 = M.trianglePotentialOffset e -
      (1/2 : K)*(M.r e).coeff (-1)^3*(M.qM ij.2-M.qM ij.1).coeff 2*
        (M.qP ij.2-M.qP ij.1).coeff 2 := by
  let z := (M.r e).coeff (-1)
  have hZ := (M.order_ZL_and_coeff e).2
  rw [he] at hZ
  norm_num at hZ
  change (M.ZL e).coeff 2 = (z ^ 2)⁻¹ at hZ
  have hz : z ≠ 0 := by
    have ho := (M.order_r_and_coeff e).1
    rw [he] at ho
    unfold z
    rw [← ho]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero e)
  have h₁ := M.signed_reciprocal_coeff e 1
  have h₂ := M.signed_reciprocal_coeff e 2
  dsimp only at h₁ h₂
  simp only [he, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h₁ h₂
  norm_num at h₁ h₂
  rw [hZ] at h₁ h₂
  have C₁ : (M.r e).coeff 0 = -(1/2 : K)*z^3*(M.ZL e).coeff 3 := by
    field_simp [hz] at h₁
    linear_combination (1/2 : K)*h₁
  rw [C₁] at h₂
  have C₂ : (M.r e).coeff 1 = -(1/2 : K)*z^3*(M.ZL e).coeff 4 +
      (3/8 : K)*z^5*((M.ZL e).coeff 3)^2 := by
    simp only [z] at hz h₂ ⊢
    field_simp [hz] at h₂
    linear_combination (1/8 : K)*h₂
  have s₁ := h.squared_jet e 1
  have s₂ := h.squared_jet e 2
  rw [he] at s₁ s₂
  simp only [triangleSquaredJet, cauchySeq, finSum, ← HahnSeries.coeff_sub] at s₁ s₂
  norm_num at s₁ s₂
  dsimp only [trianglePotentialOffset]
  rw [C₂, s₁, s₂]
  simp only [HahnSeries.coeff_sub, z]
  ring

/-- The order-one potential equation written on the three cyclic edges. -/
theorem IsNontrueTriangle.initial_potential (h : M.IsNontrueTriangle) :
    let P := M.qP
    let t₁ := (P 1-P 0).coeff 2
    let t₂ := (P 2-P 1).coeff 2
    let t₃ := (P 0-P 2).coeff 2
    (1/2 : K)*(M.ntZ1^3*M.ntY1*t₁ + M.ntZ2^3*M.ntY2*t₂ + M.ntZ3^3*M.ntY3*t₃) =
      M.trianglePotentialOffset 0 + M.trianglePotentialOffset 3 + M.trianglePotentialOffset 1 +
        ((M.r 2).coeff 1 + (M.r 4).coeff 1 + (M.r 5).coeff 1) := by
  have r₁ := h.initial_reciprocal 0 h.hd0
  have r₂ := h.initial_reciprocal 3 h.hd3
  have r₃ := h.initial_reciprocal 1 h.hd1
  dsimp only [sqDistPair, Matrix.cons_val] at r₁ r₂ r₃
  have hc := M.triangle_potential_coeff 1 (by decide)
  norm_num at hc
  dsimp only [ntZ1,ntZ2,ntZ3,ntY1,ntY2,ntY3]
  simp only [HahnSeries.coeff_sub] at r₁ r₂ r₃ ⊢
  linear_combination -hc+r₁+r₂+r₃

/-- The two conservation equations fix the centered plus coefficient of order
two in both profiles. The middle body's coefficient follows by centering. -/
theorem IsNontrueTriangle.initial_plus (h : M.IsNontrueTriangle)
    (hd : triangleInitialDet (M.ntZ1^3) (M.ntZ2^3) (M.ntZ3^3) M.ntY1 M.ntY2 ≠ 0) :
    let X := triangleInternalCoeff M.qP
    let Y := fun i n => triangleInternalCoeff M.qM i (n+2)
    let A := triangleExteriorCoeff M.qP
    let B := triangleExteriorCoeff M.qM
    let y₁ := M.ntY1
    let y₂ := M.ntY2
    let y₃ := M.ntY3
    let d₁ := (-2*M.ntZ1^3*y₁ + M.ntZ2^3*y₂ + M.ntZ3^3*y₃)/2
    let d₂ := (-2*M.ntZ2^3*y₂ + M.ntZ3^3*y₃ + M.ntZ1^3*y₁)/2
    let I := (∑ i : Fin 3, (X i 0*Y i 2+X i 1*Y i 1)) + (3/4 : K)*cauchySeq A B 4
    let U := M.trianglePotentialOffset 0 + M.trianglePotentialOffset 3 + M.trianglePotentialOffset 1 +
        ((M.r 2).coeff 1 + (M.r 4).coeff 1 + (M.r 5).coeff 1)
    X 0 2 = (I*d₂-y₂*U)/(y₁*d₂-y₂*d₁) ∧
    -X 2 2 = (y₁*U-I*d₁)/(y₁*d₂-y₂*d₁) := by
  dsimp only
  apply triangleInitial_solve
  · have hy := h.leading_relations.2.1
    have he :
        M.ntY1*((-2*M.ntZ2^3*M.ntY2+M.ntZ3^3*M.ntY3+M.ntZ1^3*M.ntY1)/2) -
        M.ntY2*((-2*M.ntZ1^3*M.ntY1+M.ntZ2^3*M.ntY2+M.ntZ3^3*M.ntY3)/2) =
        triangleInitialDet (M.ntZ1^3) (M.ntZ2^3) (M.ntZ3^3) M.ntY1 M.ntY2 / 2 := by
      unfold triangleInitialDet
      linear_combination (M.ntZ3^3*(M.ntY1-M.ntY2)/2)*hy
    rw [he]
    exact div_ne_zero hd (by norm_num)
  · have hi := h.initial_inertia
    have hc := triangle_q_coeff_sum M.sum_qP_eq_zero 2
    simp only [Fin.sum_univ_three, triangleInternalCoeff, ntY1, ntY2, HahnSeries.coeff_sub] at hi ⊢
    norm_num [show (0 : Fin 3).castSucc = 0 by decide, show (1 : Fin 3).castSucc = 1 by decide,
      show (2 : Fin 3).castSucc = 2 by decide] at hi ⊢
    linear_combination -hi + ((M.qM 1).coeff 2+(M.qM 3).coeff 2/3)*hc
  · have hu := h.initial_potential
    have hc := triangle_q_coeff_sum M.sum_qP_eq_zero 2
    simp only [triangleInternalCoeff,HahnSeries.coeff_sub] at hu ⊢
    norm_num [show (0 : Fin 3).castSucc = 0 by decide, show (2 : Fin 3).castSucc = 2 by decide]
    linear_combination hu -
        ((M.ntZ1^3*M.ntY1-M.ntZ2^3*M.ntY2)/2)*hc

private theorem IsNontrueTriangle.exterior_first (h : M.IsNontrueTriangle)
    {q : Fin 4 → LaurentSeries K} (hq : q ∈ [M.qP,M.qM]) :
    triangleExteriorCoeff q 1 = 0 := by
  have hr (e : Fin 6) (he : (M.d e).order = 0) : (M.r e).coeff (-1) = 0 := by
    have ho : (M.r e).orderTop = (0 : ℤ) := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1,he]
      norm_num
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [ho]; decide)
  have H := h.newton_coeff 3 0 q hq
  rw [show Finset.univ.erase (3 : Fin 4) = {0,1,2} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton] at H
  simp only [triangleForceCoeff,cauchySeq,finSum,Nat.cast_zero,add_zero, Nat.sub_zero,
    show edgeOfPair 3 0 = 2 by rfl, show edgeOfPair 3 1 = 4 by rfl, show edgeOfPair 3 2 = 5 by rfl,
    hr 2 h.hd2,hr 4 h.hd4,hr 5 h.hd5,zero_mul] at H
  dsimp only [triangleExteriorCoeff]
  norm_num at H ⊢
  rw [H]

private theorem IsNontrueTriangle.coeff_pos_mul_Dt (h : M.IsNontrueTriangle)
    (f g : LaurentSeries K) (hf : 0 ≤ f.orderTop) (hg : 0 ≤ g.orderTop) :
    (f*M.Dt g).coeff 0 = f.coeff 0*g.coeff 2 + (1/2 : K)*f.coeff 1*g.coeff 1 := by
  have hh : ((-1 : ℤ) : WithTop ℤ) ≤ (M.Dt g).orderTop := by
    rw [le_orderTop_iff_coeff_eq_zero]
    intro n hn
    have hlt : n < -1 := hn
    rw [h.hnorm.coeff_Dt,h.hm_t]
    by_cases he : n+2 = 0
    · simp [he]
    · have hz : g.coeff (n+2) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : n+2 < (0:ℤ))).trans_le hg)
      rw [hz,mul_zero]
  have hc := coeff_mul_of_orderTop_ge (a := 0) (b := -1) hf hh 1
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hc
  norm_num at hc
  rw [h.hnorm.coeff_Dt,h.hnorm.coeff_Dt,h.hm_t] at hc
  norm_num at hc
  linear_combination hc

/-- Constant angular momentum gives the signed velocity equation in the exterior
coordinates. The radial velocity equation comes from the degree-two inertia row. -/
theorem IsNontrueTriangle.exterior_velocity (h : M.IsNontrueTriangle) :
    let A := triangleExteriorCoeff M.qP
    let B := triangleExteriorCoeff M.qM
    let C := ∑ i : Fin 3, triangleInternalCoeff M.qP i 0 * triangleInternalCoeff M.qM i 2
    let w := algebraMap ℂ K Complex.I * algebraMap ℂ K (M.L0 : ℂ)
    (3/4 : K)*B 0*A 2 = w ∧ (3/4 : K)*A 0*B 2 = -C-w := by
  dsimp only
  have hP := h.exterior_first (q := M.qP) (by simp)
  have hM := h.exterior_first (q := M.qM) (by simp)
  have hI := M.triangle_inertia_coeff 2
  norm_num [Finset.sum_range_succ, triangle_minus_low h 0 (by decide),
    triangle_minus_low h 1 (by decide), hP,hM] at hI
  have hAng :
      (∑ i : Fin 4, (M.qP i * M.Dt (M.qM i) - M.qM i * M.Dt (M.qP i))) =
        -2 * HahnSeries.C (algebraMap ℂ K Complex.I) *
          HahnSeries.C (algebraMap ℂ K (M.L0 : ℂ)) := M.hAngMom
  have hA := congrArg (fun f : LaurentSeries K => f.coeff 0) hAng
  change (∑ i : Fin 4, (M.qP i * M.Dt (M.qM i) - M.qM i * M.Dt (M.qP i))).coeff 0 = _ at hA
  simp only [HahnSeries.coeff_sum,HahnSeries.coeff_sub,
    fun i => h.coeff_pos_mul_Dt _ _ (M.qP_orderTop_nonneg i) (M.qM_orderTop_nonneg i),
    fun i => h.coeff_pos_mul_Dt _ _ (M.qM_orderTop_nonneg i) (M.qP_orderTop_nonneg i)] at hA
  have hR (x y : K) :
      ((-2 : LaurentSeries K)*HahnSeries.C x*HahnSeries.C y).coeff 0 = -2*x*y := by
    rw [← map_ofNat (HahnSeries.C : K →+* LaurentSeries K) 2,
      ← map_neg, ← map_mul, ← map_mul, HahnSeries.C_apply,HahnSeries.coeff_single_same]
  rw [hR] at hA
  have he (m n : ℕ) :=
    triangle_centered_pair (fun i => (M.qP i).coeff (m:ℤ)) (fun i => (M.qM i).coeff (n:ℤ))
      (triangle_q_coeff_sum M.sum_qP_eq_zero (m:ℤ)) (triangle_q_coeff_sum M.sum_qM_eq_zero (n:ℤ))
  have e₁ := he 0 2
  have e₂ := he 2 0
  change _ = triangleInternalCoeff M.qP 0 0 * triangleInternalCoeff M.qM 0 2 +
    triangleInternalCoeff M.qP 1 0 * triangleInternalCoeff M.qM 1 2 +
    triangleInternalCoeff M.qP 2 0 * triangleInternalCoeff M.qM 2 2 +
    (3/4 : K)*(triangleExteriorCoeff M.qP 0 * triangleExteriorCoeff M.qM 2) at e₁
  change _ = triangleInternalCoeff M.qP 0 2 * triangleInternalCoeff M.qM 0 0 +
    triangleInternalCoeff M.qP 1 2 * triangleInternalCoeff M.qM 1 0 +
    triangleInternalCoeff M.qP 2 2 * triangleInternalCoeff M.qM 2 0 +
    (3/4 : K)*(triangleExteriorCoeff M.qP 2 * triangleExteriorCoeff M.qM 0) at e₂
  simp only [triangle_minus_low h 0 (by decide),mul_zero,zero_add] at e₂
  simp only [Fin.sum_univ_four] at hA
  norm_num at e₁ e₂
  simp only [Fin.sum_univ_three] at hI ⊢
  constructor
  · linear_combination (1/2 : K)*(hI-hA+e₁-e₂)
  · linear_combination (1/2 : K)*(hI+hA-e₁+e₂)

/-- The signed third exterior length supplies the nonzero scale parameter.
The centered exterior coordinates and leading reciprocals are recovered
from the slope and this scale. -/
theorem IsNontrueTriangle.exterior_chart (h : M.IsNontrueTriangle) :
    let X := fun i => triangleInternalCoeff M.qP i 0
    let a := triangleExteriorCoeff M.qP 0
    let b := triangleExteriorCoeff M.qM 0
    let H := (M.d 5).coeff 0
    let c := (X 2-X 0)/(X 2-X 1)
    let s := M.exteriorSlope
    let u := (2*c*s-c*s^2-1)/(1-c*s^2)
    let v := (1+c*s^2-2*s)/(1-c*s^2)
    H ≠ 0 ∧ a*b = 4/3 ∧ 1-c*s^2 ≠ 0 ∧
    b = H^2*(u^2-1)/(X 2-X 0) ∧ a = X 2+H^2/b ∧
    (M.r 2).coeff 0 = (H*u)⁻¹ ∧ (M.r 4).coeff 0 = (H*v)⁻¹ ∧
    (M.r 5).coeff 0 = H⁻¹ := by
  dsimp only
  let x := fun i => triangleInternalCoeff M.qP i 0
  let a := triangleExteriorCoeff M.qP 0
  let b := triangleExteriorCoeff M.qM 0
  let l := fun e => (M.d e).coeff 0
  have hb (i : Fin 3) : b = (M.qM 3).coeff 0-(M.qM i.castSucc).coeff 0 := by
    have hc := triangle_minus_low h 0 (by decide) i
    simp only [triangleExteriorCoeff, triangleInternalCoeff,Nat.cast_zero,b] at hc ⊢
    linear_combination hc
  have hx (i j : Fin 3) : x i-x j = (M.qP i.castSucc - M.qP j.castSucc).coeff 0 := by
    simp only [x,triangleInternalCoeff,Nat.cast_zero,HahnSeries.coeff_sub]
    ring
  have ha (i : Fin 3) : a-x i = (M.qP 3).coeff 0-(M.qP i.castSucc).coeff 0 := by
    simp only [x,a,triangleExteriorCoeff,triangleInternalCoeff,Nat.cast_zero]
    ring
  have hlen (e : Fin 6) (he : (M.d e).order = 0) : l e ≠ 0 := by
    dsimp only [l]
    rw [← he]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.d_ne_zero e)
  have hI := M.triangle_inertia_coeff 0
  simp only [Finset.sum_range_one,Nat.sub_zero,triangle_minus_low h 0 (by decide),mul_zero,
    Fin.sum_univ_three,add_zero,zero_add,ite_true] at hI
  have hab : a*b = (4/3 : K) := by
    change (3/4 : K)*(a*b) = 1 at hI
    linear_combination (4/3 : K)*hI
  have hne₁ : x 0 ≠ x 1 := Ne.symm (sub_ne_zero.mp ((hx 1 0).symm ▸ h.hqP0_ne))
  have hne₂ : x 2 ≠ x 0 := sub_ne_zero.mp ((hx 2 0).symm ▸ h.hqP1_ne)
  have hne₃ : x 2 ≠ x 1 := sub_ne_zero.mp ((hx 2 1).symm ▸ h.hqP3_ne)
  have h₁ : (a-x 0)*b = (l 2)^2 := by
    rw [ha 0,hb 0]
    exact M.exterior_distance_coeff_zero 2 h.hd2
  have h₂ : (a-x 1)*b = (l 4)^2 := by
    rw [ha 1,hb 1]
    exact M.exterior_distance_coeff_zero 4 h.hd4
  have h₃ : (a-x 2)*b = (l 5)^2 := by
    rw [ha 2,hb 2]
    exact M.exterior_distance_coeff_zero 5 h.hd5
  have hH := hlen 5 h.hd5
  obtain ⟨_,_,_,hd,hu,hv,hb',ha'⟩ := exterior_distance_chart hne₁ hne₂ hne₃ hH h₁ h₂ h₃
  change l 2/l 5 = _ at hu
  change l 4/l 5 = _ at hv
  have hr (e : Fin 6) (he : (M.d e).order = 0) : (M.r e).coeff 0 = (l e)⁻¹ := by
    simpa only [he,neg_zero] using (M.order_r_and_coeff e).2
  unfold exteriorSlope
  refine ⟨hH,hab,hd,?_,ha',?_,?_,hr 5 h.hd5⟩
  · rw [← hu]
    exact hb'
  · rw [← hu,hr 2 h.hd2, mul_comm, div_mul_cancel₀ _ hH]
  · rw [← hv,hr 4 h.hd4, mul_comm, div_mul_cancel₀ _ hH]

/-- Every surviving profile has a labeling on which the exterior chart and
the order-two solve both apply. -/
theorem IsNontrueTriangle.exists_regular_initial_data [IsAlgClosed K] (h : M.IsNontrueTriangle) :
    ∃ N : FiniteInertialLaurentModel K,
      N.IsNontrueTriangle ∧ N.U0 = M.U0 ∧ N.L0 = M.L0 ∧
      triangleInitialDet (N.ntZ1^3) (N.ntZ2^3) (N.ntZ3^3) N.ntY1 N.ntY2 ≠ 0 ∧
      triangleBoundary 1 N.inverseConicRatio (4*(1+N.inverseConicRatio)/3) N.exteriorSlope ≠ 0 := by
  rcases h.golden_or_indep_profile with ⟨N,a,hN,hU,hL,ha,hz₁,hz₂,hW⟩ |
    ⟨a,ha,hz₂,hz₃,_,h₂₃,h₃₁,h₁₂,c,hc,hy₁,hy₂,_⟩
  · exact ⟨N,hN,hU,hL,hN.initialDet_golden ha hz₁ hz₂ hW,hN.boundary_ne_zero⟩
  · exact ⟨M,h,rfl,rfl,h.initialDet_independent ha hz₂ hz₃ h₁₂ h₃₁ h₂₃ hc hy₁ hy₂,
      h.boundary_ne_zero⟩

end FiniteInertialLaurentModel
end Saari.EqualMass
