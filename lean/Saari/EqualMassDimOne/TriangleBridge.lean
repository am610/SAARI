import Saari.EqualMassDimOne.TriangleMarch

/-!
# Equal-Mass: The Model-to-March Bridge (`0 sorry`)

The dictionary between a nontrue-triangle Laurent model and the march
relations of `Saari.EqualMassDimOne.TriangleMarch`:

* the cyclic interior edges `(0,1), (1,2), (2,0)` are the model edges
  `0, 3, 1`; the exterior edge of interior body `i` is the model edge
  `2, 4, 5`;
* the interior plus column `X i n = triangleInternalCoeff N.qP i n`, the
  interior minus column `Y i n = triangleInternalCoeff N.qM i (n+2)`,
  the exterior columns `Wp = triangleExteriorCoeff N.qP`,
  `Wm = triangleExteriorCoeff N.qM`;
* the model's Newton force coefficients split into the march's interior and
  exterior forces through the shift lemmas of the march module.
-/

open scoped LaurentSeries

namespace Saari.EqualMass
namespace FiniteInertialLaurentModel

variable {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
  {N : FiniteInertialLaurentModel K}

/-! ## Edge bookkeeping -/

/-- The model edge of the cyclic interior edge `(0,1), (1,2), (2,0)`. -/
def cycEdge : Fin 3 → Fin 6 := ![0, 3, 1]

/-- The model exterior edge of interior body `i` (the edge to the fourth
body). -/
def extEdge : Fin 3 → Fin 6 := ![2, 4, 5]

lemma cycEdge_of_pairEdge (i j : Fin 3) (hij : i ≠ j) :
    edgeOfPair i.castSucc j.castSucc = cycEdge (pairEdge i j) := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals rfl

lemma extEdge_of_pairEdge (i : Fin 3) :
    edgeOfPair i.castSucc 3 = extEdge i := by
  fin_cases i <;> rfl

/-! ## The column dictionary -/

lemma qP_int_diff (i j : Fin 3) (m : ℕ) :
    (N.qP j.castSucc).coeff m - (N.qP i.castSucc).coeff m =
      triangleInternalCoeff N.qP j m - triangleInternalCoeff N.qP i m := by
  simp only [triangleInternalCoeff]
  ring

lemma qP_ext_sub (i : Fin 3) (m : ℕ) :
    (N.qP 3).coeff m - (N.qP i.castSucc).coeff m =
      triangleExteriorCoeff N.qP m - triangleInternalCoeff N.qP i m := by
  simp only [triangleInternalCoeff, triangleExteriorCoeff]
  ring

lemma qP_int_sub (i : Fin 3) (m : ℕ) :
    (N.qP i.castSucc).coeff m - (N.qP 3).coeff m =
      triangleInternalCoeff N.qP i m - triangleExteriorCoeff N.qP m := by
  simp only [triangleInternalCoeff, triangleExteriorCoeff]
  ring

private theorem qM_coeff_sum_eq (n : ℤ) :
    (N.qM 0).coeff n + (N.qM 1).coeff n + (N.qM 2).coeff n + (N.qM 3).coeff n = 0 := by
  have h := congrArg (fun f : LaurentSeries K => f.coeff n) N.sum_qM_eq_zero
  rw [Fin.sum_univ_four] at h
  simpa only [HahnSeries.coeff_add, HahnSeries.coeff_zero] using h

/-- The centered minus column vanishes below absolute order two. -/
private theorem qM_low_zero (hN : N.IsNontrueTriangle) (n : ℕ) (hn : n < 2) (i : Fin 3) :
    (N.qM i.castSucc).coeff (n : ℤ) + (N.qM 3).coeff (n : ℤ) / 3 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h10, _, h02⟩ := hN.leading_relations
  have hlt : ((n : ℤ) : WithTop ℤ) < (2 : ℤ) := WithTop.coe_lt_coe.mpr (by omega)
  have hc10 := HahnSeries.coeff_eq_zero_of_lt_orderTop (hlt.trans_le h10)
  have hc02 := HahnSeries.coeff_eq_zero_of_lt_orderTop (hlt.trans_le h02)
  simp only [HahnSeries.coeff_sub] at hc10 hc02
  have hs := qM_coeff_sum_eq (N := N) (n : ℤ)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl | rfl | rfl
  · change (N.qM 0).coeff _ + (N.qM 3).coeff _ / 3 = 0
    linear_combination (1/3 : K)*(hs - hc10 + hc02)
  · change (N.qM 1).coeff _ + (N.qM 3).coeff _ / 3 = 0
    linear_combination (1/3 : K)*(hs + 2*hc10 + hc02)
  · change (N.qM 2).coeff _ + (N.qM 3).coeff _ / 3 = 0
    linear_combination (1/3 : K)*(hs - hc10 - 2*hc02)

/-- The centered minus column splits into the shifted march column and the
exterior column. -/
theorem qM_coeff_split (hN : N.IsNontrueTriangle) (i : Fin 3) (n : ℕ) :
    (N.qM i.castSucc).coeff n + (N.qM 3).coeff n / 3 =
      if 2 ≤ n then triangleInternalCoeff N.qM i ((n-2)+2) else 0 := by
  split
  · next h => rw [show (n-2:ℕ)+2 = n from by omega]; rfl
  · next h => exact qM_low_zero hN n (by omega) i

/-- The exterior minus difference of the model is the march's `dWm`. -/
theorem qM_ext_diff (hN : N.IsNontrueTriangle) (i : Fin 3) (m : ℕ) :
    (N.qM 3).coeff m - (N.qM i.castSucc).coeff m =
      dWm (fun i n => triangleInternalCoeff N.qM i (n+2))
        (triangleExteriorCoeff N.qM) i m := by
  have hs := qM_coeff_split hN i m
  have he : triangleExteriorCoeff N.qM m = 4*(N.qM 3).coeff m/3 := rfl
  show (N.qM 3).coeff m - (N.qM i.castSucc).coeff m =
    triangleExteriorCoeff N.qM m
      - (if 2 ≤ m then triangleInternalCoeff N.qM i ((m-2)+2) else 0)
  rw [he]
  linear_combination -hs

/-- The interior minus difference of the model is the double shift of the
march's shifted minus difference. -/
theorem qM_int_diff (hN : N.IsNontrueTriangle) (i j : Fin 3) :
    (fun m : ℕ => (N.qM j.castSucc).coeff m - (N.qM i.castSucc).coeff m) =
      shiftSeq (shiftSeq
        (fun m => triangleInternalCoeff N.qM j (m+2)
          - triangleInternalCoeff N.qM i (m+2))) := by
  funext m
  match m with
  | 0 =>
      have h0 := qM_low_zero hN 0 (by decide) j
      have h1 := qM_low_zero hN 0 (by decide) i
      show (N.qM j.castSucc).coeff 0 - (N.qM i.castSucc).coeff 0 = 0
      linear_combination h0 - h1
  | 1 =>
      have h0 := qM_low_zero hN 1 (by decide) j
      have h1 := qM_low_zero hN 1 (by decide) i
      show (N.qM j.castSucc).coeff 1 - (N.qM i.castSucc).coeff 1 = 0
      linear_combination h0 - h1
  | m+2 =>
      show (N.qM j.castSucc).coeff (m+2) - (N.qM i.castSucc).coeff (m+2) =
        triangleInternalCoeff N.qM j (m+2) - triangleInternalCoeff N.qM i (m+2)
      simp only [triangleInternalCoeff]
      push_cast
      ring

omit [CharZero K] [Algebra ℂ K] in
/-- Negating both factors of a Cauchy sum leaves it unchanged. -/
lemma cauchySeq_neg_neg (a b : ℕ → K) (d : ℕ) :
    cauchySeq (fun m => -a m) (fun m => -b m) d = cauchySeq a b d := by
  simp only [cauchySeq, finSum_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

lemma qM_int_diff_succ (i j : Fin 3) (m : ℕ) :
    (N.qM j.castSucc).coeff ((2:ℤ)+(m:ℤ)) - (N.qM i.castSucc).coeff ((2:ℤ)+(m:ℤ)) =
      triangleInternalCoeff N.qM j (m+2) - triangleInternalCoeff N.qM i (m+2) := by
  have hc : ((2:ℤ)+(m:ℤ)) = ((m+2 : ℕ) : ℤ) := by push_cast; ring
  rw [hc]
  simp only [triangleInternalCoeff]
  push_cast
  ring

/-- The march interior squared-distance jet is the model's shifted squared
distance on the cyclic edge's model edge. -/
theorem SInt_eq_sqDistJet (e : Fin 3) :
    SInt (triangleInternalCoeff N.qP)
        (fun i n => triangleInternalCoeff N.qM i (n+2)) e =
      N.triangleSquaredJet (cycEdge e) 1 := by
  have hf (i j : Fin 3) :
      (fun r : ℕ => triangleInternalCoeff N.qP j r - triangleInternalCoeff N.qP i r) =
        (fun r : ℕ => (N.qP j.castSucc).coeff (r:ℤ) - (N.qP i.castSucc).coeff (r:ℤ)) :=
    funext fun r => (qP_int_diff i j r).symm
  have hg (i j : Fin 3) :
      (fun r : ℕ => triangleInternalCoeff N.qM j (r+2) - triangleInternalCoeff N.qM i (r+2)) =
        (fun r : ℕ => (N.qM j.castSucc).coeff ((2:ℤ)+(r:ℤ))
          - (N.qM i.castSucc).coeff ((2:ℤ)+(r:ℤ))) :=
    funext fun r => (qM_int_diff_succ i j r).symm
  funext m
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
    (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl
  · show cauchySeq (fun r => triangleInternalCoeff N.qP 1 r - triangleInternalCoeff N.qP 0 r)
        (fun r => triangleInternalCoeff N.qM 1 (r+2) - triangleInternalCoeff N.qM 0 (r+2)) m =
      cauchySeq (fun j => (N.qP 1).coeff (j:ℤ) - (N.qP 0).coeff (j:ℤ))
        (fun j => (N.qM 1).coeff ((2:ℤ)+(j:ℤ)) - (N.qM 0).coeff ((2:ℤ)+(j:ℤ))) m
    rw [hf 0 1, hg 0 1]
    rfl
  · show cauchySeq (fun r => triangleInternalCoeff N.qP 2 r - triangleInternalCoeff N.qP 1 r)
        (fun r => triangleInternalCoeff N.qM 2 (r+2) - triangleInternalCoeff N.qM 1 (r+2)) m =
      cauchySeq (fun j => (N.qP 2).coeff (j:ℤ) - (N.qP 1).coeff (j:ℤ))
        (fun j => (N.qM 2).coeff ((2:ℤ)+(j:ℤ)) - (N.qM 1).coeff ((2:ℤ)+(j:ℤ))) m
    rw [hf 1 2, hg 1 2]
    rfl
  · show cauchySeq (fun r => triangleInternalCoeff N.qP 0 r - triangleInternalCoeff N.qP 2 r)
        (fun r => triangleInternalCoeff N.qM 0 (r+2) - triangleInternalCoeff N.qM 2 (r+2)) m =
      cauchySeq (fun j => (N.qP 2).coeff (j:ℤ) - (N.qP 0).coeff (j:ℤ))
        (fun j => (N.qM 2).coeff ((2:ℤ)+(j:ℤ)) - (N.qM 0).coeff ((2:ℤ)+(j:ℤ))) m
    rw [hf 2 0, hg 2 0]
    have hnn : cauchySeq (fun r : ℕ => (N.qP 2).coeff (r:ℤ) - (N.qP 0).coeff (r:ℤ))
        (fun r : ℕ => (N.qM 2).coeff ((2:ℤ)+(r:ℤ)) - (N.qM 0).coeff ((2:ℤ)+(r:ℤ))) m =
      cauchySeq (fun r : ℕ => (N.qP 0).coeff (r:ℤ) - (N.qP 2).coeff (r:ℤ))
        (fun r : ℕ => (N.qM 0).coeff ((2:ℤ)+(r:ℤ)) - (N.qM 2).coeff ((2:ℤ)+(r:ℤ))) m := by
      rw [show (fun r : ℕ => (N.qP 0).coeff (r:ℤ) - (N.qP 2).coeff (r:ℤ)) =
          (fun (r : ℕ) => -((N.qP 2).coeff (r:ℤ) - (N.qP 0).coeff (r:ℤ))) from by
            funext r; ring,
        show (fun r : ℕ => (N.qM 0).coeff ((2:ℤ)+(r:ℤ)) - (N.qM 2).coeff ((2:ℤ)+(r:ℤ))) =
          (fun (r : ℕ) => -((N.qM 2).coeff ((2:ℤ)+(r:ℤ)) - (N.qM 0).coeff ((2:ℤ)+(r:ℤ)))) from by
            funext r; ring,
        cauchySeq_neg_neg]
    rw [hnn]
    rfl

/-- The march exterior squared-distance jet is the model's squared distance
on the exterior edge. -/
theorem SExt_eq_sqDistJet (hN : N.IsNontrueTriangle) (i : Fin 3) :
    SExt (triangleInternalCoeff N.qP) (fun i n => triangleInternalCoeff N.qM i (n+2))
        (triangleExteriorCoeff N.qP) (triangleExteriorCoeff N.qM) i =
      N.triangleSquaredJet (extEdge i) 0 := by
  funext m
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl | rfl | rfl
  · have hjet : N.triangleSquaredJet (extEdge 0) 0 m =
      cauchySeq (fun j => (N.qP 3).coeff (j:ℤ) - (N.qP 0).coeff (j:ℤ))
        (fun j => (N.qM 3).coeff ((0:ℤ)+(j:ℤ)) - (N.qM 0).coeff ((0:ℤ)+(j:ℤ))) m := rfl
    have hf0 : (fun r : ℕ => triangleExteriorCoeff N.qP r - triangleInternalCoeff N.qP 0 r) =
        (fun r : ℕ => (N.qP 3).coeff (r:ℤ) - (N.qP 0).coeff (r:ℤ)) :=
      funext fun r => (qP_ext_sub (N := N) 0 r).symm
    have hg0 : (fun r : ℕ => (N.qM 3).coeff ((0:ℤ)+(r:ℤ)) - (N.qM 0).coeff ((0:ℤ)+(r:ℤ))) =
        (fun r : ℕ => dWm (fun i n => triangleInternalCoeff N.qM i (n+2))
          (triangleExteriorCoeff N.qM) 0 r) := by
      funext r
      rw [show (0:ℤ)+((r:ℕ):ℤ) = ((r:ℕ):ℤ) from Int.zero_add _]
      exact qM_ext_diff hN 0 r
    show cauchySeq (fun r => triangleExteriorCoeff N.qP r - triangleInternalCoeff N.qP 0 r)
        (fun r => dWm (fun i n => triangleInternalCoeff N.qM i (n+2))
          (triangleExteriorCoeff N.qM) 0 r) m = _
    rw [hjet, hf0, hg0]
  · have hjet : N.triangleSquaredJet (extEdge 1) 0 m =
      cauchySeq (fun j => (N.qP 3).coeff (j:ℤ) - (N.qP 1).coeff (j:ℤ))
        (fun j => (N.qM 3).coeff ((0:ℤ)+(j:ℤ)) - (N.qM 1).coeff ((0:ℤ)+(j:ℤ))) m := rfl
    have hf1 : (fun r : ℕ => triangleExteriorCoeff N.qP r - triangleInternalCoeff N.qP 1 r) =
        (fun r : ℕ => (N.qP 3).coeff (r:ℤ) - (N.qP 1).coeff (r:ℤ)) :=
      funext fun r => (qP_ext_sub (N := N) 1 r).symm
    have hg1 : (fun r : ℕ => (N.qM 3).coeff ((0:ℤ)+(r:ℤ)) - (N.qM 1).coeff ((0:ℤ)+(r:ℤ))) =
        (fun r : ℕ => dWm (fun i n => triangleInternalCoeff N.qM i (n+2))
          (triangleExteriorCoeff N.qM) 1 r) := by
      funext r
      rw [show (0:ℤ)+((r:ℕ):ℤ) = ((r:ℕ):ℤ) from Int.zero_add _]
      exact qM_ext_diff hN 1 r
    show cauchySeq (fun r => triangleExteriorCoeff N.qP r - triangleInternalCoeff N.qP 1 r)
        (fun r => dWm (fun i n => triangleInternalCoeff N.qM i (n+2))
          (triangleExteriorCoeff N.qM) 1 r) m = _
    rw [hjet, hf1, hg1]
  · have hjet : N.triangleSquaredJet (extEdge 2) 0 m =
      cauchySeq (fun j => (N.qP 3).coeff (j:ℤ) - (N.qP 2).coeff (j:ℤ))
        (fun j => (N.qM 3).coeff ((0:ℤ)+(j:ℤ)) - (N.qM 2).coeff ((0:ℤ)+(j:ℤ))) m := rfl
    have hf2 : (fun r : ℕ => triangleExteriorCoeff N.qP r - triangleInternalCoeff N.qP 2 r) =
        (fun r : ℕ => (N.qP 3).coeff (r:ℤ) - (N.qP 2).coeff (r:ℤ)) :=
      funext fun r => (qP_ext_sub (N := N) 2 r).symm
    have hg2 : (fun r : ℕ => (N.qM 3).coeff ((0:ℤ)+(r:ℤ)) - (N.qM 2).coeff ((0:ℤ)+(r:ℤ))) =
        (fun r : ℕ => dWm (fun i n => triangleInternalCoeff N.qM i (n+2))
          (triangleExteriorCoeff N.qM) 2 r) := by
      funext r
      rw [show (0:ℤ)+((r:ℕ):ℤ) = ((r:ℕ):ℤ) from Int.zero_add _]
      exact qM_ext_diff hN 2 r
    show cauchySeq (fun r => triangleExteriorCoeff N.qP r - triangleInternalCoeff N.qP 2 r)
        (fun r => dWm (fun i n => triangleInternalCoeff N.qM i (n+2))
          (triangleExteriorCoeff N.qM) 2 r) m = _
    rw [hjet, hf2, hg2]

/-! ## The interior initial data and reciprocal jets -/

/-- The interior initial data carried by the model: the three cyclic leading
reciprocals and the two centered leading columns. -/
noncomputable def triInitOf (N : FiniteInertialLaurentModel K) : TriInit K where
  z1 := (N.r 0).coeff (-1)
  z2 := (N.r 3).coeff (-1)
  z3 := (N.r 1).coeff (-1)
  X0 := fun i => triangleInternalCoeff N.qP i 0
  Y0 := fun i => triangleInternalCoeff N.qM i 2

lemma triInitOf_zOf (e : Fin 3) :
    (triInitOf N).zOf e = (N.r (cycEdge e)).coeff (-1) := by
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
    (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl <;> rfl

lemma cycEdge_order (hN : N.IsNontrueTriangle) (e : Fin 3) :
    (N.d (cycEdge e)).order = 1 := by
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
    (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl
  · exact hN.hd0
  · exact hN.hd3
  · exact hN.hd1

private theorem r_eq_jet (hN : N.IsNontrueTriangle) (e : Fin 6) (k : ℤ)
    (hk : (N.d e).order = k) (j : ℕ) :
    (N.r e).coeff (-k+(j:ℤ)) =
      triangleReciprocalJet ((N.r e).coeff (-k)) (N.triangleSquaredJet e k) j := by
  subst k
  simpa only [hN.squared_jet] using N.signed_reciprocal_eq_jet e j

/-- The march interior reciprocal jet is the model's signed reciprocal on the
cyclic edge's model edge. -/
theorem rIntJet_eq (hN : N.IsNontrueTriangle) (e : Fin 3) (m : ℕ) :
    rIntJet (triInitOf N) (triangleInternalCoeff N.qP)
        (fun i n => triangleInternalCoeff N.qM i (n+2)) e m =
      (N.r (cycEdge e)).coeff (-1+(m:ℤ)) := by
  have h := r_eq_jet hN (cycEdge e) 1 (cycEdge_order hN e) m
  rw [← triInitOf_zOf e, ← SInt_eq_sqDistJet e] at h
  exact h.symm

/-! ## The exterior chart identification -/

/-- The conic ratio is nonzero at a nontrue triangle. -/
theorem cRatio_ne_zero (hN : N.IsNontrueTriangle) : cRatio (triInitOf N).X0 ≠ 0 := by
  have h20 : (triInitOf N).X0 2 - (triInitOf N).X0 0 = (N.qP 2 - N.qP 0).coeff 0 := by
    have h := qP_int_diff (N := N) 0 2 0
    rw [HahnSeries.coeff_sub]
    show triangleInternalCoeff N.qP 2 0 - triangleInternalCoeff N.qP 0 0 =
      (N.qP 2).coeff 0 - (N.qP 0).coeff 0
    rw [← h]
    rfl
  have h21 : (triInitOf N).X0 2 - (triInitOf N).X0 1 = (N.qP 2 - N.qP 1).coeff 0 := by
    have h := qP_int_diff (N := N) 1 2 0
    rw [HahnSeries.coeff_sub]
    show triangleInternalCoeff N.qP 2 0 - triangleInternalCoeff N.qP 1 0 =
      (N.qP 2).coeff 0 - (N.qP 1).coeff 0
    rw [← h]
    rfl
  unfold cRatio
  rw [h20, h21]
  exact div_ne_zero hN.hqP1_ne hN.hqP3_ne

/-- The chart minus column of the model is its exterior minus leading column. -/
theorem bChart_triInitOf (hN : N.IsNontrueTriangle) :
    bChart (triInitOf N).X0 N.exteriorSlope ((N.d 5).coeff 0) =
      triangleExteriorCoeff N.qM 0 := by
  have hc := hN.exterior_chart
  dsimp only at hc
  obtain ⟨hH, hab, hd, hbeq, haeq, hr2, hr4, hr5⟩ := hc
  unfold bChart uPar
  exact hbeq.symm

/-- The chart plus column of the model is its exterior plus leading column. -/
theorem aChart_triInitOf (hN : N.IsNontrueTriangle) :
    aChart (triInitOf N).X0 N.exteriorSlope ((N.d 5).coeff 0) =
      triangleExteriorCoeff N.qP 0 := by
  have hc := hN.exterior_chart
  dsimp only at hc
  obtain ⟨hH, hab, hd, hbeq, haeq, hr2, hr4, hr5⟩ := hc
  unfold aChart
  rw [bChart_triInitOf hN]
  exact haeq.symm

/-- The chart's leading exterior reciprocals are the model's leading exterior
reciprocal coefficients. -/
theorem extLead_triInitOf (hN : N.IsNontrueTriangle) (i : Fin 3) :
    extLead (triInitOf N).X0 N.exteriorSlope ((N.d 5).coeff 0) i =
      (N.r (extEdge i)).coeff 0 := by
  have hc := hN.exterior_chart
  dsimp only at hc
  obtain ⟨hH, hab, hd, hbeq, haeq, hr2, hr4, hr5⟩ := hc
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl | rfl | rfl
  · show ((N.d 5).coeff 0 * uPar (cRatio (triInitOf N).X0) N.exteriorSlope)⁻¹ = (N.r 2).coeff 0
    rw [hr2]
    congr 1
  · show ((N.d 5).coeff 0 * vPar (cRatio (triInitOf N).X0) N.exteriorSlope)⁻¹ = (N.r 4).coeff 0
    rw [hr4]
    congr 1
  · show ((N.d 5).coeff 0 * (1:K))⁻¹ = (N.r 5).coeff 0
    rw [hr5, mul_one]

/-- The chart denominator is nonzero. -/
theorem hdChart_triInitOf (hN : N.IsNontrueTriangle) :
    1 - cRatio (triInitOf N).X0 * N.exteriorSlope^2 ≠ 0 := by
  have hc := hN.exterior_chart
  dsimp only at hc
  obtain ⟨hH, hab, hd, hbeq, haeq, hr2, hr4, hr5⟩ := hc
  exact hd

/-- The boundary nonvanishing gives `q ≠ 1/c`. -/
theorem h1Chart_triInitOf (hN : N.IsNontrueTriangle)
    (hbound : triangleBoundary 1 ((cRatio (triInitOf N).X0)⁻¹)
      (4*(1+(cRatio (triInitOf N).X0)⁻¹)/3) N.exteriorSlope ≠ 0) :
    cRatio (triInitOf N).X0 * N.exteriorSlope - 1 ≠ 0 := by
  intro h
  apply hbound
  have hc0 := cRatio_ne_zero hN
  have hq : N.exteriorSlope = (cRatio (triInitOf N).X0)⁻¹ := by
    have h1 : cRatio (triInitOf N).X0 * N.exteriorSlope = 1 := by linear_combination h
    refine mul_right_cancel₀ hc0 ?_
    rw [inv_mul_cancel₀ hc0]
    linear_combination h1
  unfold triangleBoundary
  rw [hq]
  ring

/-- The chart plus column is nonzero. -/
theorem aChart_triInitOf_ne_zero (hN : N.IsNontrueTriangle) :
    aChart (triInitOf N).X0 N.exteriorSlope ((N.d 5).coeff 0) ≠ 0 := by
  have hc := hN.exterior_chart
  dsimp only at hc
  obtain ⟨hH, hab, hd, hbeq, haeq, hr2, hr4, hr5⟩ := hc
  rw [aChart_triInitOf hN]
  intro h0
  rw [h0, zero_mul] at hab
  exact absurd hab (by norm_num)

/-- The chart minus column is nonzero. -/
theorem bChart_triInitOf_ne_zero (hN : N.IsNontrueTriangle) :
    bChart (triInitOf N).X0 N.exteriorSlope ((N.d 5).coeff 0) ≠ 0 := by
  have hc := hN.exterior_chart
  dsimp only at hc
  obtain ⟨hH, hab, hd, hbeq, haeq, hr2, hr4, hr5⟩ := hc
  rw [bChart_triInitOf hN]
  intro h0
  rw [h0, mul_zero] at hab
  exact absurd hab (by norm_num)

/-- The leading exterior squared lengths are nonzero (the exterior edges have
order zero). -/
theorem sext0_ne_zero (hN : N.IsNontrueTriangle) (i : Fin 3) :
    SExt (triangleInternalCoeff N.qP) (fun i n => triangleInternalCoeff N.qM i (n+2))
      (triangleExteriorCoeff N.qP) (triangleExteriorCoeff N.qM) i 0 ≠ 0 := by
  rw [SExt_eq_sqDistJet hN i]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl | rfl | rfl
  · have h : N.triangleSquaredJet (extEdge 0) 0 0 = (N.ZL 2).coeff 0 := by
      rw [show N.triangleSquaredJet (extEdge 0) 0 0
          = N.triangleSquaredJet 2 ((N.d 2).order) 0 from by rw [hN.hd2]; rfl,
        ← hN.squared_jet 2 0, hN.hd2]
      rfl
    rw [h]
    have hZ := (N.order_ZL_and_coeff 2).2
    rw [hN.hd2] at hZ
    rw [show (2*(0:ℤ)) = (0:ℤ) from rfl] at hZ
    rw [hZ]
    have hr : (N.r 2).coeff (0:ℤ) ≠ 0 := by
      have ho := (N.order_r_and_coeff 2).1
      rw [hN.hd2] at ho
      rw [show (-(0:ℤ)) = (0:ℤ) from rfl] at ho
      rw [show (0:ℤ) = (N.r 2).order from ho.symm]
      exact HahnSeries.coeff_order_eq_zero.not.mpr (N.r_ne_zero 2)
    rw [show (-(0:ℤ)) = (0:ℤ) from rfl]
    exact pow_ne_zero 2 (inv_ne_zero hr)
  · have h : N.triangleSquaredJet (extEdge 1) 0 0 = (N.ZL 4).coeff 0 := by
      rw [show N.triangleSquaredJet (extEdge 1) 0 0
          = N.triangleSquaredJet 4 ((N.d 4).order) 0 from by rw [hN.hd4]; rfl,
        ← hN.squared_jet 4 0, hN.hd4]
      rfl
    rw [h]
    have hZ := (N.order_ZL_and_coeff 4).2
    rw [hN.hd4] at hZ
    rw [show (2*(0:ℤ)) = (0:ℤ) from rfl] at hZ
    rw [hZ]
    have hr : (N.r 4).coeff (0:ℤ) ≠ 0 := by
      have ho := (N.order_r_and_coeff 4).1
      rw [hN.hd4] at ho
      rw [show (-(0:ℤ)) = (0:ℤ) from rfl] at ho
      rw [show (0:ℤ) = (N.r 4).order from ho.symm]
      exact HahnSeries.coeff_order_eq_zero.not.mpr (N.r_ne_zero 4)
    rw [show (-(0:ℤ)) = (0:ℤ) from rfl]
    exact pow_ne_zero 2 (inv_ne_zero hr)
  · have h : N.triangleSquaredJet (extEdge 2) 0 0 = (N.ZL 5).coeff 0 := by
      rw [show N.triangleSquaredJet (extEdge 2) 0 0
          = N.triangleSquaredJet 5 ((N.d 5).order) 0 from by rw [hN.hd5]; rfl,
        ← hN.squared_jet 5 0, hN.hd5]
      rfl
    rw [h]
    have hZ := (N.order_ZL_and_coeff 5).2
    rw [hN.hd5] at hZ
    rw [show (2*(0:ℤ)) = (0:ℤ) from rfl] at hZ
    rw [hZ]
    have hr : (N.r 5).coeff (0:ℤ) ≠ 0 := by
      have ho := (N.order_r_and_coeff 5).1
      rw [hN.hd5] at ho
      rw [show (-(0:ℤ)) = (0:ℤ) from rfl] at ho
      rw [show (0:ℤ) = (N.r 5).order from ho.symm]
      exact HahnSeries.coeff_order_eq_zero.not.mpr (N.r_ne_zero 5)
    rw [show (-(0:ℤ)) = (0:ℤ) from rfl]
    exact pow_ne_zero 2 (inv_ne_zero hr)

lemma extEdge_order (hN : N.IsNontrueTriangle) (i : Fin 3) :
    (N.d (extEdge i)).order = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl | rfl | rfl
  · exact hN.hd2
  · exact hN.hd4
  · exact hN.hd5

/-- The march exterior reciprocal jet is the model's signed exterior
reciprocal, in natural order. -/
theorem rExtJet_eq (hN : N.IsNontrueTriangle) (i : Fin 3) (m : ℕ) :
    rExtJet (triInitOf N) N.exteriorSlope ((N.d 5).coeff 0)
        (triangleInternalCoeff N.qP) (fun i n => triangleInternalCoeff N.qM i (n+2))
        (triangleExteriorCoeff N.qP) (triangleExteriorCoeff N.qM) i m =
      (N.r (extEdge i)).coeff (m:ℤ) := by
  have h := r_eq_jet hN (extEdge i) 0 (extEdge_order hN i) m
  rw [show (-(0:ℤ)) = (0:ℤ) from rfl] at h
  rw [← extLead_triInitOf hN i, ← SExt_eq_sqDistJet hN i] at h
  rw [show ((0:ℤ)+(m:ℤ)) = (m:ℤ) from Int.zero_add (m:ℤ)] at h
  exact h.symm

/-! ## The force splitting -/

/-- The march plus column of the model. -/
noncomputable abbrev mX (N : FiniteInertialLaurentModel K) : Fin 3 → ℕ → K :=
  triangleInternalCoeff N.qP

/-- The march minus column of the model (shifted order). -/
noncomputable abbrev mY (N : FiniteInertialLaurentModel K) : Fin 3 → ℕ → K :=
  fun i n => triangleInternalCoeff N.qM i (n+2)

/-- The march exterior plus column of the model. -/
noncomputable abbrev mWp (N : FiniteInertialLaurentModel K) : ℕ → K :=
  triangleExteriorCoeff N.qP

/-- The march exterior minus column of the model. -/
noncomputable abbrev mWm (N : FiniteInertialLaurentModel K) : ℕ → K :=
  triangleExteriorCoeff N.qM

/-- The march interior reciprocal jets of the model. -/
noncomputable abbrev mRI (N : FiniteInertialLaurentModel K) : Fin 3 → ℕ → K :=
  rIntJet (triInitOf N) (mX N) (mY N)

/-- The march exterior reciprocal jets of the model. -/
noncomputable abbrev mRE (N : FiniteInertialLaurentModel K) : Fin 3 → ℕ → K :=
  rExtJet (triInitOf N) N.exteriorSlope ((N.d 5).coeff 0) (mX N) (mY N) (mWp N) (mWm N)

theorem forceCoeff_int_p (hN : N.IsNontrueTriangle) (i k : Fin 3) (hik : i ≠ k) (d : ℕ) :
    N.triangleForceCoeff N.qP i.castSucc k.castSucc d =
      cauchySeq (rCubed (mRI N (pairEdge i k))) (fun r => mX N k r - mX N i r) d := by
  have hR : (fun n : ℕ => (N.r (edgeOfPair i.castSucc k.castSucc)).coeff (-1+(n:ℤ)))
      = mRI N (pairEdge i k) := by
    rw [cycEdge_of_pairEdge i k hik]
    funext n
    exact (rIntJet_eq hN (pairEdge i k) n).symm
  have hd : (fun n : ℕ => (N.qP k.castSucc).coeff (n:ℤ) - (N.qP i.castSucc).coeff (n:ℤ))
      = fun r => triangleInternalCoeff N.qP k r - triangleInternalCoeff N.qP i r :=
    funext fun n => qP_int_diff (N := N) i k n
  dsimp only [triangleForceCoeff, mRI]
  rw [hR, hd]
  rfl

theorem forceCoeff_ext_p (hN : N.IsNontrueTriangle) (i : Fin 3) (d : ℕ) :
    N.triangleForceCoeff N.qP i.castSucc 3 d =
      cauchySeq (rCubed (comExt (mRE N) i)) (dWp (mX N) (mWp N) i) d := by
  have hR : (fun n : ℕ => (N.r (edgeOfPair i.castSucc 3)).coeff (-1+(n:ℤ)))
      = comExt (mRE N) i := by
    rw [extEdge_of_pairEdge]
    funext n
    cases n with
    | zero =>
        show (N.r (extEdge i)).coeff (-1+(0:ℤ)) = comExt (mRE N) i 0
        rw [comExt, show (-1+(0:ℤ)) = (-1:ℤ) from rfl]
        have ho : (N.r (extEdge i)).orderTop = ((0:ℤ) : WithTop ℤ) := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (N.r_ne_zero (extEdge i)),
            (N.order_r_and_coeff (extEdge i)).1, extEdge_order hN i]
          rfl
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          (by rw [ho]; exact WithTop.coe_lt_coe.mpr (by norm_num))
    | succ n =>
        show (N.r (extEdge i)).coeff (-1+((n+1:ℕ):ℤ)) = comExt (mRE N) i (n+1)
        rw [comExt, show (-1+((n+1:ℕ):ℤ)) = (n:ℤ) from by push_cast; ring]
        exact (rExtJet_eq hN i n).symm
  have hd : (fun n : ℕ => (N.qP 3).coeff (n:ℤ) - (N.qP i.castSucc).coeff (n:ℤ))
      = dWp (mX N) (mWp N) i := by
    funext n
    exact qP_ext_sub (N := N) i n
  dsimp only [triangleForceCoeff, mRE, mWp, mX, dWp]
  rw [hR, hd]
  rfl

theorem extEdge_of_pairEdge_left (i : Fin 3) :
    edgeOfPair 3 i.castSucc = extEdge i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl | rfl | rfl <;> rfl

theorem forceCoeff_ext3_p (hN : N.IsNontrueTriangle) (j : Fin 3) (d : ℕ) :
    N.triangleForceCoeff N.qP 3 j.castSucc d =
      -cauchySeq (rCubed (comExt (mRE N) j)) (dWp (mX N) (mWp N) j) d := by
  have hR : (fun n : ℕ => (N.r (edgeOfPair 3 j.castSucc)).coeff (-1+(n:ℤ)))
      = comExt (mRE N) j := by
    rw [extEdge_of_pairEdge_left]
    funext n
    cases n with
    | zero =>
        show (N.r (extEdge j)).coeff (-1+(0:ℤ)) = comExt (mRE N) j 0
        rw [comExt, show (-1+(0:ℤ)) = (-1:ℤ) from rfl]
        have ho : (N.r (extEdge j)).orderTop = ((0:ℤ) : WithTop ℤ) := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (N.r_ne_zero (extEdge j)),
            (N.order_r_and_coeff (extEdge j)).1, extEdge_order hN j]
          rfl
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          (by rw [ho]; exact WithTop.coe_lt_coe.mpr (by norm_num))
    | succ n =>
        show (N.r (extEdge j)).coeff (-1+((n+1:ℕ):ℤ)) = comExt (mRE N) j (n+1)
        rw [comExt, show (-1+((n+1:ℕ):ℤ)) = (n:ℤ) from by push_cast; ring]
        exact (rExtJet_eq hN j n).symm
  have hd : (fun n : ℕ => (N.qP j.castSucc).coeff (n:ℤ) - (N.qP 3).coeff (n:ℤ))
      = fun r => -(dWp (mX N) (mWp N) j r) := by
    funext n
    show (N.qP j.castSucc).coeff (n:ℤ) - (N.qP 3).coeff (n:ℤ)
      = -(triangleExteriorCoeff N.qP n - triangleInternalCoeff N.qP j n)
    rw [qP_int_sub (N := N) j n]
    ring
  dsimp only [triangleForceCoeff, mRE, mWp, mX, dWp]
  rw [hR, hd, cauchySeq_neg_right]
  rfl

theorem forceCoeff_int_m (hN : N.IsNontrueTriangle) (i k : Fin 3) (hik : i ≠ k) (d : ℕ) :
    N.triangleForceCoeff N.qM i.castSucc k.castSucc d =
      cauchySeq (rCubed (mRI N (pairEdge i k)))
        (shiftSeq (shiftSeq (fun r => mY N k r - mY N i r))) d := by
  have hR : (fun n : ℕ => (N.r (edgeOfPair i.castSucc k.castSucc)).coeff (-1+(n:ℤ)))
      = mRI N (pairEdge i k) := by
    rw [cycEdge_of_pairEdge i k hik]
    funext n
    exact (rIntJet_eq hN (pairEdge i k) n).symm
  have hd : (fun n : ℕ => (N.qM k.castSucc).coeff (n:ℤ) - (N.qM i.castSucc).coeff (n:ℤ))
      = shiftSeq (shiftSeq
          (fun m => triangleInternalCoeff N.qM k (m+2) - triangleInternalCoeff N.qM i (m+2))) :=
    qM_int_diff hN i k
  dsimp only [triangleForceCoeff, mRI, mY]
  rw [hR, hd]
  rfl

theorem forceCoeff_int_m_at (hN : N.IsNontrueTriangle) (i k : Fin 3) (hik : i ≠ k)
    (n : ℕ) (hn : 1 ≤ n) :
    N.triangleForceCoeff N.qM i.castSucc k.castSucc (n+1) =
      cauchySeq (rCubed (mRI N (pairEdge i k))) (fun r => mY N k r - mY N i r) (n-1) := by
  rw [forceCoeff_int_m hN i k hik, cauchySeq_shift_shift_left _ _ n hn]

theorem forceCoeff_ext_m (hN : N.IsNontrueTriangle) (i : Fin 3) (d : ℕ) :
    N.triangleForceCoeff N.qM i.castSucc 3 d =
      cauchySeq (rCubed (comExt (mRE N) i)) (dWm (mY N) (mWm N) i) d := by
  have hR : (fun n : ℕ => (N.r (edgeOfPair i.castSucc 3)).coeff (-1+(n:ℤ)))
      = comExt (mRE N) i := by
    rw [extEdge_of_pairEdge]
    funext n
    cases n with
    | zero =>
        show (N.r (extEdge i)).coeff (-1+(0:ℤ)) = comExt (mRE N) i 0
        rw [comExt, show (-1+(0:ℤ)) = (-1:ℤ) from rfl]
        have ho : (N.r (extEdge i)).orderTop = ((0:ℤ) : WithTop ℤ) := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (N.r_ne_zero (extEdge i)),
            (N.order_r_and_coeff (extEdge i)).1, extEdge_order hN i]
          rfl
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          (by rw [ho]; exact WithTop.coe_lt_coe.mpr (by norm_num))
    | succ n =>
        show (N.r (extEdge i)).coeff (-1+((n+1:ℕ):ℤ)) = comExt (mRE N) i (n+1)
        rw [comExt, show (-1+((n+1:ℕ):ℤ)) = (n:ℤ) from by push_cast; ring]
        exact (rExtJet_eq hN i n).symm
  have hd : (fun n : ℕ => (N.qM 3).coeff (n:ℤ) - (N.qM i.castSucc).coeff (n:ℤ))
      = dWm (mY N) (mWm N) i := by
    funext n
    exact qM_ext_diff hN i n
  dsimp only [triangleForceCoeff, mRE, mWm, mY, dWm]
  rw [hR, hd]
  rfl

theorem forceCoeff_ext3_m (hN : N.IsNontrueTriangle) (j : Fin 3) (d : ℕ) :
    N.triangleForceCoeff N.qM 3 j.castSucc d =
      -cauchySeq (rCubed (comExt (mRE N) j)) (dWm (mY N) (mWm N) j) d := by
  have hR : (fun n : ℕ => (N.r (edgeOfPair 3 j.castSucc)).coeff (-1+(n:ℤ)))
      = comExt (mRE N) j := by
    rw [extEdge_of_pairEdge_left]
    funext n
    cases n with
    | zero =>
        show (N.r (extEdge j)).coeff (-1+(0:ℤ)) = comExt (mRE N) j 0
        rw [comExt, show (-1+(0:ℤ)) = (-1:ℤ) from rfl]
        have ho : (N.r (extEdge j)).orderTop = ((0:ℤ) : WithTop ℤ) := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (N.r_ne_zero (extEdge j)),
            (N.order_r_and_coeff (extEdge j)).1, extEdge_order hN j]
          rfl
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          (by rw [ho]; exact WithTop.coe_lt_coe.mpr (by norm_num))
    | succ n =>
        show (N.r (extEdge j)).coeff (-1+((n+1:ℕ):ℤ)) = comExt (mRE N) j (n+1)
        rw [comExt, show (-1+((n+1:ℕ):ℤ)) = (n:ℤ) from by push_cast; ring]
        exact (rExtJet_eq hN j n).symm
  have hd : (fun n : ℕ => (N.qM j.castSucc).coeff (n:ℤ) - (N.qM 3).coeff (n:ℤ))
      = fun r => -(dWm (mY N) (mWm N) j r) := by
    funext n
    show (N.qM j.castSucc).coeff (n:ℤ) - (N.qM 3).coeff (n:ℤ)
      = -(dWm (mY N) (mWm N) j n)
    rw [show (N.qM j.castSucc).coeff (n:ℤ) - (N.qM 3).coeff (n:ℤ)
        = -((N.qM 3).coeff (n:ℤ) - (N.qM j.castSucc).coeff (n:ℤ)) from by ring,
      qM_ext_diff hN j n]
  dsimp only [triangleForceCoeff, mRE, mWm, mY, dWm]
  rw [hR, hd, cauchySeq_neg_right]
  rfl

/-! ## The force sums -/

theorem forceSplit_p (hN : N.IsNontrueTriangle) (i : Fin 3) (d : ℕ) :
    (∑ b ∈ Finset.univ.erase i.castSucc, N.triangleForceCoeff N.qP i.castSucc b d)
      = FpInt (mRI N) (mX N) i d
        + cauchySeq (rCubed (comExt (mRE N) i)) (dWp (mX N) (mWp N) i) d := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl | rfl | rfl
  · rw [show Finset.univ.erase ((0 : Fin 3).castSucc) = {1, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    show N.triangleForceCoeff N.qP (Fin.castSucc 0) (Fin.castSucc 1) d
        + (N.triangleForceCoeff N.qP (Fin.castSucc 0) (Fin.castSucc 2) d
          + N.triangleForceCoeff N.qP (Fin.castSucc 0) 3 d) = _
    rw [forceCoeff_int_p hN 0 1 (by decide), forceCoeff_int_p hN 0 2 (by decide),
      forceCoeff_ext_p hN 0]
    unfold FpInt
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  · rw [show Finset.univ.erase ((1 : Fin 3).castSucc) = {0, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    show N.triangleForceCoeff N.qP (Fin.castSucc 1) (Fin.castSucc 0) d
        + (N.triangleForceCoeff N.qP (Fin.castSucc 1) (Fin.castSucc 2) d
          + N.triangleForceCoeff N.qP (Fin.castSucc 1) 3 d) = _
    rw [forceCoeff_int_p hN 1 0 (by decide), forceCoeff_int_p hN 1 2 (by decide),
      forceCoeff_ext_p hN 1]
    unfold FpInt
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  · rw [show Finset.univ.erase ((2 : Fin 3).castSucc) = {0, 1, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    show N.triangleForceCoeff N.qP (Fin.castSucc 2) (Fin.castSucc 0) d
        + (N.triangleForceCoeff N.qP (Fin.castSucc 2) (Fin.castSucc 1) d
          + N.triangleForceCoeff N.qP (Fin.castSucc 2) 3 d) = _
    rw [forceCoeff_int_p hN 2 0 (by decide), forceCoeff_int_p hN 2 1 (by decide),
      forceCoeff_ext_p hN 2]
    unfold FpInt
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring

theorem forceSplit_m (hN : N.IsNontrueTriangle) (i : Fin 3) (n : ℕ) (hn : 1 ≤ n) :
    (∑ b ∈ Finset.univ.erase i.castSucc, N.triangleForceCoeff N.qM i.castSucc b (n+1))
      = FmInt (mRI N) (mY N) i (n-1)
        + cauchySeq (rCubed (comExt (mRE N) i)) (dWm (mY N) (mWm N) i) (n+1) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl | rfl | rfl
  · rw [show Finset.univ.erase ((0 : Fin 3).castSucc) = {1, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    show N.triangleForceCoeff N.qM (Fin.castSucc 0) (Fin.castSucc 1) (n+1)
        + (N.triangleForceCoeff N.qM (Fin.castSucc 0) (Fin.castSucc 2) (n+1)
          + N.triangleForceCoeff N.qM (Fin.castSucc 0) 3 (n+1)) = _
    rw [forceCoeff_int_m_at hN 0 1 (by decide) n hn, forceCoeff_int_m_at hN 0 2 (by decide) n hn,
      forceCoeff_ext_m hN 0]
    unfold FmInt
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  · rw [show Finset.univ.erase ((1 : Fin 3).castSucc) = {0, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    show N.triangleForceCoeff N.qM (Fin.castSucc 1) (Fin.castSucc 0) (n+1)
        + (N.triangleForceCoeff N.qM (Fin.castSucc 1) (Fin.castSucc 2) (n+1)
          + N.triangleForceCoeff N.qM (Fin.castSucc 1) 3 (n+1)) = _
    rw [forceCoeff_int_m_at hN 1 0 (by decide) n hn, forceCoeff_int_m_at hN 1 2 (by decide) n hn,
      forceCoeff_ext_m hN 1]
    unfold FmInt
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  · rw [show Finset.univ.erase ((2 : Fin 3).castSucc) = {0, 1, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    show N.triangleForceCoeff N.qM (Fin.castSucc 2) (Fin.castSucc 0) (n+1)
        + (N.triangleForceCoeff N.qM (Fin.castSucc 2) (Fin.castSucc 1) (n+1)
          + N.triangleForceCoeff N.qM (Fin.castSucc 2) 3 (n+1)) = _
    rw [forceCoeff_int_m_at hN 2 0 (by decide) n hn, forceCoeff_int_m_at hN 2 1 (by decide) n hn,
      forceCoeff_ext_m hN 2]
    unfold FmInt
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring

theorem forceSplit_three_p (hN : N.IsNontrueTriangle) (d : ℕ) :
    (∑ b ∈ Finset.univ.erase 3, N.triangleForceCoeff N.qP 3 b d)
      = -WpForce (mRE N) (mX N) (mWp N) d := by
  rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  show N.triangleForceCoeff N.qP 3 (Fin.castSucc 0) d
      + (N.triangleForceCoeff N.qP 3 (Fin.castSucc 1) d
        + N.triangleForceCoeff N.qP 3 (Fin.castSucc 2) d) = _
  rw [forceCoeff_ext3_p hN 0, forceCoeff_ext3_p hN 1, forceCoeff_ext3_p hN 2]
  unfold WpForce dWp
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem forceSplit_three_m (hN : N.IsNontrueTriangle) (d : ℕ) :
    (∑ b ∈ Finset.univ.erase 3, N.triangleForceCoeff N.qM 3 b d)
      = -WmForce (mRE N) (mY N) (mWm N) d := by
  rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  show N.triangleForceCoeff N.qM 3 (Fin.castSucc 0) d
      + (N.triangleForceCoeff N.qM 3 (Fin.castSucc 1) d
        + N.triangleForceCoeff N.qM 3 (Fin.castSucc 2) d) = _
  rw [forceCoeff_ext3_m hN 0, forceCoeff_ext3_m hN 1, forceCoeff_ext3_m hN 2]
  unfold WmForce dWm
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-! ## The Newton relations -/

theorem triJet_hXk (hN : N.IsNontrueTriangle) (i : Fin 3) (k : ℕ) (hk : 3 ≤ k) :
    ((k:K)*((k:K)-2)/4) * mX N i k =
      FpInt (mRI N) (mX N) i (k-1) + FpExt (mRE N) (mX N) (mWp N) i (k-1) := by
  have heq := (hN.centered_newton_coeff (q := N.qP) (by simp) i k hk).1
  dsimp only at heq
  have hk0 : (k:K) ≠ 0 := natCast_ne_zero k (by omega)
  have hk2 : ((k:K)-2) ≠ 0 := by
    intro h
    have h2 : (k:K) = ((2:ℕ):K) := by rw [Nat.cast_two]; linear_combination h
    have h0 : k = 2 := Nat.cast_injective h2
    omega
  show ((k:K)*((k:K)-2)/4) * ((N.qP i.castSucc).coeff (k:ℤ) + (N.qP 3).coeff (k:ℤ)/3) = _
  rw [heq, ← mul_assoc,
    show ((k:K)*((k:K)-2)/4) * (4/((k:K)*((k:K)-2))) = 1 from by field_simp, one_mul,
    forceSplit_p hN i (k-1), forceSplit_three_p hN (k-1)]
  unfold FpExt dWp
  ring

theorem triJet_hYk (hN : N.IsNontrueTriangle) (i : Fin 3) (k : ℕ) (hk : 2 ≤ k) :
    (((k:K)+2)*(k:K)/4) * mY N i k =
      FmInt (mRI N) (mY N) i (k-1) + FmExt (mRE N) (mY N) (mWm N) i (k+1) := by
  have heq := (hN.centered_newton_coeff (q := N.qM) (by simp) i (k+2) (by omega)).1
  dsimp only at heq
  have hc : ((k+2:ℕ):K) = (k:K)+2 := by push_cast; ring
  rw [hc] at heq
  rw [show k+2-1 = k+1 from by omega] at heq
  have hk0 : (k:K) ≠ 0 := natCast_ne_zero k (by omega)
  have hk2 : ((k:K)+2) ≠ 0 := by
    intro h
    have hc : ((k+2:ℕ):K) = (k:K)+2 := by rw [Nat.cast_add, Nat.cast_two]
    rw [← hc] at h
    have h0 : k+2 = 0 := Nat.cast_injective (h.trans (Nat.cast_zero).symm)
    omega
  have hkk : ((k:K)+2)-2 = (k:K) := by ring
  show (((k:K)+2)*(k:K)/4) *
      ((N.qM i.castSucc).coeff (((k+2:ℕ)):ℤ) + (N.qM 3).coeff (((k+2:ℕ)):ℤ)/3) = _
  rw [heq, ← mul_assoc,
    show (((k:K)+2)*(k:K)/4) * (4/(((k:K)+2)*(((k:K)+2)-2))) = 1 from by
      rw [hkk]; field_simp [hk0, hk2], one_mul,
    forceSplit_m hN i k (by omega), forceSplit_three_m hN (k+1)]
  unfold FmExt dWm
  ring

theorem triJet_hWpk (hN : N.IsNontrueTriangle) (k : ℕ) (hk : 3 ≤ k) :
    ((k:K)*((k:K)-2)/4) * mWp N k =
      -(4/3) * WpForce (mRE N) (mX N) (mWp N) (k-1) := by
  have heq := (hN.centered_newton_coeff (q := N.qP) (by simp) 0 k hk).2
  dsimp only at heq
  have hk0 : (k:K) ≠ 0 := natCast_ne_zero k (by omega)
  have hk2 : ((k:K)-2) ≠ 0 := by
    intro h
    have h2 : (k:K) = ((2:ℕ):K) := by rw [Nat.cast_two]; linear_combination h
    have h0 : k = 2 := Nat.cast_injective h2
    omega
  show ((k:K)*((k:K)-2)/4) * (4*(N.qP 3).coeff (k:ℤ)/3) = _
  rw [heq, ← mul_assoc,
    show ((k:K)*((k:K)-2)/4) * (4/((k:K)*((k:K)-2))) = 1 from by field_simp, one_mul,
    forceSplit_three_p hN (k-1)]
  ring

theorem triJet_hWmk (hN : N.IsNontrueTriangle) (k : ℕ) (hk : 3 ≤ k) :
    ((k:K)*((k:K)-2)/4) * mWm N k =
      -(4/3) * WmForce (mRE N) (mY N) (mWm N) (k-1) := by
  have heq := (hN.centered_newton_coeff (q := N.qM) (by simp) 0 k hk).2
  dsimp only at heq
  have hk0 : (k:K) ≠ 0 := natCast_ne_zero k (by omega)
  have hk2 : ((k:K)-2) ≠ 0 := by
    intro h
    have h2 : (k:K) = ((2:ℕ):K) := by rw [Nat.cast_two]; linear_combination h
    have h0 : k = 2 := Nat.cast_injective h2
    omega
  show ((k:K)*((k:K)-2)/4) * (4*(N.qM 3).coeff (k:ℤ)/3) = _
  rw [heq, ← mul_assoc,
    show ((k:K)*((k:K)-2)/4) * (4/((k:K)*((k:K)-2))) = 1 from by field_simp, one_mul,
    forceSplit_three_m hN (k-1)]
  ring

/-! ## The order-one Newton relations -/

omit [CharZero K] in
omit [Algebra ℂ K] in
lemma rCubed_zero (r : ℕ → K) : rCubed r 0 = (r 0)^3 := by
  show cauchySeq (cauchySeq r r) r 0 = (r 0)^3
  simp only [cauchySeq, finSum, pow_succ]
  ring

omit [CharZero K] in
omit [Algebra ℂ K] in
lemma cauchySeq_zero_eq (a b : ℕ → K) : cauchySeq a b 0 = a 0 * b 0 := rfl

omit [CharZero K] in
omit [Algebra ℂ K] in
lemma cauchySeq_eq_zero_of_first_zero (a b : ℕ → K) (ha : a 0 = 0) :
    cauchySeq a b 0 = 0 := by
  rw [cauchySeq_zero_eq, ha, zero_mul]

/-- The march interior reciprocal jet at index zero is the leading reciprocal. -/
lemma mRI_zero (e : Fin 3) : mRI N e 0 = (triInitOf N).zOf e := by
  show triangleReciprocalJet ((triInitOf N).zOf e) (SInt (mX N) (mY N) e) 0 = (triInitOf N).zOf e
  simp only [triangleReciprocalJet]

lemma mX_zero (i : Fin 3) : mX N i 0 = (triInitOf N).X0 i := rfl
lemma mY_zero (i : Fin 3) : mY N i 0 = (triInitOf N).Y0 i := rfl

/-- The order-zero plus force sum is the `k`-matrix force on the leading plus
column. -/
theorem forceSum_zero_p (hN : N.IsNontrueTriangle) (i : Fin 3) :
    (∑ b ∈ Finset.univ.erase i.castSucc, N.triangleForceCoeff N.qP i.castSucc b 0)
      = (triInitOf N).kForce (triInitOf N).X0 i := by
  rw [forceSplit_p hN i 0]
  have hext : cauchySeq (rCubed (comExt (mRE N) i)) (dWp (mX N) (mWp N) i) 0 = 0 :=
    cauchySeq_eq_zero_of_first_zero _ _
      (rCubed_comExt_of_le_two (mRE N) i 0 (by norm_num))
  rw [hext, add_zero]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl | rfl | rfl
  · unfold FpInt
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    show cauchySeq (rCubed (mRI N (pairEdge 0 1))) (fun r => mX N 1 r - mX N 0 r) 0
        + cauchySeq (rCubed (mRI N (pairEdge 0 2))) (fun r => mX N 2 r - mX N 0 r) 0
      = (triInitOf N).kForce (triInitOf N).X0 0
    rw [cauchySeq_zero_eq, cauchySeq_zero_eq, rCubed_zero, rCubed_zero]
    show (mRI N (pairEdge 0 1) 0)^3 * (mX N 1 0 - mX N 0 0)
        + (mRI N (pairEdge 0 2) 0)^3 * (mX N 2 0 - mX N 0 0)
      = (triInitOf N).z1^3 * ((triInitOf N).X0 1 - (triInitOf N).X0 0)
        + (triInitOf N).z3^3 * ((triInitOf N).X0 2 - (triInitOf N).X0 0)
    rw [show mRI N (pairEdge 0 1) 0 = (triInitOf N).z1 from (mRI_zero (pairEdge 0 1)).trans rfl,
      show mRI N (pairEdge 0 2) 0 = (triInitOf N).z3 from (mRI_zero (pairEdge 0 2)).trans rfl,
      show mX N 1 0 = (triInitOf N).X0 1 from rfl,
      show mX N 0 0 = (triInitOf N).X0 0 from rfl,
      show mX N 2 0 = (triInitOf N).X0 2 from rfl]
  · unfold FpInt
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    show cauchySeq (rCubed (mRI N (pairEdge 1 0))) (fun r => mX N 0 r - mX N 1 r) 0
        + cauchySeq (rCubed (mRI N (pairEdge 1 2))) (fun r => mX N 2 r - mX N 1 r) 0
      = (triInitOf N).kForce (triInitOf N).X0 1
    rw [cauchySeq_zero_eq, cauchySeq_zero_eq, rCubed_zero, rCubed_zero]
    show (mRI N (pairEdge 1 0) 0)^3 * (mX N 0 0 - mX N 1 0)
        + (mRI N (pairEdge 1 2) 0)^3 * (mX N 2 0 - mX N 1 0)
      = (triInitOf N).z1^3 * ((triInitOf N).X0 0 - (triInitOf N).X0 1)
        + (triInitOf N).z2^3 * ((triInitOf N).X0 2 - (triInitOf N).X0 1)
    rw [show mRI N (pairEdge 1 0) 0 = (triInitOf N).z1 from (mRI_zero (pairEdge 1 0)).trans rfl,
      show mRI N (pairEdge 1 2) 0 = (triInitOf N).z2 from (mRI_zero (pairEdge 1 2)).trans rfl,
      show mX N 0 0 = (triInitOf N).X0 0 from rfl,
      show mX N 1 0 = (triInitOf N).X0 1 from rfl,
      show mX N 2 0 = (triInitOf N).X0 2 from rfl]
  · unfold FpInt
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    show cauchySeq (rCubed (mRI N (pairEdge 2 0))) (fun r => mX N 0 r - mX N 2 r) 0
        + cauchySeq (rCubed (mRI N (pairEdge 2 1))) (fun r => mX N 1 r - mX N 2 r) 0
      = (triInitOf N).kForce (triInitOf N).X0 2
    rw [cauchySeq_zero_eq, cauchySeq_zero_eq, rCubed_zero, rCubed_zero]
    show (mRI N (pairEdge 2 0) 0)^3 * (mX N 0 0 - mX N 2 0)
        + (mRI N (pairEdge 2 1) 0)^3 * (mX N 1 0 - mX N 2 0)
      = (triInitOf N).z3^3 * ((triInitOf N).X0 0 - (triInitOf N).X0 2)
        + (triInitOf N).z2^3 * ((triInitOf N).X0 1 - (triInitOf N).X0 2)
    rw [show mRI N (pairEdge 2 0) 0 = (triInitOf N).z3 from (mRI_zero (pairEdge 2 0)).trans rfl,
      show mRI N (pairEdge 2 1) 0 = (triInitOf N).z2 from (mRI_zero (pairEdge 2 1)).trans rfl,
      show mX N 0 0 = (triInitOf N).X0 0 from rfl,
      show mX N 2 0 = (triInitOf N).X0 2 from rfl,
      show mX N 1 0 = (triInitOf N).X0 1 from rfl]

/-- The order-zero minus force sum is the `k`-matrix force on the leading
minus column. -/
theorem forceSum_zero_m (hN : N.IsNontrueTriangle) (i : Fin 3) :
    (∑ b ∈ Finset.univ.erase i.castSucc, N.triangleForceCoeff N.qM i.castSucc b 2)
      = (triInitOf N).kForce (triInitOf N).Y0 i := by
  rw [show (2:ℕ) = 1+1 from rfl, forceSplit_m hN i 1 (by norm_num)]
  have hext : cauchySeq (rCubed (comExt (mRE N) i)) (dWm (mY N) (mWm N) i) (1+1) = 0 :=
    cauchySeq_eq_zero_of_left _ _ (1+1)
      (fun m hm => rCubed_comExt_of_le_two (mRE N) i m (by omega))
  rw [hext, add_zero]
  -- goal: FmInt ... i (1-1) = kForce Y0 i
  rw [show (1:ℕ)-1 = 0 from rfl]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
    (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl | rfl | rfl
  · unfold FmInt
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    show cauchySeq (rCubed (mRI N (pairEdge 0 1))) (fun r => mY N 1 r - mY N 0 r) 0
        + cauchySeq (rCubed (mRI N (pairEdge 0 2))) (fun r => mY N 2 r - mY N 0 r) 0
      = (triInitOf N).kForce (triInitOf N).Y0 0
    rw [cauchySeq_zero_eq, cauchySeq_zero_eq, rCubed_zero, rCubed_zero]
    show (mRI N (pairEdge 0 1) 0)^3 * (mY N 1 0 - mY N 0 0)
        + (mRI N (pairEdge 0 2) 0)^3 * (mY N 2 0 - mY N 0 0)
      = (triInitOf N).z1^3 * ((triInitOf N).Y0 1 - (triInitOf N).Y0 0)
        + (triInitOf N).z3^3 * ((triInitOf N).Y0 2 - (triInitOf N).Y0 0)
    rw [show mRI N (pairEdge 0 1) 0 = (triInitOf N).z1 from (mRI_zero (pairEdge 0 1)).trans rfl,
      show mRI N (pairEdge 0 2) 0 = (triInitOf N).z3 from (mRI_zero (pairEdge 0 2)).trans rfl,
      show mY N 1 0 = (triInitOf N).Y0 1 from rfl,
      show mY N 0 0 = (triInitOf N).Y0 0 from rfl,
      show mY N 2 0 = (triInitOf N).Y0 2 from rfl]
  · unfold FmInt
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    show cauchySeq (rCubed (mRI N (pairEdge 1 0))) (fun r => mY N 0 r - mY N 1 r) 0
        + cauchySeq (rCubed (mRI N (pairEdge 1 2))) (fun r => mY N 2 r - mY N 1 r) 0
      = (triInitOf N).kForce (triInitOf N).Y0 1
    rw [cauchySeq_zero_eq, cauchySeq_zero_eq, rCubed_zero, rCubed_zero]
    show (mRI N (pairEdge 1 0) 0)^3 * (mY N 0 0 - mY N 1 0)
        + (mRI N (pairEdge 1 2) 0)^3 * (mY N 2 0 - mY N 1 0)
      = (triInitOf N).z1^3 * ((triInitOf N).Y0 0 - (triInitOf N).Y0 1)
        + (triInitOf N).z2^3 * ((triInitOf N).Y0 2 - (triInitOf N).Y0 1)
    rw [show mRI N (pairEdge 1 0) 0 = (triInitOf N).z1 from (mRI_zero (pairEdge 1 0)).trans rfl,
      show mRI N (pairEdge 1 2) 0 = (triInitOf N).z2 from (mRI_zero (pairEdge 1 2)).trans rfl,
      show mY N 0 0 = (triInitOf N).Y0 0 from rfl,
      show mY N 1 0 = (triInitOf N).Y0 1 from rfl,
      show mY N 2 0 = (triInitOf N).Y0 2 from rfl]
  · unfold FmInt
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    show cauchySeq (rCubed (mRI N (pairEdge 2 0))) (fun r => mY N 0 r - mY N 2 r) 0
        + cauchySeq (rCubed (mRI N (pairEdge 2 1))) (fun r => mY N 1 r - mY N 2 r) 0
      = (triInitOf N).kForce (triInitOf N).Y0 2
    rw [cauchySeq_zero_eq, cauchySeq_zero_eq, rCubed_zero, rCubed_zero]
    show (mRI N (pairEdge 2 0) 0)^3 * (mY N 0 0 - mY N 2 0)
        + (mRI N (pairEdge 2 1) 0)^3 * (mY N 1 0 - mY N 2 0)
      = (triInitOf N).z3^3 * ((triInitOf N).Y0 0 - (triInitOf N).Y0 2)
        + (triInitOf N).z2^3 * ((triInitOf N).Y0 1 - (triInitOf N).Y0 2)
    rw [show mRI N (pairEdge 2 0) 0 = (triInitOf N).z3 from (mRI_zero (pairEdge 2 0)).trans rfl,
      show mRI N (pairEdge 2 1) 0 = (triInitOf N).z2 from (mRI_zero (pairEdge 2 1)).trans rfl,
      show mY N 0 0 = (triInitOf N).Y0 0 from rfl,
      show mY N 2 0 = (triInitOf N).Y0 2 from rfl,
      show mY N 1 0 = (triInitOf N).Y0 1 from rfl]

/-- The leading exterior plus coefficient at order one vanishes. -/
theorem qP3_coeff_one (hN : N.IsNontrueTriangle) : (N.qP 3).coeff (1:ℤ) = 0 := by
  have h3eq := hN.newton_coeff 3 0 N.qP (by simp)
  rw [Nat.cast_zero] at h3eq
  rw [show ((0:K)+1)*((0:K)-1)/4 = -(1/4:K) from by norm_num,
    forceSplit_three_p hN 0,
    WpForce_eq_zero_of_le_two (mRE N) (mX N) (mWp N) 0 (by norm_num),
    neg_zero] at h3eq
  exact (mul_eq_zero.mp h3eq).resolve_left (by norm_num)

/-- The leading exterior minus coefficient at order one vanishes. -/
theorem qM3_coeff_one (hN : N.IsNontrueTriangle) : (N.qM 3).coeff (1:ℤ) = 0 := by
  have h3eq := hN.newton_coeff 3 0 N.qM (by simp)
  rw [Nat.cast_zero] at h3eq
  rw [show ((0:K)+1)*((0:K)-1)/4 = -(1/4:K) from by norm_num,
    forceSplit_three_m hN 0,
    WmForce_eq_zero_of_le_two (mRE N) (mY N) (mWm N) 0 (by norm_num),
    neg_zero] at h3eq
  exact (mul_eq_zero.mp h3eq).resolve_left (by norm_num)

theorem triJet_hX1 (hN : N.IsNontrueTriangle) (i : Fin 3) :
    mX N i 1 = -4 * (triInitOf N).kForce (triInitOf N).X0 i := by
  have heq := hN.newton_coeff i.castSucc 0 N.qP (by simp)
  rw [Nat.cast_zero] at heq
  rw [show ((0:K)+1)*((0:K)-1)/4 = -(1/4:K) from by norm_num,
    forceSum_zero_p hN i] at heq
  rw [show ((↑(0:ℕ):ℤ)+1) = (1:ℤ) from by norm_num] at heq
  have h3 := qP3_coeff_one hN
  show (N.qP i.castSucc).coeff (1:ℤ) + (N.qP 3).coeff (1:ℤ)/3
      = -4 * (triInitOf N).kForce (triInitOf N).X0 i
  rw [h3, zero_div, add_zero]
  linear_combination (-4) * heq

theorem triJet_hY1 (hN : N.IsNontrueTriangle) (i : Fin 3) :
    mY N i 1 = (4/3) * (triInitOf N).kForce (triInitOf N).Y0 i := by
  have heq := hN.newton_coeff i.castSucc 2 N.qM (by simp)
  rw [Nat.cast_two] at heq
  rw [show ((2:K)+1)*((2:K)-1)/4 = (3/4:K) from by norm_num,
    forceSum_zero_m hN i] at heq
  rw [show ((↑(2:ℕ):ℤ)+1) = ((3:ℕ):ℤ) from by norm_num] at heq
  have h3 : (N.qM 3).coeff ((3:ℕ):ℤ) = 0 := by
    have h3eq := hN.newton_coeff 3 2 N.qM (by simp)
    rw [Nat.cast_two] at h3eq
    rw [show ((2:K)+1)*((2:K)-1)/4 = (3/4:K) from by norm_num,
      forceSplit_three_m hN 2,
      WmForce_eq_zero_of_le_two (mRE N) (mY N) (mWm N) 2 (by norm_num),
      neg_zero] at h3eq
    exact (mul_eq_zero.mp h3eq).resolve_left (by norm_num)
  show (N.qM i.castSucc).coeff ((3:ℕ):ℤ) + (N.qM 3).coeff ((3:ℕ):ℤ)/3
      = (4/3) * (triInitOf N).kForce (triInitOf N).Y0 i
  rw [h3, zero_div, add_zero]
  linear_combination (4/3) * heq

theorem triJet_hWp1 (hN : N.IsNontrueTriangle) : mWp N 1 = 0 := by
  have h3 := qP3_coeff_one hN
  show 4*(N.qP 3).coeff (1:ℤ)/3 = 0
  rw [h3]; ring

theorem triJet_hWm1 (hN : N.IsNontrueTriangle) : mWm N 1 = 0 := by
  have h3 := qM3_coeff_one hN
  show 4*(N.qM 3).coeff (1:ℤ)/3 = 0
  rw [h3]; ring

theorem triJet_hWp2 (hN : N.IsNontrueTriangle) :
    (3/4) * mWm N 0 * mWp N 2 = algebraMap ℂ K (Complex.I * (N.L0 : ℂ)) := by
  have h := hN.exterior_velocity
  dsimp only at h
  rw [map_mul]
  exact h.1

theorem triJet_hWm2 (hN : N.IsNontrueTriangle) :
    (3/4) * mWp N 0 * mWm N 2 =
      -(∑ i, mX N i 0 * mY N i 0) - algebraMap ℂ K (Complex.I * (N.L0 : ℂ)) := by
  have h := hN.exterior_velocity
  dsimp only at h
  rw [map_mul]
  exact h.2

theorem triJet_hinertia (hN : N.IsNontrueTriangle) :
    (∑ i, mX N i 2 * mY N i 0) =
      -(∑ i, (mX N i 0 * mY N i 2 + mX N i 1 * mY N i 1))
        - (3/4) * cauchySeq (mWp N) (mWm N) 4 := by
  have h := hN.initial_inertia
  dsimp only at h
  exact h

/-! ## The leading-column nonvanishings -/

/-- The leading reciprocals are nonzero. -/
theorem triJet_hz (hN : N.IsNontrueTriangle) (e : Fin 3) : (triInitOf N).zOf e ≠ 0 := by
  rw [triInitOf_zOf]
  have ho := (N.order_r_and_coeff (cycEdge e)).1
  rw [cycEdge_order hN e] at ho
  rw [← ho]
  exact HahnSeries.coeff_order_eq_zero.not.mpr (N.r_ne_zero (cycEdge e))

/-- The leading plus-column differences are nonzero. -/
theorem triJet_hdX (hN : N.IsNontrueTriangle) (e : Fin 3) : (triInitOf N).dX e ≠ 0 := by
  have hdiff : ∀ i j : Fin 3, ∀ m : ℕ,
      triangleInternalCoeff N.qP j m - triangleInternalCoeff N.qP i m =
        (N.qP j.castSucc - N.qP i.castSucc).coeff (m:ℤ) := by
    intro i j m
    rw [HahnSeries.coeff_sub]
    show _ = (N.qP j.castSucc).coeff _ - (N.qP i.castSucc).coeff _
    exact (qP_int_diff (N := N) i j m).symm
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
    (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl
  · show triangleInternalCoeff N.qP 1 0 - triangleInternalCoeff N.qP 0 0 ≠ 0
    rw [hdiff 0 1 0]
    exact hN.hqP0_ne
  · show triangleInternalCoeff N.qP 2 0 - triangleInternalCoeff N.qP 1 0 ≠ 0
    rw [hdiff 1 2 0]
    exact hN.hqP3_ne
  · show triangleInternalCoeff N.qP 0 0 - triangleInternalCoeff N.qP 2 0 ≠ 0
    have h' : triangleInternalCoeff N.qP 0 0 - triangleInternalCoeff N.qP 2 0
        = -((N.qP 2 - N.qP 0).coeff 0) := by
      rw [HahnSeries.coeff_sub]
      show triangleInternalCoeff N.qP 0 0 - triangleInternalCoeff N.qP 2 0
          = -((N.qP ((2:Fin 3).castSucc) - N.qP ((0:Fin 3).castSucc)).coeff ((0:ℕ):ℤ))
      rw [← hdiff 0 2 0]
      ring
    rw [h']
    exact neg_ne_zero.mpr hN.hqP1_ne

/-- The per-edge squared-length leading coefficient is the model's
squared-distance leading coefficient. -/
theorem triInitOf_S0 (hN : N.IsNontrueTriangle) (e : Fin 3) :
    (triInitOf N).S0 e = (N.ZL (cycEdge e)).coeff 2 := by
  have hs : (N.ZL (cycEdge e)).coeff 2 = N.triangleSquaredJet (cycEdge e) 1 0 := by
    have h := hN.squared_jet (cycEdge e) 0
    rw [show (2 * ((N.d (cycEdge e)).order) + ((0:ℕ):ℤ)) = ((2:ℤ)) from by
      rw [cycEdge_order hN e]; norm_num] at h
    rw [show ((N.d (cycEdge e)).order) = (1:ℤ) from cycEdge_order hN e] at h
    exact h
  have hjet : N.triangleSquaredJet (cycEdge e) 1 0 =
      SInt (mX N) (mY N) e 0 :=
    (congrFun (SInt_eq_sqDistJet (N := N) e) 0).symm
  rw [hs, hjet]
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
    (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl
  · show (triangleInternalCoeff N.qP 1 0 - triangleInternalCoeff N.qP 0 0)
        * (triangleInternalCoeff N.qM 1 2 - triangleInternalCoeff N.qM 0 2)
      = cauchySeq (fun r => triangleInternalCoeff N.qP 1 r - triangleInternalCoeff N.qP 0 r)
        (fun r => triangleInternalCoeff N.qM 1 (r+2) - triangleInternalCoeff N.qM 0 (r+2)) 0
    rw [cauchySeq_zero_eq]
  · show (triangleInternalCoeff N.qP 2 0 - triangleInternalCoeff N.qP 1 0)
        * (triangleInternalCoeff N.qM 2 2 - triangleInternalCoeff N.qM 1 2)
      = cauchySeq (fun r => triangleInternalCoeff N.qP 2 r - triangleInternalCoeff N.qP 1 r)
        (fun r => triangleInternalCoeff N.qM 2 (r+2) - triangleInternalCoeff N.qM 1 (r+2)) 0
    rw [cauchySeq_zero_eq]
  · show (triangleInternalCoeff N.qP 0 0 - triangleInternalCoeff N.qP 2 0)
        * (triangleInternalCoeff N.qM 0 2 - triangleInternalCoeff N.qM 2 2)
      = cauchySeq (fun r => triangleInternalCoeff N.qP 0 r - triangleInternalCoeff N.qP 2 r)
        (fun r => triangleInternalCoeff N.qM 0 (r+2) - triangleInternalCoeff N.qM 2 (r+2)) 0
    rw [cauchySeq_zero_eq]

/-- The per-edge `r²ZL = 1` leading relation. -/
theorem triJet_hzS0 (hN : N.IsNontrueTriangle) (e : Fin 3) :
    (triInitOf N).zOf e ^ 2 * (triInitOf N).S0 e = 1 := by
  have hZL := (N.order_ZL_and_coeff (cycEdge e)).2
  rw [show (2 * (N.d (cycEdge e)).order) = ((2:ℤ)) from by
    rw [cycEdge_order hN e]; norm_num] at hZL
  have hS := triInitOf_S0 hN e
  have hz := triInitOf_zOf (N := N) e
  have hz0 : (N.r (cycEdge e)).coeff (-1) ≠ 0 := by
    rw [← hz]; exact triJet_hz hN e
  rw [hS, hZL, hz]
  rw [show (-(N.d (cycEdge e)).order) = (-1:ℤ) from by
    rw [cycEdge_order hN e]]
  rw [show ((N.r (cycEdge e)).coeff (-1))^2 * (((N.r (cycEdge e)).coeff (-1))⁻¹)^2
      = (((N.r (cycEdge e)).coeff (-1)) * ((N.r (cycEdge e)).coeff (-1))⁻¹)^2
      from (mul_pow _ _ 2).symm,
    mul_inv_cancel₀ hz0]
  norm_num

/-- The squared-length leading coefficients are nonzero. -/
theorem triJet_hS0 (hN : N.IsNontrueTriangle) (e : Fin 3) : (triInitOf N).S0 e ≠ 0 :=
  right_ne_zero_of_mul_eq_one (triJet_hzS0 hN e)

/-- The leading minus-column differences are nonzero. -/
theorem triJet_hdY (hN : N.IsNontrueTriangle) (e : Fin 3) : (triInitOf N).dY e ≠ 0 := by
  have hS := triJet_hS0 hN e
  have hSdef : (triInitOf N).S0 e = (triInitOf N).dX e * (triInitOf N).dY e := rfl
  rw [hSdef] at hS
  exact (mul_ne_zero_iff.mp hS).2

/-- The minus-column differences in `ntY` form. -/
theorem triInitOf_dY_zero : (triInitOf N).dY 0 = N.ntY1 := by
  show triangleInternalCoeff N.qM 1 2 - triangleInternalCoeff N.qM 0 2 = N.ntY1
  rw [show N.ntY1 = (N.qM 1 - N.qM 0).coeff 2 from rfl, HahnSeries.coeff_sub]
  show _ = (N.qM 1).coeff 2 - (N.qM 0).coeff 2
  simp only [triangleInternalCoeff]
  push_cast
  ring

theorem triInitOf_dY_one : (triInitOf N).dY 1 = N.ntY2 := by
  show triangleInternalCoeff N.qM 2 2 - triangleInternalCoeff N.qM 1 2 = N.ntY2
  rw [show N.ntY2 = (N.qM 2 - N.qM 1).coeff 2 from rfl, HahnSeries.coeff_sub]
  show _ = (N.qM 2).coeff 2 - (N.qM 1).coeff 2
  simp only [triangleInternalCoeff]
  push_cast
  ring

theorem triInitOf_dY_two : (triInitOf N).dY 2 = N.ntY3 := by
  show triangleInternalCoeff N.qM 0 2 - triangleInternalCoeff N.qM 2 2 = N.ntY3
  rw [show N.ntY3 = (N.qM 0 - N.qM 2).coeff 2 from rfl, HahnSeries.coeff_sub]
  show _ = (N.qM 0).coeff 2 - (N.qM 2).coeff 2
  simp only [triangleInternalCoeff]
  push_cast
  ring

/-- The model's interior potential offset is the march offset. -/
theorem offset_eq (_hN : N.IsNontrueTriangle) (e : Fin 3) :
    trianglePotentialOffset N (cycEdge e) = mOffset (triInitOf N) (mX N) (mY N) e := by
  have hpd : ∀ i j : Fin 3, ∀ m : ℕ,
      (N.qP j.castSucc - N.qP i.castSucc).coeff (m:ℤ) = mX N j m - mX N i m := by
    intro i j m
    rw [HahnSeries.coeff_sub]
    exact qP_int_diff (N := N) i j m
  have hqd : ∀ i j : Fin 3, ∀ m : ℕ,
      (N.qM j.castSucc - N.qM i.castSucc).coeff ((2:ℤ)+(m:ℤ)) = mY N j m - mY N i m := by
    intro i j m
    rw [HahnSeries.coeff_sub]
    exact qM_int_diff_succ (N := N) i j m
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
    (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl
  · have hred : trianglePotentialOffset N (cycEdge 0)
        = (-1/2) * ((N.r 0).coeff (-1))^3 * (((N.qP (1:Fin 3).castSucc - N.qP (0:Fin 3).castSucc).coeff ((0:ℕ):ℤ)) * ((N.qM (1:Fin 3).castSucc - N.qM (0:Fin 3).castSucc).coeff ((2:ℤ)+((2:ℕ):ℤ))) + ((N.qP (1:Fin 3).castSucc - N.qP (0:Fin 3).castSucc).coeff ((1:ℕ):ℤ)) * ((N.qM (1:Fin 3).castSucc - N.qM (0:Fin 3).castSucc).coeff ((2:ℤ)+((1:ℕ):ℤ))))
          + (3/8) * ((N.r 0).coeff (-1))^5 * (((N.qP (1:Fin 3).castSucc - N.qP (0:Fin 3).castSucc).coeff ((0:ℕ):ℤ)) * ((N.qM (1:Fin 3).castSucc - N.qM (0:Fin 3).castSucc).coeff ((2:ℤ)+((1:ℕ):ℤ))) + ((N.qP (1:Fin 3).castSucc - N.qP (0:Fin 3).castSucc).coeff ((1:ℕ):ℤ)) * ((N.qM (1:Fin 3).castSucc - N.qM (0:Fin 3).castSucc).coeff ((2:ℤ)+((0:ℕ):ℤ))))^2 := rfl
    have hmred : mOffset (triInitOf N) (mX N) (mY N) 0
        = -(1/2) * ((triInitOf N).zOf 0)^3 * ((mX N 1 0 - mX N 0 0) * (mY N 1 2 - mY N 0 2) + (mX N 1 1 - mX N 0 1) * (mY N 1 1 - mY N 0 1))
          + (3/8) * ((triInitOf N).zOf 0)^5 * ((mX N 1 0 - mX N 0 0) * (mY N 1 1 - mY N 0 1) + (mX N 1 1 - mX N 0 1) * (mY N 1 0 - mY N 0 0))^2 := rfl
    rw [hred, hmred, hpd 0 1 0, hpd 0 1 1, hqd 0 1 0, hqd 0 1 1, hqd 0 1 2,
      show ((N.r 0).coeff (-1)) = (triInitOf N).zOf 0 from (triInitOf_zOf (N := N) 0).symm]
    ring
  · have hred : trianglePotentialOffset N (cycEdge 1)
        = (-1/2) * ((N.r 3).coeff (-1))^3 * (((N.qP (2:Fin 3).castSucc - N.qP (1:Fin 3).castSucc).coeff ((0:ℕ):ℤ)) * ((N.qM (2:Fin 3).castSucc - N.qM (1:Fin 3).castSucc).coeff ((2:ℤ)+((2:ℕ):ℤ))) + ((N.qP (2:Fin 3).castSucc - N.qP (1:Fin 3).castSucc).coeff ((1:ℕ):ℤ)) * ((N.qM (2:Fin 3).castSucc - N.qM (1:Fin 3).castSucc).coeff ((2:ℤ)+((1:ℕ):ℤ))))
          + (3/8) * ((N.r 3).coeff (-1))^5 * (((N.qP (2:Fin 3).castSucc - N.qP (1:Fin 3).castSucc).coeff ((0:ℕ):ℤ)) * ((N.qM (2:Fin 3).castSucc - N.qM (1:Fin 3).castSucc).coeff ((2:ℤ)+((1:ℕ):ℤ))) + ((N.qP (2:Fin 3).castSucc - N.qP (1:Fin 3).castSucc).coeff ((1:ℕ):ℤ)) * ((N.qM (2:Fin 3).castSucc - N.qM (1:Fin 3).castSucc).coeff ((2:ℤ)+((0:ℕ):ℤ))))^2 := rfl
    have hmred : mOffset (triInitOf N) (mX N) (mY N) 1
        = -(1/2) * ((triInitOf N).zOf 1)^3 * ((mX N 2 0 - mX N 1 0) * (mY N 2 2 - mY N 1 2) + (mX N 2 1 - mX N 1 1) * (mY N 2 1 - mY N 1 1))
          + (3/8) * ((triInitOf N).zOf 1)^5 * ((mX N 2 0 - mX N 1 0) * (mY N 2 1 - mY N 1 1) + (mX N 2 1 - mX N 1 1) * (mY N 2 0 - mY N 1 0))^2 := rfl
    rw [hred, hmred, hpd 1 2 0, hpd 1 2 1, hqd 1 2 0, hqd 1 2 1, hqd 1 2 2,
      show ((N.r 3).coeff (-1)) = (triInitOf N).zOf 1 from (triInitOf_zOf (N := N) 1).symm]
    ring
  · have hred : trianglePotentialOffset N (cycEdge 2)
        = (-1/2) * ((N.r 1).coeff (-1))^3 * (((N.qP (2:Fin 3).castSucc - N.qP (0:Fin 3).castSucc).coeff ((0:ℕ):ℤ)) * ((N.qM (2:Fin 3).castSucc - N.qM (0:Fin 3).castSucc).coeff ((2:ℤ)+((2:ℕ):ℤ))) + ((N.qP (2:Fin 3).castSucc - N.qP (0:Fin 3).castSucc).coeff ((1:ℕ):ℤ)) * ((N.qM (2:Fin 3).castSucc - N.qM (0:Fin 3).castSucc).coeff ((2:ℤ)+((1:ℕ):ℤ))))
          + (3/8) * ((N.r 1).coeff (-1))^5 * (((N.qP (2:Fin 3).castSucc - N.qP (0:Fin 3).castSucc).coeff ((0:ℕ):ℤ)) * ((N.qM (2:Fin 3).castSucc - N.qM (0:Fin 3).castSucc).coeff ((2:ℤ)+((1:ℕ):ℤ))) + ((N.qP (2:Fin 3).castSucc - N.qP (0:Fin 3).castSucc).coeff ((1:ℕ):ℤ)) * ((N.qM (2:Fin 3).castSucc - N.qM (0:Fin 3).castSucc).coeff ((2:ℤ)+((0:ℕ):ℤ))))^2 := rfl
    have hmred : mOffset (triInitOf N) (mX N) (mY N) 2
        = -(1/2) * ((triInitOf N).zOf 2)^3 * ((mX N 0 0 - mX N 2 0) * (mY N 0 2 - mY N 2 2) + (mX N 0 1 - mX N 2 1) * (mY N 0 1 - mY N 2 1))
          + (3/8) * ((triInitOf N).zOf 2)^5 * ((mX N 0 0 - mX N 2 0) * (mY N 0 1 - mY N 2 1) + (mX N 0 1 - mX N 2 1) * (mY N 0 0 - mY N 2 0))^2 := rfl
    rw [hred, hmred, hpd 0 2 0, hpd 0 2 1, hqd 0 2 0, hqd 0 2 1, hqd 0 2 2,
      show ((N.r 1).coeff (-1)) = (triInitOf N).zOf 2 from (triInitOf_zOf (N := N) 2).symm]
    ring

/-- The order-one potential row of the model is the march's first potential
identity. -/
theorem triJet_hpotential1 (hN : N.IsNontrueTriangle) :
    (1/2) * ((triInitOf N).z1^3 * (triInitOf N).dY 0 * (mX N 1 2 - mX N 0 2)
      + (triInitOf N).z2^3 * (triInitOf N).dY 1 * (mX N 2 2 - mX N 1 2)
      + (triInitOf N).z3^3 * (triInitOf N).dY 2 * (mX N 0 2 - mX N 2 2)) =
    (∑ e, mOffset (triInitOf N) (mX N) (mY N) e)
      + (∑ i, rExtJet (triInitOf N) N.exteriorSlope ((N.d 5).coeff 0)
          (mX N) (mY N) (mWp N) (mWm N) i 1) := by
  have h := hN.initial_potential
  dsimp only at h
  have ht1 : (N.qP 1 - N.qP 0).coeff 2 = mX N 1 2 - mX N 0 2 := by
    rw [HahnSeries.coeff_sub]
    exact qP_int_diff (N := N) 0 1 2
  have ht2 : (N.qP 2 - N.qP 1).coeff 2 = mX N 2 2 - mX N 1 2 := by
    rw [HahnSeries.coeff_sub]
    exact qP_int_diff (N := N) 1 2 2
  have ht3 : (N.qP 0 - N.qP 2).coeff 2 = mX N 0 2 - mX N 2 2 := by
    rw [HahnSeries.coeff_sub]
    exact qP_int_diff (N := N) 2 0 2
  have he0 : (N.r 2).coeff 1 = rExtJet (triInitOf N) N.exteriorSlope ((N.d 5).coeff 0)
      (mX N) (mY N) (mWp N) (mWm N) 0 1 := (rExtJet_eq hN 0 1).symm
  have he1 : (N.r 4).coeff 1 = rExtJet (triInitOf N) N.exteriorSlope ((N.d 5).coeff 0)
      (mX N) (mY N) (mWp N) (mWm N) 1 1 := (rExtJet_eq hN 1 1).symm
  have he2 : (N.r 5).coeff 1 = rExtJet (triInitOf N) N.exteriorSlope ((N.d 5).coeff 0)
      (mX N) (mY N) (mWp N) (mWm N) 2 1 := (rExtJet_eq hN 2 1).symm
  rw [show N.ntZ1 = (triInitOf N).z1 from rfl,
    show N.ntZ2 = (triInitOf N).z2 from rfl,
    show N.ntZ3 = (triInitOf N).z3 from rfl,
    show N.ntY1 = (triInitOf N).dY 0 from (triInitOf_dY_zero (N := N)).symm,
    show N.ntY2 = (triInitOf N).dY 1 from (triInitOf_dY_one (N := N)).symm,
    show N.ntY3 = (triInitOf N).dY 2 from (triInitOf_dY_two (N := N)).symm,
    ht1, ht2, ht3,
    show trianglePotentialOffset N 0 = mOffset (triInitOf N) (mX N) (mY N) 0 from offset_eq hN 0,
    show trianglePotentialOffset N 3 = mOffset (triInitOf N) (mX N) (mY N) 1 from offset_eq hN 1,
    show trianglePotentialOffset N 1 = mOffset (triInitOf N) (mX N) (mY N) 2 from offset_eq hN 2,
    he0, he1, he2] at h
  rw [Fin.sum_univ_three (fun e : Fin 3 => mOffset (triInitOf N) (mX N) (mY N) e),
    Fin.sum_univ_three (fun i : Fin 3 => rExtJet (triInitOf N) N.exteriorSlope ((N.d 5).coeff 0)
      (mX N) (mY N) (mWp N) (mWm N) i 1)]
  linear_combination h

/-- The Cramer determinant of the model is the march initial determinant. -/
theorem triJet_hdet (_hN : N.IsNontrueTriangle)
    (hdet : triangleInitialDet (N.ntZ1^3) (N.ntZ2^3) (N.ntZ3^3) N.ntY1 N.ntY2 ≠ 0) :
    triangleInitialDet ((triInitOf N).z1^3) ((triInitOf N).z2^3) ((triInitOf N).z3^3)
      ((triInitOf N).dY 0) ((triInitOf N).dY 1) ≠ 0 := by
  rw [show (triInitOf N).z1 = N.ntZ1 from rfl,
    show (triInitOf N).z2 = N.ntZ2 from rfl,
    show (triInitOf N).z3 = N.ntZ3 from rfl,
    triInitOf_dY_zero (N := N), triInitOf_dY_one (N := N)]
  exact hdet

/-- The potential rows of the model are the march potential rows. -/
theorem triJet_hpot (hN : N.IsNontrueTriangle) (m : ℕ) (hm : 0 < m) :
    (∑ e, rIntJet (triInitOf N) (mX N) (mY N) e (m+1))
      + (∑ i, rExtJet (triInitOf N) N.exteriorSlope ((N.d 5).coeff 0)
          (mX N) (mY N) (mWp N) (mWm N) i m) = 0 := by
  have h := hN.potential_jet m hm
  dsimp only at h
  have h0 : triangleReciprocalJet ((N.r 0).coeff (-1)) (N.triangleSquaredJet 0 1) (m+1)
      = rIntJet (triInitOf N) (mX N) (mY N) 0 (m+1) := by
    show triangleReciprocalJet ((N.r 0).coeff (-1)) (N.triangleSquaredJet 0 1) (m+1)
      = triangleReciprocalJet ((triInitOf N).zOf 0) (SInt (mX N) (mY N) 0) (m+1)
    rw [show ((N.r 0).coeff (-1)) = (triInitOf N).zOf 0 from
        (triInitOf_zOf (N := N) 0).symm,
      show N.triangleSquaredJet 0 1 = SInt (mX N) (mY N) 0 from
        (SInt_eq_sqDistJet (N := N) 0).symm]
  have h1 : triangleReciprocalJet ((N.r 3).coeff (-1)) (N.triangleSquaredJet 3 1) (m+1)
      = rIntJet (triInitOf N) (mX N) (mY N) 1 (m+1) := by
    show triangleReciprocalJet ((N.r 3).coeff (-1)) (N.triangleSquaredJet 3 1) (m+1)
      = triangleReciprocalJet ((triInitOf N).zOf 1) (SInt (mX N) (mY N) 1) (m+1)
    rw [show ((N.r 3).coeff (-1)) = (triInitOf N).zOf 1 from
        (triInitOf_zOf (N := N) 1).symm,
      show N.triangleSquaredJet 3 1 = SInt (mX N) (mY N) 1 from
        (SInt_eq_sqDistJet (N := N) 1).symm]
  have h2 : triangleReciprocalJet ((N.r 1).coeff (-1)) (N.triangleSquaredJet 1 1) (m+1)
      = rIntJet (triInitOf N) (mX N) (mY N) 2 (m+1) := by
    show triangleReciprocalJet ((N.r 1).coeff (-1)) (N.triangleSquaredJet 1 1) (m+1)
      = triangleReciprocalJet ((triInitOf N).zOf 2) (SInt (mX N) (mY N) 2) (m+1)
    rw [show ((N.r 1).coeff (-1)) = (triInitOf N).zOf 2 from
        (triInitOf_zOf (N := N) 2).symm,
      show N.triangleSquaredJet 1 1 = SInt (mX N) (mY N) 2 from
        (SInt_eq_sqDistJet (N := N) 2).symm]
  have e0 : triangleReciprocalJet ((N.r 2).coeff (0:ℤ)) (N.triangleSquaredJet 2 0) m
      = rExtJet (triInitOf N) N.exteriorSlope ((N.d 5).coeff 0)
          (mX N) (mY N) (mWp N) (mWm N) 0 m := by
    show triangleReciprocalJet ((N.r 2).coeff (0:ℤ)) (N.triangleSquaredJet 2 0) m
      = triangleReciprocalJet (extLead (triInitOf N).X0 N.exteriorSlope ((N.d 5).coeff 0) 0)
          (SExt (mX N) (mY N) (mWp N) (mWm N) 0) m
    rw [show ((N.r 2).coeff (0:ℤ)) = extLead (triInitOf N).X0 N.exteriorSlope ((N.d 5).coeff 0) 0
        from (extLead_triInitOf hN 0).symm,
      show N.triangleSquaredJet 2 0 = SExt (mX N) (mY N) (mWp N) (mWm N) 0
        from (SExt_eq_sqDistJet hN 0).symm]
  have e1 : triangleReciprocalJet ((N.r 4).coeff (0:ℤ)) (N.triangleSquaredJet 4 0) m
      = rExtJet (triInitOf N) N.exteriorSlope ((N.d 5).coeff 0)
          (mX N) (mY N) (mWp N) (mWm N) 1 m := by
    show triangleReciprocalJet ((N.r 4).coeff (0:ℤ)) (N.triangleSquaredJet 4 0) m
      = triangleReciprocalJet (extLead (triInitOf N).X0 N.exteriorSlope ((N.d 5).coeff 0) 1)
          (SExt (mX N) (mY N) (mWp N) (mWm N) 1) m
    rw [show ((N.r 4).coeff (0:ℤ)) = extLead (triInitOf N).X0 N.exteriorSlope ((N.d 5).coeff 0) 1
        from (extLead_triInitOf hN 1).symm,
      show N.triangleSquaredJet 4 0 = SExt (mX N) (mY N) (mWp N) (mWm N) 1
        from (SExt_eq_sqDistJet hN 1).symm]
  have e2 : triangleReciprocalJet ((N.r 5).coeff (0:ℤ)) (N.triangleSquaredJet 5 0) m
      = rExtJet (triInitOf N) N.exteriorSlope ((N.d 5).coeff 0)
          (mX N) (mY N) (mWp N) (mWm N) 2 m := by
    show triangleReciprocalJet ((N.r 5).coeff (0:ℤ)) (N.triangleSquaredJet 5 0) m
      = triangleReciprocalJet (extLead (triInitOf N).X0 N.exteriorSlope ((N.d 5).coeff 0) 2)
          (SExt (mX N) (mY N) (mWp N) (mWm N) 2) m
    rw [show ((N.r 5).coeff (0:ℤ)) = extLead (triInitOf N).X0 N.exteriorSlope ((N.d 5).coeff 0) 2
        from (extLead_triInitOf hN 2).symm,
      show N.triangleSquaredJet 5 0 = SExt (mX N) (mY N) (mWp N) (mWm N) 2
        from (SExt_eq_sqDistJet hN 2).symm]
  rw [Fin.sum_univ_three (fun e : Fin 3 =>
      rIntJet (triInitOf N) (mX N) (mY N) e (m+1)),
    Fin.sum_univ_three (fun i : Fin 3 =>
      rExtJet (triInitOf N) N.exteriorSlope ((N.d 5).coeff 0)
        (mX N) (mY N) (mWp N) (mWm N) i m)]
  rw [← h0, ← h1, ← h2, ← e0, ← e1, ← e2]
  exact h

/-- The order-two plus column is centered. -/
theorem triJet_hX2c (_hN : N.IsNontrueTriangle) : (∑ i, mX N i 2) = 0 := by
  have h := congrArg (fun f : LaurentSeries K => f.coeff (2:ℤ)) N.sum_qP_eq_zero
  rw [Fin.sum_univ_four] at h
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at h
  rw [Fin.sum_univ_three]
  simp only [triangleInternalCoeff]
  push_cast
  linear_combination h

/-- The march leading plus differences at absolute order two are nonzero. -/
theorem triJet_hd31 (hN : N.IsNontrueTriangle) :
    (triInitOf N).X0 2 - (triInitOf N).X0 1 ≠ 0 := by
  have h : (triInitOf N).X0 2 - (triInitOf N).X0 1 = (N.qP 2 - N.qP 1).coeff 0 := by
    rw [HahnSeries.coeff_sub]
    show triangleInternalCoeff N.qP 2 0 - triangleInternalCoeff N.qP 1 0
      = (N.qP 2).coeff 0 - (N.qP 1).coeff 0
    rw [← qP_int_diff (N := N) 1 2 0]
    rfl
  rw [h]
  exact hN.hqP3_ne

theorem triJet_hd30 (hN : N.IsNontrueTriangle) :
    (triInitOf N).X0 2 - (triInitOf N).X0 0 ≠ 0 := by
  have h : (triInitOf N).X0 2 - (triInitOf N).X0 0 = (N.qP 2 - N.qP 0).coeff 0 := by
    rw [HahnSeries.coeff_sub]
    show triangleInternalCoeff N.qP 2 0 - triangleInternalCoeff N.qP 0 0
      = (N.qP 2).coeff 0 - (N.qP 0).coeff 0
    rw [← qP_int_diff (N := N) 0 2 0]
    rfl
  rw [h]
  exact hN.hqP1_ne

/-! ## The bridge theorem -/

/-- A nontrue-triangle Laurent model produces a gauge-normalized nontrue
triangle jet. -/
noncomputable def IsNontrueTriangle.toTriJet (hN : N.IsNontrueTriangle)
    (hdet : triangleInitialDet (N.ntZ1^3) (N.ntZ2^3) (N.ntZ3^3) N.ntY1 N.ntY2 ≠ 0)
    (hbound : triangleBoundary 1 ((cRatio (triInitOf N).X0)⁻¹)
      (4*(1+(cRatio (triInitOf N).X0)⁻¹)/3) N.exteriorSlope ≠ 0) :
    TriJet K where
  I := triInitOf N
  q := N.exteriorSlope
  h := (N.d 5).coeff 0
  w := algebraMap ℂ K (Complex.I * (N.L0 : ℂ))
  X := mX N
  Y := mY N
  Wp := mWp N
  Wm := mWm N
  hz := triJet_hz hN
  hdX := triJet_hdX hN
  hdY := triJet_hdY hN
  hS0 := triJet_hS0 hN
  hzS0 := triJet_hzS0 hN
  hd31 := triJet_hd31 hN
  hd30 := triJet_hd30 hN
  hh := by
    have := (hN.exterior_chart)
    dsimp only at this
    exact this.1
  hb := bChart_triInitOf_ne_zero hN
  ha := aChart_triInitOf_ne_zero hN
  hdChart := hdChart_triInitOf hN
  h1Chart := h1Chart_triInitOf hN hbound
  hbound := hbound
  hSext0 := sext0_ne_zero hN
  hX0f := fun i => rfl
  hX1 := triJet_hX1 hN
  hY0f := fun i => rfl
  hY1 := triJet_hY1 hN
  hWp0 := (aChart_triInitOf hN).symm
  hWm0 := (bChart_triInitOf hN).symm
  hWp1 := triJet_hWp1 hN
  hWm1 := triJet_hWm1 hN
  hWp2 := triJet_hWp2 hN
  hWm2 := triJet_hWm2 hN
  hXk := triJet_hXk hN
  hYk := triJet_hYk hN
  hWpk := triJet_hWpk hN
  hWmk := triJet_hWmk hN
  hX2c := triJet_hX2c hN
  hdet := triJet_hdet hN hdet
  hinertia := triJet_hinertia hN
  hpotential1 := triJet_hpotential1 hN
  hpot := triJet_hpot hN

end FiniteInertialLaurentModel
end Saari.EqualMass
