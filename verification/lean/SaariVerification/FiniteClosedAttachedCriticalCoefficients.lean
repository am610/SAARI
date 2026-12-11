import SaariVerification.FiniteClosedAttachedCriticalForcePairing
import SaariVerification.FiniteTriangleHorizontal
import SaariVerification.LaurentSignedReciprocalDefect

namespace SaariVerification

noncomputable section

open scoped LaurentSeries BigOperators

variable {K : Type*} [Field K]

/-- The centered weighted triangle force inherits the sum of the
column and weight bounds, including when its first coefficient vanishes. -/
theorem triangle_weighted_force_laurent_term (m n : ℤ) (X W : Fin 3 → K⸨X⸩) (x w : Fin 3 → K)
    (hX : ∀ i, LaurentTermAt (X i) m (x i)) (hW : ∀ i, LaurentTermAt (W i) n (w i)) (i : Fin 3) :
    LaurentTermAt (triangleWeightedForce W X i) (m + n) (triangleWeightedForce w x i) := by
  fin_cases i
  · exact (((hX 1).sub (hX 0)).mul (hW 0)).add (((hX 2).sub (hX 0)).mul (hW 2))
  · exact (((hX 0).sub (hX 1)).mul (hW 0)).add (((hX 2).sub (hX 1)).mul (hW 1))
  · exact (((hX 1).sub (hX 2)).mul (hW 1)).add (((hX 0).sub (hX 2)).mul (hW 2))

variable [CharZero K]

set_option maxRecDepth 4200 in
set_option maxHeartbeats 12600000 in
/-- At the first critical correction the large triangle force has
one term from the position correction and one from the weight correction. -/
theorem attached_critical_inner_force_coefficient (s j : ℤ)
    (X r g : Fin 3 → K⸨X⸩) (x ξ β δ : Fin 3 → K) (hβ : ∀ i, β i ≠ 0)
    (hX : ∀ i, LaurentTermAt (X i) 0 (x i))
    (hX' : ∀ i, LaurentTermAt (X i - HahnSeries.single 0 (x i)) j (ξ i))
    (hR : ∀ i, LaurentTermAt (r i) s (β i)) (hG : ∀ i, LaurentTermAt (g i) s (β i))
    (hGap : ∀ i, LaurentTermAt (r i ^ 2 - g i ^ 2) (2 * s + j) (δ i))
    (S : K⸨X⸩) (hScale : ∀ i, (g i)⁻¹ ^ 3 = S * HahnSeries.C ((β i)⁻¹ ^ 3))
    (hLead : ∀ i, triangleWeightedForce (fun k => (β k)⁻¹ ^ 3) x i = 0) (i : Fin 3) :
    let w (k : Fin 3) := (β k)⁻¹ ^ 3
    let w₁ (k : Fin 3) := -(3 / 2 : K) * (β k)⁻¹ ^ 5 * δ k
    LaurentTermAt (triangleWeightedForce (fun k => (r k)⁻¹ ^ 3) X i) (-3 * s + j)
      (triangleWeightedForce w ξ i + triangleWeightedForce w₁ x i) := by
  intro w w₁
  let R (k : Fin 3) := (r k)⁻¹ ^ 3
  let G (k : Fin 3) := (g k)⁻¹ ^ 3
  let C : K →+* K⸨X⸩ := HahnSeries.C
  let x₀ := C ∘ x
  let P (k : Fin 3) := X k - x₀ k
  let W (k : Fin 3) := R k - G k
  have hW (k : Fin 3) : LaurentTermAt (W k) (-3 * s + j) (w₁ k) :=
    (laurent_signed_reciprocal_defect s j _ _ (hβ k) _ _ (hR k) (hG k) (hGap k)).1
  have hG' (k : Fin 3) : LaurentTermAt (G k) (-3 * s) (w k) := by
    simpa only [mul_neg, neg_mul] using ((hG k).inv (hβ k)).cube
  have hP (k : Fin 3) : LaurentTermAt (P k) j (ξ k) := by
    simpa only [P, x₀, C, Function.comp_apply, HahnSeries.C_apply] using hX' k
  have hZero : triangleWeightedForce G x₀ i = 0 := by
    have hC : triangleWeightedForce (C ∘ w) x₀ i = 0 := by
      rw [← map_triangle_weighted_force C, hLead, map_zero]
    have hS : triangleWeightedForce G x₀ i = S * triangleWeightedForce (C ∘ w) x₀ i := by
      fin_cases i <;> simp [triangleWeightedForce, hScale, G, C, w, Function.comp_apply] <;> ring
    rw [hS, hC, mul_zero]
  have hSplit : triangleWeightedForce R X i =
      triangleWeightedForce G x₀ i + triangleWeightedForce G P i + triangleWeightedForce W X i := by
    fin_cases i <;> simp [triangleWeightedForce, W, P] <;> ring
  have hLin : LaurentTermAt (triangleWeightedForce G P i) (-3 * s + j) (triangleWeightedForce w ξ i) := by
    simpa only [add_comm j (-3 * s)] using triangle_weighted_force_laurent_term j (-3 * s) P G ξ w hP hG' i
  have hCor : LaurentTermAt (triangleWeightedForce W X i) (-3 * s + j) (triangleWeightedForce w₁ x i) := by
    simpa only [zero_add] using triangle_weighted_force_laurent_term 0 (-3 * s + j) X W x w₁ hX hW i
  rw [hSplit, hZero, zero_add]
  exact hLin.add hCor

set_option maxHeartbeats 7800000 in
/-- At the critical degree the sum of inner reciprocal corrections
is the negative of the leading attachment reciprocal. -/
theorem attached_critical_inner_potential_coefficient (s d j : ℤ) (hd : 0 < d) (hj : 0 < j) (hOrder : -s + j = -d)
    (r g : Fin 3 → K⸨X⸩) (β δ : Fin 3 → K) (hβ : ∀ i, β i ≠ 0)
    (hR : ∀ i, LaurentTermAt (r i) s (β i)) (hG : ∀ i, LaurentTermAt (g i) s (β i))
    (hGap : ∀ i, LaurentTermAt (r i ^ 2 - g i ^ 2) (2 * s + j) (δ i))
    (hSumG : ∑ i, (g i)⁻¹ = 0) (rA U : K⸨X⸩) (βA : K) (hβA : βA ≠ 0)
    (hA : LaurentTermAt rA d βA) (hU : LaurentTermAt U 0 (U.coeff 0))
    (hPotential : U = (∑ i, (r i)⁻¹) + rA⁻¹) :
    (∑ i, -(1 / 2 : K) * (β i)⁻¹ ^ 3 * δ i) + βA⁻¹ = 0 := by
  have hR' (i : Fin 3) : LaurentTermAt ((r i)⁻¹ - (g i)⁻¹) (-d) (-(1 / 2 : K) * (β i)⁻¹ ^ 3 * δ i) := by
    simpa only [hOrder] using laurent_signed_reciprocal_first_term s j hj _ _ (hβ i) _ _ (hR i) (hG i) (hGap i)
  have hT := LaurentTermAt.finset_sum Finset.univ (fun i _ => hR' i)
  rw [Finset.sum_sub_distrib, hSumG, sub_zero] at hT
  have he := (hT.add (hA.inv hβA)).coeff
  rw [← hPotential, (hU.earlier (neg_lt_zero.mpr hd)).coeff] at he
  exact he.symm

end

end SaariVerification
