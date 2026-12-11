import SaariVerification.FiniteAttachedTriangleAffinePolynomials

namespace SaariVerification

open Polynomial

set_option maxHeartbeats 5700000 in
/-- If all three triangle squares have the same root multiplicities
modulo two, an affine small factor must be proportional to its own
large factor. -/
theorem attached_triangle_three_affine_square_shape {K : Type*} [Field K] [CharZero K]
    (s : K) (hs : s ≠ 0) (A : Fin 3 → K[X]) (hA : ∀ i, A i ≠ 0)
    (hADeg : ∀ i, (A i).natDegree ≤ 1) :
    let L := attachedTriangleLargeFactors s
    let P (i : Fin 3) := L i * A i
    (∀ i j x, (P i).rootMultiplicity x % 2 = (P j).rootMultiplicity x % 2) →
    ∀ i, ∃ c : K, c ≠ 0 ∧ A i = C c * L i := by
  intro L P hParity i
  let r := attachedTriangleRoots s
  have hL (i : Fin 3) : L i ≠ 0 := attached_triangle_large_factor_ne_zero s i
  have hDeg (i : Fin 3) : (L i).natDegree ≤ 1 := (attached_triangle_large_factor_degree s i).le
  have hLR (i : Fin 3) : (L i).IsRoot (r i) := attached_triangle_large_factor_root s i
  have hOther (i j : Fin 3) (hij : i ≠ j) : (L i).eval (r j) ≠ 0 :=
    attached_triangle_large_factor_eval_ne_zero s hs i j hij
  have hRoot (i : Fin 3) : (L i).rootMultiplicity (r i) = 1 :=
    affine_polynomial_root_multiplicity_one _ _ (hL i) (hDeg i) (hLR i)
  have hProd (i : Fin 3) (x : K) :
      (P i).rootMultiplicity x = (L i).rootMultiplicity x + (A i).rootMultiplicity x :=
    rootMultiplicity_mul (mul_ne_zero (hL i) (hA i))
  apply affine_polynomial_root_proportional (A i) (L i) (r i) (hA i) (hL i) (hADeg i) (hDeg i) _ (hLR i)
  by_contra hNo
  have hAtI : (P i).rootMultiplicity (r i) % 2 = 1 := by
    rw [hProd, hRoot, rootMultiplicity_eq_zero hNo, add_zero]
  have hFactor (j : Fin 3) (hji : j ≠ i) : ∃ c : K, c ≠ 0 ∧ A j = C c * L i := by
    have he := (hParity j i (r i)).trans hAtI
    have hR : (A j).IsRoot (r i) := by
      by_contra hMiss
      rw [hProd, rootMultiplicity_eq_zero (hOther j i hji), rootMultiplicity_eq_zero hMiss] at he
      omega
    exact affine_polynomial_root_proportional (A j) (L i) (r i) (hA j) (hL i)
      (hADeg j) (hDeg i) hR (hLR i)
  have hDistinct : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by decide
  obtain ⟨j, k, hj, hk, hjk⟩ := hDistinct i
  obtain ⟨c, hc, hcEq⟩ := hFactor j hj
  obtain ⟨b, hb, hbEq⟩ := hFactor k hk
  have hNoj : ¬ (A j).IsRoot (r j) := by
    rw [hcEq, IsRoot.def, eval_mul, eval_C]
    exact mul_ne_zero hc (hOther i j hj.symm)
  have hNok : ¬ (A k).IsRoot (r j) := by
    rw [hbEq, IsRoot.def, eval_mul, eval_C]
    exact mul_ne_zero hb (hOther i j hj.symm)
  have he := hParity j k (r j)
  rw [hProd, hProd, hRoot, rootMultiplicity_eq_zero hNoj,
    rootMultiplicity_eq_zero (hOther k j hjk.symm), rootMultiplicity_eq_zero hNok] at he
  omega

end SaariVerification
