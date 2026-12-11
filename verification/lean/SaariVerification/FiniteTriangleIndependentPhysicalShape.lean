import SaariVerification.FiniteTriangleIndependentPhysicalShapeData

namespace SaariVerification.IndependentPhysicalShape

open Polynomial TriangleCoefficient

theorem relation_eq : DenseMonicQuotient.modulus relation =
    (triangleTerminalProfilePolynomial true).map (Int.castRingHom ℚ) := by
  rw [DenseMonicQuotient.modulus_eq_coefficients, triangleTerminalProfilePolynomial, if_pos rfl,
    triangleProfilePolynomial, if_pos rfl, map_polynomialOfCoefficients]
  congr 1

noncomputable def evaluate {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) : A →+* K :=
  let hh : (DenseMonicQuotient.modulus relation).eval₂ (Rat.castHom K) a = 0 := by
    rw [relation_eq, Polynomial.eval₂_map, show (Rat.castHom K).comp (Int.castRingHom ℚ) = Int.castRingHom K from Subsingleton.elim _ _]
    exact ha
  (AdjoinRoot.lift (Rat.castHom K) a hh).comp (DenseMonicQuotient.toAdjoinRoot (h := relation))

theorem evaluate_root {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) : evaluate a ha root = a := by
  unfold evaluate root
  rw [RingHom.comp_apply]
  apply Eq.trans (congrArg (AdjoinRoot.lift (Rat.castHom K) a _) (DenseMonicQuotient.toAdjoinRoot_root (h := relation)))
  exact AdjoinRoot.lift_root _

private theorem map_column {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    (r v : R) (hr : f r = 1/3) :
    let k := -r * (2+v)
    f ∘ ![k,k+1,k+1+v] = triangleColumnFromDifferences 1 (f v) := by
  intro k
  have hc : f k = -(2 * 1 + f v) / 3 := by
    simp only [k, map_mul, map_neg, hr, map_add, map_ofNat]
    ring
  funext j
  fin_cases j
  · exact hc
  · exact (map_add f k 1).trans (by rw [map_one, hc]; rfl)
  · exact (map_add f (k+1) v).trans (by rw [map_add, map_one, hc]; rfl)

private theorem map_reciprocals {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (v : R) : f ∘ triangleNormalizedReciprocals v =
    triangleNormalizedReciprocals (f v) := by
  funext j
  fin_cases j
  · exact map_one f
  · rfl
  · change f (-1-v) = -1 - f v
    rw [map_sub, map_neg, map_one]

private theorem map_weight {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (v : R) (j : Fin 3) : f (weight v j) = weight (f v) j := by
  have hz (k : Fin 3) : f (triangleNormalizedReciprocals v k) =
    triangleNormalizedReciprocals (f v) k := congrFun (map_reciprocals f v) k
  unfold weight
  rw [map_mul, map_sub, map_pow, map_pow, map_pow, hz, hz, hz]

private theorem solve_edges {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    (v x y : R) (hs : weight v 0 * y = weight v 1) (ht : (v^2 * y) * x = 1)
    (h0 : weight (f v) 0 ≠ 0) (h1 : weight (f v) 1 ≠ 0) (hv : f v ≠ 0) :
    f y = weight (f v) 1 / weight (f v) 0 ∧ f x = (f v)⁻¹ ^ 2 / f y := by
  have hy := congrArg f hs
  rw [map_mul, map_weight, map_weight] at hy
  have ey := (eq_div_iff h0).2 (by simpa only [mul_comm] using hy : f y * weight (f v) 0 = weight (f v) 1)
  have hn : f y ≠ 0 := ey ▸ div_ne_zero h1 h0
  have hx := congrArg f ht
  rw [map_mul, map_mul, map_pow, map_one] at hx
  refine ⟨ey, ?_⟩
  field_simp [hn,hv]
  linear_combination hx

theorem evaluate_columns {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    let f := evaluate a ha
    terminalColumns true a = (f ∘ column plusEdge, f ∘ column minusEdge, f ∘ reciprocals) := by
  intro f
  have fr : f root = a := evaluate_root a ha
  have hr : f.comp scalar = Rat.castHom K := Subsingleton.elim _ _
  have hthird : f (scalar (1/3)) = (1/3 : K) := by
    change (f.comp scalar) (1/3) = _
    rw [hr, map_div₀, map_one, map_ofNat]
  have hcol (v : A) : f ∘ column v = triangleColumnFromDifferences 1 (f v) := by
    exact map_column f (scalar (1/3)) v hthird
  have hrec : f ∘ reciprocals = triangleNormalizedReciprocals a :=
    (map_reciprocals f root).trans (congrArg triangleNormalizedReciprocals fr)
  obtain ⟨ha0,_,hn⟩ := profile_numerators_ne_zero_of_root true a ha
  have h0 : weight a 0 ≠ 0 := (hn rfl).1
  have h1 : weight a 1 ≠ 0 := (hn rfl).2
  obtain ⟨hv',hx'⟩ := solve_edges f root plusEdge minusEdge minus_edge_eq plus_edge_eq
    (fr.symm ▸ h0) (fr.symm ▸ h1) (fr.symm ▸ ha0)
  rw [fr] at hv' hx'
  rw [hcol, hcol, hrec, hx', hv']
  rfl
end SaariVerification.IndependentPhysicalShape
