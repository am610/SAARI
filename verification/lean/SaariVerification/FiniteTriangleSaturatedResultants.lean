import SaariVerification.PolynomialSylvesterCoprime

namespace SaariVerification

open Polynomial

set_option maxHeartbeats 6100000 in
/-- The two successive saturated eliminations send every admissible
common zero of the jets to a common zero of the terminal quotients. -/
theorem finite_triangle_saturated_resultant_quotients_vanish
    {R K : Type*} [CommRing R] [Field K] (f : R →+* K) (q h w : K)
    (F : Fin 4 → R[X][X][X]) (G B : Fin 3 → R[X][X]) (Q D : Fin 2 → R[X])
    (dW : Fin 4 → ℕ) (dH : Fin 3 → ℕ)
    (hW : ∀ i, (F i).natDegree ≤ dW i) (hH : ∀ i, (G i).natDegree ≤ dH i)
    (hWPos : ∀ i : Fin 3, 0 < dW 0 + dW i.succ)
    (hHPos : ∀ i : Fin 2, 0 < dH 0 + dH i.succ)
    (hAngular : ∀ i : Fin 3,
      (polynomialSylvesterMatrix (F 0) (F i.succ) (dW 0) (dW i.succ)).det = B i * G i)
    (hScale : ∀ i : Fin 2,
      (polynomialSylvesterMatrix (G 0) (G i.succ) (dH 0) (dH i.succ)).det = D i * Q i) :
    let g := Polynomial.eval₂RingHom f q
    let v := Polynomial.eval₂RingHom g h
    (∀ i, v (B i) ≠ 0) →
    (∀ i, g (D i) ≠ 0) →
    (∀ i, (F i).eval₂ v w = 0) →
    ∀ i, g (Q i) = 0 := by
  intro g v hBoundaryW hBoundaryH hJets
  have hG (i : Fin 3) : (G i).eval₂ g h = 0 := by
    have hg := polynomialSylvester_map_det_eq_zero_of_common_root v (F 0) (F i.succ)
      (dW 0) (dW i.succ) (hWPos i) (hW 0) (hW i.succ) w (hJets 0) (hJets i.succ)
    rw [hAngular, map_mul] at hg
    exact (mul_eq_zero.mp hg).resolve_left (hBoundaryW i)
  intro i
  have hq := polynomialSylvester_map_det_eq_zero_of_common_root g (G 0) (G i.succ)
    (dH 0) (dH i.succ) (hHPos i) (hH 0) (hH i.succ) h (hG 0) (hG i.succ)
  rw [hScale, map_mul] at hq
  exact (mul_eq_zero.mp hq).resolve_left (hBoundaryH i)

/-- Two successive eliminations exclude an admissible common zero
when the two final quotients are coprime. -/
theorem finite_triangle_saturated_resultants_false
    {R K : Type*} [CommRing R] [Field K] (f : R →+* K) (q h w : K)
    (F : Fin 4 → R[X][X][X]) (G B : Fin 3 → R[X][X]) (Q D : Fin 2 → R[X])
    (dW : Fin 4 → ℕ) (dH : Fin 3 → ℕ)
    (hW : ∀ i, (F i).natDegree ≤ dW i) (hH : ∀ i, (G i).natDegree ≤ dH i)
    (hWPos : ∀ i : Fin 3, 0 < dW 0 + dW i.succ)
    (hHPos : ∀ i : Fin 2, 0 < dH 0 + dH i.succ)
    (hAngular : ∀ i : Fin 3,
      (polynomialSylvesterMatrix (F 0) (F i.succ) (dW 0) (dW i.succ)).det = B i * G i)
    (hScale : ∀ i : Fin 2,
      (polynomialSylvesterMatrix (G 0) (G i.succ) (dH 0) (dH i.succ)).det = D i * Q i)
    (hCoprime : IsCoprime ((Q 0).map f) ((Q 1).map f)) :
    let g := Polynomial.eval₂RingHom f q
    let v := Polynomial.eval₂RingHom g h
    (∀ i, v (B i) ≠ 0) →
    (∀ i, g (D i) ≠ 0) →
    (∀ i, (F i).eval₂ v w = 0) →
    False := by
  intro g v hBoundaryW hBoundaryH hJets
  have hQ : ∀ i, g (Q i) = 0 := finite_triangle_saturated_resultant_quotients_vanish
    f q h w F G B Q D dW dH hW hH hWPos hHPos hAngular hScale hBoundaryW hBoundaryH hJets
  obtain ⟨a, b, hab⟩ := hCoprime
  have he := congrArg (Polynomial.evalRingHom q) hab
  have heval (i : Fin 2) : Polynomial.evalRingHom q ((Q i).map f) = g (Q i) := by
    change ((Q i).map f).eval q = (Q i).eval₂ f q
    exact Polynomial.eval_map f q
  change Polynomial.evalRingHom q (a * (Q 0).map f + b * (Q 1).map f) = _ at he
  rw [map_add, map_mul, map_mul, heval, heval, hQ, hQ, mul_zero, mul_zero, zero_add, map_one] at he
  exact zero_ne_one he

/-- The terminal quotient coprimality can be checked in a residue
field once the left degree is preserved and the coefficient map to
the chart field is injective. -/
theorem finite_triangle_saturated_resultants_false_of_modular_quotients
    {R K L : Type*} [CommRing R] [Field K] [Field L]
    (f : R →+* K) (hf : Function.Injective f) (red : R →+* L) (q h w : K)
    (F : Fin 4 → R[X][X][X]) (G B : Fin 3 → R[X][X]) (Q D : Fin 2 → R[X])
    (dW : Fin 4 → ℕ) (dH : Fin 3 → ℕ) (m n : ℕ)
    (hW : ∀ i, (F i).natDegree ≤ dW i) (hH : ∀ i, (G i).natDegree ≤ dH i)
    (hWPos : ∀ i : Fin 3, 0 < dW 0 + dW i.succ)
    (hHPos : ∀ i : Fin 2, 0 < dH 0 + dH i.succ)
    (hAngular : ∀ i : Fin 3,
      (polynomialSylvesterMatrix (F 0) (F i.succ) (dW 0) (dW i.succ)).det = B i * G i)
    (hScale : ∀ i : Fin 2,
      (polynomialSylvesterMatrix (G 0) (G i.succ) (dH 0) (dH i.succ)).det = D i * Q i)
    (hSize : 0 < m + n) (hLeft : (Q 0).natDegree ≤ m) (hRight : (Q 1).natDegree ≤ n)
    (hLeftRed : ((Q 0).map red).natDegree = m) (hLeftNonzero : (Q 0).map red ≠ 0)
    (hCoprime : IsCoprime ((Q 0).map red) ((Q 1).map red)) :
    let g := Polynomial.eval₂RingHom f q
    let v := Polynomial.eval₂RingHom g h
    (∀ i, v (B i) ≠ 0) →
    (∀ i, g (D i) ≠ 0) →
    (∀ i, (F i).eval₂ v w = 0) → False := by
  intro g v hBoundaryW hBoundaryH hJets
  have hQ : ∀ i, g (Q i) = 0 := finite_triangle_saturated_resultant_quotients_vanish
    f q h w F G B Q D dW dH hW hH hWPos hHPos hAngular hScale hBoundaryW hBoundaryH hJets
  exact no_common_root_of_coprime_reduction_of_left_degree red f hf (Q 0) (Q 1) m n
    hSize hLeft hRight hLeftRed hLeftNonzero hCoprime q (hQ 0) (hQ 1)

end SaariVerification
