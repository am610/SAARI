import SaariVerification.FiniteTriangleAngularBoundaryTransfer

namespace SaariVerification

open Polynomial

set_option maxRecDepth 8000
attribute [local irreducible] Matrix.detRowAlternating polynomialSylvesterMatrix finiteTriangleScaleBoundary

/-- Assemble the two determinant identities while their inputs are variables.
The left and right replays may use separate encodings of the same first row. -/
theorem angular_pair_residues {X Y : Type*} (det : X → X → Y) (boundaryMul : Y → Y)
    (G : Fin 3 → X) (a b c d : X) (u v : Y)
    (ha : G 0 = a) (hb : G 1 = b) (hc : G 0 = c) (hd : G 2 = d)
    (hleft : det a b = boundaryMul u) (hright : det c d = boundaryMul v) (j : Fin 2) :
    det (G 0) (G j.succ) = boundaryMul ((![u, v] : Fin 2 → Y) j) := by
  fin_cases j
  · change det (G 0) (G 1) = boundaryMul u
    rwa [ha, hb]
  · change det (G 0) (G 2) = boundaryMul v
    rwa [hc, hd]

/-- Transport a determinant identity from a single chosen residue to the
reduction of each polynomial in the integral family. -/
theorem angular_pair_specialization {R F : Type*} [CommRing R] [Field F] (red : R →+* F)
    (α t z : R) (a t₀ z₀ : F) (A : Fin 3 → R[X][X]) (G : F → Fin 3 → F[X][X]) (W : Fin 2 → F[X])
    (hA : ∀ i, (A i).map (mapRingHom red) = G (red α) i)
    (ha : red α = a) (ht : red t = t₀) (hz : red z = z₀)
    (h : ∀ j : Fin 2, (polynomialSylvesterMatrix (G a 0) (G a j.succ) 8 14).det =
      finiteTriangleScaleBoundary t₀ z₀ * W j) (j : Fin 2) :
    (polynomialSylvesterMatrix ((A 0).map (mapRingHom red)) ((A j.succ).map (mapRingHom red)) 8 14).det =
      finiteTriangleScaleBoundary (red t) (red z) * W j := by
  rw [hA, hA, ha, ht, hz]
  exact h j

end SaariVerification
