import SaariVerification.TrueTripleShortInertia

namespace SaariVerification.TrueTripleCoefficientTable

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- The exterior column used in the shortened inertia calculation. -/
def shortExteriorColumn (C : Scalars R) (T V : TrueTripleCoefficientTable R)
    (column : TrueTripleCoefficientTable R → ℕ → R) (x : Fin 3 → ℕ → R)
    (v : R) (m j : ℕ) : R :=
  if j ≤ m + 1 then column V j else outsidePositionWith C T (column T) x v (j - 1)

/-- The shortened inertia can reuse separately checked exterior
positions and the three inner convolution terms. -/
theorem shortInertia_eq_add_convolutions (C : Scalars R) (S : Resonance R)
    (rows : Array (Row R)) (r : Row R) (m : ℕ) (p q : ℕ → R)
    (hp : ∀ j ≤ m + 5, shortExteriorColumn C (ofRows rows) (ofRows (rows.push r))
      TrueTripleCoefficientTable.p (ofRows rows).x S.p₃ m j = p j)
    (hq : ∀ j ≤ m + 5, shortExteriorColumn C (ofRows rows) (ofRows (rows.push r))
      TrueTripleCoefficientTable.q (ofRows rows).y S.q₃ m j = q j) :
    shortInertia C S rows r m =
      12 * powerSeriesConvolutionCoeff p q (m + 5) +
        ∑ i, powerSeriesConvolutionCoeff ((ofRows (rows.push r)).x i) ((ofRows (rows.push r)).y i) (m + 1) := by
  let T := ofRows rows
  let V := ofRows (rows.push r)
  let p' := shortExteriorColumn C T V TrueTripleCoefficientTable.p T.x S.p₃ m
  let q' := shortExteriorColumn C T V TrueTripleCoefficientTable.q T.y S.q₃ m
  have he : powerSeriesConvolutionCoeff p' q' (m + 5) = powerSeriesConvolutionCoeff p q (m + 5) := by
    unfold powerSeriesConvolutionCoeff
    apply Finset.sum_congr rfl
    intro i hi
    have he := Finset.mem_range.mp hi
    exact congrArg₂ (· * ·) (hp i (by omega)) (hq (m + 5 - i) (Nat.sub_le _ _))
  change inertiaWith { V with p := p', q := q' } (m + 5) = _
  simp only [inertiaWith, if_pos (by omega : 4 ≤ m + 5), he, show m + 5 - 4 = m + 1 by omega]
  rfl

end SaariVerification.TrueTripleCoefficientTable
