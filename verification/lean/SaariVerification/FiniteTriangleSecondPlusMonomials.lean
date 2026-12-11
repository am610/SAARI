import SaariVerification.FiniteTriangleSecondPlusInitialization

namespace SaariVerification.TriangleJetSeed

open scoped BigOperators

private def innerOnlySeed {R : Type*} [CommRing R] (x y r : Fin 3 → R) : TriangleJetSeed R :=
  { x₀ := x, y₀ := y, r₀ := r, e₀ := 0, x₂ := 0,
    wPlus₀ := 0, wMinus₀ := 0, wPlus₂ := 0, wMinus₂ := 0 }

/-- Coefficients of the seven scale and inverse monomials in the second
plus column. The inputs may themselves be polynomials in the slope. -/
def secondPlusMonomialCoefficients {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (x y r : Fin 3 → R) (a b eLeft eRight aInv bInv dInv : R) : Fin 7 → Fin 3 → R :=
  let S := innerOnlySeed x y r
  let value := recoverSecondPlusFromExteriorTerms C S dInv
  let baseline := value 0 0
  let moment (i : Fin 3) := value 1 0 i - baseline i
  let force (j i : Fin 3) := value 0 (fun k => if k = j then 1 else 0) i - baseline i
  let c := C.third * C.plus 4 * C.quarter
  let angularPair := C.third ^ 2 * aInv * bInv
  let norm := ∑ j, x j * y j
  fun j i => match j.val with
    | 0 => baseline i
    | 1 => -norm * angularPair * moment i
    | 2 => -angularPair * moment i
    | 3 => b * (force 2 i + c * x 2 * moment i)
    | 4 => -2 * a * b * c * moment i
    | 5 => b * (eLeft ^ 3 * (force 0 i + c * x 0 * moment i) +
        eRight ^ 3 * (force 1 i + c * x 1 * moment i))
    | _ => -2 * a * b * c * moment i * (eLeft ^ 3 + eRight ^ 3)

theorem ofExteriorWith_secondPlusMonomials {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (x y r : Fin 3 → R) (a b eLeft eRight aInv bInv dInv h hi di ℓ : R)
    (hQuarter : 4 * C.quarter = 1) (i : Fin 3) :
    let coeff := secondPlusMonomialCoefficients C x y r a b eLeft eRight aInv bInv dInv
    (ofExteriorWith C x y r ![eLeft * di * hi, eRight * di * hi, hi]
      (a * di) (h ^ 2 * (b * di ^ 2)) ℓ (aInv * di) (hi ^ 2 * (bInv * di)) dInv).x₂ i =
        coeff 0 i + coeff 1 i * (ℓ * hi ^ 2 * di ^ 2) + coeff 2 i * (ℓ ^ 2 * hi ^ 2 * di ^ 2) +
          coeff 3 i * (h ^ 2 * hi ^ 3 * di ^ 2) + coeff 4 i * (h ^ 2 * hi ^ 3 * di ^ 3) +
          coeff 5 i * (h ^ 2 * hi ^ 3 * di ^ 5) + coeff 6 i * (h ^ 2 * hi ^ 3 * di ^ 6) := by
  let S := exteriorInitialWith C x y r ![eLeft * di * hi, eRight * di * hi, hi]
    (a * di) (h ^ 2 * (b * di ^ 2)) ℓ (aInv * di) (hi ^ 2 * (bInv * di))
  have hInner (moment : R) (force : Fin 3 → R) :
      recoverSecondPlusFromExteriorTerms C S dInv moment force =
        recoverSecondPlusFromExteriorTerms C (innerOnlySeed x y r) dInv moment force := rfl
  have hFour (z : R) : 4 * (z * C.quarter) = z := by
    rw [show 4 * (z * C.quarter) = (4 * C.quarter) * z by ring, hQuarter, one_mul]
  change S.recoverSecondPlusWith C dInv i = _
  rw [recoverSecondPlusWith_eq_exteriorTerms, hInner, recoverSecondPlusFromExteriorTerms_affine]
  simp only [S, exteriorInitialWith, TriangleJetCoefficients.fourthExteriorPositionWith,
    secondPlusMonomialCoefficients, hFour, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem map_secondPlusMonomialCoefficients {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (C : TriangleJetScalars R) (x y r : Fin 3 → R)
    (a b eLeft eRight aInv bInv dInv : R) (j : Fin 7) (i : Fin 3) :
    f (secondPlusMonomialCoefficients C x y r a b eLeft eRight aInv bInv dInv j i) =
      secondPlusMonomialCoefficients (C.map f) (f ∘ x) (f ∘ y) (f ∘ r)
        (f a) (f b) (f eLeft) (f eRight) (f aInv) (f bInv) (f dInv) j i := by
  have hZero : (f ∘ (0 : Fin 3 → R)) = 0 := funext fun _ => map_zero f
  have hBasis (k : Fin 3) : (f ∘ fun l => if l = k then (1 : R) else 0) =
      fun l => if l = k then 1 else 0 := by
    funext l
    by_cases he : l = k <;> simp [he]
  have hSeed : (innerOnlySeed x y r).map f = innerOnlySeed (f ∘ x) (f ∘ y) (f ∘ r) := by
    simp only [innerOnlySeed, TriangleJetSeed.map, map_zero, hZero]
  have hValue (m : R) (v : Fin 3 → R) :
      f (recoverSecondPlusFromExteriorTerms C (innerOnlySeed x y r) dInv m v i) =
        recoverSecondPlusFromExteriorTerms (C.map f) (innerOnlySeed (f ∘ x) (f ∘ y) (f ∘ r))
          (f dInv) (f m) (f ∘ v) i := by
    have he := congrFun (map_recoverSecondPlusFromExteriorTerms f C (innerOnlySeed x y r) dInv m v) i
    rw [hSeed] at he
    exact he
  fin_cases j <;>
    simp [secondPlusMonomialCoefficients, hValue, hZero, hBasis, TriangleJetScalars.map,
      Function.comp_apply, map_sum, map_neg, map_mul, map_sub, map_add, map_pow, map_ofNat]

end SaariVerification.TriangleJetSeed
