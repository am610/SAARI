import SaariVerification.FiniteTrianglePhysicalJetInterpolation
import SaariVerification.FiniteTriangleAngularNumeratorFactor

namespace SaariVerification.PhysicalJetGrid

open Polynomial TriangleCoefficient

/-- Slope powers in the denominator of each reduced physical jet fraction.
The two profiles differ only in the order-five exponent of the third factor. -/
def denominatorOrders (m : Bool) (i : Fin 4) : Fin 7 → ℕ :=
  ![![1,1,0,4,6,6,1], ![1,1,0,6,8,8,1], ![2,2,2,8,11,11,2],
    ![2,2,if m then 2 else 1,10,13,13,2]] i

def integerClearing (m : Bool) : Fin 4 → ℕ :=
  if m then ![1620,1296,8164800,13996800] else ![540,648,8164800,13996800]

noncomputable def multiplier {K : Type*} [Field K] (m : Bool) (i : Fin 4) (a q : K) : K :=
  let t := triangleChartTNum m a / triangleChartDen m a
  let z := triangleChartZNum m a / triangleChartDen m a
  (integerClearing m i : K) * ∏ n : Fin 7, (finiteTriangleScaleBoundaryFactor t z n).eval q ^ denominatorOrders m i n

theorem multiplier_ne_zero {K : Type*} [Field K] [CharZero K] (m : Bool) (i : Fin 4) (a q : K)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0) :
    let p := terminalColumns m a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q → multiplier m i a q ≠ 0 := by
  intro p hg
  obtain ⟨ht,hz⟩ := terminal_boundary_parameters m a q ha hg
  have hD := conic_scale_boundary_ne_zero p.1 p.2.1 p.2.2 q 1 one_ne_zero hg
  dsimp only [p] at hD
  rw [ht,hz] at hD
  have hi : integerClearing m i ≠ 0 := by cases m <;> fin_cases i <;> decide
  apply mul_ne_zero (Nat.cast_ne_zero.mpr hi)
  exact Finset.prod_ne_zero_iff.mpr (fun n _ => pow_ne_zero _ (triangleJetAngularFactor_ne_zero _ _ _ hD n))

/-- Each cell is a univariate identity in the admissible slope over the profile field. -/
def ExactCell (m : Bool) (i : Fin 4) (s t : Fin 7) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a q : K),
    (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0 →
    let p := terminalColumns m a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    let h : K := ((s.val+1 : ℕ) : K)
    let w : K := t.val
    let j := i.val+2
    multiplier m i a q * (h^(j+1) * (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w)
      (j+1)).potentialCoeff j) = h^(i.val%2) * terminalRecordedJet m a q h w i

theorem checks_of_exact_cells (m : Bool) (i : Fin 4)
    (cells : ∀ s t, ExactCell m i s t) : Checks m i := by
  intro K _ _ a q ha p hg
  exact ⟨multiplier m i a q, fun s t => cells s t K a q ha hg⟩

end SaariVerification.PhysicalJetGrid
