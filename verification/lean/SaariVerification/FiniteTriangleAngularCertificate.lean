import SaariVerification.FiniteTriangleGoldenExactAngularTransfer
import SaariVerification.FiniteTriangleIndependentExactAngularTransfer
import SaariVerification.FiniteTriangleAngularChartGeometry
import SaariVerification.FiniteTrianglePhysicalAngularReduction

namespace SaariVerification

open Polynomial TriangleCoefficient

noncomputable def terminalExactAngular {R : Type*} [CommRing R] (m : Bool) (a : R) : Fin 3 → R[X][X] :=
  if m then FiniteTriangleIndependentExactAngular.angular a else FiniteTriangleGoldenExactAngular.angular a

private theorem exactAngular_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m : Bool) (a : R) (i : Fin 3) :
    (terminalExactAngular m a i).map (mapRingHom f) = terminalExactAngular m (f a) i := by
  cases m
  · exact FiniteTriangleGoldenExactAngular.angular_map f a i
  · exact FiniteTriangleIndependentExactAngular.angular_map f a i

/-- The finite set of row-divisibility checks, over the actual profile field. -/
def TerminalAngularBoundaryOrders (m : Bool) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (α : K),
    (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) α = 0 →
    let d := triangleChartDen m α
    let t := triangleChartTNum m α / d
    let z := triangleChartZNum m α / d
    ∀ a i n, n ≤ triangleAngularScaleDegree i →
      finiteTriangleScaleBoundaryFactor t z a ^ triangleAngularBoundaryOrder m a i n ∣
        (terminalExactAngular m α i).coeff n

/-- After specializing an admissible slope and scale, the raw physical
determinant for each jet equals its recorded eliminant up to a nonzero factor. -/
def TerminalAngularFactorization (m : Bool) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (α q : K) (h : Kˣ)
    (hα : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) α = 0),
    let p := terminalColumns m α
    let V := terminalConicRatios m
    let f := eval₂RingHom (AdjoinRoot.lift (Int.castRingHom K) α hα) q
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    ∀ hf : f (denominatorProduct V) ≠ 0,
      let g := IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hf)
      ∀ i : Fin 3, ∃ u : K, u ≠ 0 ∧
        (terminalPhysicalAngular m (i.val + 3)).eval₂ g (h : K) =
          u * (terminalExactAngular m α i).eval₂ (evalRingHom q) (h : K)

private theorem mapped_root {R K : Type*} [CommRing R] [Field K] (m : Bool) (f : R →+* K)
    (a : R) (i : Fin 3) (q h : K) :
    (terminalExactAngular m a i).eval₂ (eval₂RingHom f q) h =
      (terminalExactAngular m (f a) i).eval₂ (evalRingHom q) h := by
  rw [← exactAngular_map, eval₂_map]
  have he : (evalRingHom q).comp (mapRingHom f) = eval₂RingHom f q :=
    RingHom.ext fun p => eval_map f q
  rw [he]

local instance : Fact (Nat.Prime 89) := ⟨by decide⟩
local instance : Fact (Nat.Prime 113) := ⟨by decide⟩

theorem terminalExactAngular_no_common_root {K : Type} [Field K] [CharZero K] (m : Bool) (α q h : K)
    (hα : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) α = 0)
    (hb : TerminalAngularBoundaryOrders m) :
    let t := triangleChartTNum m α / triangleChartDen m α
    let z := triangleChartZNum m α / triangleChartDen m α
    (finiteTriangleScaleBoundary t z).eval q ≠ 0 →
    (∀ i, (terminalExactAngular m α i).eval₂ (evalRingHom q) h = 0) → False := by
  intro t z hD hroots
  cases m
  · let L := triangleAngularChartLift false α (10 : ZMod 89) hα triangleGolden_residue_root (by decide +kernel)
    letI : CommRing L.R := L.ring
    letI : IsDomain L.R := L.domain
    obtain ⟨hf, ht, hz⟩ := L.chart
    obtain ⟨hr, ht', hz'⟩ := L.residue
    refine FiniteTriangleGoldenExactAngular.no_common_root_of_boundary_orders L.red L.f L.injective
      L.root L.ratio L.ordinate hr (ht'.trans (by apply (div_eq_iff (by decide +kernel)).2; decide +kernel))
      (hz'.trans (by apply (div_eq_iff (by decide +kernel)).2; decide +kernel)) ?_ q h ?_ ?_
    · rw [hf, ht, hz]
      exact hb K α hα
    · rwa [ht, hz]
    · intro i
      apply (mapped_root false L.f L.root i q h).trans
      rw [hf]
      exact hroots i
  · let L := triangleAngularChartLift true α (100 : ZMod 113) hα triangleIndependent_residue_root (by decide +kernel)
    letI : CommRing L.R := L.ring
    letI : IsDomain L.R := L.domain
    obtain ⟨hf, ht, hz⟩ := L.chart
    obtain ⟨hr, ht', hz'⟩ := L.residue
    refine FiniteTriangleIndependentExactAngular.no_common_root_of_boundary_orders L.red L.f L.injective
      L.root L.ratio L.ordinate hr (ht'.trans (by apply (div_eq_iff (by decide +kernel)).2; decide +kernel))
      (hz'.trans (by apply (div_eq_iff (by decide +kernel)).2; decide +kernel)) ?_ q h ?_ ?_
    · rw [hf, ht, hz]
      exact hb K α hα
    · rwa [ht, hz]
    · intro i
      apply (mapped_root true L.f L.root i q h).trans
      rw [hf]
      exact hroots i

/-- The physical theorem reduces to explicit factorization and row divisibility
for the two arrays of three angular eliminants. -/
theorem planarFourBodySaari_of_exact_angular_certificates
    (orders : ∀ m, TerminalAngularBoundaryOrders m)
    (factors : ∀ m, TerminalAngularFactorization m) : PlanarFourBodySaari := by
  apply planarFourBodySaari_of_terminal_physical_angular
  intro m K _ _ α q h hα p V f hg hf g
  classical
  by_contra! hzero
  obtain ⟨ht, hz⟩ := terminal_boundary_parameters m α q hα hg
  have hD := conic_scale_boundary_ne_zero p.1 p.2.1 p.2.2 q (h : K) h.ne_zero hg
  dsimp only [p] at hD
  rw [ht, hz] at hD
  apply terminalExactAngular_no_common_root m α q (h : K) hα (orders m) hD
  intro i
  obtain ⟨u, hu, he⟩ := factors m K α q h hα hg hf i
  have hj := hzero (i.val + 3) (by omega) (by omega)
  exact (mul_eq_zero.mp (he.symm.trans hj)).resolve_left hu

end SaariVerification
