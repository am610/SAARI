import SaariVerification.FiniteTrianglePhysicalDataReplay
import SaariVerification.FiniteTriangleConicFactors

namespace SaariVerification.TriangleExteriorPolynomialData.Factored

open TriangleCoefficient

def factors {R : Type*} [CommRing R] (t z q : R) : Fin 5 → R :=
  ![q*(q-1)*(q-t), q^2-t, q^2-2*q+t, q^2-2*t*q+t,
    q^4-4*z*q^3+(-2*t+4*z*(1+t))*q^2-4*z*t*q+t^2]

def denominator {R : Type*} [CommRing R] (s : Fin 5 → R) := s 0*s 1*s 2*s 3*s 4

/-- Reconstruct the exterior conic inputs with one formal inverse for the
five slope factors. The centered profile columns are arbitrary. -/
def data {R : Type*} [CommRing R] (x y z : Fin 3 → R) (dx dxi pi quarter : R)
    (s : Fin 5 → R) (di : R) : TriangleExteriorPolynomialData R :=
  let iS := s 1*s 2*s 3*s 4*di
  let iD := s 0*s 2*s 3*s 4*di
  let iU := s 0*s 1*s 3*s 4*di
  let iV := s 0*s 1*s 2*s 4*di
  let iW := s 0*s 1*s 2*s 3*di
  { x := x, y := y, innerReciprocal := z,
    exteriorFactor := ![s 1*iU, -(s 1*iV), 1],
    a := -dx*s 4*quarter*iS, bScale := -4*s 0*dxi*iD^2,
    aInv := -4*s 0*dxi*iW, bScaleInv := -dx*s 1^2*quarter*iS,
    pairingInv := pi }

theorem map_factors {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t z q : R) (k : Fin 5) :
    f (factors t z q k) = factors (f t) (f z) (f q) k := by
  fin_cases k <;> simp [factors, map_ofNat]

theorem map_data {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y z : Fin 3 → R) (dx dxi pi quarter : R) (s : Fin 5 → R) (di : R) :
    (data x y z dx dxi pi quarter s di).mapValues f =
      data (f ∘ x) (f ∘ y) (f ∘ z) (f dx) (f dxi) (f pi) (f quarter) (f ∘ s) (f di) := by
  unfold data mapValues
  congr 1
  all_goals first
    | (funext k; fin_cases k <;> simp [Function.comp_def, map_ofNat])
    | simp [Function.comp_def, map_ofNat]

private theorem inv_factor {K : Type*} [Field K] (a b v : K) (hn : v ≠ 0) (he : a*b=v) :
    b*v⁻¹ = a⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_assoc, he, mul_inv_cancel₀ hn]

/-- The reconstructed data specialize to the physical conic before any
monic factor is cleared from a potential coefficient. -/
theorem specialize {K : Type*} [Field K] [CharZero K] (x y z : Fin 3 → K) (q : K)
    (hg : ConicDenominatorsNonzero x y z q) :
    let dx := x 2-x 0
    let c := dx/(x 2-x 1)
    let s := factors c⁻¹ (x 2/dx) q
    denominator s ≠ 0 ∧
      data x y z dx dx⁻¹ (TriangleJetSeed.secondPlusDeterminant y z)⁻¹ (1/4) s (denominator s)⁻¹ =
        conicFieldData x y z q := by
  intro dx c s
  let u := (2*c*q-c*q^2-1)/(1-c*q^2)
  let v := (1+c*q^2-2*q)/(1-c*q^2)
  let b := (u^2-1)/dx
  let a := x 2+b⁻¹
  obtain ⟨hx,hy,hD,hu,hv,hb,ha,_⟩ := hg
  change dx ≠ 0 at hx
  change 1-c*q^2 ≠ 0 at hD
  change u ≠ 0 at hu
  change v ≠ 0 at hv
  change b ≠ 0 at hb
  change a ≠ 0 at ha
  have hc : c ≠ 0 := div_ne_zero hx hy
  have hfact := finiteTriangleConic_factored_parameters dx (x 2) c q hx hc hD hb
  obtain ⟨hU,hV,hB,hA⟩ := hfact
  change u = s 2 / s 1 at hU
  change v = -(s 3) / s 1 at hV
  change b = -4*s 0/(dx*s 1^2) at hB
  change a = -dx*s 4/(4*s 0) at hA
  have hS : s 0 ≠ 0 := by intro e; exact hb (by rw [hB, e, mul_zero, zero_div])
  have hDn : s 1 ≠ 0 := by intro e; exact hu (by rw [hU, e, div_zero])
  have hUn : s 2 ≠ 0 := by intro e; exact hu (by rw [hU, e, zero_div])
  have hVn : s 3 ≠ 0 := by intro e; exact hv (by rw [hV, e, neg_zero, zero_div])
  have hW : s 4 ≠ 0 := by intro e; exact ha (by rw [hA, e, mul_zero, zero_div])
  have hn : denominator s ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hS hDn) hUn) hVn) hW
  refine ⟨hn,?_⟩
  have hI (a b : K) (he : a*b=denominator s) := inv_factor a b _ hn he
  have iS := hI (s 0) (s 1*s 2*s 3*s 4) (by unfold denominator; ring)
  have iD := hI (s 1) (s 0*s 2*s 3*s 4) (by unfold denominator; ring)
  have iU := hI (s 2) (s 0*s 1*s 3*s 4) (by unfold denominator; ring)
  have iV := hI (s 3) (s 0*s 1*s 2*s 4) (by unfold denominator; ring)
  have iW := hI (s 4) (s 0*s 1*s 2*s 3) (by unfold denominator; ring)
  have heU : s 1*(s 2)⁻¹ = u⁻¹ := by rw [hU, inv_div, div_eq_mul_inv]
  have heV : -(s 1*(s 3)⁻¹) = v⁻¹ := by rw [hV, neg_div, inv_neg, inv_div, div_eq_mul_inv]
  have heA : -dx*s 4*(1/4)*(s 0)⁻¹ = a := by rw [hA]; field_simp
  have heB : -4*s 0*dx⁻¹*((s 1)⁻¹)^2 = b := by rw [hB]; field_simp
  have heAi : -4*s 0*dx⁻¹*(s 4)⁻¹ = a⁻¹ := by rw [hA]; field_simp
  have heBi : -dx*s 1^2*(1/4)*(s 0)⁻¹ = b⁻¹ := by rw [hB]; field_simp
  simp only [data,iS,iD,iU,iV,iW,heU,heV,heA,heB,heAi,heBi]
  rfl

end SaariVerification.TriangleExteriorPolynomialData.Factored
