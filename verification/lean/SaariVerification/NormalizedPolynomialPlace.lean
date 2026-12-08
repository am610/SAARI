import SaariVerification.AffinePole
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.GoingUp

/-!
Finite parameter places on a normalized affine line.
-/
namespace SaariVerification

open Polynomial

set_option maxHeartbeats 1900000 in
/-- Every finite parameter value has a normalized discrete valuation
    place above it in a finite separable extension of the rational line. -/
theorem exists_normalized_polynomial_place {k F : Type*} [Field k] [CharZero k] [Field F]
    [Algebra k[X] F] [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] (a : k) :
    let C := integralClosure k[X] F
    ∃ (p : Ideal C) (hp : p.IsPrime), letI := hp
      p.under k[X] = RingHom.ker (evalRingHom a) ∧ p ≠ ⊥ ∧
        IsDiscreteValuationRing (Localization.AtPrime p) ∧
        ∃ f : Localization.AtPrime p →+* F, Function.Injective f ∧
          ∀ c : C, f (algebraMap C (Localization.AtPrime p) c) = algebraMap C F c := by
  let R := k[X]
  let C := integralClosure R F
  let P := RingHom.ker (evalRingHom a)
  letI : P.IsPrime := RingHom.ker_isPrime _
  letI : IsFractionRing C F := integralClosure.isFractionRing_of_finite_extension (RatFunc k) F
  let m := algebraMap R C
  have hm : Function.Injective m := by
    intro b c h
    have hi := congrArg (algebraMap C F) h
    rw [← IsScalarTower.algebraMap_apply R C F, ← IsScalarTower.algebraMap_apply R C F,
      IsScalarTower.algebraMap_apply R (RatFunc k) F, IsScalarTower.algebraMap_apply R (RatFunc k) F] at hi
    exact IsFractionRing.injective R (RatFunc k) ((algebraMap (RatFunc k) F).injective hi)
  have hKer : RingHom.ker m ≤ P := by
    rw [(RingHom.injective_iff_ker_eq_bot m).mp hm]
    exact bot_le
  obtain ⟨p, hp, hUnder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := C) P hKer
  letI : p.IsPrime := hp
  have hUnder' : p.under R = P := hUnder
  have hx : X - Polynomial.C a ∈ P := by
    change (evalRingHom a) (X - Polynomial.C a) = 0
    simp
  have hP : p ≠ ⊥ := by
    intro hp₀
    have he : m (X - Polynomial.C a) ∈ p := by
      change X - Polynomial.C a ∈ p.under R
      rwa [hUnder']
    rw [hp₀, Ideal.mem_bot] at he
    exact X_sub_C_ne_zero a ((map_eq_zero_iff m hm).mp he)
  letI : CharZero (RatFunc k) := Algebra.charZero_of_charZero k (RatFunc k)
  letI : IsDedekindDomain C := integralClosure.isDedekindDomain R (RatFunc k) F
  let A := Localization.AtPrime p
  have hDvr : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hP A
  have hUnits (s : p.primeCompl) : IsUnit (algebraMap C F s) := by
    rw [isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective C F)).mpr
      (fun e => s.property (e ▸ p.zero_mem))
  let f : A →+* F := IsLocalization.lift (M := p.primeCompl) hUnits
  have hf (c : C) : f (algebraMap C A c) = algebraMap C F c :=
    IsLocalization.lift_eq hUnits c
  letI : Algebra A F := f.toAlgebra
  letI : IsFractionRing A F := fractionField_of_prime_localization p f hf
  exact ⟨p, hp, hUnder, hP, hDvr, f, IsFractionRing.injective A F, hf⟩

/-- The residue of a polynomial at a normalized place above a
    finite parameter value is its evaluation at that value. -/
theorem normalized_polynomial_place_residue_eval {k F : Type*} [Field k] [Field F]
    [Algebra k[X] F]
    (a : k) (p : Ideal (integralClosure k[X] F)) [p.IsPrime]
    (hUnder : p.under k[X] = RingHom.ker (evalRingHom a)) (P : k[X]) :
    let R := k[X]
    let C := integralClosure R F
    let A := Localization.AtPrime p
    letI : Algebra k A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap k R))).toAlgebra
    IsLocalRing.residue A (algebraMap C A (algebraMap R C P)) =
      algebraMap k (IsLocalRing.ResidueField A) (P.eval a) := by
  let R := k[X]
  let C := integralClosure R F
  let A := Localization.AtPrime p
  let m := algebraMap R C
  let j := algebraMap C A
  let ρ := IsLocalRing.residue A
  letI : Algebra k A := (j.comp (m.comp (algebraMap k R))).toAlgebra
  have hConst (b : k) : ρ (j (m (Polynomial.C b))) =
      algebraMap k (IsLocalRing.ResidueField A) b := rfl
  have hUnder' : p.under R = RingHom.ker (evalRingHom a) := hUnder
  have hMem : m (P - Polynomial.C (P.eval a)) ∈ p := by
    change P - Polynomial.C (P.eval a) ∈ p.under R
    rw [hUnder']
    change (evalRingHom a) (P - Polynomial.C (P.eval a)) = 0
    simp
  have hZero : ρ (j (m (P - Polynomial.C (P.eval a)))) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff A p _).mpr hMem)
  change ρ (j (m P)) = _
  rw [map_sub m, map_sub j, map_sub ρ, hConst] at hZero
  exact sub_eq_zero.mp hZero

set_option maxHeartbeats 2300000 in
/-- The residue field at a normalized finite parameter place is
    algebraic over the coefficient field. -/
theorem normalized_polynomial_place_residue_isAlgebraic {k F : Type*} [Field k] [Field F]
    [Algebra k[X] F] (a : k) (p : Ideal (integralClosure k[X] F)) [p.IsPrime]
    (hUnder : p.under k[X] = RingHom.ker (evalRingHom a)) :
    let R := k[X]
    let C := integralClosure R F
    let A := Localization.AtPrime p
    letI : Algebra k A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap k R))).toAlgebra
    Algebra.IsAlgebraic k (IsLocalRing.ResidueField A) := by
  let R := k[X]
  let C := integralClosure R F
  let A := Localization.AtPrime p
  let E := IsLocalRing.ResidueField A
  let m := algebraMap R C
  let j := algebraMap C A
  let ρ := IsLocalRing.residue A
  let s := ρ.comp j
  letI : Algebra k A := (j.comp (m.comp (algebraMap k R))).toAlgebra
  have hEval : s.comp m = (algebraMap k E).comp (evalRingHom a) := by
    apply RingHom.ext
    intro P
    exact normalized_polynomial_place_residue_eval a p hUnder P
  have hIntegral (x : C) : IsIntegral k (s x) := by
    obtain ⟨P, hMonic, hP⟩ := Algebra.IsIntegral.isIntegral (R := R) x
    refine ⟨P.map (evalRingHom a), hMonic.map _, ?_⟩
    change P.eval₂ m x = 0 at hP
    change (P.map (evalRingHom a)).eval₂ (algebraMap k E) (s x) = 0
    rw [Polynomial.eval₂_map, ← hEval, ← Polynomial.hom_eval₂, hP, map_zero]
  constructor
  intro y
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨⟨x, v⟩, hUV⟩ := IsLocalization.surj p.primeCompl u
  have hEq : ρ u * s v = s x := by
    simpa only [map_mul, s, RingHom.comp_apply] using congrArg ρ hUV
  have hNonzero : s v ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (IsLocalization.map_units A v)
  have hDiv : ρ u = s x * (s v)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (eq_div_iff hNonzero).mpr hEq
  rw [hDiv]
  exact ((hIntegral x).mul (hIntegral v).inv).isAlgebraic

end SaariVerification
