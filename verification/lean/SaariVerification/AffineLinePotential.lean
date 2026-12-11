import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import SaariVerification.RationalPotential
import SaariVerification.SquareClasses

/-!
For a potential that is constant on an affine line, positive branch values
at the base point first force each reciprocal length to be rational in
the line parameter. Their inverses are integral over the polynomial ring,
so the rational inverse is a polynomial. Degree at infinity and positivity
then force every squared-distance polynomial to be constant.
-/
namespace SaariVerification

open scoped BigOperators Polynomial

noncomputable section

section GaloisField

variable {L : Type*} [Field L] [Algebra (RatFunc ℂ) L]
  [FiniteDimensional (RatFunc ℂ) L] [IsGalois (RatFunc ℂ) L]

/-- A constant sum of reciprocal square roots of polynomials, with
    positive real branch values at one specialization, has only constant
    radicands. -/
theorem radicands_constant_of_positive_reciprocal_sum {ι : Type*} [Fintype ι]
    (p : ι → ℂ[X]) (R : Subring L) (ev : R →+* ℂ) (z : ι → R) (c : R) (U : ℂ)
    (hc : (c : L) = algebraMap (RatFunc ℂ) L (RatFunc.C U)) (hcne : (c : L) ≠ 0)
    (hrec : ∀ i, (z i : L) ^ 2 *
      algebraMap (RatFunc ℂ) L (algebraMap ℂ[X] (RatFunc ℂ) (p i)) = 1)
    (hsum : ∑ i, z i = c) (hpos : ∀ i, 0 < (ev (z i)).re) (i : ι) :
    (p i).natDegree = 0 := by
  classical
  letI : CharZero (RatFunc ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (RatFunc ℂ)).injective
  let b := algebraMap (RatFunc ℂ) L
  let a := algebraMap ℂ[X] (RatFunc ℂ)
  have hz (j : ι) : (z j : L) ^ 2 = b ((a (p j))⁻¹) := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left (hrec j)
  have hbase (j : ι) : (z j : L) ∈ (⊥ : IntermediateField (RatFunc ℂ) L) :=
    squareClass_mem_base_of_positive_sum R ev z c
      (fun j => IntermediateField.mem_bot.mpr ⟨_, (hz j).symm⟩)
      (IntermediateField.mem_bot.mpr ⟨_, hc.symm⟩) hcne hsum hpos j
  choose w hw using fun j => IntermediateField.mem_bot.mp (hbase j)
  have hpoly (j : ι) : (w j)⁻¹ ^ 2 = a (p j) := by
    apply b.injective
    rw [map_pow, map_inv₀, hw j, inv_pow]
    exact (eq_inv_of_mul_eq_one_right (hrec j)).symm
  have hint (j : ι) : IsIntegral ℂ[X] ((w j)⁻¹) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (p j),
      Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero]
    exact hpoly j
  choose r hr using fun j => IsIntegrallyClosed.isIntegral_iff.mp (hint j)
  have hpolyEq (j : ι) : (r j) ^ 2 = p j := by
    apply RatFunc.algebraMap_injective
    change a ((r j) ^ 2) = a (p j)
    rw [map_pow, hr j, hpoly]
  have hw_reciprocal (j : ι) : (a (r j))⁻¹ = w j := by rw [hr j, inv_inv]
  have hsumW : (∑ j, (a (r j))⁻¹) = RatFunc.C U := by
    apply b.injective
    simp only [hw_reciprocal, map_sum]
    simp_rw [show ∀ j, b (w j) = (z j : L) from hw]
    change (∑ j, R.subtype (z j)) = _
    rw [← map_sum, hsum]
    exact hc
  let S := Finset.univ.filter (fun j => 0 < (r j).natDegree)
  have hsumR : ∑ j ∈ S, z j = 0 := by
    have H := nonconstant_reciprocal_sum_eq_zero r U hsumW
    change ∑ j ∈ S, (a (r j))⁻¹ = 0 at H
    have he := congrArg b H
    simp only [map_sum, map_zero, hw_reciprocal] at he
    simp_rw [show ∀ j, b (w j) = (z j : L) from hw] at he
    apply Subtype.ext
    change R.subtype (∑ j ∈ S, z j) = R.subtype 0
    rw [map_sum, map_zero]
    exact he
  have hzero (j : ι) : (r j).natDegree = 0 := by
    refine Nat.eq_zero_of_not_pos (fun hdegree => ?_)
    have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdegree⟩⟩
    have hp := Finset.sum_pos (fun k (_ : k ∈ S) => hpos k) hS
    have he := congrArg (fun v => (ev v).re) hsumR
    simp only [map_sum, map_zero, Complex.re_sum, Complex.zero_re] at he
    exact hp.ne' he
  rw [← hpolyEq i, Polynomial.natDegree_pow, hzero, mul_zero]

end GaloisField

open scoped nonZeroDivisors

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- On an affine line with a transcendental line parameter, a constant
    potential with positive real branch values forces all squared distances
    to be constant polynomials. -/
theorem radicands_constant_in_line_coordinate_ring
    {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    {ι : Type*} [Fintype ι] (t : A) (w : ι → A) (ev : A →ₐ[ℂ] ℂ)
    (ht : Function.Injective (Polynomial.aeval t : ℂ[X] →ₐ[ℂ] A))
    (hgen : Algebra.adjoin ℂ (insert t (Set.range w)) = ⊤)
    (p : ι → ℂ[X]) (U : ℂ) (hU : U ≠ 0)
    (hrec : ∀ i, (w i) ^ 2 * Polynomial.aeval t (p i) = 1)
    (hsum : ∑ i, w i = algebraMap ℂ A U) (hpos : ∀ i, 0 < (ev (w i)).re) (i : ι) :
    (p i).natDegree = 0 := by
  classical
  let L := FractionRing A
  let φ := IsScalarTower.toAlgHom ℂ A L
  have hφ : Function.Injective φ := IsFractionRing.injective A L
  let f := φ.comp (Polynomial.aeval t)
  have hf : Function.Injective f := hφ.comp ht
  let b := RatFunc.liftAlgHom f (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hf)
  letI : Algebra (RatFunc ℂ) L := b.toRingHom.toAlgebra
  let a := algebraMap ℂ[X] (RatFunc ℂ)
  have hba (r : ℂ[X]) : b (a r) = φ (Polynomial.aeval t r) := by
    dsimp only [a, b]
    simpa only [map_one, div_one] using
      RatFunc.liftAlgHom_apply_div' f (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hf)
        r 1
  have hB (j : ι) : (φ (w j)) ^ 2 * algebraMap (RatFunc ℂ) L (a (p j)) = 1 := by
    change (φ (w j)) ^ 2 * b (a (p j)) = 1
    rw [hba, ← map_pow, ← map_mul, hrec j, map_one]
  have hSq (j : ι) : (φ (w j)) ^ 2 = algebraMap (RatFunc ℂ) L ((a (p j))⁻¹) := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left (hB j)
  let E := IntermediateField.adjoin (RatFunc ℂ) (Set.range (φ ∘ w))
  have heW (j : ι) : φ (w j) ∈ E :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)
  have heT : φ t ∈ E := by
    have hr : algebraMap (RatFunc ℂ) L RatFunc.X ∈ E := E.algebraMap_mem _
    change b (a Polynomial.X) ∈ E at hr
    simpa only [hba, Polynomial.aeval_X] using hr
  have heC (z : ℂ) : φ (algebraMap ℂ A z) ∈ E := by
    have hr : algebraMap (RatFunc ℂ) L (RatFunc.C z) ∈ E := E.algebraMap_mem _
    change b (algebraMap ℂ (RatFunc ℂ) z) ∈ E at hr
    rw [b.commutes, ← φ.commutes] at hr
    exact hr
  have heA (x : A) : φ x ∈ E := by
    have hx : x ∈ Algebra.adjoin ℂ (insert t (Set.range w)) := hgen.symm ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | h
      · exact heT
      · obtain ⟨j, rfl⟩ := h
        exact heW j
    | algebraMap z => exact heC z
    | add x y _ _ hx hy => exact (map_add φ x y).symm ▸ E.add_mem hx hy
    | mul x y _ _ hx hy => exact (map_mul φ x y).symm ▸ E.mul_mem hx hy
  have heTop : E = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨u, v, _, hx⟩ := IsFractionRing.div_surjective (A := A) x
    rw [← hx]
    exact E.div_mem (heA u) (heA v)
  let equiv : E ≃ₐ[RatFunc ℂ] L :=
    (IntermediateField.equivOfEq heTop).trans IntermediateField.topEquiv
  letI : CharZero (RatFunc ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (RatFunc ℂ)).injective
  letI : IsGalois (RatFunc ℂ) E :=
    isGalois_adjoin_square_roots (φ ∘ w)
      (fun j => IntermediateField.mem_bot.mpr ⟨_, (hSq j).symm⟩)
  letI : IsGalois (RatFunc ℂ) L := IsGalois.of_algEquiv equiv
  letI : FiniteDimensional (RatFunc ℂ) E := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨j, rfl⟩
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ((a (p j))⁻¹),
      Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      sub_eq_zero]
    exact hSq j
  letI : FiniteDimensional (RatFunc ℂ) L := equiv.toLinearEquiv.finiteDimensional
  let e := AlgEquiv.ofInjective φ hφ
  let R := φ.range.toSubring
  let evR : R →+* ℂ := ev.toRingHom.comp e.symm.toRingHom
  refine radicands_constant_of_positive_reciprocal_sum p R evR
    (fun j => e (w j)) (e (algebraMap ℂ A U)) U ?_ ?_ hB ?_ ?_ i
  · change φ (algebraMap ℂ A U) = b (algebraMap ℂ (RatFunc ℂ) U)
    rw [φ.commutes, b.commutes]
  · change φ (algebraMap ℂ A U) ≠ 0
    exact (map_ne_zero_iff φ hφ).mpr ((map_ne_zero_iff _ (algebraMap ℂ A).injective).mpr hU)
  · change ∑ j, e (w j) = e (algebraMap ℂ A U)
    rw [← map_sum, hsum]
  · intro j
    change 0 < (ev (e.symm (e (w j)))).re
    rw [e.symm_apply_apply]
    exact hpos j

end
end SaariVerification
