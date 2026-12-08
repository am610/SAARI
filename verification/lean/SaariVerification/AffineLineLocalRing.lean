import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Tactic

/-!
The reciprocal square roots are unramified at an affine-line state with
nonzero squared lengths. The parameter generates the maximal ideal at
the prescribed branch.
-/
namespace SaariVerification

open scoped Polynomial

noncomputable section

variable {k R ι : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]

omit [CharZero k] in
private theorem evaluation_units (ev : R →ₐ[k] k) [(RingHom.ker ev.toRingHom).IsPrime]
    (a : (RingHom.ker ev.toRingHom).primeCompl) :
    IsUnit (ev (a : R)) :=
  isUnit_iff_ne_zero.mpr a.property

/-- Evaluation at the branch extends to its local ring. -/
def affineLineLocalEvaluation (ev : R →ₐ[k] k) [(RingHom.ker ev.toRingHom).IsPrime] :
    Localization.AtPrime (RingHom.ker ev.toRingHom) →+* k :=
  IsLocalization.lift (evaluation_units ev)

omit [CharZero k] in
theorem affineLineLocalEvaluation_algebraMap (ev : R →ₐ[k] k)
    [(RingHom.ker ev.toRingHom).IsPrime] (a : R) :
    affineLineLocalEvaluation ev (algebraMap R
      (Localization.AtPrime (RingHom.ker ev.toRingHom)) a) = ev a :=
  IsLocalization.lift_eq (evaluation_units ev) a

/-- The local ideal at a nonsingular reciprocal square-root state is generated
    by the line parameter. -/
theorem affineLine_local_maximalIdeal (ev : R →ₐ[k] k)
    [(RingHom.ker ev.toRingHom).IsPrime] (T : R) (W : ι → R) (p : ι → k[X])
    (hT : ev T = 0) (hGen : Algebra.adjoin k (insert T (Set.range W)) = ⊤)
    (hRec : ∀ i, W i ^ 2 * Polynomial.aeval T (p i) = 1) :
    let A := Localization.AtPrime (RingHom.ker ev.toRingHom)
    IsLocalRing.maximalIdeal A = Ideal.span ({algebraMap R A T} : Set A) := by
  let P := RingHom.ker ev.toRingHom
  let A := Localization.AtPrime P
  let m := algebraMap R A
  let c := m.comp (algebraMap k R)
  let B := Ideal.span ({m T} : Set A)
  have hEval (x : k) : ev (algebraMap k R x) = x := ev.commutes x
  have hTmem : m T ∈ B := Ideal.subset_span (Set.mem_singleton _)
  have hW (i : ι) : m (W i) - c (ev (W i)) ∈ B := by
    let a := (p i).eval 0
    let b := ev (W i)
    have hb : b ^ 2 * a = 1 := by
      have he := congrArg ev (hRec i)
      rw [map_mul, map_pow, map_one, ← Polynomial.aeval_algHom_apply ev, hT] at he
      exact he
    have hb₀ : b ≠ 0 := by
      intro hz
      simp [hz] at hb
    have hu : IsUnit (m (W i) + c b) := by
      rw [show m (W i) + c b = m (W i + algebraMap k R b) from (map_add m _ _).symm]
      apply (IsLocalization.AtPrime.isUnit_to_map_iff A P _).mpr
      change ev (W i + algebraMap k R b) ≠ 0
      simp only [map_add, hEval]
      change b + b ≠ 0
      rw [← two_mul]
      exact mul_ne_zero (by norm_num) hb₀
    have hDiv : Polynomial.X ∣ Polynomial.C a - p i := Polynomial.X_dvd_iff.mpr (by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero]
      exact sub_self _)
    obtain ⟨q, hq⟩ := hDiv
    have hDiff : c a - m (Polynomial.aeval T (p i)) ∈ B := by
      have he := congrArg (fun f : k[X] => m (Polynomial.aeval T f)) hq
      simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at he
      change c a - m (Polynomial.aeval T (p i)) = m T * m (Polynomial.aeval T q) at he
      rw [he]
      exact B.mul_mem_right _ hTmem
    have hRecA : m (W i) ^ 2 * m (Polynomial.aeval T (p i)) = 1 := by
      simpa only [map_mul, map_pow, map_one] using congrArg m (hRec i)
    have hbA : c b ^ 2 * c a = 1 := by
      simpa only [map_mul, map_pow, map_one] using congrArg c hb
    have hFactor : (m (W i) - c b) * (m (W i) + c b) =
        m (W i) ^ 2 * c b ^ 2 * (c a - m (Polynomial.aeval T (p i))) := by
      linear_combination -(m (W i) ^ 2) * hbA + c b ^ 2 * hRecA
    exact (B.mul_unit_mem_iff_mem hu).mp (hFactor ▸ B.mul_mem_left _ hDiff)
  have hRegular (r : R) : m r - c (ev r) ∈ B := by
    have hr : r ∈ Algebra.adjoin k (insert T (Set.range W)) := hGen.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun a _ => m a - c (ev a) ∈ B) ?_ ?_ ?_ ?_ hr
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ⟨i, rfl⟩
      · simpa only [hT, map_zero, sub_zero] using hTmem
      · exact hW i
    · intro a
      change m (algebraMap k R a) - c (ev (algebraMap k R a)) ∈ B
      rw [hEval]
      change c a - c a ∈ B
      rw [sub_self]
      exact B.zero_mem
    · intro a b _ _ ha hb
      have he : m (a + b) - c (ev (a + b)) =
          (m a - c (ev a)) + (m b - c (ev b)) := by
        simp only [map_add]
        ring
      rw [he]
      exact B.add_mem ha hb
    · intro a b _ _ ha hb
      have he : m (a * b) - c (ev (a * b)) =
          m a * (m b - c (ev b)) + (m a - c (ev a)) * c (ev b) := by
        simp only [map_mul]
        ring
      rw [he]
      exact B.add_mem (B.mul_mem_left _ hb) (B.mul_mem_right _ ha)
  change IsLocalRing.maximalIdeal A = B
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj P.primeCompl z
    change z * m s = m r at hs
    have hr : ev r = 0 := by
      apply (IsLocalization.AtPrime.to_map_mem_maximal_iff A P r).mp
      exact hs ▸ (IsLocalRing.maximalIdeal A).mul_mem_right (m s) hz
    have hrB : m r ∈ B := by simpa only [hr, map_zero, sub_zero] using hRegular r
    exact (B.mul_unit_mem_iff_mem (IsLocalization.map_units A s)).mp (hs.symm ▸ hrB)
  · apply Ideal.span_le.mpr
    rintro _ rfl
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A P T).mpr hT

/-- At a nonsingular branch over the origin, the localized coordinate
    ring is a discrete valuation ring with the line parameter as uniformizer. -/
theorem affineLine_local_uniformizer [IsDomain R] [IsNoetherianRing R] (ev : R →ₐ[k] k)
    [(RingHom.ker ev.toRingHom).IsPrime] (T : R) (W : ι → R) (p : ι → k[X])
    (hT : ev T = 0) (hT₀ : T ≠ 0) (hGen : Algebra.adjoin k (insert T (Set.range W)) = ⊤)
    (hRec : ∀ i, W i ^ 2 * Polynomial.aeval T (p i) = 1) :
    let A := Localization.AtPrime (RingHom.ker ev.toRingHom)
    IsDiscreteValuationRing A ∧ Irreducible (algebraMap R A T) := by
  let P := RingHom.ker ev.toRingHom
  let A := Localization.AtPrime P
  letI : IsNoetherianRing A := IsLocalization.isNoetherianRing P.primeCompl A inferInstance
  have hSpan := affineLine_local_maximalIdeal ev T W p hT hGen hRec
  change IsLocalRing.maximalIdeal A = Ideal.span ({algebraMap R A T} : Set A) at hSpan
  have hInjective : Function.Injective (algebraMap R A) :=
    IsLocalization.injective A P.primeCompl_le_nonZeroDivisors
  have hNonzero : algebraMap R A T ≠ 0 := (map_ne_zero_iff _ hInjective).mpr hT₀
  have hMax : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    intro hBot
    exact hNonzero (Ideal.span_singleton_eq_bot.mp (hSpan.symm.trans hBot))
  have hField : ¬IsField A := IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr hMax
  have hPrincipal : (IsLocalRing.maximalIdeal A).IsPrincipal := ⟨algebraMap R A T, hSpan⟩
  exact ⟨((IsDiscreteValuationRing.TFAE (R := A) hField).out 4 0).mp hPrincipal,
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hNonzero hSpan⟩

end

end SaariVerification
