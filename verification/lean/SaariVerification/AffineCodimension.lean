import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import SaariVerification.AffineDimension
import SaariVerification.AffineNormalization
import SaariVerification.IntegralGoingDown

/-!
A height-one prime of an affine domain of dimension at least two over
an algebraically closed field of characteristic zero is nonmaximal.
-/
namespace SaariVerification

noncomputable section

open MvPolynomial

universe u

private theorem affineField_isAlgebraic (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Algebra.FiniteType k L] : Algebra.IsAlgebraic k L := by
  obtain ⟨n, f, hInj, hInt⟩ := exists_integral_inj_algHom_of_fg k L
  let A := MvPolynomial (Fin n) k
  letI : Algebra A L := f.toRingHom.toAlgebra
  letI : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  letI : Algebra.IsIntegral A L := ⟨hInt⟩
  have hField : IsField A := isField_of_isIntegral_of_isField hInj (Field.toIsField L)
  have hn : n = 0 := by
    by_contra h
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero h⟩
    let e : A →ₐ[k] k := aeval (fun _ => 0)
    obtain ⟨y, hy⟩ := hField.mul_inv_cancel (X_ne_zero i)
    have hu := congrArg e hy
    change e (X i * y) = e 1 at hu
    rw [map_mul, map_one, show e (X i) = 0 from aeval_X _ _, zero_mul] at hu
    exact zero_ne_one hu
  subst n
  letI : Algebra.IsIntegral k A := ⟨fun p => by
    obtain ⟨a, rfl⟩ := C_surjective (Fin 0) p
    exact isIntegral_algebraMap⟩
  exact (Algebra.IsIntegral.trans A : Algebra.IsIntegral k L).isAlgebraic

private theorem polynomial_prime_between_bot_and_maximal {k : Type u} [Field k] [IsAlgClosed k]
    {n : ℕ} (hn : 2 ≤ n) (M : Ideal (MvPolynomial (Fin n) k)) [M.IsMaximal] :
    ∃ P : Ideal (MvPolynomial (Fin n) k), P.IsPrime ∧ ⊥ < P ∧ P < M := by
  classical
  let A := MvPolynomial (Fin n) k
  let L := A ⧸ M
  letI : Field L := Ideal.Quotient.field M
  letI : Algebra.FiniteType k A := Algebra.FiniteType.mvPolynomial k _
  letI : Algebra.IsAlgebraic k L := affineField_isAlgebraic k L
  let m : A →ₐ[k] L := Ideal.Quotient.mkₐ k M
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  have hSurj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := L)).2
  obtain ⟨a, ha⟩ := hSurj (m (X i))
  obtain ⟨b, hb⟩ := hSurj (m (X j))
  let g : A →ₐ[k] A := aeval (fun e => if e = i then C a else X e)
  have hgX (e : Fin n) : g (X e) = if e = i then C a else X e := aeval_X _ _
  have hgC (c : k) : g (C c) = C c := aeval_C _ _
  let P := RingHom.ker g
  have hP : P.IsPrime := RingHom.ker_isPrime _
  have hcomp : m.comp g = m := by
    apply MvPolynomial.algHom_ext
    intro e
    rw [AlgHom.comp_apply]
    change m (aeval (fun e => if e = i then C a else X e) (X e)) = m (X e)
    rw [aeval_X]
    by_cases h : e = i
    · subst e
      rw [if_pos rfl, ← MvPolynomial.algebraMap_eq, m.commutes, ha]
    · rw [if_neg h]
  have hle : P ≤ M := by
    intro p hp
    have hg : g p = 0 := hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m p = 0
    rw [← hcomp, AlgHom.comp_apply, hg, map_zero]
  have hNonzero (e : Fin n) (c : k) : (X e - C c : A) ≠ 0 := by
    intro h
    let ev : A →ₐ[k] k := aeval (fun _ => c + 1)
    have h' := congrArg ev h
    change ev (X e - C c) = ev 0 at h'
    rw [map_sub, map_zero, show ev (X e) = c + 1 from aeval_X _ _,
      show ev (C c) = c from aeval_C _ _, show c + 1 - c = 1 by ring] at h'
    exact one_ne_zero h'
  have hp : X i - C a ∈ P := by
    show g (X i - C a) = 0
    rw [map_sub, hgX, hgC, if_pos rfl, sub_self]
  have hnP : ⊥ < P := by
    apply bot_lt_iff_ne_bot.mpr
    intro h
    exact hNonzero i a (by simpa only [h, Ideal.mem_bot] using hp)
  have hjM : X j - C b ∈ M := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m (X j - C b) = 0
    rw [map_sub, ← MvPolynomial.algebraMap_eq, m.commutes, hb, sub_self]
  have hjP : X j - C b ∉ P := by
    intro h
    apply hNonzero j b
    change g (X j - C b) = 0 at h
    simpa only [map_sub, hgX, hgC, if_neg hij.symm] using h
  exact ⟨P, hP, hnP, lt_of_le_of_ne hle (fun h => hjP (h.symm ▸ hjM))⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- Every maximal ideal of an affine domain of dimension at least two
    has a nonzero prime ideal strictly below it. -/
theorem affine_maximal_has_nonzero_prime_below (k R : Type u)
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] (hDim : 2 ≤ ringKrullDim R) (M : Ideal R) [M.IsMaximal] :
    ∃ P : Ideal R, P.IsPrime ∧ ⊥ < P ∧ P < M := by
  obtain ⟨n, f, hInj, hF⟩ := exists_finite_inj_algHom_of_fg k R
  let A := MvPolynomial (Fin n) k
  let K := FractionRing A
  let L := FractionRing R
  letI : Algebra A R := f.toRingHom.toAlgebra
  letI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  letI : Module.Finite A R := hF
  have hn : 2 ≤ n := by
    rw [ringKrullDim_eq_of_integral_injection hInj] at hDim
    have ht := hDim.trans (ringKrullDim_le_trdeg k A)
    have h := show (Algebra.trdeg k A).toNat = n by simp [A, MvPolynomial.trdeg_of_isDomain]
    rw [h] at ht
    exact_mod_cast ht
  letI : CharZero A := charZero_of_injective_algebraMap (C_injective (Fin n) k)
  letI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  letI : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A R L]
    exact (IsFractionRing.injective R L).comp hInj
  let g : K →ₐ[A] L := IsFractionRing.liftAlgHom (g := Algebra.ofId A L) hAL
  letI : Algebra K L := g.toRingHom.toAlgebra
  letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun a => (g.commutes a).symm)
  letI : FiniteDimensional K L := fractionField_finite_of_finite (A := A) (R := R)
  letI : Algebra.HasGoingDown A R :=
    integral_hasGoingDown_of_normal_base A R K L (IsFractionRing.injective R L)
  let m := M.under A
  letI : m.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M
  letI : M.LiesOver m := ⟨rfl⟩
  obtain ⟨p, hp, hp₀, hpm⟩ := polynomial_prime_between_bot_and_maximal hn m
  letI : p.IsPrime := hp
  obtain ⟨P, hPM, hP, hPA⟩ := M.exists_ideal_lt_liesOver_of_lt (p := p) (q := m) hpm
  refine ⟨P, hP, bot_lt_iff_ne_bot.mpr (fun he => ?_), hPM⟩
  have he₀ : P.under A = ⊥ := by
    rw [he, Ideal.under_def, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot (algebraMap A R)).mp hInj
  exact hp₀.ne' (hPA.over.trans he₀)

/-- A prime whose local ring is a discrete valuation ring cannot
    be maximal on an affine domain of dimension at least two. -/
theorem affine_dvr_prime_not_maximal (k R : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    (hDim : 2 ≤ ringKrullDim R) (M : Ideal R) [M.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime M)] : ¬ M.IsMaximal := by
  intro hM
  letI : M.IsMaximal := hM
  obtain ⟨P, hP, hp₀, hpM⟩ := affine_maximal_has_nonzero_prime_below k R hDim M
  letI : P.IsPrime := hP
  let A := Localization.AtPrime M
  let m := algebraMap R A
  let Q := P.map m
  letI : Q.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime M hpM.le
  have hQ : Q.under R = P := Ideal.under_map_of_isLocalizationAtPrime (S := A) M hpM.le
  have hInj : Function.Injective m := by
    apply IsLocalization.injective (M := M.primeCompl) A
    intro a ha
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => ha (h ▸ M.zero_mem))
  have hq₀ : Q ≠ ⊥ := by
    intro h
    apply hp₀.ne'
    rw [← hQ, h, Ideal.under_def, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot m).mp hInj
  have hqM : Q < IsLocalRing.maximalIdeal A := by
    apply lt_of_le_of_ne
    · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := M)]
      exact Ideal.map_mono hpM.le
    · intro h
      apply hpM.ne
      rw [← hQ]
      change Q.comap m = M
      rw [h, Localization.AtPrime.comap_maximalIdeal (I := M)]
  exact hq₀ (Ring.DimensionLEOne.eq_bot_of_lt _ _ hqM)

/-- A nonzero, nonmaximal prime on a two-dimensional affine domain has
    one-dimensional quotient. -/
theorem ringKrullDim_quotient_eq_one_of_surface {R : Type*} [CommRing R] [IsDomain R]
    (hDim : ringKrullDim R = 2) (P : Ideal R) [P.IsPrime] (hP : P ≠ ⊥)
    (hMax : ¬ P.IsMaximal) : ringKrullDim (R ⧸ P) = 1 := by
  have hPos : 0 < ringKrullDim (R ⧸ P) := by
    by_contra! h
    letI : Ring.KrullDimLE 0 (R ⧸ P) := ⟨by simpa using h⟩
    exact hMax (Ideal.Quotient.maximal_of_isField _ Ring.KrullDimLE.isField_of_isDomain)
  obtain ⟨a, ha, ha₀⟩ := (Submodule.ne_bot_iff P).mp hP
  have hUp := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_iff_ne_zero.mpr ha₀)
    (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  rw [hDim] at hUp
  apply le_antisymm
  · by_contra! h
    have h₂ : (2 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
      simpa using (WithBot.add_one_le_iff (n := 1)).mpr h
    have h₃ : (3 : WithBot ℕ∞) ≤ 2 := (add_le_add_right h₂ 1).trans hUp
    exact (not_le_of_gt (by exact_mod_cast (show (2 : ℕ) < 3 by decide))) h₃
  · simpa using (WithBot.add_one_le_iff (n := 0)).mpr hPos

end
end SaariVerification
