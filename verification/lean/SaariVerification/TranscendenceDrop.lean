import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.KrullDimension.Basic

/-!
A strict prime quotient drops transcendence degree. Algebraically independent
coordinates downstairs remain independent after adjoining a nonzero element of
the kernel upstairs.
-/
namespace SaariVerification

noncomputable section

universe u

variable {k : Type*} [Field k] {A B : Type u} [CommRing A] [IsDomain A]
  [CommRing B] [IsDomain B] [Algebra k A] [Algebra k B]

omit [IsDomain B] in
private theorem independent_lifts_and_kernel {ι : Type*} (f : A →ₐ[k] B)
    (x : ι → A) (hx : AlgebraicIndependent k (f ∘ x)) (y : A)
    (hy : y ≠ 0) (hfy : f y = 0) :
    AlgebraicIndependent k (fun i : Option ι => i.elim y x) := by
  classical
  have hA := AlgebraicIndependent.of_comp f hx
  apply (hA.option_iff_transcendental y).mpr
  let C := Algebra.adjoin k (Set.range x)
  let g : C →+* B := f.toRingHom.comp C.val.toRingHom
  have hginj : Function.Injective g := by
    intro a b h
    have he (c : C) : MvPolynomial.aeval (f ∘ x) (hA.repr c) = g c := by
      change MvPolynomial.aeval (fun i => f (x i)) (hA.repr c) = g c
      rw [← MvPolynomial.comp_aeval_apply (f := x) f, hA.aeval_repr]
      rfl
    have hh : hA.repr a = hA.repr b :=
      (algebraicIndependent_iff_injective_aeval.mp hx) ((he a).trans (h.trans (he b).symm))
    exact hA.aevalEquiv.symm.injective hh
  apply transcendental_iff.mpr
  intro p hp
  by_contra hne
  obtain ⟨q, hq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hne 0
  have hfactor : p = Polynomial.X ^ p.rootMultiplicity 0 * q := by simpa using hq
  have hqzero : q.eval₂ (algebraMap C A) y = 0 := by
    change p.eval₂ (algebraMap C A) y = 0 at hp
    rw [hfactor, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hp
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hy)
  have hzero : f (q.eval₂ (algebraMap C A) y) = 0 := by rw [hqzero, map_zero]
  change f.toRingHom (q.eval₂ (algebraMap C A) y) = 0 at hzero
  rw [Polynomial.hom_eval₂, show f.toRingHom y = 0 from hfy, Polynomial.eval₂_at_zero] at hzero
  have hc : q.coeff 0 = 0 := (map_eq_zero_iff g hginj).mp hzero
  apply hndvd
  apply Polynomial.dvd_iff_isRoot.mpr
  change q.eval 0 = 0
  rwa [← q.coeff_zero_eq_eval_zero]

/-- A surjective map of domains over a field with a nonzero kernel strictly
    lowers transcendence degree when the target is of finite type. -/
theorem trdeg_lt_of_surjective_nonzero_kernel [Algebra.FiniteType k B]
    (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (y : A) (hy : y ≠ 0) (hfy : f y = 0) :
    Algebra.trdeg k B < Algebra.trdeg k A := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k B
  choose x hx using fun i : s => hf i
  have hB : AlgebraicIndependent k (f ∘ x) := by
    have he : f ∘ x = Subtype.val := funext hx
    rw [he]
    exact hs.1
  have ho := independent_lifts_and_kernel f x hB y hy hfy
  have hcard := ho.cardinalMk_le_trdeg
  rw [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at hcard
  rwa [← Cardinal.succ_eq_of_lt_aleph0 (trdeg_lt_aleph0 (R := k) (S := B)),
    Order.succ_le_iff] at hcard

variable (k A)

omit [IsDomain A] in
private theorem prime_quotient_trdeg_strictAnti [Algebra.FiniteType k A] :
    StrictAnti (fun p : PrimeSpectrum A => Algebra.trdeg k (A ⧸ p.asIdeal)) := by
  intro p q hpq
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : q.asIdeal.IsPrime := q.isPrime
  have hpq' : p.asIdeal < q.asIdeal := hpq
  obtain ⟨hle, x, hxq, hxp⟩ := SetLike.lt_iff_le_and_exists.mp hpq'
  let f : (A ⧸ p.asIdeal) →ₐ[k] (A ⧸ q.asIdeal) :=
    Ideal.Quotient.liftₐ p.asIdeal (Ideal.Quotient.mkₐ k q.asIdeal)
      (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))
  have hf (a : A) : f (Ideal.Quotient.mk p.asIdeal a) = Ideal.Quotient.mk q.asIdeal a := rfl
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k q.asIdeal y
    exact ⟨_, hf a⟩
  exact trdeg_lt_of_surjective_nonzero_kernel f hsurj (Ideal.Quotient.mk p.asIdeal x)
    (fun h => hxp (Ideal.Quotient.eq_zero_iff_mem.mp h))
    ((hf x).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hxq))

/-- A finite-type domain over a field has Krull dimension at most its
    transcendence degree. Each strict step in a prime chain decreases the
    transcendence degree of the corresponding quotient. -/
theorem ringKrullDim_le_trdeg [Algebra.FiniteType k A] :
    ringKrullDim A ≤ ((Algebra.trdeg k A).toNat : WithBot ℕ∞) := by
  let n := (Algebra.trdeg k A).toNat
  have hA := trdeg_lt_aleph0 (R := k) (S := A)
  have hfin (p : PrimeSpectrum A) : Algebra.trdeg k (A ⧸ p.asIdeal) < Cardinal.aleph0 :=
    trdeg_lt_aleph0
  have hp (p : PrimeSpectrum A) : (Algebra.trdeg k (A ⧸ p.asIdeal)).toNat ≤ n :=
    (Cardinal.toNat_le_iff_le_of_lt_aleph0 (hfin p) hA).mpr
      (trdeg_le_of_surjective (Ideal.Quotient.mkₐ k p.asIdeal)
        (Ideal.Quotient.mkₐ_surjective k p.asIdeal))
  let rank (p : PrimeSpectrum A) : Fin (n + 1) := ⟨_, Nat.lt_succ_of_le (hp p)⟩
  have hrank : StrictAnti rank := by
    intro p q h
    exact (Cardinal.toNat_lt_iff_lt_of_lt_aleph0 (hfin q) (hfin p)).mpr
      (prime_quotient_trdeg_strictAnti k A h)
  change Order.krullDim (PrimeSpectrum A) ≤ (n : WithBot ℕ∞)
  rw [Order.krullDim_eq_iSup_length]
  change (↑(⨆ c : LTSeries (PrimeSpectrum A), (c.length : ℕ∞)) : WithBot ℕ∞) ≤ ↑(n : ℕ∞)
  rw [WithBot.coe_le_coe]
  apply iSup_le
  intro c
  have he := Fintype.card_le_of_injective (rank ∘ c) (hrank.comp_strictMono c.strictMono).injective
  simp only [Fintype.card_fin] at he
  exact_mod_cast Nat.le_of_succ_le_succ he

end
end SaariVerification
