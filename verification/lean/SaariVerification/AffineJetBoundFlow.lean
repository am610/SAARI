import SaariVerification.AffineJetBound
import SaariVerification.AffineLineLocalRing
import SaariVerification.AffinePole
import SaariVerification.FractionDerivation

/-!
The affine jet bound applies to the coordinate ring of a polynomial flow.
Repeated coordinates with the same square and initial value can share a
single representative in the Wronskian.
-/
namespace SaariVerification

open Polynomial
open scoped BigOperators

noncomputable section

variable {k R ι κ : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R]
  [IsNoetherianRing R] [Algebra k R] [Fintype ι] [Fintype κ]

/-- A sum of reciprocal square-root coordinates is constant if its derivatives
    through order 57 vanish at a regular branch covered by six representatives. -/
theorem affineLine_ring_observable_zero_of_jets (d : Derivation k R R)
    (ev : R →ₐ[k] k) (T : R) (W : ι → R) (p : ι → k[X]) (c : k)
    (hD : d T = 1) (hT : ev T = 0)
    (hGen : Algebra.adjoin k (insert T (Set.range W)) = ⊤)
    (hRec : ∀ i, W i ^ 2 * aeval T (p i) = 1)
    (chooseIndex : κ → ι) (hCard : Fintype.card κ ≤ 6)
    (hCover : ∀ i, ∃ j, p i = p (chooseIndex j) ∧ ev (W i) = ev (W (chooseIndex j)))
    (hp : ∀ j, (p (chooseIndex j)).natDegree ≤ 2)
    (hJets : ∀ n < 58, ev ((d : R → R)^[n] ((∑ i, W i) - algebraMap k R c)) = 0) :
    (∑ i, W i) - algebraMap k R c = 0 := by
  let P := RingHom.ker ev.toRingHom
  letI : P.IsPrime := RingHom.ker_isPrime ev.toRingHom
  let A := Localization.AtPrime P
  let K := FractionRing R
  let m := algebraMap R A
  let n := algebraMap R K
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hAlgebra (a : k) : algebraMap k A a = m (algebraMap k R a) :=
    IsScalarTower.algebraMap_apply k R A a
  have hUnits (s : P.primeCompl) : IsUnit (n (s : R)) := by
    apply isUnit_iff_ne_zero.mpr
    apply (map_ne_zero_iff n (IsFractionRing.injective R K)).mpr
    intro hs
    exact s.property (hs ▸ P.zero_mem)
  let f : A →+* K := IsLocalization.lift hUnits
  have hf (a : R) : f (m a) = n a := IsLocalization.lift_eq hUnits a
  letI : Algebra A K := f.toAlgebra
  letI : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq (fun a => (hf a).symm)
  letI : IsScalarTower k A K := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap k K a = f (algebraMap k A a)
    rw [hAlgebra, hf, ← IsScalarTower.algebraMap_apply k R K]
  )
  letI : IsFractionRing A K := fractionField_of_prime_localization P f hf
  let evA : A →ₐ[k] k :=
    { affineLineLocalEvaluation ev with
      commutes' := fun a => by
        rw [hAlgebra]
        exact (affineLineLocalEvaluation_algebraMap ev _).trans (ev.commutes a) }
  have hEv (a : R) : evA (m a) = ev a := affineLineLocalEvaluation_algebraMap ev a
  let D : Derivation k K K := fractionDerivation d
  have hComm (a : R) : D (n a) = n (d a) := fractionDerivation_algebraMap d a
  have hReg (a : R) : n (1 : R) * D (n a) ∈ n.range := by
    rw [hComm, map_one, one_mul]
    exact ⟨d a, rfl⟩
  have hRegular (a : A) : ∃ b : A, D (f a) = f b := by
    obtain ⟨b, hb⟩ := localized_derivation_mul_mem D (1 : R) hReg P A a
    exact ⟨b, by simpa only [map_one, one_mul] using hb.symm⟩
  have hT₀ : T ≠ 0 := by
    intro h
    rw [h, map_zero] at hD
    exact zero_ne_one hD
  obtain ⟨hDVR, hZ⟩ := affineLine_local_uniformizer ev T W p hT hT₀ hGen hRec
  letI : IsDiscreteValuationRing A := hDVR
  let Z := m T
  have hZ_D : D (f Z) = 1 := by
    change D (f (m T)) = 1
    rw [hf, hComm, hD, map_one]
  have hW_eq (i j : ι) (hp' : p i = p j) (he : ev (W i) = ev (W j)) : W i = W j := by
    have hq : aeval T (p j) ≠ 0 := right_ne_zero_of_mul_eq_one (hRec j)
    have hi := hRec i
    rw [hp'] at hi
    have hSquare : W i ^ 2 = W j ^ 2 := mul_right_cancel₀ hq (hi.trans (hRec j).symm)
    have hFactor : (W i - W j) * (W i + W j) = 0 := by linear_combination hSquare
    have hSum : W i + W j ≠ 0 := by
      intro h
      have hZero := congrArg ev h
      rw [map_add, he, ← two_mul, map_zero] at hZero
      have hRoot := congrArg ev (hRec j)
      rw [map_mul, map_pow, map_one,
        (mul_eq_zero.mp hZero).resolve_left (by norm_num), zero_pow (by decide),
        zero_mul] at hRoot
      exact zero_ne_one hRoot
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFactor).resolve_right hSum)
  let G := (∑ i, W i) - algebraMap k R c
  let ws (j : κ) := m (W (chooseIndex j))
  have hRec_A (j : κ) : ws j ^ 2 * aeval Z (p (chooseIndex j)) = 1 := by
    let mₐ : R →ₐ[k] A := IsScalarTower.toAlgHom k R A
    simpa only [map_mul, map_pow, map_one, ← aeval_algHom_apply mₐ] using
      congrArg mₐ (hRec (chooseIndex j))
  have hg : D (f (m G)) ∈ Submodule.span k (Set.range (fun j => D (f (ws j)))) := by
    change D (f (m ((∑ i, W i) - algebraMap k R c))) ∈ _
    have hc : D (n (algebraMap k R c)) = 0 := by
      change D (algebraMap R K (algebraMap k R c)) = 0
      rw [← IsScalarTower.algebraMap_apply k R K, D.map_algebraMap]
    simp only [map_sub, map_sum, hf, hc, sub_zero]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨j, hjp, hje⟩ := hCover i
    apply Submodule.subset_span
    refine ⟨j, ?_⟩
    change D (f (ws j)) = D (n (W i))
    rw [show f (ws j) = n (W (chooseIndex j)) from hf _]
    exact congrArg (fun a : R => D (n a)) (hW_eq _ _ hjp hje).symm
  have hIter (r : ℕ) : (D : K → K)^[r] (n G) = n ((d : R → R)^[r] G) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hComm]
  have hJet_A (r : ℕ) (hr : r < 58) :
      ∃ b : A, (D : K → K)^[r] (f (m G)) = f b ∧ evA b = 0 := by
    refine ⟨m ((d : R → R)^[r] G), ?_, ?_⟩
    · simp only [hf, hIter]
    · exact (hEv _).trans (hJets r hr)
  have hZero : m G = 0 := affineLine_observable_zero_of_jets hCard D evA Z hZ
    ((hEv T).trans hT) hZ_D hRegular (p ∘ chooseIndex) hp ws hRec_A (m G) hg hJet_A
  exact (map_eq_zero_iff m (IsLocalization.injective A P.primeCompl_le_nonZeroDivisors)).mp hZero

end

end SaariVerification
