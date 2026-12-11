import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import SaariVerification.SignedDistanceLevelIdeal
import SaariVerification.DistanceField
import SaariVerification.RectangleShapeComponent

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

private def edgeProfile (i : Fin 6) : Finset (Fin 4) :=
  {(fourPairs i).1, (fourPairs i).2}

private theorem edgeProfile_injective : Function.Injective edgeProfile := by decide

private theorem fourPairs_distinct (i : Fin 6) : (fourPairs i).1 ≠ (fourPairs i).2 := by
  fin_cases i <;> decide

private theorem relabeledEdge_exists (e : Equiv.Perm (Fin 4)) (i : Fin 6) :
    ∃ j, fourPairs j = (e (fourPairs i).1, e (fourPairs i).2) ∨
      fourPairs j = (e (fourPairs i).2, e (fourPairs i).1) :=
  (fourPairs_exhaustive _ _).resolve_left (e.injective.ne (fourPairs_distinct i))

private noncomputable def relabeledEdge (e : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) := by
  let f (i : Fin 6) := (relabeledEdge_exists e i).choose
  have h (i : Fin 6) : edgeProfile (f i) = (edgeProfile i).map e.toEmbedding := by
    dsimp only [f]
    rcases (relabeledEdge_exists e i).choose_spec with hf | hf
    · simp [edgeProfile, hf]
    · simp [edgeProfile, hf, Finset.pair_comm]
  refine Equiv.ofBijective f (Finite.injective_iff_bijective.mp ?_)
  intro i j hij
  apply edgeProfile_injective
  apply Finset.map_injective e.toEmbedding
  rw [← h, ← h, hij]

private theorem relabeledEdge_order (e : Equiv.Perm (Fin 4)) (i : Fin 6) :
    fourPairs (relabeledEdge e i) = (e (fourPairs i).1, e (fourPairs i).2) ∨
      fourPairs (relabeledEdge e i) = (e (fourPairs i).2, e (fourPairs i).1) :=
  (relabeledEdge_exists e i).choose_spec

private def edgeGram {R : Type*} [CommRing R] (r : Fin 4 → Fin 4 → R) : R :=
  doubledGram (r 0 1) (r 0 2) (r 0 3) (r 1 2) (r 1 3) (r 2 3)

set_option maxHeartbeats 1200000 in
private theorem edgeGram_swap {R : Type*} [CommRing R] (r : Fin 4 → Fin 4 → R)
    (hs : ∀ i j, r i j = r j i) (i j : Fin 4) :
    edgeGram (fun a b => r (Equiv.swap i j a) (Equiv.swap i j b)) = edgeGram r := by
  have h01 : edgeGram (fun a b => r (Equiv.swap (0 : Fin 4) 1 a) (Equiv.swap 0 1 b)) = edgeGram r := by
    change doubledGram (r 1 0) (r 1 2) (r 1 3) (r 0 2) (r 0 3) (r 2 3) = edgeGram r
    simp only [edgeGram, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2, doubledGram]
    ring
  have h02 : edgeGram (fun a b => r (Equiv.swap (0 : Fin 4) 2 a) (Equiv.swap 0 2 b)) = edgeGram r := by
    change doubledGram (r 2 1) (r 2 0) (r 2 3) (r 1 0) (r 1 3) (r 0 3) = edgeGram r
    simp only [edgeGram, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2, doubledGram]
    ring
  have h03 : edgeGram (fun a b => r (Equiv.swap (0 : Fin 4) 3 a) (Equiv.swap 0 3 b)) = edgeGram r := by
    change doubledGram (r 3 1) (r 3 2) (r 3 0) (r 1 2) (r 1 0) (r 2 0) = edgeGram r
    simp only [edgeGram, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2, doubledGram]
    ring
  have h12 : edgeGram (fun a b => r (Equiv.swap (1 : Fin 4) 2 a) (Equiv.swap 1 2 b)) = edgeGram r := by
    change doubledGram (r 0 2) (r 0 1) (r 0 3) (r 2 1) (r 2 3) (r 1 3) = edgeGram r
    simp only [edgeGram, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2, doubledGram]
    ring
  have h13 : edgeGram (fun a b => r (Equiv.swap (1 : Fin 4) 3 a) (Equiv.swap 1 3 b)) = edgeGram r := by
    change doubledGram (r 0 3) (r 0 2) (r 0 1) (r 3 2) (r 3 1) (r 2 1) = edgeGram r
    simp only [edgeGram, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2, doubledGram]
    ring
  have h23 : edgeGram (fun a b => r (Equiv.swap (2 : Fin 4) 3 a) (Equiv.swap 2 3 b)) = edgeGram r := by
    change doubledGram (r 0 1) (r 0 3) (r 0 2) (r 1 3) (r 1 2) (r 3 2) = edgeGram r
    simp only [edgeGram, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2, doubledGram]
    ring
  fin_cases i <;> fin_cases j
  · rfl
  · exact h01
  · exact h02
  · exact h03
  · exact (congrArg (fun p : Equiv.Perm (Fin 4) => edgeGram (fun a b => r (p a) (p b)))
      (Equiv.swap_comm 1 0)).trans h01
  · rfl
  · exact h12
  · exact h13
  · exact (congrArg (fun p : Equiv.Perm (Fin 4) => edgeGram (fun a b => r (p a) (p b)))
      (Equiv.swap_comm 2 0)).trans h02
  · exact (congrArg (fun p : Equiv.Perm (Fin 4) => edgeGram (fun a b => r (p a) (p b)))
      (Equiv.swap_comm 2 1)).trans h12
  · rfl
  · exact h23
  · exact (congrArg (fun p : Equiv.Perm (Fin 4) => edgeGram (fun a b => r (p a) (p b)))
      (Equiv.swap_comm 3 0)).trans h03
  · exact (congrArg (fun p : Equiv.Perm (Fin 4) => edgeGram (fun a b => r (p a) (p b)))
      (Equiv.swap_comm 3 1)).trans h13
  · exact (congrArg (fun p : Equiv.Perm (Fin 4) => edgeGram (fun a b => r (p a) (p b)))
      (Equiv.swap_comm 3 2)).trans h23
  · rfl

/-- The Gram determinant of a symmetric distance profile is invariant
under any permutation of the four labels. -/
private theorem edgeGram_relabel {R : Type*} [CommRing R] (r : Fin 4 → Fin 4 → R)
    (hs : ∀ i j, r i j = r j i) (e : Equiv.Perm (Fin 4)) :
    edgeGram (fun i j => r (e i) (e j)) = edgeGram r := by
  induction e using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap e i j _ ih =>
      exact (edgeGram_swap (fun a b => r (e a) (e b)) (fun a b => hs (e a) (e b)) i j).trans ih

/-- A permutation of the ordered signed-distance variables. -/
noncomputable def signedLevelRename (e : Equiv.Perm (Fin 4)) :
    DistancePolynomial (Fin 4) ≃ₐ[ℂ] DistancePolynomial (Fin 4) :=
  MvPolynomial.renameEquiv ℂ (e.prodCongr e)

@[simp] theorem signedLevelRename_symm (e : Equiv.Perm (Fin 4)) :
    (signedLevelRename e).symm = signedLevelRename e.symm := rfl

private theorem signedLevelRename_X (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    signedLevelRename e (MvPolynomial.X (i, j)) = MvPolynomial.X (e i, e j) := by
  simp [signedLevelRename]

private theorem map_signedLengthGram {R : Type*} [CommRing R] [Algebra ℂ R]
    (f : DistancePolynomial (Fin 4) →ₐ[ℂ] R) :
    f signedLengthGram = edgeGram (fun i j => (f (MvPolynomial.X (i, j))) ^ 2) := by
  simp only [signedLengthGram, doubledGram, map_mul, map_add, map_sub, map_pow, map_ofNat]
  rfl

set_option maxHeartbeats 800000 in
private theorem signedLengthLevelIdeal_le_rename_comap (I U : ℝ) (e : Equiv.Perm (Fin 4)) :
    signedLengthLevelIdeal I U ≤ (signedLengthLevelIdeal I U).comap (signedLevelRename e).toRingEquiv.toRingHom := by
  let J := signedLengthLevelIdeal I U
  let f := signedLevelRename e
  let q := Ideal.Quotient.mkₐ ℂ J
  let r (i j : Fin 4) := q (MvPolynomial.X (i, j))
  have hr (i j : Fin 4) : r i j = r j i := by
    apply sub_eq_zero.mp
    change q (MvPolynomial.X (i, j)) - q (MvPolynomial.X (j, i)) = 0
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (signedLengthLevel_symmetry_mem I U i j)
  let k := relabeledEdge e
  let a (i : Fin 6) := q (signedLengthEdge i)
  have ha (i : Fin 6) : q (f (signedLengthEdge i)) = a (k i) := by
    change q (f (MvPolynomial.X ((fourPairs i).1, (fourPairs i).2))) = _
    rw [signedLevelRename_X]
    rcases relabeledEdge_order e i with h | h
    · dsimp only [a, k, signedLengthEdge]
      rw [h]
    · dsimp only [a, k, signedLengthEdge]
      rw [h]
      exact hr _ _
  have hp (i : Fin 6) : (∏ j ∈ Finset.univ.erase i, a (k j)) = ∏ j ∈ Finset.univ.erase (k i), a j := by
    change (∏ j ∈ Finset.univ.erase i, a (k.toEmbedding j)) = _
    rw [← Finset.prod_map, Finset.map_erase, Finset.map_univ_equiv]
    rfl
  let g := q.comp f.toAlgHom
  have hg (i : Fin 6) : g (signedLengthEdge i) = a (k i) := ha i
  have hC (z : ℂ) : g (MvPolynomial.C z) = q (MvPolynomial.C z) :=
    congrArg q (show f (MvPolynomial.C z) = MvPolynomial.C z from f.commutes z)
  apply Ideal.span_le.mpr
  rintro p ((⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | h)
  · change f (MvPolynomial.X (i, i)) ∈ J
    rw [signedLevelRename_X]
    exact signedLengthLevel_diagonal_mem I U (e i)
  · change f (MvPolynomial.X (i, j) - MvPolynomial.X (j, i)) ∈ J
    rw [map_sub, signedLevelRename_X, signedLevelRename_X]
    exact signedLengthLevel_symmetry_mem I U (e i) (e j)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    · change f signedLengthGram ∈ J
      have hRename (i j : Fin 4) : (q.comp f.toAlgHom) (MvPolynomial.X (i, j)) = r (e i) (e j) := by
        change q (f (MvPolynomial.X (i, j))) = _
        rw [signedLevelRename_X]
      have hProfile : (fun i j => ((q.comp f.toAlgHom) (MvPolynomial.X (i, j))) ^ 2) =
          (fun i j => r (e i) (e j) ^ 2) := by
        funext i j
        exact congrArg (· ^ 2) (hRename i j)
      have hGram : q signedLengthGram = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (signedLengthLevel_gram_mem I U)
      have he : (q.comp f.toAlgHom) signedLengthGram = 0 := calc
        _ = edgeGram _ := map_signedLengthGram (q.comp f.toAlgHom)
        _ = edgeGram (fun i j => r (e i) (e j) ^ 2) := congrArg edgeGram hProfile
        _ = edgeGram (fun i j => r i j ^ 2) :=
          edgeGram_relabel (fun i j => r i j ^ 2) (fun i j => congrArg (· ^ 2) (hr i j)) e
        _ = q signedLengthGram := (map_signedLengthGram q).symm
        _ = 0 := hGram
      exact Ideal.Quotient.eq_zero_iff_mem.mp (show q (f signedLengthGram) = 0 from he)
    · change f (signedLengthInertia I) ∈ J
      have hI : q (signedLengthInertia I) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (signedLengthLevel_inertia_mem I U)
      have hSum := Equiv.sum_comp k (fun i => a i ^ 2)
      have he : g (signedLengthInertia I) = 0 := calc
        _ = (∑ i, a (k i) ^ 2) - q (MvPolynomial.C ((4 * I : ℝ) : ℂ)) := by
          simp only [signedLengthInertia, map_sub, map_sum, map_pow, hg, hC]
        _ = (∑ i, a i ^ 2) - q (MvPolynomial.C ((4 * I : ℝ) : ℂ)) := congrArg (· - _) hSum
        _ = q (signedLengthInertia I) := by simp only [signedLengthInertia, map_sub, map_sum, map_pow, a]
        _ = 0 := hI
      exact Ideal.Quotient.eq_zero_iff_mem.mp (show q (f (signedLengthInertia I)) = 0 from he)
    · change f (signedLengthPotential U) ∈ J
      have hU : q (signedLengthPotential U) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (signedLengthLevel_potential_mem I U)
      have hProd := Equiv.prod_comp k a
      have hSum : (∑ i, ∏ j ∈ Finset.univ.erase i, a (k j)) = ∑ i, ∏ j ∈ Finset.univ.erase i, a j :=
        (Finset.sum_congr rfl (fun i _ => hp i)).trans
          (Equiv.sum_comp k (fun i => ∏ j ∈ Finset.univ.erase i, a j))
      have he : g (signedLengthPotential U) = 0 := calc
        _ = q (MvPolynomial.C (U : ℂ)) * (∏ i, a (k i)) - ∑ i, ∏ j ∈ Finset.univ.erase i, a (k j) := by
          simp only [signedLengthPotential, map_sub, map_sum, map_prod, map_mul, hg, hC]
        _ = q (MvPolynomial.C (U : ℂ)) * (∏ i, a i) - ∑ i, ∏ j ∈ Finset.univ.erase i, a j :=
          congrArg₂ (fun x y => q (MvPolynomial.C (U : ℂ)) * x - y) hProd hSum
        _ = q (signedLengthPotential U) := by
          simp only [signedLengthPotential, map_sub, map_sum, map_prod, map_mul, a]
        _ = 0 := hU
      exact Ideal.Quotient.eq_zero_iff_mem.mp (show q (f (signedLengthPotential U)) = 0 from he)

private theorem comap_eq_of_inverse_le {A : Type*} [CommRing A] (J : Ideal A) (f : A ≃+* A)
    (hf : J ≤ J.comap f.toRingHom) (hg : J ≤ J.comap f.symm.toRingHom) : J.comap f.toRingHom = J := by
  refine le_antisymm ?_ hf
  intro p hp
  have hp' : f p ∈ J := hp
  have hBack : f.symm (f p) ∈ J := hg hp'
  exact (f.symm_apply_apply p) ▸ hBack

/-- Relabeling preserves the fixed-inertia and fixed-potential level ideal. -/
theorem signedLengthLevelIdeal_rename_comap (I U : ℝ) (e : Equiv.Perm (Fin 4)) :
    (signedLengthLevelIdeal I U).comap (signedLevelRename e).toRingEquiv.toRingHom = signedLengthLevelIdeal I U := by
  let J := signedLengthLevelIdeal I U
  let f := (signedLevelRename e).toRingEquiv
  have he : f.symm = (signedLevelRename e.symm).toRingEquiv :=
    congrArg AlgEquiv.toRingEquiv (signedLevelRename_symm e)
  have hRev : J ≤ J.comap f.symm.toRingHom := by
    rw [he]
    exact signedLengthLevelIdeal_le_rename_comap I U e.symm
  exact comap_eq_of_inverse_le J f (signedLengthLevelIdeal_le_rename_comap I U e) hRev

theorem signedLengthLevelMinimalPrime_relabel (I U : ℝ) (e : Equiv.Perm (Fin 4))
    {P : Ideal (DistancePolynomial (Fin 4))} (hP : P ∈ (signedLengthLevelIdeal I U).minimalPrimes) :
    P.comap (signedLevelRename e).toRingEquiv.toRingHom ∈ (signedLengthLevelIdeal I U).minimalPrimes := by
  have h := Ideal.minimal_primes_comap_of_surjective (f := (signedLevelRename e).toRingEquiv.toRingHom)
    (signedLevelRename e).surjective hP
  simpa only [signedLengthLevelIdeal_rename_comap I U e] using h

theorem shapeSignedLengths_eval_relabel (x y : Fin 4 → ℝ) (e : Equiv.Perm (Fin 4))
    (p : DistancePolynomial (Fin 4)) :
    MvPolynomial.aeval (shapeSignedLengths (x ∘ e, y ∘ e)) p =
      MvPolynomial.aeval (shapeSignedLengths (x, y)) (signedLevelRename e p) := by
  simp only [signedLevelRename, MvPolynomial.renameEquiv_apply, MvPolynomial.aeval_rename]
  rfl

theorem shapeSignedLengths_zeroSet_relabel (x y : Fin 4 → ℝ) (e : Equiv.Perm (Fin 4))
    {P : Ideal (DistancePolynomial (Fin 4))} (hP : shapeSignedLengths (x, y) ∈ signedDistanceZeroSet P) :
    shapeSignedLengths (x ∘ e, y ∘ e) ∈ signedDistanceZeroSet (P.comap (signedLevelRename e).toRingEquiv.toRingHom) := by
  intro p hp
  rw [shapeSignedLengths_eval_relabel]
  exact hP _ hp

end SaariVerification.NewtonianTrajectory
