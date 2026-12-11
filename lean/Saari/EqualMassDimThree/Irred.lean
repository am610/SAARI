import Saari.EqualMassDimThree.Ruppert
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Equal-Mass `d = 3`: Irreducibility of the 4-Variable Level-Set Polynomial `gKPoly` (`0 sorry`)

Lifts `irreducible_sliceBPencil` (`Saari.EqualMassDimThree.Ruppert`) across the `[192 : 12] = 16`
multiquadratic Kummer tower (`H_1, H_2, H_3, H_4`) and the Slice `B_1` / Slice `B_2` multidegree
`(32, 32, 32, 32)` specializations to prove `theorem irreducible_gKPoly` unconditionally in
Lean `v4.35.0` with `0 sorry`, `0` custom axioms, and `0` `native_decide`.
-/

open scoped BigOperators Polynomial

set_option maxRecDepth 16384

namespace Saari.EqualMass

/-! ## 1. Exported 4-Variable Level-Set Polynomials (`gKNX1..gKPoly`) -/

noncomputable def gKNX1 : MvPolynomial (Fin 4) ℂ :=
  (MvPolynomial.X 0 ^ 2 + 1) * (MvPolynomial.X 1 ^ 2 + 1)

noncomputable def gKNX3 : MvPolynomial (Fin 4) ℂ :=
  (MvPolynomial.X 0 ^ 2 - 1) * (MvPolynomial.X 1 ^ 2 - 1)

noncomputable def gKNX2 : MvPolynomial (Fin 4) ℂ :=
  (MvPolynomial.X 2 ^ 2 + 1) * (MvPolynomial.X 3 ^ 2 + 1)

noncomputable def gKNX4 : MvPolynomial (Fin 4) ℂ :=
  (MvPolynomial.X 2 ^ 2 - 1) * (MvPolynomial.X 3 ^ 2 - 1)

noncomputable def gKDtrue : MvPolynomial (Fin 4) ℂ :=
  16 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 *
    MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2

noncomputable def gKNS5 : MvPolynomial (Fin 4) ℂ :=
  (MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 ^ 2) *
    (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 - 1) *
    (MvPolynomial.X 3 ^ 2 - MvPolynomial.X 1 ^ 2) *
    (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 ^ 2 - 1)

noncomputable def gKNI5 : MvPolynomial (Fin 4) ℂ :=
  gKDtrue +
    MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 * (gKNX1 ^ 2 + gKNX3 ^ 2) +
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * (gKNX2 ^ 2 + gKNX4 ^ 2) +
    gKNS5

noncomputable def gKP4 : MvPolynomial (Fin 4) ℂ :=
  gKNX1 * gKNX3 * gKNX2 * gKNX4

noncomputable def gKNSig4 : MvPolynomial (Fin 4) ℂ :=
  gKP4 +
    4 * MvPolynomial.X 0 * MvPolynomial.X 1 * (gKNX1 + gKNX3) * gKNX2 * gKNX4 +
    4 * MvPolynomial.X 2 * MvPolynomial.X 3 * (gKNX2 + gKNX4) * gKNX1 * gKNX3

noncomputable def gKAK (K : ℂ) : MvPolynomial (Fin 4) ℂ :=
  gKP4 ^ 2 * gKDtrue * (MvPolynomial.C K * gKNS5 - gKNI5) -
    gKNI5 * gKNSig4 ^ 2 * gKNS5

noncomputable def gKPoly (K : ℂ) : MvPolynomial (Fin 4) ℂ :=
  gKAK K ^ 2 - 4 * gKP4 ^ 2 * gKDtrue * gKNI5 ^ 2 * gKNSig4 ^ 2 * gKNS5

/-! ## 2. Slice `B_1` / `B_2` Polynomial `q64Poly K`, Primitivity, and `(32, 32, 32, 32)` Lift -/

noncomputable def bivI : BivPoly := Polynomial.C (Polynomial.C Complex.I)

private lemma bivI_sq : bivI ^ 2 = -1 := by
  unfold bivI
  rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]

noncomputable def q64NS5 : BivPoly :=
  (bivB ^ 4 - bivA ^ 4) * (bivA ^ 4 * bivB ^ 4 - 1)

noncomputable def q64NI5 : BivPoly :=
  3 * bivA ^ 4 * (bivB ^ 4 - 1) ^ 2 - 3 * (bivA ^ 4 + 1) ^ 2 * bivB ^ 4 -
    20 * bivA ^ 4 * bivB ^ 4

noncomputable def q64NSig4 : BivPoly :=
  ((bivA ^ 4 - 1) ^ 2 + 8 * bivA ^ 2 * (bivA ^ 4 + 1)) * (bivB ^ 4 - 1) -
    8 * bivI * (bivA ^ 4 - 1) ^ 2 * bivB ^ 2

noncomputable def q64AK (K : ℂ) : BivPoly :=
  -16 * bivA ^ 4 * bivB ^ 4 * (bivA ^ 4 - 1) ^ 4 * (bivB ^ 4 - 1) ^ 2 *
    (Polynomial.C (Polynomial.C K) * q64NS5 - q64NI5) -
    q64NI5 * q64NSig4 ^ 2 * q64NS5

noncomputable def q64BP : BivPoly :=
  8 * bivA ^ 2 * bivB ^ 2 * (bivA ^ 4 - 1) ^ 2 * (bivB ^ 4 - 1) * q64NI5 * q64NSig4

noncomputable def q64Poly (K : ℂ) : BivPoly :=
  q64AK K ^ 2 + q64BP ^ 2 * q64NS5

noncomputable def sliceB1Map : Fin 4 → BivPoly
  | 0 => bivA
  | 1 => bivA
  | 2 => bivB
  | 3 => bivI * bivB

noncomputable def sliceB2Map : Fin 4 → BivPoly
  | 0 => bivB
  | 1 => bivI * bivB
  | 2 => bivA
  | 3 => bivA

noncomputable def sliceB1Hom : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] BivPoly :=
  MvPolynomial.aeval sliceB1Map

noncomputable def sliceB2Hom : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] BivPoly :=
  MvPolynomial.aeval sliceB2Map

private lemma sliceB1Hom_gKPoly (K : ℂ) :
    sliceB1Hom (gKPoly K) = (bivB ^ 4 - 1) ^ 4 * q64Poly K := by
  have hi2 := bivI_sq
  have hib2 : (bivI * bivB) ^ 2 = -bivB ^ 2 := by linear_combination bivB ^ 2 * hi2
  have hnx1 : sliceB1Hom gKNX1 = (bivA ^ 2 + 1) ^ 2 := by
    unfold sliceB1Hom gKNX1; simp [sliceB1Map]; ring
  have hnx3 : sliceB1Hom gKNX3 = (bivA ^ 2 - 1) ^ 2 := by
    unfold sliceB1Hom gKNX3; simp [sliceB1Map]; ring
  have hnx2 : sliceB1Hom gKNX2 = -(bivB ^ 4 - 1) := by
    unfold sliceB1Hom gKNX2; simp [sliceB1Map]; rw [hib2]; ring
  have hnx4 : sliceB1Hom gKNX4 = -(bivB ^ 4 - 1) := by
    unfold sliceB1Hom gKNX4; simp [sliceB1Map]; rw [hib2]; ring
  have hdt : sliceB1Hom gKDtrue = -16 * bivA ^ 4 * bivB ^ 4 := by
    unfold sliceB1Hom gKDtrue; simp [sliceB1Map]; rw [hib2]; ring
  have hns5 : sliceB1Hom gKNS5 = q64NS5 := by
    unfold sliceB1Hom gKNS5 q64NS5; simp [sliceB1Map]; rw [hib2]; ring
  have hni5 : sliceB1Hom gKNI5 = q64NI5 := by
    unfold gKNI5
    simp only [map_add, map_mul, map_pow, hdt, hnx1, hnx3, hnx2, hnx4, hns5]
    have hx23 : sliceB1Hom (MvPolynomial.X 2) ^ 2 * sliceB1Hom (MvPolynomial.X 3) ^ 2 = -bivB ^ 4 := by
      unfold sliceB1Hom; simp [sliceB1Map]; rw [hib2]; ring
    have hx01 : sliceB1Hom (MvPolynomial.X 0) ^ 2 * sliceB1Hom (MvPolynomial.X 1) ^ 2 = bivA ^ 4 := by
      unfold sliceB1Hom; simp [sliceB1Map]; ring
    rw [hx23, hx01]; unfold q64NI5 q64NS5; ring
  have hp4 : sliceB1Hom gKP4 = (bivA ^ 4 - 1) ^ 2 * (bivB ^ 4 - 1) ^ 2 := by
    unfold gKP4; simp only [map_mul, hnx1, hnx3, hnx2, hnx4]; ring
  have hnsig4 : sliceB1Hom gKNSig4 = (bivB ^ 4 - 1) * q64NSig4 := by
    unfold gKNSig4
    simp only [map_add, map_mul, map_ofNat, hp4, hnx1, hnx3, hnx2, hnx4]
    have hx0 : sliceB1Hom (MvPolynomial.X 0) = bivA := by simp [sliceB1Hom, sliceB1Map]
    have hx1 : sliceB1Hom (MvPolynomial.X 1) = bivA := by simp [sliceB1Hom, sliceB1Map]
    have hx2 : sliceB1Hom (MvPolynomial.X 2) = bivB := by simp [sliceB1Hom, sliceB1Map]
    have hx3 : sliceB1Hom (MvPolynomial.X 3) = bivI * bivB := by simp [sliceB1Hom, sliceB1Map]
    rw [hx0, hx1, hx2, hx3]; unfold q64NSig4; ring
  have hak : sliceB1Hom (gKAK K) = (bivB ^ 4 - 1) ^ 2 * q64AK K := by
    unfold gKAK
    have hcK : sliceB1Hom (MvPolynomial.C K) = Polynomial.C (Polynomial.C K) := by
      simp [sliceB1Hom, Polynomial.algebraMap_apply]
    simp only [map_sub, map_mul, map_pow, hcK, hp4, hdt, hns5, hni5, hnsig4]
    unfold q64AK; ring
  unfold gKPoly
  simp only [map_sub, map_mul, map_pow, map_ofNat, hak, hp4, hdt, hni5, hnsig4, hns5]
  unfold q64Poly q64BP; ring

private lemma sliceB2Hom_gKPoly (K : ℂ) :
    sliceB2Hom (gKPoly K) = (bivB ^ 4 - 1) ^ 4 * q64Poly K := by
  have hi2 := bivI_sq
  have hib2 : (bivI * bivB) ^ 2 = -bivB ^ 2 := by linear_combination bivB ^ 2 * hi2
  have hnx1 : sliceB2Hom gKNX1 = -(bivB ^ 4 - 1) := by
    unfold sliceB2Hom gKNX1; simp [sliceB2Map]; rw [hib2]; ring
  have hnx3 : sliceB2Hom gKNX3 = -(bivB ^ 4 - 1) := by
    unfold sliceB2Hom gKNX3; simp [sliceB2Map]; rw [hib2]; ring
  have hnx2 : sliceB2Hom gKNX2 = (bivA ^ 2 + 1) ^ 2 := by
    unfold sliceB2Hom gKNX2; simp [sliceB2Map]; ring
  have hnx4 : sliceB2Hom gKNX4 = (bivA ^ 2 - 1) ^ 2 := by
    unfold sliceB2Hom gKNX4; simp [sliceB2Map]; ring
  have hdt : sliceB2Hom gKDtrue = -16 * bivA ^ 4 * bivB ^ 4 := by
    unfold sliceB2Hom gKDtrue; simp [sliceB2Map]; rw [hib2]; ring
  have hns5 : sliceB2Hom gKNS5 = q64NS5 := by
    unfold sliceB2Hom gKNS5 q64NS5; simp [sliceB2Map]; rw [hib2]; ring
  have hni5 : sliceB2Hom gKNI5 = q64NI5 := by
    unfold gKNI5
    simp only [map_add, map_mul, map_pow, hdt, hnx1, hnx3, hnx2, hnx4, hns5]
    have hx23 : sliceB2Hom (MvPolynomial.X 2) ^ 2 * sliceB2Hom (MvPolynomial.X 3) ^ 2 = bivA ^ 4 := by
      unfold sliceB2Hom; simp [sliceB2Map]; ring
    have hx01 : sliceB2Hom (MvPolynomial.X 0) ^ 2 * sliceB2Hom (MvPolynomial.X 1) ^ 2 = -bivB ^ 4 := by
      unfold sliceB2Hom; simp [sliceB2Map]; rw [hib2]; ring
    rw [hx23, hx01]; unfold q64NI5 q64NS5; ring
  have hp4 : sliceB2Hom gKP4 = (bivA ^ 4 - 1) ^ 2 * (bivB ^ 4 - 1) ^ 2 := by
    unfold gKP4; simp only [map_mul, hnx1, hnx3, hnx2, hnx4]; ring
  have hnsig4 : sliceB2Hom gKNSig4 = (bivB ^ 4 - 1) * q64NSig4 := by
    unfold gKNSig4
    simp only [map_add, map_mul, map_ofNat, hp4, hnx1, hnx3, hnx2, hnx4]
    have hx0 : sliceB2Hom (MvPolynomial.X 0) = bivB := by simp [sliceB2Hom, sliceB2Map]
    have hx1 : sliceB2Hom (MvPolynomial.X 1) = bivI * bivB := by simp [sliceB2Hom, sliceB2Map]
    have hx2 : sliceB2Hom (MvPolynomial.X 2) = bivA := by simp [sliceB2Hom, sliceB2Map]
    have hx3 : sliceB2Hom (MvPolynomial.X 3) = bivA := by simp [sliceB2Hom, sliceB2Map]
    rw [hx0, hx1, hx2, hx3]; unfold q64NSig4; ring
  have hak : sliceB2Hom (gKAK K) = (bivB ^ 4 - 1) ^ 2 * q64AK K := by
    unfold gKAK
    have hcK : sliceB2Hom (MvPolynomial.C K) = Polynomial.C (Polynomial.C K) := by
      simp [sliceB2Hom, Polynomial.algebraMap_apply]
    simp only [map_sub, map_mul, map_pow, hcK, hp4, hdt, hns5, hni5, hnsig4]
    unfold q64AK; ring
  unfold gKPoly
  simp only [map_sub, map_mul, map_pow, map_ofNat, hak, hp4, hdt, hni5, hnsig4, hns5]
  unfold q64Poly q64BP; ring

private lemma biv_top_mul {R : Type*} [CommRing R] {p q : Polynomial R} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).natDegree ≤ m + n ∧ (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq), ?_⟩
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : m < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
    · have h2 : n < x.2 := by
        rcases x with ⟨x1, x2⟩; dsimp only at hx h1 ⊢
        have : x1 ≠ m ∨ x2 ≠ n := by
          by_contra hnb
          exact hne (Prod.ext
            (not_ne_iff.mp fun h1' => hnb (Or.inl h1'))
            (not_ne_iff.mp fun h2' => hnb (Or.inr h2')))
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h2), mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr rfl : (m, n) ∈ Finset.antidiagonal (m + n)) h

private lemma natDeg_C_le {R : Type*} [Semiring R] (c : R) (n : ℕ) :
    (Polynomial.C c).natDegree ≤ n := by
  rw [Polynomial.natDegree_C]; exact Nat.zero_le n

private lemma natDeg_one_le {R : Type*} [Semiring R] (n : ℕ) :
    (1 : Polynomial R).natDegree ≤ n :=
  Polynomial.natDegree_one.le.trans (Nat.zero_le n)

private lemma poly_as_sum_support {R : Type*} [Semiring R] (G : Polynomial R) :
    G = ∑ k ∈ G.support, Polynomial.C (G.coeff k) * Polynomial.X ^ k := by
  apply Polynomial.ext; intro n
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n ∈ G.support
  · rw [Finset.sum_eq_single n (fun k _ hkn => by simp [hkn.symm]) (fun h => absurd hn h)]
    simp
  · rw [Polynomial.notMem_support_iff.mp hn]
    refine (Finset.sum_eq_zero fun k hk => ?_).symm
    have hnk : n ≠ k := fun h => hn (h ▸ hk)
    simp [hnk]

private lemma q64Poly_degB_and_lc (K : ℂ) :
    (q64Poly K).natDegree = 48 ∧
      (q64Poly K).coeff 48 =
        9 * Polynomial.X ^ 16 *
          (Polynomial.X ^ 8 + 8 * Polynomial.X ^ 6 - 2 * Polynomial.X ^ 4 +
            8 * Polynomial.X ^ 2 + 1) ^ 4 := by
  let X1 : Polynomial ℂ := Polynomial.X
  have hns5_f : q64NS5 =
      Polynomial.C (X1 ^ 4) * Polynomial.X ^ 8 -
        Polynomial.C (X1 ^ 8 + 1) * Polynomial.X ^ 4 + Polynomial.C (X1 ^ 4) := by
    unfold q64NS5 bivA bivB; simp only [X1, map_add, map_pow, map_one]; ring
  have hns5 : q64NS5.natDegree ≤ 8 ∧ q64NS5.coeff 8 = X1 ^ 4 := by
    rw [hns5_f]
    refine ⟨?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (natDeg_C_le _ _))
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 8)
      · exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 4)).trans (by decide)
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte]; norm_num
  have hni5_f : q64NI5 =
      Polynomial.C (3 * X1 ^ 4) * Polynomial.X ^ 8 -
        Polynomial.C (3 * (X1 ^ 4 + 1) ^ 2 + 26 * X1 ^ 4) * Polynomial.X ^ 4 +
        Polynomial.C (3 * X1 ^ 4) := by
    unfold q64NI5 bivA bivB; simp only [X1, map_add, map_mul, map_pow, map_one, map_ofNat]; ring
  have hni5 : q64NI5.natDegree ≤ 8 ∧ q64NI5.coeff 8 = 3 * X1 ^ 4 := by
    rw [hni5_f]
    refine ⟨?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (natDeg_C_le _ _))
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 8)
      · exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 4)).trans (by decide)
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte]; norm_num
  let S1 : Polynomial ℂ := (X1 ^ 4 - 1) ^ 2 + 8 * X1 ^ 2 * (X1 ^ 4 + 1)
  have hnsig_f : q64NSig4 =
      Polynomial.C S1 * Polynomial.X ^ 4 -
        Polynomial.C (8 * Polynomial.C Complex.I * (X1 ^ 4 - 1) ^ 2) * Polynomial.X ^ 2 -
        Polynomial.C S1 := by
    unfold q64NSig4 bivA bivB bivI
    simp only [S1, X1, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
  have hnsig : q64NSig4.natDegree ≤ 4 ∧ q64NSig4.coeff 4 = S1 := by
    rw [hnsig_f]
    refine ⟨?_, ?_⟩
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (natDeg_C_le _ _))
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 4)
      · exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)).trans (by decide)
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte]; norm_num
  have hnsig2 := biv_top_mul hnsig.1 hnsig.1
  have h_ni_sig2 := biv_top_mul hni5.1 hnsig2.1
  have h_term2 := biv_top_mul h_ni_sig2.1 hns5.1
  have hb4m1 : (bivB ^ 4 - 1 : BivPoly).natDegree ≤ 4 := by
    unfold bivB
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow_le 4) (natDeg_one_le 4))
  have hb4m1_2 := (biv_top_mul hb4m1 hb4m1).1
  have hdiff_8 : (Polynomial.C (Polynomial.C K) * q64NS5 - q64NI5).natDegree ≤ 8 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hns5.1) hni5.1)
  have h_term1_le : (-16 * bivA ^ 4 * bivB ^ 4 * (bivA ^ 4 - 1) ^ 4 * (bivB ^ 4 - 1) ^ 2 *
      (Polynomial.C (Polynomial.C K) * q64NS5 - q64NI5)).natDegree ≤ 20 := by
    have hpre : (-16 * bivA ^ 4 * bivB ^ 4 * (bivA ^ 4 - 1) ^ 4 : BivPoly).natDegree ≤ 4 := by
      have heq : (-16 * bivA ^ 4 * bivB ^ 4 * (bivA ^ 4 - 1) ^ 4 : BivPoly) =
          Polynomial.C (-16 * X1 ^ 4 * (X1 ^ 4 - 1) ^ 4) * Polynomial.X ^ 4 := by
        unfold bivA bivB; simp only [X1, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring
      rw [heq]; exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 4)
    have h1 := (biv_top_mul (biv_top_mul hpre hb4m1_2).1 hdiff_8).1
    have h2 : (4 + (4 + 4) + 8) = 20 := rfl
    rwa [sq (bivB ^ 4 - 1), ← h2]
  have hak : (q64AK K).natDegree ≤ 24 ∧ (q64AK K).coeff 24 = -3 * X1 ^ 8 * S1 ^ 2 := by
    unfold q64AK
    refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (h_term1_le.trans (by decide)) (by rw [sq q64NSig4]; exact h_term2.1)), ?_⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (h_term1_le.trans_lt (by decide)),
        zero_sub]
    change -(q64NI5 * q64NSig4 ^ 2 * q64NS5).coeff (8 + (4 + 4) + 8) = _
    rw [sq q64NSig4, h_term2.2, h_ni_sig2.2, hnsig2.2, hni5.2, hnsig.2, hns5.2]; ring
  have hak2 := biv_top_mul hak.1 hak.1
  have hbp_le : q64BP.natDegree ≤ 18 := by
    unfold q64BP
    have hpre : (8 * bivA ^ 2 * bivB ^ 2 * (bivA ^ 4 - 1) ^ 2 : BivPoly).natDegree ≤ 2 := by
      have heq : (8 * bivA ^ 2 * bivB ^ 2 * (bivA ^ 4 - 1) ^ 2 : BivPoly) =
          Polynomial.C (8 * X1 ^ 2 * (X1 ^ 4 - 1) ^ 2) * Polynomial.X ^ 2 := by
        unfold bivA bivB; simp only [X1, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
      rw [heq]; exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    exact (biv_top_mul (biv_top_mul (biv_top_mul hpre hb4m1).1 hni5.1).1 hnsig.1).1
  have hbp2_ns5_le : (q64BP ^ 2 * q64NS5).natDegree ≤ 44 := by
    rw [sq]; exact (biv_top_mul (biv_top_mul hbp_le hbp_le).1 hns5.1).1
  have hpoly_le : (q64Poly K).natDegree ≤ 48 := by
    unfold q64Poly; rw [sq (q64AK K)]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hak2.1 (hbp2_ns5_le.trans (by decide)))
  have hlc_eq : (q64Poly K).coeff 48 =
      9 * X1 ^ 16 * (X1 ^ 8 + 8 * X1 ^ 6 - 2 * X1 ^ 4 + 8 * X1 ^ 2 + 1) ^ 4 := by
    unfold q64Poly
    rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt (hbp2_ns5_le.trans_lt (by decide)),
        add_zero, sq (q64AK K)]
    change (q64AK K * q64AK K).coeff (24 + 24) = _
    rw [hak2.2, hak.2]; dsimp only [S1]; ring
  have hlc_ne : (q64Poly K).coeff 48 ≠ 0 := by
    rw [hlc_eq]
    intro h0
    have hc16 := congrArg (fun p : Polynomial ℂ => p.coeff 16) h0
    have hmul : (9 : Polynomial ℂ) * X1 ^ 16 *
        (X1 ^ 8 + 8 * X1 ^ 6 - 2 * X1 ^ 4 + 8 * X1 ^ 2 + 1) ^ 4 =
        ((9 : Polynomial ℂ) * (X1 ^ 8 + 8 * X1 ^ 6 - 2 * X1 ^ 4 + 8 * X1 ^ 2 + 1) ^ 4) * X1 ^ 16 := by ring
    rw [hmul, Polynomial.coeff_mul_X_pow, Polynomial.coeff_zero] at hc16
    have hev0 : ((9 : Polynomial ℂ) * (X1 ^ 8 + 8 * X1 ^ 6 - 2 * X1 ^ 4 + 8 * X1 ^ 2 + 1) ^ 4).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hc16
    simp [X1] at hev0
  exact ⟨le_antisymm hpoly_le (Polynomial.le_natDegree_of_ne_zero hlc_ne), hlc_eq⟩

private lemma swapBivHom_bivA : swapBivHom bivA = bivB := by
  apply Polynomial.ext; intro jb; apply Polynomial.ext; intro ia
  rw [coeff_swapBivHom]; unfold bivA bivB
  simp only [Polynomial.coeff_C, Polynomial.coeff_X]
  split_ifs <;> simp_all [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_zero]

private lemma swapBivHom_bivB : swapBivHom bivB = bivA := by
  rw [← swapBivHom_bivA, swapBivHom_involutive]

private lemma swapBivHom_C_C (c : ℂ) :
    swapBivHom (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) := by
  apply Polynomial.ext; intro jb; apply Polynomial.ext; intro ia
  rw [coeff_swapBivHom]; simp only [Polynomial.coeff_C]
  split_ifs <;> simp_all [Polynomial.coeff_C, Polynomial.coeff_zero]

private lemma swap_q64Poly_natDegree (K : ℂ) :
    (swapBivHom (q64Poly K)).natDegree = 64 := by
  let X2 : Polynomial ℂ := Polynomial.X
  have hns5_f : swapBivHom q64NS5 =
      Polynomial.C (-X2 ^ 4) * Polynomial.X ^ 8 +
        Polynomial.C (X2 ^ 8 + 1) * Polynomial.X ^ 4 - Polynomial.C (X2 ^ 4) := by
    unfold q64NS5
    simp only [map_mul, map_sub, map_pow, map_one, swapBivHom_bivA, swapBivHom_bivB]
    unfold bivA bivB; simp only [X2, map_add, map_neg, map_pow, map_one]; ring
  have hns5 : (swapBivHom q64NS5).natDegree ≤ 8 ∧ (swapBivHom q64NS5).coeff 8 = -X2 ^ 4 := by
    rw [hns5_f]
    refine ⟨?_, ?_⟩
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (natDeg_C_le _ _))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 8)
      · exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 4)).trans (by decide)
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte]; norm_num
  have hni5_f : swapBivHom q64NI5 =
      Polynomial.C (-3 * X2 ^ 4) * Polynomial.X ^ 8 +
        Polynomial.C (3 * (X2 ^ 4 - 1) ^ 2 - 26 * X2 ^ 4) * Polynomial.X ^ 4 -
        Polynomial.C (3 * X2 ^ 4) := by
    unfold q64NI5
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, swapBivHom_bivA, swapBivHom_bivB]
    unfold bivA bivB; simp only [X2, map_neg, map_ofNat]; ring
  have hni5 : (swapBivHom q64NI5).natDegree ≤ 8 ∧ (swapBivHom q64NI5).coeff 8 = -3 * X2 ^ 4 := by
    rw [hni5_f]
    refine ⟨?_, ?_⟩
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (natDeg_C_le _ _))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 8)
      · exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 4)).trans (by decide)
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte]; norm_num
  let S2 : Polynomial ℂ := X2 ^ 4 - 1 - 8 * Polynomial.C Complex.I * X2 ^ 2
  have hnsig_f : swapBivHom q64NSig4 =
      Polynomial.C S2 * Polynomial.X ^ 8 +
        Polynomial.C (8 * (X2 ^ 4 - 1)) * Polynomial.X ^ 6 +
        Polynomial.C (-2 * S2) * Polynomial.X ^ 4 +
        Polynomial.C (8 * (X2 ^ 4 - 1)) * Polynomial.X ^ 2 +
        Polynomial.C S2 := by
    unfold q64NSig4 bivI
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
      swapBivHom_bivA, swapBivHom_bivB, swapBivHom_C_C]
    unfold bivA bivB
    simp only [S2, X2, Polynomial.C_sub, Polynomial.C_mul,
      Polynomial.C_neg, Polynomial.C_pow, map_one, map_ofNat]
    ring
  have hnsig : (swapBivHom q64NSig4).natDegree ≤ 8 ∧ (swapBivHom q64NSig4).coeff 8 = S2 := by
    rw [hnsig_f]
    refine ⟨?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (natDeg_C_le _ _))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
        (((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)).trans (by decide)))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
        (((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 4)).trans (by decide)))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 8))
        (((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 6)).trans (by decide)))
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, ↓reduceIte]; norm_num
  have hnsig2 := biv_top_mul hnsig.1 hnsig.1
  have h_ni_sig2 := biv_top_mul hni5.1 hnsig2.1
  have h_term2 := biv_top_mul h_ni_sig2.1 hns5.1
  have ha4m1 : (Polynomial.X ^ 4 - 1 : BivPoly).natDegree ≤ 4 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow_le 4) (natDeg_one_le 4))
  have ha4m1_2 := (biv_top_mul ha4m1 ha4m1).1
  have ha4m1_4 := (biv_top_mul ha4m1_2 ha4m1_2).1
  have hdiff_8 : (swapBivHom (Polynomial.C (Polynomial.C K) * q64NS5 - q64NI5)).natDegree ≤ 8 := by
    rw [map_sub, map_mul, swapBivHom_C_C]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hns5.1) hni5.1)
  have h_term1_le :
      (swapBivHom (-16 * bivA ^ 4 * bivB ^ 4 * (bivA ^ 4 - 1) ^ 4 * (bivB ^ 4 - 1) ^ 2 *
        (Polynomial.C (Polynomial.C K) * q64NS5 - q64NI5))).natDegree ≤ 28 := by
    have hpre : (swapBivHom (-16 * bivA ^ 4 * bivB ^ 4 * (bivB ^ 4 - 1) ^ 2)).natDegree ≤ 4 := by
      have heq : swapBivHom (-16 * bivA ^ 4 * bivB ^ 4 * (bivB ^ 4 - 1) ^ 2) =
          Polynomial.C (-16 * X2 ^ 4 * (X2 ^ 4 - 1) ^ 2) * Polynomial.X ^ 4 := by
        simp only [map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat,
          swapBivHom_bivA, swapBivHom_bivB]
        unfold bivA bivB; dsimp only [X2]; ring
      rw [heq]; exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 4)
    have hcomm : -16 * bivA ^ 4 * bivB ^ 4 * (bivA ^ 4 - 1) ^ 4 * (bivB ^ 4 - 1) ^ 2 =
        (-16 * bivA ^ 4 * bivB ^ 4 * (bivB ^ 4 - 1) ^ 2) * (bivA ^ 4 - 1) ^ 4 := by ring
    rw [hcomm, map_mul, map_mul]
    have hpow4 : swapBivHom ((bivA ^ 4 - 1) ^ 4) = (Polynomial.X ^ 4 - 1 : BivPoly) ^ 4 := by
      simp [swapBivHom_bivA, bivB]
    rw [hpow4]
    have hp4_le : ((Polynomial.X ^ 4 - 1 : BivPoly) ^ 4).natDegree ≤ 16 := by
      have hsq : (Polynomial.X ^ 4 - 1 : BivPoly) ^ 4 =
          ((Polynomial.X ^ 4 - 1) * (Polynomial.X ^ 4 - 1)) *
          ((Polynomial.X ^ 4 - 1) * (Polynomial.X ^ 4 - 1)) := by ring
      rw [hsq]; exact ha4m1_4
    exact (biv_top_mul (biv_top_mul hpre hp4_le).1 hdiff_8).1
  have hak : (swapBivHom (q64AK K)).natDegree ≤ 32 ∧
      (swapBivHom (q64AK K)).coeff 32 = -3 * X2 ^ 8 * S2 ^ 2 := by
    unfold q64AK
    have h2_eq : swapBivHom (q64NI5 * q64NSig4 ^ 2 * q64NS5) =
        swapBivHom q64NI5 * (swapBivHom q64NSig4 * swapBivHom q64NSig4) * swapBivHom q64NS5 := by
      simp only [map_mul, sq]
    rw [map_sub, h2_eq]
    refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (h_term1_le.trans (by decide)) h_term2.1), ?_⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (h_term1_le.trans_lt (by decide)),
        zero_sub]
    change -(swapBivHom q64NI5 * (swapBivHom q64NSig4 * swapBivHom q64NSig4) * swapBivHom q64NS5).coeff (8 + (8 + 8) + 8) = _
    rw [h_term2.2, h_ni_sig2.2, hnsig2.2, hni5.2, hnsig.2, hns5.2]; ring
  have hak2 := biv_top_mul hak.1 hak.1
  have hbp_le : (swapBivHom q64BP).natDegree ≤ 26 := by
    unfold q64BP
    have hcomm : 8 * bivA ^ 2 * bivB ^ 2 * (bivA ^ 4 - 1) ^ 2 * (bivB ^ 4 - 1) =
        (8 * bivA ^ 2 * bivB ^ 2 * (bivB ^ 4 - 1)) * ((bivA ^ 4 - 1) * (bivA ^ 4 - 1)) := by ring
    rw [hcomm, map_mul, map_mul, map_mul]
    have hpre : (swapBivHom (8 * bivA ^ 2 * bivB ^ 2 * (bivB ^ 4 - 1))).natDegree ≤ 2 := by
      have heq : swapBivHom (8 * bivA ^ 2 * bivB ^ 2 * (bivB ^ 4 - 1)) =
          Polynomial.C (8 * X2 ^ 2 * (X2 ^ 4 - 1)) * Polynomial.X ^ 2 := by
        simp only [map_mul, map_sub, map_pow, map_one, map_ofNat, swapBivHom_bivA, swapBivHom_bivB]
        unfold bivA bivB; dsimp only [X2]; ring
      rw [heq]; exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    have hp2 : swapBivHom ((bivA ^ 4 - 1) * (bivA ^ 4 - 1)) =
        (Polynomial.X ^ 4 - 1 : BivPoly) * (Polynomial.X ^ 4 - 1) := by
      simp [swapBivHom_bivA, bivB]
    rw [hp2]
    exact (biv_top_mul (biv_top_mul (biv_top_mul hpre ha4m1_2).1 hni5.1).1 hnsig.1).1
  have hbp2_ns5_le : (swapBivHom (q64BP ^ 2 * q64NS5)).natDegree ≤ 60 := by
    rw [map_mul, map_pow, sq]
    exact (biv_top_mul (biv_top_mul hbp_le hbp_le).1 hns5.1).1
  have hpoly_le : (swapBivHom (q64Poly K)).natDegree ≤ 64 := by
    unfold q64Poly; rw [map_add, map_pow, sq]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hak2.1 (hbp2_ns5_le.trans (by decide)))
  have hlc_eq : (swapBivHom (q64Poly K)).coeff 64 = 9 * X2 ^ 16 * S2 ^ 4 := by
    unfold q64Poly; rw [map_add, Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hbp2_ns5_le.trans_lt (by decide)),
        add_zero, map_pow, sq (swapBivHom (q64AK K))]
    change (swapBivHom (q64AK K) * swapBivHom (q64AK K)).coeff (32 + 32) = _
    rw [hak2.2, hak.2]; ring
  have hlc_ne : (swapBivHom (q64Poly K)).coeff 64 ≠ 0 := by
    rw [hlc_eq]
    intro h0
    have hc16 := congrArg (fun p : Polynomial ℂ => p.coeff 16) h0
    have hmul : (9 : Polynomial ℂ) * X2 ^ 16 * S2 ^ 4 = ((9 : Polynomial ℂ) * S2 ^ 4) * X2 ^ 16 := by ring
    rw [hmul, Polynomial.coeff_mul_X_pow, Polynomial.coeff_zero] at hc16
    have hev0 : ((9 : Polynomial ℂ) * S2 ^ 4).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hc16
    simp [S2, X2] at hev0
  exact le_antisymm hpoly_le (Polynomial.le_natDegree_of_ne_zero hlc_ne)

/-! ### Bezout Primitivity of `q64Poly K` in `BivPoly` -/

private noncomputable def evalOneBiv : BivPoly →+* Polynomial ℂ :=
  Polynomial.evalRingHom 1

private lemma evalOneBiv_q64Poly (K : ℂ) :
    evalOneBiv (q64Poly K) =
      4096 * (Polynomial.X ^ 4 - 1) ^ 12 *
        (3 * Polynomial.X ^ 8 + 26 * Polynomial.X ^ 4 + 3) ^ 2 := by
  have hbA : evalOneBiv bivA = Polynomial.X := by simp [evalOneBiv, bivA]
  have hbB : evalOneBiv bivB = 1 := by simp [evalOneBiv, bivB]
  have hbI : evalOneBiv bivI = Polynomial.C Complex.I := by simp [evalOneBiv, bivI]
  have hns5 : evalOneBiv q64NS5 = -(Polynomial.X ^ 4 - 1) ^ 2 := by
    unfold q64NS5; simp only [map_mul, map_sub, map_pow, map_one, hbA, hbB]; ring
  have hni5 : evalOneBiv q64NI5 = -(3 * Polynomial.X ^ 8 + 26 * Polynomial.X ^ 4 + 3) := by
    unfold q64NI5; simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, hbA, hbB]; ring
  have hnsig : evalOneBiv q64NSig4 = -8 * Polynomial.C Complex.I * (Polynomial.X ^ 4 - 1) ^ 2 := by
    unfold q64NSig4; simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, hbA, hbB, hbI]; ring
  have hak : evalOneBiv (q64AK K) =
      64 * (Polynomial.X ^ 4 - 1) ^ 6 * (3 * Polynomial.X ^ 8 + 26 * Polynomial.X ^ 4 + 3) := by
    unfold q64AK
    have hcK : evalOneBiv (Polynomial.C (Polynomial.C K)) = Polynomial.C K := by simp [evalOneBiv]
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hcK, hbA, hbB, hns5, hni5, hnsig]
    have hi2 : (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    linear_combination
      64 * (Polynomial.X ^ 4 - 1) ^ 6 * (3 * Polynomial.X ^ 8 + 26 * Polynomial.X ^ 4 + 3) * (-hi2)
  have hbp : evalOneBiv q64BP = 0 := by
    unfold q64BP; simp [hbB]
  unfold q64Poly
  rw [map_add, map_pow, map_mul, map_pow, hak, hbp, zero_pow (by decide), zero_mul, add_zero]
  ring

private noncomputable def primUZPoly : Polynomial ℂ :=
  (-790208398044735309913718784 : Polynomial ℂ) +
    (6358695590236850191851417600 : Polynomial ℂ) * Polynomial.X +
    (3359456312778955740481212416 : Polynomial ℂ) * Polynomial.X ^ 2 +
    (-27268849604951098752917745664 : Polynomial ℂ) * Polynomial.X ^ 3 +
    (19964462440444144209391951872 : Polynomial ℂ) * Polynomial.X ^ 4 +
    (-157549160293736299639272198144 : Polynomial ℂ) * Polynomial.X ^ 5 +
    (-213961685955719444049479307264 : Polynomial ℂ) * Polynomial.X ^ 6 +
    (1703631953635618684964958867456 : Polynomial ℂ) * Polynomial.X ^ 7 +
    (866291142005940349501995433984 : Polynomial ℂ) * Polynomial.X ^ 8 +
    (-6908530180890676729663469146112 : Polynomial ℂ) * Polynomial.X ^ 9 +
    (-2107222760419587437494741315584 : Polynomial ℂ) * Polynomial.X ^ 10 +
    (16814123654542508916397513445376 : Polynomial ℂ) * Polynomial.X ^ 11 +
    (3452678351825257387327770943488 : Polynomial ℂ) * Polynomial.X ^ 12 +
    (-27556499196632999146305700564992 : Polynomial ℂ) * Polynomial.X ^ 13 +
    (-3973729112015346617933092982784 : Polynomial ℂ) * Polynomial.X ^ 14 +
    (31718506224590541476320148410368 : Polynomial ℂ) * Polynomial.X ^ 15 +
    (3238079742681432091763749060608 : Polynomial ℂ) * Polynomial.X ^ 16 +
    (-25847621259375694096342688772096 : Polynomial ℂ) * Polynomial.X ^ 17 +
    (-1828710435327149626384774041600 : Polynomial ℂ) * Polynomial.X ^ 18 +
    (14597600673628264887994628370432 : Polynomial ℂ) * Polynomial.X ^ 19 +
    (668335813450099775766186385408 : Polynomial ℂ) * Polynomial.X ^ 20 +
    (-5334888766937401007779670061056 : Polynomial ℂ) * Polynomial.X ^ 21 +
    (-127281151066034911690196987904 : Polynomial ℂ) * Polynomial.X ^ 22 +
    (1015964627126520903445413605376 : Polynomial ℂ) * Polynomial.X ^ 23 +
    (-1836611996135045939421954048 : Polynomial ℂ) * Polynomial.X ^ 24 +
    (14669814300693057400411754496 : Polynomial ℂ) * Polynomial.X ^ 25 +
    (5331022572037382481097158656 : Polynomial ℂ) * Polynomial.X ^ 26 +
    (-42553068999534070922400059392 : Polynomial ℂ) * Polynomial.X ^ 27 +
    (-426525984531027339009024000 : Polynomial ℂ) * Polynomial.X ^ 28 +
    (3404313290105415098565218304 : Polynomial ℂ) * Polynomial.X ^ 29 +
    (-81499960049387397052870656 : Polynomial ℂ) * Polynomial.X ^ 30 +
    (650526030502257592627458048 : Polynomial ℂ) * Polynomial.X ^ 31

private noncomputable def primVZPoly : Polynomial ℂ :=
  (2646269652047839100928 : Polynomial ℂ) +
    (-14113438144255141871616 : Polynomial ℂ) * Polynomial.X ^ 2 +
    (246985167524464982753280 : Polynomial ℂ) * Polynomial.X ^ 4 +
    (-2275399860812690095079424 : Polynomial ℂ) * Polynomial.X ^ 6 +
    (24442030263717116205030576 : Polynomial ℂ) * Polynomial.X ^ 8 +
    (4621087194139326104830953 : Polynomial ℂ) * Polynomial.X ^ 9 +
    (-216555067231075366100961669 : Polynomial ℂ) * Polynomial.X ^ 10 +
    (-263705817613023075479389677 : Polynomial ℂ) * Polynomial.X ^ 11 +
    (-163384400261518234113309714 : Polynomial ℂ) * Polynomial.X ^ 12 +
    (-2215766272883793371677260783 : Polynomial ℂ) * Polynomial.X ^ 13 +
    (1094824914816329843818906197 : Polynomial ℂ) * Polynomial.X ^ 14 +
    (-3998680446654964751138909325 : Polynomial ℂ) * Polynomial.X ^ 15 +
    (1020824697228458341351700916 : Polynomial ℂ) * Polynomial.X ^ 16 +
    (-2436685011903377472362456013 : Polynomial ℂ) * Polynomial.X ^ 17 +
    (-274989837101183528863510539 : Polynomial ℂ) * Polynomial.X ^ 18 +
    (-489516735599363344233253167 : Polynomial ℂ) * Polynomial.X ^ 19 +
    (-291863334266702400646086066 : Polynomial ℂ) * Polynomial.X ^ 20 +
    (-59063630340501749526395949 : Polynomial ℂ) * Polynomial.X ^ 21 +
    (-5062337162114954972418405 : Polynomial ℂ) * Polynomial.X ^ 22 +
    (-158819831665590232575063 : Polynomial ℂ) * Polynomial.X ^ 23

set_option maxHeartbeats 1600000 in
private lemma q64Poly_bezout_z :
    primUZPoly * (9 * Polynomial.X ^ 8 *
        (Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 +
          8 * Polynomial.X + 1) ^ 4) +
      primVZPoly * (4096 * (Polynomial.X ^ 2 - 1) ^ 12 *
        (3 * Polynomial.X ^ 4 + 26 * Polynomial.X ^ 2 + 3) ^ 2) =
      (97552084453091540616609792 : Polynomial ℂ) := by
  unfold primUZPoly primVZPoly
  ring

private lemma q64Poly_isPrimitive (K : ℂ) : (q64Poly K).IsPrimitive := by
  refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun c hc => ?_
  rcases hc with ⟨Q, hQ⟩
  have hdvd_lc : c ∣ (q64Poly K).coeff 48 :=
    ⟨Q.coeff 48, by rw [hQ, Polynomial.coeff_C_mul]⟩
  have hdvd_one : c ∣ evalOneBiv (q64Poly K) := by
    refine ⟨evalOneBiv Q, ?_⟩
    have hc1 : evalOneBiv (Polynomial.C c) = c := by simp [evalOneBiv]
    rw [hQ, map_mul, hc1]
  let sqSub : Polynomial ℂ →+* Polynomial ℂ :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)
  have hsq_lc : sqSub (9 * Polynomial.X ^ 8 *
      (Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 +
        8 * Polynomial.X + 1) ^ 4) = (q64Poly K).coeff 48 := by
    rw [(q64Poly_degB_and_lc K).2]
    dsimp only [sqSub]
    simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    ring
  have hsq_one : sqSub (4096 * (Polynomial.X ^ 2 - 1) ^ 12 *
      (3 * Polynomial.X ^ 4 + 26 * Polynomial.X ^ 2 + 3) ^ 2) = evalOneBiv (q64Poly K) := by
    rw [evalOneBiv_q64Poly K]
    dsimp only [sqSub]
    simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    ring
  have hsq_den : sqSub (97552084453091540616609792 : Polynomial ℂ) = Polynomial.C (97552084453091540616609792 : ℂ) := by
    rw [map_ofNat, ← map_ofNat Polynomial.C 97552084453091540616609792]
  have hbez : sqSub primUZPoly * (q64Poly K).coeff 48 +
      sqSub primVZPoly * evalOneBiv (q64Poly K) = Polynomial.C (97552084453091540616609792 : ℂ) := by
    rw [← hsq_lc, ← hsq_one, ← hsq_den, ← map_mul, ← map_mul, ← map_add, q64Poly_bezout_z]
  have hdvd_den : c ∣ Polynomial.C (97552084453091540616609792 : ℂ) := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right hdvd_lc _) (dvd_mul_of_dvd_right hdvd_one _)
  have hunit_den : IsUnit (Polynomial.C (97552084453091540616609792 : ℂ)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  exact isUnit_of_dvd_unit hdvd_den hunit_den

/-! ### Multidegree `(32, 32, 32, 32)` Lift from `Irreducible (q64Poly K)` to `Irreducible (gKPoly K)` -/

private noncomputable def toUni4 (i : Fin 4) :
    MvPolynomial (Fin 4) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin 4) ℂ) :=
  MvPolynomial.aeval fun j : Fin 4 =>
    if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j)

private noncomputable def fromUni4 (i : Fin 4) :
    Polynomial (MvPolynomial (Fin 4) ℂ) →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  (Polynomial.aeval (MvPolynomial.X i)).restrictScalars ℂ

private lemma fromUni4_toUni4 (i : Fin 4) (F : MvPolynomial (Fin 4) ℂ) :
    fromUni4 i (toUni4 i F) = F := by
  have hcomp : (fromUni4 i).comp (toUni4 i) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toUni4, MvPolynomial.aeval_X]
    by_cases hj : j = i
    · subst hj; simp [fromUni4]
    · simp [hj, fromUni4]
  exact DFunLike.congr_fun hcomp F

private lemma degreeOf_coeff_toUni4 (i : Fin 4) (F : MvPolynomial (Fin 4) ℂ) :
    ∀ k : ℕ, ((toUni4 i F).coeff k).degreeOf i = 0 := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    intro k
    have hc : toUni4 i (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
      simp [toUni4, Polynomial.algebraMap_apply]
    rw [hc, Polynomial.coeff_C]
    split_ifs <;> simp
  | add p q hp hq =>
    intro k
    rw [map_add, Polynomial.coeff_add]
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le i _ _).trans (by simp [hp k, hq k]))
  | mul_X p j hp =>
    intro k
    rw [map_mul]
    have hXj : toUni4 i (MvPolynomial.X j) =
        if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j) := by
      simp [toUni4]
    rw [hXj]
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte]
      cases k with
      | zero => simp
      | succ k' => rw [Polynomial.coeff_mul_X]; exact hp k'
    · simp only [hj, ↓reduceIte]
      have hcomm : toUni4 i p * Polynomial.C (MvPolynomial.X j) =
          Polynomial.C (MvPolynomial.X j) * toUni4 i p := mul_comm _ _
      rw [hcomm, Polynomial.coeff_C_mul, mul_comm,
          MvPolynomial.degreeOf_mul_X_of_ne _ (Ne.symm hj)]
      exact hp k

private lemma mvMonomial_eq_C_mul_finset_prod {σ R : Type*} [CommSemiring R] [Fintype σ]
    (m : σ →₀ ℕ) (c : R) :
    MvPolynomial.monomial m c =
      MvPolynomial.C c * ∏ x : σ, MvPolynomial.X x ^ m x := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod]
  congr 1
  exact Finset.prod_subset (Finset.subset_univ _) fun x _ hx => by
    rw [Finsupp.notMem_support_iff.mp hx, pow_zero]

private lemma natDegree_toUni4 (i : Fin 4) (F : MvPolynomial (Fin 4) ℂ) :
    (toUni4 i F).natDegree = F.degreeOf i := by
  apply le_antisymm
  · conv_lhs => rw [F.as_sum]
    rw [map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
    dsimp only [Function.comp_apply]
    rw [mvMonomial_eq_C_mul_finset_prod, map_mul, map_prod]
    have hc : toUni4 i (MvPolynomial.C (F.coeff m)) = Polynomial.C (MvPolynomial.C (F.coeff m)) := by
      simp [toUni4, Polynomial.algebraMap_apply]
    rw [hc]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hsum : (∑ x : Fin 4, (toUni4 i (MvPolynomial.X x ^ m x)).natDegree) ≤ m i := by
      calc (∑ x : Fin 4, (toUni4 i (MvPolynomial.X x ^ m x)).natDegree)
          ≤ ∑ x : Fin 4, if x = i then m i else 0 := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [map_pow]
            have hXx : toUni4 i (MvPolynomial.X x) =
                if x = i then Polynomial.X else Polynomial.C (MvPolynomial.X x) := by simp [toUni4]
            rw [hXx]
            by_cases hxi : x = i
            · subst hxi; simp only [↓reduceIte]; exact Polynomial.natDegree_X_pow_le _
            · simp only [hxi, ↓reduceIte, ← Polynomial.C_pow, Polynomial.natDegree_C, le_rfl]
        _ = m i := by simp
    exact hsum.trans (MvPolynomial.le_degreeOf_of_mem_support i hm)
  · conv_lhs => rw [← fromUni4_toUni4 i F]
    let G := toUni4 i F
    change (fromUni4 i G).degreeOf i ≤ G.natDegree
    have hG_sum : fromUni4 i G = ∑ k ∈ G.support, G.coeff k * MvPolynomial.X i ^ k := by
      conv_lhs => rw [poly_as_sum_support G]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow]
      have hC : fromUni4 i (Polynomial.C (G.coeff k)) = G.coeff k := by
        dsimp [fromUni4]; simp
      have hX : fromUni4 i Polynomial.X = MvPolynomial.X i := by
        dsimp [fromUni4]; simp
      rw [hC, hX]
    rw [hG_sum]
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun k hk => ?_)
    have hk_le : k ≤ G.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    rw [degreeOf_coeff_toUni4 i F k, zero_add, MvPolynomial.degreeOf_X_self_pow]
    exact hk_le

private lemma degreeOf_mul_eq_four {A B : MvPolynomial (Fin 4) ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (i : Fin 4) : (A * B).degreeOf i = A.degreeOf i + B.degreeOf i := by
  have hAi : toUni4 i A ≠ 0 := fun h0 => hA (by rw [← fromUni4_toUni4 i A, h0, map_zero])
  have hBi : toUni4 i B ≠ 0 := fun h0 => hB (by rw [← fromUni4_toUni4 i B, h0, map_zero])
  rw [← natDegree_toUni4 i (A * B), map_mul, Polynomial.natDegree_mul hAi hBi,
      natDegree_toUni4, natDegree_toUni4]

private lemma degreeOf_sub_le (i : Fin 4) (p q : MvPolynomial (Fin 4) ℂ) :
    (p - q).degreeOf i ≤ max (p.degreeOf i) (q.degreeOf i) := by
  rw [sub_eq_add_neg]
  have hneg : (-q).degreeOf i = q.degreeOf i := by
    rw [← natDegree_toUni4 i (-q), map_neg, Polynomial.natDegree_neg, natDegree_toUni4]
  exact (MvPolynomial.degreeOf_add_le i p (-q)).trans (by rw [hneg])

private lemma deg4_mul_le (i : Fin 4) {p q : MvPolynomial (Fin 4) ℂ} {a b : ℕ}
    (hp : p.degreeOf i ≤ a) (hq : q.degreeOf i ≤ b) : (p * q).degreeOf i ≤ a + b :=
  (MvPolynomial.degreeOf_mul_le i p q).trans (Nat.add_le_add hp hq)

private lemma deg4_add_le (i : Fin 4) {p q : MvPolynomial (Fin 4) ℂ} {m : ℕ}
    (hp : p.degreeOf i ≤ m) (hq : q.degreeOf i ≤ m) : (p + q).degreeOf i ≤ m :=
  (MvPolynomial.degreeOf_add_le i p q).trans (max_le hp hq)

private lemma deg4_sub_le (i : Fin 4) {p q : MvPolynomial (Fin 4) ℂ} {m : ℕ}
    (hp : p.degreeOf i ≤ m) (hq : q.degreeOf i ≤ m) : (p - q).degreeOf i ≤ m :=
  (degreeOf_sub_le i p q).trans (max_le hp hq)

private lemma deg4_sq_le (i : Fin 4) {p : MvPolynomial (Fin 4) ℂ} {a : ℕ}
    (hp : p.degreeOf i ≤ a) : (p ^ 2).degreeOf i ≤ a + a := by
  rw [sq]; exact deg4_mul_le i hp hp

private lemma deg4_ofNat_le (i : Fin 4) (n m : ℕ) [ n.AtLeastTwo ] :
    ((OfNat.ofNat n : MvPolynomial (Fin 4) ℂ)).degreeOf i ≤ m := by
  have hC : (OfNat.ofNat n : MvPolynomial (Fin 4) ℂ) = MvPolynomial.C (OfNat.ofNat n) :=
    (map_ofNat MvPolynomial.C n).symm
  rw [hC, MvPolynomial.degreeOf_C]
  exact Nat.zero_le m

private lemma deg4_one_le (i : Fin 4) (m : ℕ) :
    (1 : MvPolynomial (Fin 4) ℂ).degreeOf i ≤ m := by
  rw [MvPolynomial.degreeOf_one]; exact Nat.zero_le m

private lemma degreeOf_gKPoly_le_32 (K : ℂ) (i : Fin 4) : (gKPoly K).degreeOf i ≤ 32 := by
  have hX : ∀ j : Fin 4, (MvPolynomial.X j : MvPolynomial (Fin 4) ℂ).degreeOf i ≤
      if i = j then 1 else 0 := fun j => by
    rw [MvPolynomial.degreeOf_X]
  have hX2 : ∀ j : Fin 4, ((MvPolynomial.X j : MvPolynomial (Fin 4) ℂ) ^ 2).degreeOf i ≤
      if i = j then 2 else 0 := fun j => by
    have h1 := deg4_sq_le i (hX j)
    split_ifs at h1 ⊢ <;> exact h1
  have hnx1 : gKNX1.degreeOf i ≤ (if i = 0 then 2 else 0) + (if i = 1 then 2 else 0) := by
    unfold gKNX1
    exact deg4_mul_le i (deg4_add_le i (hX2 0) (deg4_one_le i _)) (deg4_add_le i (hX2 1) (deg4_one_le i _))
  have hnx3 : gKNX3.degreeOf i ≤ (if i = 0 then 2 else 0) + (if i = 1 then 2 else 0) := by
    unfold gKNX3
    exact deg4_mul_le i (deg4_sub_le i (hX2 0) (deg4_one_le i _)) (deg4_sub_le i (hX2 1) (deg4_one_le i _))
  have hnx2 : gKNX2.degreeOf i ≤ (if i = 2 then 2 else 0) + (if i = 3 then 2 else 0) := by
    unfold gKNX2
    exact deg4_mul_le i (deg4_add_le i (hX2 2) (deg4_one_le i _)) (deg4_add_le i (hX2 3) (deg4_one_le i _))
  have hnx4 : gKNX4.degreeOf i ≤ (if i = 2 then 2 else 0) + (if i = 3 then 2 else 0) := by
    unfold gKNX4
    exact deg4_mul_le i (deg4_sub_le i (hX2 2) (deg4_one_le i _)) (deg4_sub_le i (hX2 3) (deg4_one_le i _))
  have hdt : gKDtrue.degreeOf i ≤ 2 := by
    unfold gKDtrue
    have h := deg4_mul_le i (deg4_mul_le i (deg4_mul_le i (deg4_mul_le i
      (deg4_ofNat_le i 16 0) (hX2 0)) (hX2 1)) (hX2 2)) (hX2 3)
    refine h.trans ?_
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, i = k := ⟨i, rfl⟩; rw [hk]; clear hk; fin_cases k <;> decide
  have hns5 : gKNS5.degreeOf i ≤ 4 := by
    unfold gKNS5
    have hsub02 : (MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 4) ℂ).degreeOf i ≤
        (if i = 2 then 2 else 0) + (if i = 0 then 2 else 0) :=
      (degreeOf_sub_le i _ _).trans (max_le ((hX2 2).trans (Nat.le_add_right _ _)) ((hX2 0).trans (Nat.le_add_left _ _)))
    have hsub13 : (MvPolynomial.X 3 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 4) ℂ).degreeOf i ≤
        (if i = 3 then 2 else 0) + (if i = 1 then 2 else 0) :=
      (degreeOf_sub_le i _ _).trans (max_le ((hX2 3).trans (Nat.le_add_right _ _)) ((hX2 1).trans (Nat.le_add_left _ _)))
    have h := deg4_mul_le i (deg4_mul_le i (deg4_mul_le i hsub02
      (deg4_sub_le i (deg4_mul_le i (hX2 0) (hX2 2)) (deg4_one_le i _))) hsub13)
      (deg4_sub_le i (deg4_mul_le i (hX2 1) (hX2 3)) (deg4_one_le i _))
    refine h.trans ?_
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, i = k := ⟨i, rfl⟩; rw [hk]; clear hk; fin_cases k <;> decide
  have hni5 : gKNI5.degreeOf i ≤ 4 := by
    unfold gKNI5
    refine deg4_add_le i (deg4_add_le i (deg4_add_le i (hdt.trans (by decide)) ?_) ?_) hns5
    · have h := deg4_mul_le i (deg4_mul_le i (hX2 2) (hX2 3))
        (deg4_add_le i (deg4_sq_le i hnx1) (deg4_sq_le i hnx3))
      refine h.trans ?_
      obtain ⟨k, hk⟩ : ∃ k : Fin 4, i = k := ⟨i, rfl⟩; rw [hk]; clear hk; fin_cases k <;> decide
    · have h := deg4_mul_le i (deg4_mul_le i (hX2 0) (hX2 1))
        (deg4_add_le i (deg4_sq_le i hnx2) (deg4_sq_le i hnx4))
      refine h.trans ?_
      obtain ⟨k, hk⟩ : ∃ k : Fin 4, i = k := ⟨i, rfl⟩; rw [hk]; clear hk; fin_cases k <;> decide
  have hp4 : gKP4.degreeOf i ≤ 4 := by
    unfold gKP4
    have h := deg4_mul_le i (deg4_mul_le i (deg4_mul_le i hnx1 hnx3) hnx2) hnx4
    refine h.trans ?_
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, i = k := ⟨i, rfl⟩; rw [hk]; clear hk; fin_cases k <;> decide
  have hnsig4 : gKNSig4.degreeOf i ≤ 4 := by
    unfold gKNSig4
    refine deg4_add_le i (deg4_add_le i hp4 ?_) ?_
    · have h := deg4_mul_le i (deg4_mul_le i (deg4_mul_le i (deg4_mul_le i (deg4_mul_le i
        (deg4_ofNat_le i 4 0) (hX 0)) (hX 1)) (deg4_add_le i hnx1 hnx3)) hnx2) hnx4
      refine h.trans ?_
      obtain ⟨k, hk⟩ : ∃ k : Fin 4, i = k := ⟨i, rfl⟩; rw [hk]; clear hk; fin_cases k <;> decide
    · have h := deg4_mul_le i (deg4_mul_le i (deg4_mul_le i (deg4_mul_le i (deg4_mul_le i
        (deg4_ofNat_le i 4 0) (hX 2)) (hX 3)) (deg4_add_le i hnx2 hnx4)) hnx1) hnx3
      refine h.trans ?_
      obtain ⟨k, hk⟩ : ∃ k : Fin 4, i = k := ⟨i, rfl⟩; rw [hk]; clear hk; fin_cases k <;> decide
  have hak : (gKAK K).degreeOf i ≤ 16 := by
    unfold gKAK
    have hdiff : (MvPolynomial.C K * gKNS5 - gKNI5).degreeOf i ≤ 4 :=
      deg4_sub_le i ((MvPolynomial.degreeOf_C_mul_le gKNS5 i K).trans hns5) hni5
    have ht1 : (gKP4 ^ 2 * gKDtrue * (MvPolynomial.C K * gKNS5 - gKNI5)).degreeOf i ≤ 16 :=
      (deg4_mul_le i (deg4_mul_le i (deg4_sq_le i hp4) hdt) hdiff).trans (by decide)
    have ht2 : (gKNI5 * gKNSig4 ^ 2 * gKNS5).degreeOf i ≤ 16 :=
      deg4_mul_le i (deg4_mul_le i hni5 (deg4_sq_le i hnsig4)) hns5
    exact deg4_sub_le i ht1 ht2
  unfold gKPoly
  have ht2 : (4 * gKP4 ^ 2 * gKDtrue * gKNI5 ^ 2 * gKNSig4 ^ 2 * gKNS5).degreeOf i ≤ 32 :=
    (deg4_mul_le i (deg4_mul_le i (deg4_mul_le i (deg4_mul_le i (deg4_mul_le i
      (deg4_ofNat_le i 4 0) (deg4_sq_le i hp4)) hdt) (deg4_sq_le i hni5)) (deg4_sq_le i hnsig4)) hns5).trans (by decide)
  exact deg4_sub_le i (deg4_sq_le i hak) ht2

private lemma swap_sliceB1Hom_natDegree_le (F : MvPolynomial (Fin 4) ℂ) :
    (swapBivHom (sliceB1Hom F)).natDegree ≤ F.degreeOf 0 + F.degreeOf 1 := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
  dsimp only [Function.comp_apply]
  rw [mvMonomial_eq_C_mul_finset_prod, map_mul, map_prod, map_mul, map_prod]
  have hc : swapBivHom (sliceB1Hom (MvPolynomial.C (F.coeff m))) =
      Polynomial.C (Polynomial.C (F.coeff m)) := by
    have hc1 : sliceB1Hom (MvPolynomial.C (F.coeff m)) = Polynomial.C (Polynomial.C (F.coeff m)) := by
      simp [sliceB1Hom, Polynomial.algebraMap_apply]
    rw [hc1, swapBivHom_C_C]
  rw [hc]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  rw [Fin.sum_univ_four]
  have hx0 : sliceB1Hom (MvPolynomial.X 0) = bivA := by simp [sliceB1Hom, sliceB1Map]
  have hx1 : sliceB1Hom (MvPolynomial.X 1) = bivA := by simp [sliceB1Hom, sliceB1Map]
  have hx2 : sliceB1Hom (MvPolynomial.X 2) = bivB := by simp [sliceB1Hom, sliceB1Map]
  have hx3 : sliceB1Hom (MvPolynomial.X 3) = bivI * bivB := by simp [sliceB1Hom, sliceB1Map]
  have h0 : (swapBivHom (sliceB1Hom (MvPolynomial.X 0 ^ m 0))).natDegree ≤ m 0 := by
    rw [map_pow, map_pow, hx0, swapBivHom_bivA]; exact Polynomial.natDegree_X_pow_le _
  have h1 : (swapBivHom (sliceB1Hom (MvPolynomial.X 1 ^ m 1))).natDegree ≤ m 1 := by
    rw [map_pow, map_pow, hx1, swapBivHom_bivA]; exact Polynomial.natDegree_X_pow_le _
  have h2 : (swapBivHom (sliceB1Hom (MvPolynomial.X 2 ^ m 2))).natDegree = 0 := by
    rw [map_pow, map_pow, hx2, swapBivHom_bivB]; unfold bivA
    rw [← Polynomial.C_pow]; exact Polynomial.natDegree_C _
  have h3 : (swapBivHom (sliceB1Hom (MvPolynomial.X 3 ^ m 3))).natDegree = 0 := by
    rw [map_pow, map_pow, hx3, map_mul, swapBivHom_bivB]; unfold bivI; rw [swapBivHom_C_C]; unfold bivA
    rw [← Polynomial.C_mul, ← Polynomial.C_pow]; exact Polynomial.natDegree_C _
  have hm0 := MvPolynomial.le_degreeOf_of_mem_support 0 hm
  have hm1 := MvPolynomial.le_degreeOf_of_mem_support 1 hm
  omega

private lemma swap_sliceB2Hom_natDegree_le (F : MvPolynomial (Fin 4) ℂ) :
    (swapBivHom (sliceB2Hom F)).natDegree ≤ F.degreeOf 2 + F.degreeOf 3 := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
  dsimp only [Function.comp_apply]
  rw [mvMonomial_eq_C_mul_finset_prod, map_mul, map_prod, map_mul, map_prod]
  have hc : swapBivHom (sliceB2Hom (MvPolynomial.C (F.coeff m))) =
      Polynomial.C (Polynomial.C (F.coeff m)) := by
    have hc1 : sliceB2Hom (MvPolynomial.C (F.coeff m)) = Polynomial.C (Polynomial.C (F.coeff m)) := by
      simp [sliceB2Hom, Polynomial.algebraMap_apply]
    rw [hc1, swapBivHom_C_C]
  rw [hc]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  rw [Fin.sum_univ_four]
  have hx0 : sliceB2Hom (MvPolynomial.X 0) = bivB := by simp [sliceB2Hom, sliceB2Map]
  have hx1 : sliceB2Hom (MvPolynomial.X 1) = bivI * bivB := by simp [sliceB2Hom, sliceB2Map]
  have hx2 : sliceB2Hom (MvPolynomial.X 2) = bivA := by simp [sliceB2Hom, sliceB2Map]
  have hx3 : sliceB2Hom (MvPolynomial.X 3) = bivA := by simp [sliceB2Hom, sliceB2Map]
  have h0 : (swapBivHom (sliceB2Hom (MvPolynomial.X 0 ^ m 0))).natDegree = 0 := by
    rw [map_pow, map_pow, hx0, swapBivHom_bivB]; unfold bivA
    rw [← Polynomial.C_pow]; exact Polynomial.natDegree_C _
  have h1 : (swapBivHom (sliceB2Hom (MvPolynomial.X 1 ^ m 1))).natDegree = 0 := by
    rw [map_pow, map_pow, hx1, map_mul, swapBivHom_bivB]; unfold bivI; rw [swapBivHom_C_C]; unfold bivA
    rw [← Polynomial.C_mul, ← Polynomial.C_pow]; exact Polynomial.natDegree_C _
  have h2 : (swapBivHom (sliceB2Hom (MvPolynomial.X 2 ^ m 2))).natDegree ≤ m 2 := by
    rw [map_pow, map_pow, hx2, swapBivHom_bivA]; exact Polynomial.natDegree_X_pow_le _
  have h3 : (swapBivHom (sliceB2Hom (MvPolynomial.X 3 ^ m 3))).natDegree ≤ m 3 := by
    rw [map_pow, map_pow, hx3, swapBivHom_bivA]; exact Polynomial.natDegree_X_pow_le _
  have hm2 := MvPolynomial.le_degreeOf_of_mem_support 2 hm
  have hm3 := MvPolynomial.le_degreeOf_of_mem_support 3 hm
  omega

private lemma sliceB2Hom_natDegree_le (F : MvPolynomial (Fin 4) ℂ) :
    (sliceB2Hom F).natDegree ≤ F.degreeOf 0 + F.degreeOf 1 := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
  dsimp only [Function.comp_apply]
  rw [mvMonomial_eq_C_mul_finset_prod, map_mul, map_prod]
  have hc : sliceB2Hom (MvPolynomial.C (F.coeff m)) = Polynomial.C (Polynomial.C (F.coeff m)) := by
    simp [sliceB2Hom, Polynomial.algebraMap_apply]
  rw [hc]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  rw [Fin.sum_univ_four]
  have hx0 : sliceB2Hom (MvPolynomial.X 0) = bivB := by simp [sliceB2Hom, sliceB2Map]
  have hx1 : sliceB2Hom (MvPolynomial.X 1) = bivI * bivB := by simp [sliceB2Hom, sliceB2Map]
  have hx2 : sliceB2Hom (MvPolynomial.X 2) = bivA := by simp [sliceB2Hom, sliceB2Map]
  have hx3 : sliceB2Hom (MvPolynomial.X 3) = bivA := by simp [sliceB2Hom, sliceB2Map]
  have h0 : (sliceB2Hom (MvPolynomial.X 0 ^ m 0)).natDegree ≤ m 0 := by
    rw [map_pow, hx0]; unfold bivB; exact Polynomial.natDegree_X_pow_le _
  have h1 : (sliceB2Hom (MvPolynomial.X 1 ^ m 1)).natDegree ≤ m 1 := by
    rw [map_pow, hx1, mul_pow]; unfold bivI bivB; rw [← Polynomial.C_pow]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
  have h2 : (sliceB2Hom (MvPolynomial.X 2 ^ m 2)).natDegree = 0 := by
    rw [map_pow, hx2]; unfold bivA; rw [← Polynomial.C_pow]; exact Polynomial.natDegree_C _
  have h3 : (sliceB2Hom (MvPolynomial.X 3 ^ m 3)).natDegree = 0 := by
    rw [map_pow, hx3]; unfold bivA; rw [← Polynomial.C_pow]; exact Polynomial.natDegree_C _
  have hm0 := MvPolynomial.le_degreeOf_of_mem_support 0 hm
  have hm1 := MvPolynomial.le_degreeOf_of_mem_support 1 hm
  omega

private lemma isUnit_of_all_degreeOf_zero {B : MvPolynomial (Fin 4) ℂ} (hB_ne : B ≠ 0)
    (hdeg0 : ∀ i : Fin 4, B.degreeOf i = 0) : IsUnit B := by
  have htot0 : B.totalDegree = 0 := by
    rw [MvPolynomial.totalDegree]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
    have hm0 : m = 0 := by
      ext i
      have hle := MvPolynomial.le_degreeOf_of_mem_support i hm
      rw [hdeg0 i] at hle
      exact Nat.eq_zero_of_le_zero hle
    subst hm0; simp
  have hBC : B = MvPolynomial.C (B.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htot0
  have hc_ne : B.coeff 0 ≠ 0 := fun h0 => hB_ne (by rw [hBC, h0, map_zero])
  rw [hBC]
  exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C

private lemma irreducible_gKPoly_of_irreducible_q64Poly {K : ℂ}
    (hirr : Irreducible (q64Poly K)) : Irreducible (gKPoly K) := by
  have hq64_ne : q64Poly K ≠ 0 := hirr.ne_zero
  have hq64_degB : (q64Poly K).natDegree = 48 := (q64Poly_degB_and_lc K).1
  have hq64_degA : (swapBivHom (q64Poly K)).natDegree = 64 := swap_q64Poly_natDegree K
  have hb4_ne : (bivB ^ 4 - 1 : BivPoly) ^ 4 ≠ 0 := by
    refine pow_ne_zero 4 (fun h0 => ?_)
    have hc4 := congrArg (fun p : BivPoly => p.coeff 4) h0
    unfold bivB at hc4; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc4
  have hgk_ne : gKPoly K ≠ 0 := by
    intro h0
    have hs := sliceB1Hom_gKPoly K
    rw [h0, map_zero] at hs
    exact mul_ne_zero hb4_ne hq64_ne hs.symm
  have hgk_nunit : ¬IsUnit (gKPoly K) := by
    intro hu
    have hu1 : IsUnit (sliceB1Hom (gKPoly K)) := hu.map sliceB1Hom.toRingHom
    rw [sliceB1Hom_gKPoly K] at hu1
    rcases isUnit_iff_exists_inv.mp hu1 with ⟨w, hw⟩
    exact hirr.not_isUnit (isUnit_iff_exists_inv.mpr
      ⟨(bivB ^ 4 - 1) ^ 4 * w, by linear_combination hw⟩)
  refine ⟨hgk_nunit, fun A B hAB => ?_⟩
  have hA_ne : A ≠ 0 := fun h0 => hgk_ne (by rw [hAB, h0, zero_mul])
  have hB_ne : B ≠ 0 := fun h0 => hgk_ne (by rw [hAB, h0, mul_zero])
  have hprime : Prime (q64Poly K) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hS1 : (bivB ^ 4 - 1) ^ 4 * q64Poly K = sliceB1Hom A * sliceB1Hom B := by
    rw [← sliceB1Hom_gKPoly K, hAB, map_mul]
  have hdvd1 : q64Poly K ∣ sliceB1Hom A ∨ q64Poly K ∣ sliceB1Hom B :=
    hprime.dvd_or_dvd ⟨(bivB ^ 4 - 1) ^ 4, by rw [← hS1, mul_comm]⟩
  have hhalf : ∀ X Y : MvPolynomial (Fin 4) ℂ,
      X ≠ 0 → Y ≠ 0 → X * Y = gKPoly K → q64Poly K ∣ sliceB1Hom X → IsUnit Y := by
    intro X Y hX_ne hY_ne hXY hdvdX
    have hsumXY : ∀ i : Fin 4, X.degreeOf i + Y.degreeOf i ≤ 32 := fun i => by
      rw [← degreeOf_mul_eq_four hX_ne hY_ne i, hXY]
      exact degreeOf_gKPoly_le_32 K i
    have hS1_XY : (bivB ^ 4 - 1) ^ 4 * q64Poly K = sliceB1Hom X * sliceB1Hom Y := by
      rw [← sliceB1Hom_gKPoly K, ← hXY, map_mul]
    have hsX1_ne : sliceB1Hom X ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hS1_XY; exact mul_ne_zero hb4_ne hq64_ne hS1_XY
    have hswap_dvd1 : swapBivHom (q64Poly K) ∣ swapBivHom (sliceB1Hom X) :=
      map_dvd swapBivHom hdvdX
    have h64_X : 64 ≤ X.degreeOf 0 + X.degreeOf 1 := by
      have h1 := Polynomial.natDegree_le_of_dvd hswap_dvd1
        (fun h0 => hsX1_ne ((swapBivHom_eq_zero_iff _).mp h0))
      rw [hq64_degA] at h1
      exact h1.trans (swap_sliceB1Hom_natDegree_le X)
    have hY0 : Y.degreeOf 0 = 0 := by have := hsumXY 0; have := hsumXY 1; omega
    have hY1 : Y.degreeOf 1 = 0 := by have := hsumXY 0; have := hsumXY 1; omega
    have hS2_XY : (bivB ^ 4 - 1) ^ 4 * q64Poly K = sliceB2Hom X * sliceB2Hom Y := by
      rw [← sliceB2Hom_gKPoly K, ← hXY, map_mul]
    have hsX2_ne : sliceB2Hom X ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hS2_XY; exact mul_ne_zero hb4_ne hq64_ne hS2_XY
    have hsY2_ne : sliceB2Hom Y ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hS2_XY; exact mul_ne_zero hb4_ne hq64_ne hS2_XY
    have hsY2_degB0 : (sliceB2Hom Y).natDegree = 0 := by
      have := sliceB2Hom_natDegree_le Y; omega
    have hdvd2 : q64Poly K ∣ sliceB2Hom X ∨ q64Poly K ∣ sliceB2Hom Y :=
      hprime.dvd_or_dvd ⟨(bivB ^ 4 - 1) ^ 4, by rw [← hS2_XY, mul_comm]⟩
    have hdvdX2 : q64Poly K ∣ sliceB2Hom X := by
      rcases hdvd2 with hX2 | hY2
      · exact hX2
      · exfalso
        have hle := Polynomial.natDegree_le_of_dvd hY2 hsY2_ne
        rw [hq64_degB, hsY2_degB0] at hle; omega
    have hswap_dvd2 : swapBivHom (q64Poly K) ∣ swapBivHom (sliceB2Hom X) :=
      map_dvd swapBivHom hdvdX2
    have h64_X2 : 64 ≤ X.degreeOf 2 + X.degreeOf 3 := by
      have h1 := Polynomial.natDegree_le_of_dvd hswap_dvd2
        (fun h0 => hsX2_ne ((swapBivHom_eq_zero_iff _).mp h0))
      rw [hq64_degA] at h1
      exact h1.trans (swap_sliceB2Hom_natDegree_le X)
    have hY2 : Y.degreeOf 2 = 0 := by have := hsumXY 2; have := hsumXY 3; omega
    have hY3 : Y.degreeOf 3 = 0 := by have := hsumXY 2; have := hsumXY 3; omega
    refine isUnit_of_all_degreeOf_zero hY_ne fun i => ?_
    fin_cases i
    · exact hY0
    · exact hY1
    · exact hY2
    · exact hY3
  rcases hdvd1 with hA1 | hB1
  · exact Or.inr (hhalf A B hA_ne hB_ne hAB.symm hA1)
  · exact Or.inl (hhalf B A hB_ne hA_ne (by rw [mul_comm]; exact hAB.symm) hB1)

/-! ## 3. Direct PowerSeries Simple-Root Newton Lift & Gauss-Lemma Kernel Equality -/

private lemma taylor_dvd_sq {R : Type*} [CommRing R] (f : Polynomial R) (x d : R) :
    d ^ 2 ∣ f.eval (x - d) - (f.eval x - f.derivative.eval x * d) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add, Polynomial.derivative_add, add_mul]
    have hrew : p.eval (x - d) + q.eval (x - d) - (p.eval x + q.eval x - (p.derivative.eval x * d + q.derivative.eval x * d)) =
        (p.eval (x - d) - (p.eval x - p.derivative.eval x * d)) +
        (q.eval (x - d) - (q.eval x - q.derivative.eval x * d)) := by ring
    rw [hrew]; exact dvd_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    have hpow : ∀ m : ℕ, d ^ 2 ∣ (x - d) ^ m - (x ^ m - (m : R) * x ^ (m - 1) * d) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m' =>
          rcases ih with ⟨q, hq⟩
          have hsub : (x - d) ^ (m' + 1) = x ^ (m' + 1) - ((m' + 1 : ℕ) : R) * x ^ m' * d + d ^ 2 * q := by
            have hm1 : m' + 1 - 1 = m' := rfl
            rw [hm1] at hq
            linear_combination hq
          refine ⟨x * q - d * q + ((m' + 1 : ℕ) : R) * x ^ m', ?_⟩
          have hm2 : m' + 1 + 1 - 1 = m' + 1 := rfl
          rw [pow_succ (x - d) (m' + 1), hsub, hm2]
          push_cast; ring
    rcases hpow n with ⟨q, hq⟩
    exact ⟨c * q, by linear_combination c * hq⟩

private noncomputable def newtonStepPS (f : Polynomial (PowerSeries ℂ)) (y : PowerSeries ℂ) :
    PowerSeries ℂ :=
  y - f.eval y * (f.derivative.eval y)⁻¹

private noncomputable def newtonSeqPS (f : Polynomial (PowerSeries ℂ)) (b0 : ℂ) :
    ℕ → PowerSeries ℂ
  | 0 => PowerSeries.C b0
  | n + 1 => newtonStepPS f (newtonSeqPS f b0 n)

private lemma exists_powerSeries_root_of_simple (f : Polynomial (PowerSeries ℂ)) (b0 : ℂ)
    (hf0 : PowerSeries.constantCoeff (f.eval (PowerSeries.C b0)) = 0)
    (hdf0 : PowerSeries.constantCoeff (f.derivative.eval (PowerSeries.C b0)) ≠ 0) :
    ∃ β : PowerSeries ℂ, PowerSeries.constantCoeff β = b0 ∧ f.eval β = 0 := by
  obtain ⟨c, hc0, hcS⟩ : ∃ c : ℕ → PowerSeries ℂ,
      c 0 = PowerSeries.C b0 ∧ ∀ n, c (n + 1) = newtonStepPS f (c n) :=
    ⟨newtonSeqPS f b0, rfl, fun _ => rfl⟩
  have hinv : ∀ n : ℕ,
      PowerSeries.constantCoeff (c n) = b0 ∧
        (PowerSeries.X : PowerSeries ℂ) ^ (2 ^ n) ∣ f.eval (c n) := by
    intro n
    induction n with
    | zero =>
      rw [hc0]
      refine ⟨by simp, ?_⟩
      rw [pow_zero, pow_one, PowerSeries.X_dvd_iff]; exact hf0
    | succ n ih =>
      obtain ⟨hcc_n, hdvd_n⟩ := ih
      have hdf_cc : PowerSeries.constantCoeff (f.derivative.eval (c n)) =
          PowerSeries.constantCoeff (f.derivative.eval (PowerSeries.C b0)) := by
        have hmap : ∀ g : Polynomial (PowerSeries ℂ),
            PowerSeries.constantCoeff (g.eval (c n)) =
              PowerSeries.constantCoeff (g.eval (PowerSeries.C b0)) := by
          intro g
          rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, hcc_n, PowerSeries.constantCoeff_C]
        exact hmap f.derivative
      have hdf_ne : PowerSeries.constantCoeff (f.derivative.eval (c n)) ≠ 0 := by
        rw [hdf_cc]; exact hdf0
      have hf_cc0 : PowerSeries.constantCoeff (f.eval (c n)) = 0 := by
        rw [← PowerSeries.X_dvd_iff, ← pow_one PowerSeries.X]
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        exact dvd_trans (pow_dvd_pow PowerSeries.X h1) hdvd_n
      let δ := f.eval (c n) * (f.derivative.eval (c n))⁻¹
      have hc_step : c (n + 1) = c n - δ := hcS n
      have hcc_succ : PowerSeries.constantCoeff (c (n + 1)) = b0 := by
        rw [hc_step]; simp [δ, hcc_n, hf_cc0]
      have hδ_dvd : (PowerSeries.X : PowerSeries ℂ) ^ (2 ^ n) ∣ δ :=
        dvd_mul_of_dvd_left hdvd_n _
      have hδ_sq_dvd : (PowerSeries.X : PowerSeries ℂ) ^ (2 ^ (n + 1)) ∣ δ ^ 2 := by
        have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ _ _
        rw [h2, pow_mul]
        exact pow_dvd_pow_of_dvd hδ_dvd 2
      have hcancel : f.eval (c n) - f.derivative.eval (c n) * δ = 0 := by
        dsimp only [δ]
        rw [← mul_assoc, mul_comm (f.derivative.eval (c n)) (f.eval (c n)), mul_assoc,
            PowerSeries.mul_inv_cancel _ hdf_ne, mul_one, sub_self]
      have htay := taylor_dvd_sq f (c n) δ
      rw [hcancel, sub_zero, ← hc_step] at htay
      exact ⟨hcc_succ, dvd_trans hδ_sq_dvd htay⟩
  have hstep_dvd : ∀ n : ℕ, (PowerSeries.X : PowerSeries ℂ) ^ (2 ^ n) ∣ c (n + 1) - c n := by
    intro n
    have hrew : c (n + 1) - c n = -(f.eval (c n) * (f.derivative.eval (c n))⁻¹) := by
      rw [hcS n]; unfold newtonStepPS; ring
    rw [hrew, dvd_neg]
    exact dvd_mul_of_dvd_left (hinv n).2 _
  have hpow_gt : ∀ k : ℕ, k < 2 ^ k := fun _ => Nat.lt_two_pow_self
  have hstab : ∀ k m : ℕ, k + 1 ≤ m → (PowerSeries.X : PowerSeries ℂ) ^ (k + 1) ∣ c m - c (k + 1) := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ m hkm ih =>
      have hrew : c (m + 1) - c (k + 1) = (c (m + 1) - c m) + (c m - c (k + 1)) := by ring
      rw [hrew]
      refine dvd_add (dvd_trans (pow_dvd_pow PowerSeries.X ?_) (hstep_dvd m)) ih
      exact hkm.trans (hpow_gt m).le
  let β : PowerSeries ℂ := PowerSeries.mk fun k => PowerSeries.coeff k (c (k + 1))
  have hβ_cc : PowerSeries.constantCoeff β = b0 := by
    rw [PowerSeries.constantCoeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (hinv 1).1
  have hβ_approx : ∀ n : ℕ, (PowerSeries.X : PowerSeries ℂ) ^ (n + 1) ∣ β - c (n + 1) := by
    intro n
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, PowerSeries.coeff_mk]
    have hdvd_c : (PowerSeries.X : PowerSeries ℂ) ^ (k + 1) ∣ c (n + 1) - c (k + 1) :=
      hstab k (n + 1) (by omega)
    rw [PowerSeries.X_pow_dvd_iff] at hdvd_c
    have h0 := hdvd_c k (Nat.lt_succ_self k)
    rw [map_sub] at h0
    linear_combination -h0
  refine ⟨β, hβ_cc, ?_⟩
  ext k
  rw [map_zero]
  have hdvd_eval : (PowerSeries.X : PowerSeries ℂ) ^ (k + 1) ∣ f.eval β := by
    have hrew : f.eval β = (f.eval β - f.eval (c (k + 1))) + f.eval (c (k + 1)) := by ring
    rw [hrew]
    refine dvd_add ?_ ?_
    · exact dvd_trans (hβ_approx k) (Polynomial.sub_dvd_eval_sub β (c (k + 1)) f)
    · exact dvd_trans (pow_dvd_pow PowerSeries.X (hpow_gt (k + 1)).le) (hinv (k + 1)).2
  rw [PowerSeries.X_pow_dvd_iff] at hdvd_eval
  exact hdvd_eval k (Nat.lt_succ_self k)

private lemma ker_eq_span_of_irreducible_of_disjoint_C {S : Type*} [CommRing S] [IsDomain S]
    {P : BivPoly} (hP_irr : Irreducible P) (hP_deg : 1 ≤ P.natDegree)
    (ψ : BivPoly →+* S) (hψP : ψ P = 0)
    (hψC : ∀ p : Polynomial ℂ, p ≠ 0 → ψ (Polynomial.C p) ≠ 0) :
    RingHom.ker ψ = Ideal.span {P} := by
  apply le_antisymm
  · intro Q hQ
    rw [RingHom.mem_ker] at hQ
    rw [Ideal.mem_span_singleton]
    by_contra hnot_dvd
    have hP_prim : P.IsPrimitive := by
      refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun c hc => ?_
      rcases hc with ⟨R_fac, hR_fac⟩
      rcases hP_irr.isUnit_or_isUnit hR_fac with huC | huR
      · exact Polynomial.isUnit_C.mp huC
      · exfalso
        have hdeg0 : R_fac.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huR
        have hdegP : P.natDegree = 0 := by
          rw [hR_fac]
          exact ((Polynomial.natDegree_C_mul_le c R_fac).trans hdeg0.le).antisymm (Nat.zero_le _)
        omega
    let K1 := FractionRing (Polynomial ℂ)
    let ι1 : Polynomial ℂ →+* K1 := algebraMap (Polynomial ℂ) K1
    have hP1_irr : Irreducible (P.map ι1) :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP_prim).mp hP_irr
    have hnot_dvd1 : ¬(P.map ι1 ∣ Q.map ι1) := fun hd =>
      hnot_dvd ((Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map K1 hP_prim).mpr hd)
    have hcop : IsCoprime (P.map ι1) (Q.map ι1) := by
      classical
      let g := EuclideanDomain.gcd (P.map ι1) (Q.map ι1)
      have hgP : g ∣ P.map ι1 := EuclideanDomain.gcd_dvd_left _ _
      have hgQ : g ∣ Q.map ι1 := EuclideanDomain.gcd_dvd_right _ _
      rcases hgP with ⟨R', hR'⟩
      have hu_g : IsUnit g := by
        rcases hP1_irr.isUnit_or_isUnit hR' with hug | huR'
        · exact hug
        · exfalso
          rcases isUnit_iff_exists_inv.mp huR' with ⟨w, hw⟩
          have hP_dvd_g : P.map ι1 ∣ g := ⟨w, by rw [hR', mul_assoc, hw, mul_one]⟩
          exact hnot_dvd1 (dvd_trans hP_dvd_g hgQ)
      rcases isUnit_iff_exists_inv.mp hu_g with ⟨ug_inv, hug_inv⟩
      refine ⟨ug_inv * EuclideanDomain.gcdA (P.map ι1) (Q.map ι1),
        ug_inv * EuclideanDomain.gcdB (P.map ι1) (Q.map ι1), ?_⟩
      have hbez_g : g = P.map ι1 * EuclideanDomain.gcdA (P.map ι1) (Q.map ι1) +
          Q.map ι1 * EuclideanDomain.gcdB (P.map ι1) (Q.map ι1) :=
        EuclideanDomain.gcd_eq_gcd_ab _ _
      linear_combination -ug_inv * hbez_g + hug_inv
    rcases hcop with ⟨U, V, hUV⟩
    obtain ⟨dU, hdU_mem, hU_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℂ)) U
    obtain ⟨dV, hdV_mem, hV_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℂ)) V
    let U0 : BivPoly := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℂ)) U
    let V0 : BivPoly := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℂ)) V
    have hdU_ne : (dU : Polynomial ℂ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hdU_mem
    have hdV_ne : (dV : Polynomial ℂ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hdV_mem
    let d : Polynomial ℂ := dU * dV
    have hd_ne : d ≠ 0 := mul_ne_zero hdU_ne hdV_ne
    have hclear_K1 :
        ((Polynomial.C (dV : Polynomial ℂ) * U0 * P + Polynomial.C (dU : Polynomial ℂ) * V0 * Q).map ι1) =
          (Polynomial.C d).map ι1 := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      have hU' : U0.map ι1 = Polynomial.C (ι1 dU) * U := by
        have h1 : U0.map ι1 = dU • U := hU_eq
        rw [h1]
        apply Polynomial.ext; intro k
        dsimp only [ι1]
        simp [Algebra.smul_def, Polynomial.coeff_C_mul]
      have hV' : V0.map ι1 = Polynomial.C (ι1 dV) * V := by
        have h1 : V0.map ι1 = dV • V := hV_eq
        rw [h1]
        apply Polynomial.ext; intro k
        dsimp only [ι1]
        simp [Algebra.smul_def, Polynomial.coeff_C_mul]
      rw [hU', hV']
      calc Polynomial.C (ι1 dV) * (Polynomial.C (ι1 dU) * U) * P.map ι1 +
              Polynomial.C (ι1 dU) * (Polynomial.C (ι1 dV) * V) * Q.map ι1
          = Polynomial.C (ι1 dU * ι1 dV) * (U * P.map ι1 + V * Q.map ι1) := by
              simp only [Polynomial.C_mul]; ring
        _ = Polynomial.C (ι1 d) := by rw [hUV, mul_one, ← map_mul]
    have hclear : Polynomial.C (dV : Polynomial ℂ) * U0 * P +
        Polynomial.C (dU : Polynomial ℂ) * V0 * Q = Polynomial.C d :=
      Polynomial.map_injective ι1 (IsFractionRing.injective (Polynomial ℂ) K1) hclear_K1
    have hψd := congrArg ψ hclear
    simp only [map_add, map_mul, hψP, hQ, mul_zero, add_zero] at hψd
    exact hψC d hd_ne hψd.symm
  · intro x hx
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨R, rfl⟩
    rw [RingHom.mem_ker, map_mul, hψP, zero_mul]

/-! ## 4. Odd-Multiplicity Real Root Existence & Non-Square Subsets of `{H_1, H_2, H_3, H_4}` -/

private lemma monic_eq_sq_of_all_even_roots :
    ∀ (n : ℕ) (q : Polynomial ℂ),
      q.natDegree ≤ n → q.Monic →
      (∀ r : ℂ, q.rootMultiplicity r % 2 = 0) →
      ∃ h : Polynomial ℂ, h.Monic ∧ q = h ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro q hdeg hmon _
    have h0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    refine ⟨1, Polynomial.monic_one, ?_⟩
    rw [one_pow, Polynomial.eq_C_of_natDegree_eq_zero h0]
    have hlc : q.coeff 0 = 1 := by rw [← h0]; exact hmon.leadingCoeff
    rw [hlc, map_one]
  | succ n ih =>
    intro q hdeg hmon heven
    by_cases h0 : q.natDegree = 0
    · have h1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
        have hlc : q.coeff 0 = 1 := by rw [← h0]; exact hmon.leadingCoeff
        rw [hlc, map_one]
      exact ⟨1, Polynomial.monic_one, by rw [h1, one_pow]⟩
    · have hdeg_ne : q.degree ≠ 0 := fun hd =>
        h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le)
      obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root q hdeg_ne
      let m := q.rootMultiplicity r
      have hm_pos : 0 < m := (Polynomial.rootMultiplicity_pos hmon.ne_zero).mpr hr_root
      have hm_even : m % 2 = 0 := heven r
      let k := m / 2
      have hmk : m = 2 * k := by omega
      obtain ⟨q', hq_fac⟩ := Polynomial.pow_rootMultiplicity_dvd q r
      have hm_def : q.rootMultiplicity r = m := rfl
      rw [hm_def] at hq_fac
      have hlin_mon : ((Polynomial.X - Polynomial.C r) ^ m).Monic :=
        (Polynomial.monic_X_sub_C r).pow m
      have hq'_mon : q'.Monic := by
        refine Polynomial.Monic.of_mul_monic_left hlin_mon ?_
        rwa [← hq_fac]
      have hq'_deg : q'.natDegree ≤ n := by
        have hsum : q.natDegree = ((Polynomial.X - Polynomial.C r) ^ m).natDegree + q'.natDegree := by
          conv_lhs => rw [hq_fac]
          exact Polynomial.natDegree_mul hlin_mon.ne_zero hq'_mon.ne_zero
        have hlin_deg : ((Polynomial.X - Polynomial.C r) ^ m).natDegree = m := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        omega
      have hnot_root_q' : ¬q'.IsRoot r := by
        intro hroot'
        have hdvd1 : Polynomial.X - Polynomial.C r ∣ q' := Polynomial.dvd_iff_isRoot.mpr hroot'
        rcases hdvd1 with ⟨q'', hq''⟩
        have hdvd_succ : (Polynomial.X - Polynomial.C r) ^ (m + 1) ∣ q :=
          ⟨q'', by rw [hq_fac, hq'']; ring⟩
        exact Polynomial.pow_rootMultiplicity_not_dvd hmon.ne_zero r hdvd_succ
      have hq'_even : ∀ s : ℂ, q'.rootMultiplicity s % 2 = 0 := by
        intro s
        by_cases hsr : s = r
        · subst hsr
          rw [Polynomial.rootMultiplicity_eq_zero hnot_root_q']
        · have hrm_mul : q.rootMultiplicity s =
              ((Polynomial.X - Polynomial.C r) ^ m).rootMultiplicity s + q'.rootMultiplicity s := by
            conv_lhs => rw [hq_fac]
            exact Polynomial.rootMultiplicity_mul (mul_ne_zero hlin_mon.ne_zero hq'_mon.ne_zero)
          have hlin_not_root : ¬((Polynomial.X - Polynomial.C r) ^ m).IsRoot s := by
            simp [Polynomial.IsRoot, sub_eq_zero, hsr, hm_pos.ne']
          rw [Polynomial.rootMultiplicity_eq_zero hlin_not_root, zero_add] at hrm_mul
          rw [← hrm_mul]; exact heven s
      obtain ⟨h', hh'_mon, hq'_sq⟩ := ih q' hq'_deg hq'_mon hq'_even
      refine ⟨(Polynomial.X - Polynomial.C r) ^ k * h',
        ((Polynomial.monic_X_sub_C r).pow k).mul hh'_mon, ?_⟩
      rw [hq_fac, hq'_sq, hmk, mul_comm 2 k, pow_mul, mul_pow]

private lemma exists_odd_rootMultiplicity_of_eval_neg (g : Polynomial ℝ)
    (hlc_pos : 0 < g.leadingCoeff) {x0 : ℝ} (hev_neg : g.eval x0 < 0) :
    ∃ α : ℂ, (g.map (algebraMap ℝ ℂ)).IsRoot α ∧
      (g.map (algebraMap ℝ ℂ)).rootMultiplicity α % 2 = 1 := by
  let gC : Polynomial ℂ := g.map (algebraMap ℝ ℂ)
  by_contra hno
  have heven : ∀ r : ℂ, gC.rootMultiplicity r % 2 = 0 := by
    intro r
    by_cases hroot : gC.IsRoot r
    · exact (Nat.mod_two_eq_zero_or_one (gC.rootMultiplicity r)).resolve_right
        (fun h1 => hno ⟨r, hroot, h1⟩)
    · rw [Polynomial.rootMultiplicity_eq_zero hroot]
  have hlcC_ne : (g.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlc_pos.ne'
  have hgC_lc : gC.leadingCoeff = (g.leadingCoeff : ℂ) := by
    dsimp [gC]; rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective]; rfl
  let q : Polynomial ℂ := Polynomial.C ((g.leadingCoeff : ℂ)⁻¹) * gC
  have hq_mon : q.Monic := by
    have hq_deg : q.natDegree = gC.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero hlcC_ne)
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hq_deg]
    dsimp only [q]
    rw [Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, hgC_lc, inv_mul_cancel₀ hlcC_ne]
  have hq_even : ∀ r : ℂ, q.rootMultiplicity r % 2 = 0 := by
    intro r
    classical
    dsimp only [q]
    rw [← Polynomial.count_roots, Polynomial.roots_C_mul _ (inv_ne_zero hlcC_ne),
        Polynomial.count_roots]
    exact heven r
  obtain ⟨h, hh_mon, hq_sq⟩ :=
    monic_eq_sq_of_all_even_roots q.natDegree q le_rfl hq_mon hq_even
  let conjP : Polynomial ℂ →+* Polynomial ℂ := Polynomial.mapRingHom (starRingEnd ℂ)
  have hconj_q : conjP q = q := by
    apply Polynomial.ext; intro n
    dsimp only [conjP, q, gC]
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  have hconj_sq : (conjP h) ^ 2 = h ^ 2 := by
    rw [← map_pow, ← hq_sq, hconj_q]
  have hdiff_mul : (conjP h - h) * (conjP h + h) = 0 := by
    linear_combination hconj_sq
  have hsum_ne : conjP h + h ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff h.natDegree) h0
    dsimp only [conjP] at hc
    rw [Polynomial.coeff_add, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero,
        show h.coeff h.natDegree = 1 from hh_mon.leadingCoeff, map_one] at hc
    norm_num at hc
  have hconj_h : conjP h = h := sub_eq_zero.mp ((mul_eq_zero.mp hdiff_mul).resolve_right hsum_ne)
  have hreal_ev : starRingEnd ℂ (h.eval (x0 : ℂ)) = h.eval (x0 : ℂ) := by
    have hev_map : ∀ p : Polynomial ℂ,
        starRingEnd ℂ (p.eval (x0 : ℂ)) = (p.map (starRingEnd ℂ)).eval (starRingEnd ℂ (x0 : ℂ)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        simp only [Polynomial.map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
      | monomial m c =>
        simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow]
    have h1 := hev_map h
    change starRingEnd ℂ (h.eval (x0 : ℂ)) = (conjP h).eval (starRingEnd ℂ (x0 : ℂ)) at h1
    rw [h1, hconj_h, Complex.conj_ofReal]
  have him0 : (h.eval (x0 : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hreal_ev
  have hev_re : h.eval (x0 : ℂ) = (((h.eval (x0 : ℂ)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him0]
  have hgC_eq : gC = Polynomial.C (g.leadingCoeff : ℂ) * h ^ 2 := by
    calc gC = Polynomial.C (g.leadingCoeff : ℂ) * (Polynomial.C ((g.leadingCoeff : ℂ)⁻¹) * gC) := by
            rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlcC_ne, map_one, one_mul]
      _ = Polynomial.C (g.leadingCoeff : ℂ) * h ^ 2 := by rw [← hq_sq]
  have hev_gC : gC.eval (x0 : ℂ) = ((g.eval x0 : ℝ) : ℂ) := by
    dsimp only [gC]
    have hmap_ev : ∀ p : Polynomial ℝ,
        (p.map (algebraMap ℝ ℂ)).eval (x0 : ℂ) = ((p.eval x0 : ℝ) : ℂ) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        simp only [Polynomial.map_add, Polynomial.eval_add, Complex.ofReal_add, ih₁, ih₂]
      | monomial m c =>
        simp only [Polynomial.map_monomial, Polynomial.eval_monomial,
          Complex.ofReal_mul, Complex.ofReal_pow]; rfl
    exact hmap_ev g
  have hev_pos_C : ((g.eval x0 : ℝ) : ℂ) =
      ((g.leadingCoeff * ((h.eval (x0 : ℂ)).re) ^ 2 : ℝ) : ℂ) := by
    rw [← hev_gC, hgC_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hev_re]
    push_cast; rfl
  have hev_eq_R : g.eval x0 = g.leadingCoeff * ((h.eval (x0 : ℂ)).re) ^ 2 :=
    Complex.ofReal_injective hev_pos_C
  have hnonneg : 0 ≤ g.eval x0 := by
    rw [hev_eq_R]; exact mul_nonneg hlc_pos.le (sq_nonneg _)
  linarith

/-! ### Bezout Smoothness Certificates at `b = 0` and `a = 0` for `K ≥ 234` -/

private noncomputable def g8aReal (K : ℝ) : Polynomial ℝ :=
  (8 * Polynomial.X ^ 2 + 3) *
    (2 * Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 + 2 * Polynomial.X + 5) ^ 2 -
    4 * Polynomial.C K * Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1) ^ 2

private noncomputable def g8bReal (K : ℝ) : Polynomial ℝ :=
  (8 * Polynomial.X ^ 2 + 3) *
    (2 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X - 3) ^ 2 -
    4 * Polynomial.C K * Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1) ^ 2

private noncomputable def g8aPoly (K : ℂ) : Polynomial ℂ :=
  (8 * Polynomial.X ^ 2 + 3) *
    (2 * Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 + 2 * Polynomial.X + 5) ^ 2 -
    4 * Polynomial.C K * Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1) ^ 2

private noncomputable def h9aPoly (K : ℂ) : Polynomial ℂ :=
  4 * Polynomial.C K * Polynomial.X ^ 4 * (Polynomial.X ^ 2 - 1) ^ 2 +
    (80 * Polynomial.X ^ 9 - 180 * Polynomial.X ^ 8 - 118 * Polynomial.X ^ 7 +
      610 * Polynomial.X ^ 6 - 98 * Polynomial.X ^ 5 - 475 * Polynomial.X ^ 4 +
      118 * Polynomial.X ^ 3 + 80 * Polynomial.X ^ 2 + 18 * Polynomial.X + 45)

private noncomputable def g8bPoly (K : ℂ) : Polynomial ℂ :=
  (8 * Polynomial.X ^ 2 + 3) *
    (2 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X - 3) ^ 2 -
    4 * Polynomial.C K * Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1) ^ 2

private noncomputable def h9bPoly (K : ℂ) : Polynomial ℂ :=
  4 * Polynomial.C K * Polynomial.X ^ 4 * (Polynomial.X ^ 2 - 1) ^ 2 +
    (-48 * Polynomial.X ^ 9 - 52 * Polynomial.X ^ 8 + 122 * Polynomial.X ^ 7 +
      322 * Polynomial.X ^ 6 + 78 * Polynomial.X ^ 5 - 283 * Polynomial.X ^ 4 -
      122 * Polynomial.X ^ 3 + 48 * Polynomial.X ^ 2 - 30 * Polynomial.X + 45)

private lemma sliceBPencil_coeff0_and_coeff1 (K : ℂ) :
    (sliceBPencil K).coeff 0 = -Polynomial.X ^ 2 * g8aPoly K ∧
      (sliceBPencil K).coeff 1 = -2 * Polynomial.X * h9aPoly K ∧
      (swapBivHom (sliceBPencil K)).coeff 0 = -Polynomial.X ^ 2 * g8bPoly K ∧
      (swapBivHom (sliceBPencil K)).coeff 1 = -2 * Polynomial.X * h9bPoly K := by
  have hev0 : ∀ F : BivPoly, F.coeff 0 = F.eval 0 := Polynomial.coeff_zero_eq_eval_zero
  have hev1 : ∀ F : BivPoly, F.coeff 1 = (Polynomial.derivative F).eval 0 := fun F => by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hev0]; unfold sliceBPencil
    rw [sliceBQ1_factored_eq, sliceBF0_factored_eq]
    simp only [bivA, bivB, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    unfold g8aPoly; ring
  · rw [hev1]; unfold sliceBPencil
    rw [sliceBQ1_factored_eq, sliceBF0_factored_eq]
    simp only [bivA, bivB, map_add, map_sub, map_neg, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_ofNat,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_ofNat, Nat.cast_ofNat]
    unfold h9aPoly; ring
  · rw [hev0]; unfold sliceBPencil
    rw [sliceBQ1_factored_eq, sliceBF0_factored_eq]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      swapBivHom_C_C, swapBivHom_bivA, swapBivHom_bivB]
    simp only [bivA, bivB, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    unfold g8bPoly; ring
  · rw [hev1]; unfold sliceBPencil
    rw [sliceBQ1_factored_eq, sliceBF0_factored_eq]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      swapBivHom_C_C, swapBivHom_bivA, swapBivHom_bivB]
    simp only [bivA, bivB, map_add, map_sub, map_neg, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_ofNat,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_ofNat, Nat.cast_ofNat]
    unfold h9bPoly; ring

private noncomputable def sb0Ev (z K : ℂ) : ℂ :=
  ((11316008595205371093750 : ℂ) + (-773940841310862448750 : ℂ) * K + (81375848241043250338 : ℂ) * K ^ 2 + (-1792324572379569758 : ℂ) * K ^ 3 + (51313028787558192 : ℂ) * K ^ 4 + (538814919371680 : ℂ) * K ^ 5 + (-24861817332736 : ℂ) * K ^ 6 + (203955634176 : ℂ) * K ^ 7) +
    ((-10811996063973193359375 : ℂ) + (1635659574304554584375 : ℂ) * K + (-45962294666715850265 : ℂ) * K ^ 2 + (2802586842835223815 : ℂ) * K ^ 3 + (-50687410087521060 : ℂ) * K ^ 4 + (1877270854248400 : ℂ) * K ^ 5 + (-34489997341120 : ℂ) * K ^ 6 + (234235576320 : ℂ) * K ^ 7) * z +
    ((34772696872253320312500 : ℂ) + (-4387925529735126267500 : ℂ) * K + (-89399956821547242012 : ℂ) * K ^ 2 + (3176300017425988132 : ℂ) * K ^ 3 + (-311500098434175448 : ℂ) * K ^ 4 + (2797227909914240 : ℂ) * K ^ 5 + (89395408385664 : ℂ) * K ^ 6 + (-1720382357504 : ℂ) * K ^ 7 + (8053063680 : ℂ) * K ^ 8) * z ^ 2 +
    ((-17459979516364013671875 : ℂ) + (6712096378829669346875 : ℂ) * K + (48904604174506509195 : ℂ) * K ^ 2 + (-2937158410579082581 : ℂ) * K ^ 3 + (436771158309388156 : ℂ) * K ^ 4 + (-9793946079555824 : ℂ) * K ^ 5 + (55081559476800 : ℂ) * K ^ 6 + (376428511232 : ℂ) * K ^ 7 + (-3221225472 : ℂ) * K ^ 8) * z ^ 3 +
    ((-95780122789021289062500 : ℂ) + (-1437378926486585032500 : ℂ) * K + (119013790727619107932 : ℂ) * K ^ 2 + (-10058701672823630692 : ℂ) * K ^ 3 + (247244805471267368 : ℂ) * K ^ 4 + (-507561203424000 : ℂ) * K ^ 5 + (-90888921810304 : ℂ) * K ^ 6 + (1525506125824 : ℂ) * K ^ 7 + (-8320450560 : ℂ) * K ^ 8) * z ^ 4 +
    ((105182354591062792968750 : ℂ) + (-4166365671376609906250 : ℂ) * K + (-72567794409916499570 : ℂ) * K ^ 2 + (9677177510108950542 : ℂ) * K ^ 3 + (-496641160936905932 : ℂ) * K ^ 4 + (10165772812085648 : ℂ) * K ^ 5 + (-69758363429440 : ℂ) * K ^ 6 + (-200183751424 : ℂ) * K ^ 7 + (3390111744 : ℂ) * K ^ 8) * z ^ 5 +
    ((10823249786735449218750 : ℂ) + (1828878845117592486250 : ℂ) * K + (-37098313750697447238 : ℂ) * K ^ 2 + (2476070041026042298 : ℂ) * K ^ 3 + (-4125420270081232 : ℂ) * K ^ 4 + (-1520263746327520 : ℂ) * K ^ 5 + (36932472999936 : ℂ) * K ^ 6 + (-376280109056 : ℂ) * K ^ 7 + (1682964480 : ℂ) * K ^ 8) * z ^ 6 +
    ((-44342938436159179687500 : ℂ) + (410559969418267925000 : ℂ) * K + (39575238501145183920 : ℂ) * K ^ 2 + (-4526543297690058256 : ℂ) * K ^ 3 + (161200349756234356 : ℂ) * K ^ 4 + (-2982086478637424 : ℂ) * K ^ 5 + (27296627505600 : ℂ) * K ^ 6 + (-91814157568 : ℂ) * K ^ 7 + (-168886272 : ℂ) * K ^ 8) * z ^ 7 +
    ((14841509614886718750000 : ℂ) + (-109371618996193550000 : ℂ) * K + (-13916282195919820720 : ℂ) * K ^ 2 + (1130955529383421520 : ℂ) * K ^ 3 + (-41706092503212480 : ℂ) * K ^ 4 + (572796808236800 : ℂ) * K ^ 5 + (-2661466588160 : ℂ) * K ^ 6 + (-3377725440 : ℂ) * K ^ 7) * z ^ 8

private noncomputable def tb0Ev (z K : ℂ) : ℂ :=
  ((-18860014325342285156250 : ℂ) + (1267896137143104081250 : ℂ) * K + (-15845638216611817230 : ℂ) * K ^ 2 + (2051702112634934770 : ℂ) * K ^ 3 + (7352693413592240 : ℂ) * K ^ 4 + (1391549280025760 : ℂ) * K ^ 5 + (12912377256960 : ℂ) * K ^ 6 + (-865241661440 : ℂ) * K ^ 7 + (8053063680 : ℂ) * K ^ 8) +
    ((10475987709818408203125 : ℂ) + (-2201336623617016008125 : ℂ) * K + (-25559051256886523117 : ℂ) * K ^ 2 + (-3101892819939920589 : ℂ) * K ^ 3 + (13120567730353948 : ℂ) * K ^ 4 + (-4403824361586544 : ℂ) * K ^ 5 + (85467467776064 : ℂ) * K ^ 6 + (-316236808192 : ℂ) * K ^ 7 + (-3221225472 : ℂ) * K ^ 8) * z +
    ((-29790925938504199218750 : ℂ) + (5831012779280313618750 : ℂ) * K + (67764054786305903230 : ℂ) * K ^ 2 + (-1734495415049609410 : ℂ) * K ^ 3 + (338414671582973000 : ℂ) * K ^ 4 + (-4058619072061920 : ℂ) * K ^ 5 + (-77999289708160 : ℂ) * K ^ 6 + (1728747089920 : ℂ) * K ^ 7 + (-8320450560 : ℂ) * K ^ 8) * z ^ 2 +
    ((145741613857177734375 : ℂ) + (-7542735204482787486875 : ℂ) * K + (16957185958891941229 : ℂ) * K ^ 2 + (-85716840419553267 : ℂ) * K ^ 3 + (-354081691247142416 : ℂ) * K ^ 4 + (9389327514219488 : ℂ) * K ^ 5 + (-62812403603968 : ℂ) * K ^ 6 + (-307659563776 : ℂ) * K ^ 7 + (3390111744 : ℂ) * K ^ 8) * z ^ 3 +
    ((67446751736876367187500 : ℂ) + (3611839455460615087500 : ℂ) * K + (-83161481785761704900 : ℂ) * K ^ 2 + (7529170142895634940 : ℂ) * K ^ 3 + (-76485470107708840 : ℂ) * K ^ 4 + (-1172066294586240 : ℂ) * K ^ 5 + (34018012553600 : ℂ) * K ^ 6 + (-323503738880 : ℂ) * K ^ 7 + (1682964480 : ℂ) * K ^ 8) * z ^ 4 +
    ((-76333494741766992187500 : ℂ) + (-401967372085614215000 : ℂ) * K + (69145894501784098384 : ℂ) * K ^ 2 + (-7395345946172231280 : ℂ) * K ^ 3 + (212864225024873332 : ℂ) * K ^ 4 + (-3143808867247984 : ℂ) * K ^ 5 + (24394731526592 : ℂ) * K ^ 6 + (-78520311040 : ℂ) * K ^ 7 + (-168886272 : ℂ) * K ^ 8) * z ^ 5 +
    ((34062835950839062500000 : ℂ) + (12297423634614300000 : ℂ) * K + (-33325438195893747360 : ℂ) * K ^ 2 + (2776342757479390560 : ℂ) * K ^ 3 + (-87737731068359040 : ℂ) * K ^ 4 + (988789230451200 : ℂ) * K ^ 5 + (-2390328084480 : ℂ) * K ^ 6 + (-20219166720 : ℂ) * K ^ 7) * z ^ 6 +
    ((-5936603845954687500000 : ℂ) + (43748647598477420000 : ℂ) * K + (5566512878367928288 : ℂ) * K ^ 2 + (-452382211753368608 : ℂ) * K ^ 3 + (16682437001284992 : ℂ) * K ^ 4 + (-229118723294720 : ℂ) * K ^ 5 + (1064586635264 : ℂ) * K ^ 6 + (1351090176 : ℂ) * K ^ 7) * z ^ 7

private noncomputable def rb0Real (K : ℝ) : ℝ :=
  let u : ℝ := K - 234
  (2223344392589334128108468198400 : ℝ) +
    (80556748925104233455492313600 : ℝ) * u +
    (1274356271237569542674803200 : ℝ) * u ^ 2 +
    (11488451467877347121702400 : ℝ) * u ^ 3 +
    (64525717867645349107200 : ℝ) * u ^ 4 +
    (231140226426816000000 : ℝ) * u ^ 5 +
    (515596886596608000 : ℝ) * u ^ 6 +
    (654750882201600 : ℝ) * u ^ 7 +
    (362387865600 : ℝ) * u ^ 8

private noncomputable def sa0Ev (z K : ℂ) : ℂ :=
  ((360993138095055633750 : ℂ) + (94132548626819814450 : ℂ) * K + (9658054857227203650 : ℂ) * K ^ 2 + (341003787490142850 : ℂ) * K ^ 3 + (-2620193260896720 : ℂ) * K ^ 4 + (-196478489003616 : ℂ) * K ^ 5 + (7868815825920 : ℂ) * K ^ 6 + (17124556800 : ℂ) * K ^ 7) +
    ((326889582714263570625 : ℂ) + (84027156965761148775 : ℂ) * K + (11575640121886913175 : ℂ) * K ^ 2 + (383197512649666455 : ℂ) * K ^ 3 + (-13044097873494180 : ℂ) * K ^ 4 + (-383445061267248 : ℂ) * K ^ 5 + (22073003634240 : ℂ) * K ^ 6 + (-246463119360 : ℂ) * K ^ 7) * z +
    ((899166741293231086500 : ℂ) + (302423114124653560740 : ℂ) * K + (36084196325552018420 : ℂ) * K ^ 2 + (843091726693479860 : ℂ) * K ^ 3 + (-47348627638464792 : ℂ) * K ^ 4 + (-563981021186688 : ℂ) * K ^ 5 + (70077678410368 : ℂ) * K ^ 6 + (-1255931084800 : ℂ) * K ^ 7 + (8053063680 : ℂ) * K ^ 8) * z ^ 2 +
    ((434909712212774290125 : ℂ) + (156038752552995183915 : ℂ) * K + (11882522992213601275 : ℂ) * K ^ 2 + (-190086580832768133 : ℂ) * K ^ 3 + (-31394871981601924 : ℂ) * K ^ 4 + (268199507437584 : ℂ) * K ^ 5 + (28304906830400 : ℂ) * K ^ 6 + (-840903737344 : ℂ) * K ^ 7 + (5368709120 : ℂ) * K ^ 8) * z ^ 3 +
    ((-1586124904066417599300 : ℂ) + (-491791119131483316180 : ℂ) * K + (-58354133046606184260 : ℂ) * K ^ 2 + (-1596455200471973508 : ℂ) * K ^ 3 + (62302349088189480 : ℂ) * K ^ 4 + (1142026652056320 : ℂ) * K ^ 5 + (-99882016183680 : ℂ) * K ^ 6 + (1474437918720 : ℂ) * K ^ 7 + (-8320450560 : ℂ) * K ^ 8) * z ^ 4 +
    ((-1868222981994455603250 : ℂ) + (-579949981871005377450 : ℂ) * K + (-61545231729819963730 : ℂ) * K ^ 2 + (-1272085347244666514 : ℂ) * K ^ 3 + (78384169160951924 : ℂ) * K ^ 4 + (831924920069520 : ℂ) * K ^ 5 + (-104214197249600 : ℂ) * K ^ 6 + (1714345598208 : ℂ) * K ^ 7 + (-8127447040 : ℂ) * K ^ 8) * z ^ 5 +
    ((-354870561709072991250 : ℂ) + (-130301107557317373510 : ℂ) * K + (-16560485511042551030 : ℂ) * K ^ 2 + (-896618245508414390 : ℂ) * K ^ 3 + (-12613293490664208 : ℂ) * K ^ 4 + (422689850104608 : ℂ) * K ^ 5 + (2365606298624 : ℂ) * K ^ 6 + (-539013140480 : ℂ) * K ^ 7 + (1682964480 : ℂ) * K ^ 8) * z ^ 6 +
    ((420947161744966528500 : ℂ) + (116816088674636906760 : ℂ) * K + (10052692484400677680 : ℂ) * K ^ 2 + (-161573903576172048 : ℂ) * K ^ 3 + (-34477085492181580 : ℂ) * K ^ 4 + (-6070051015536 : ℂ) * K ^ 5 + (34615906758080 : ℂ) * K ^ 6 + (-854919503104 : ℂ) * K ^ 7 + (2758737920 : ℂ) * K ^ 8) * z ^ 7 +
    ((244982809434852442800 : ℂ) + (79609341043743080400 : ℂ) * K + (9233956079045760720 : ℂ) * K ^ 2 + (318740264265428688 : ℂ) * K ^ 3 + (-4755665525515200 : ℂ) * K ^ 4 + (-199674878720256 : ℂ) * K ^ 5 + (9586324036608 : ℂ) * K ^ 6 + (-33104855040 : ℂ) * K ^ 7) * z ^ 8

private noncomputable def ta0Ev (z K : ℂ) : ℂ :=
  ((-216595882857033380250 : ℂ) + (-64019680049682977310 : ℂ) * K + (-7864947321189414030 : ℂ) * K ^ 2 + (-417155503637256270 : ℂ) * K ^ 3 + (-1186672118601552 : ℂ) * K ^ 4 + (529065183051936 : ℂ) * K ^ 5 + (-235117716480 : ℂ) * K ^ 6 + (-492640665600 : ℂ) * K ^ 7 + (8053063680 : ℂ) * K ^ 8) +
    ((-51736494390535888875 : ℂ) + (-17790041977789489245 : ℂ) * K + (-4462238401476661005 : ℂ) * K ^ 2 + (-235219146689189773 : ℂ) * K ^ 3 + (4939189369644764 : ℂ) * K ^ 4 + (425594367592080 : ℂ) * K ^ 5 + (-7105494664128 : ℂ) * K ^ 6 + (-166849593344 : ℂ) * K ^ 7 + (5368709120 : ℂ) * K ^ 8) * z +
    ((-322105858547419871550 : ℂ) + (-88471265643811521090 : ℂ) * K + (-5046919738638231810 : ℂ) * K ^ 2 + (720013986950692734 : ℂ) * K ^ 3 + (54590718074721096 : ℂ) * K ^ 4 + (-350894461461984 : ℂ) * K ^ 5 + (-51585040146048 : ℂ) * K ^ 6 + (1658672394240 : ℂ) * K ^ 7 + (-8320450560 : ℂ) * K ^ 8) * z ^ 2 +
    ((263812722183864469575 : ℂ) + (108600825759417929925 : ℂ) * K + (22166042563488409805 : ℂ) * K ^ 2 + (1889435683475955853 : ℂ) * K ^ 3 + (46034485251227120 : ℂ) * K ^ 4 + (-1188646427106336 : ℂ) * K ^ 5 + (-20381598185984 : ℂ) * K ^ 6 + (1610834189568 : ℂ) * K ^ 7 + (-8127447040 : ℂ) * K ^ 8) * z ^ 3 +
    ((903912819702892807500 : ℂ) + (276078905774285594220 : ℂ) * K + (32688452519307053340 : ℂ) * K ^ 2 + (943542341946550620 : ℂ) * K ^ 3 + (-32524301498901288 : ℂ) * K ^ 4 + (-753573231520128 : ℂ) * K ^ 5 + (52074116856192 : ℂ) * K ^ 6 + (-617418608640 : ℂ) * K ^ 7 + (1682964480 : ℂ) * K ^ 8) * z ^ 4 +
    ((1132650254959495794900 : ℂ) + (346865886279956209320 : ℂ) * K + (37815852607525708240 : ℂ) * K ^ 2 + (862496255511616656 : ℂ) * K ^ 3 + (-46633081327278412 : ℂ) * K ^ 4 + (-667171848165744 : ℂ) * K ^ 5 + (63381046218176 : ℂ) * K ^ 6 + (-920445017344 : ℂ) * K ^ 7 + (2758737920 : ℂ) * K ^ 8) * z ^ 5 +
    ((593665030996733584800 : ℂ) + (193210595418699231840 : ℂ) * K + (22923480037477983840 : ℂ) * K ^ 2 + (812560850790919776 : ℂ) * K ^ 3 + (-11353614929311104 : ℂ) * K ^ 4 + (-523390463792640 : ℂ) * K ^ 5 + (24233414178816 : ℂ) * K ^ 6 + (-79673425920 : ℂ) * K ^ 7) * z ^ 6 +
    ((163321872956568295200 : ℂ) + (53072894029162053600 : ℂ) * K + (6155970719363840480 : ℂ) * K ^ 2 + (212493509510285792 : ℂ) * K ^ 3 + (-3170443683676800 : ℂ) * K ^ 4 + (-133116585813504 : ℂ) * K ^ 5 + (6390882691072 : ℂ) * K ^ 6 + (-22069903360 : ℂ) * K ^ 7) * z ^ 7

private noncomputable def ra0Real (K : ℝ) : ℝ :=
  let u : ℝ := K - 234
  (2469371012260094017323970255872 : ℝ) +
    (87545920397050030994795819520 : ℝ) * u +
    (1357410673629920221254167040 : ℝ) * u ^ 2 +
    (12021649012389525783897600 : ℝ) * u ^ 3 +
    (66509320425188852897280 : ℝ) * u ^ 4 +
    (235363686223845224448 : ℝ) * u ^ 5 +
    (520248164043939840 : ℝ) * u ^ 6 +
    (656683617484800 : ℝ) * u ^ 7 +
    (362387865600 : ℝ) * u ^ 8

set_option maxHeartbeats 1600000 in
private lemma bezout_b0_eval (z : ℂ) (K : ℝ) :
    sb0Ev z (K : ℂ) * (g8aPoly (K : ℂ)).eval z +
      tb0Ev z (K : ℂ) * (h9aPoly (K : ℂ)).eval z = (rb0Real K : ℂ) := by
  unfold sb0Ev tb0Ev g8aPoly h9aPoly rb0Real
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
private lemma bezout_a0_eval (z : ℂ) (K : ℝ) :
    sa0Ev z (K : ℂ) * (g8bPoly (K : ℂ)).eval z +
      ta0Ev z (K : ℂ) * (h9bPoly (K : ℂ)).eval z = (ra0Real K : ℂ) := by
  unfold sa0Ev ta0Ev g8bPoly h9bPoly ra0Real
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  push_cast
  ring

private lemma rb0Real_pos {K : ℝ} (hK : 234 ≤ K) : 0 < rb0Real K := by
  unfold rb0Real
  have hu : 0 ≤ K - 234 := by linarith
  dsimp only
  positivity

private lemma ra0Real_pos {K : ℝ} (hK : 234 ≤ K) : 0 < ra0Real K := by
  unfold ra0Real
  have hu : 0 ≤ K - 234 := by linarith
  dsimp only
  positivity

private lemma exists_smooth_odd_root_g8a {K : ℝ} (hK : 234 ≤ K) :
    ∃ a3 : ℂ,
      (g8aPoly (K : ℂ)).IsRoot a3 ∧
      (g8aPoly (K : ℂ)).rootMultiplicity a3 % 2 = 1 ∧
      a3 ≠ 0 ∧ a3 ≠ 1 ∧ a3 ≠ -1 ∧
      (h9aPoly (K : ℂ)).eval a3 ≠ 0 := by
  have hmap : (g8aReal K).map (algebraMap ℝ ℂ) = g8aPoly (K : ℂ) := by
    unfold g8aReal g8aPoly
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat]
    rfl
  have hlc : (g8aReal K).leadingCoeff = 32 := by
    have hexp : g8aReal K =
        Polynomial.C 32 * Polynomial.X ^ 8 +
        (Polynomial.C (-160) * Polynomial.X ^ 7 +
         Polynomial.C (276 - 4 * K) * Polynomial.X ^ 6 +
         Polynomial.C (-60) * Polynomial.X ^ 5 +
         Polynomial.C (8 * K - 269) * Polynomial.X ^ 4 +
         Polynomial.C 160 * Polynomial.X ^ 3 +
         Polynomial.C (62 - 4 * K) * Polynomial.X ^ 2 +
         Polynomial.C 60 * Polynomial.X + Polynomial.C 75) := by
      unfold g8aReal; simp only [map_sub, map_mul, map_neg, map_ofNat]; ring
    have hc8 : (g8aReal K).coeff 8 = 32 := by
      rw [hexp]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    have hdeg_le : (g8aReal K).natDegree ≤ 8 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs <;> first | omega | ring
    have hdeg : (g8aReal K).natDegree = 8 :=
      le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hc8]; norm_num))
    rw [Polynomial.leadingCoeff, hdeg, hc8]
  have hev2 : (g8aReal K).eval 2 < 0 := by
    unfold g8aReal
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    linarith
  obtain ⟨a3, hroot, hodd⟩ :=
    exists_odd_rootMultiplicity_of_eval_neg (g8aReal K) (by rw [hlc]; norm_num) hev2
  rw [hmap] at hroot hodd
  have ha0 : a3 ≠ 0 := by
    rintro rfl
    have : (g8aPoly (K : ℂ)).eval 0 = 0 := hroot
    unfold g8aPoly at this; simp at this
  have ha1 : a3 ≠ 1 := by
    rintro rfl
    have : (g8aPoly (K : ℂ)).eval 1 = 0 := hroot
    unfold g8aPoly at this; simp at this; norm_num at this
  have ham1 : a3 ≠ -1 := by
    rintro rfl
    have : (g8aPoly (K : ℂ)).eval (-1) = 0 := hroot
    unfold g8aPoly at this; simp at this; norm_num at this
  have hh9 : (h9aPoly (K : ℂ)).eval a3 ≠ 0 := by
    intro hh0
    have hb := bezout_b0_eval a3 K
    have hg0 : (g8aPoly (K : ℂ)).eval a3 = 0 := hroot
    rw [hg0, hh0, mul_zero, mul_zero, add_zero] at hb
    exact (Complex.ofReal_ne_zero.mpr (rb0Real_pos hK).ne') hb.symm
  exact ⟨a3, hroot, hodd, ha0, ha1, ham1, hh9⟩

private lemma exists_smooth_odd_root_g8b {K : ℝ} (hK : 234 ≤ K) :
    ∃ b4 : ℂ,
      (g8bPoly (K : ℂ)).IsRoot b4 ∧
      (g8bPoly (K : ℂ)).rootMultiplicity b4 % 2 = 1 ∧
      b4 ≠ 0 ∧ b4 ≠ 1 ∧ b4 ≠ -1 ∧
      (h9bPoly (K : ℂ)).eval b4 ≠ 0 := by
  have hmap : (g8bReal K).map (algebraMap ℝ ℂ) = g8bPoly (K : ℂ) := by
    unfold g8bReal g8bPoly
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat]
    rfl
  have hlc : (g8bReal K).leadingCoeff = 32 := by
    have hexp : g8bReal K =
        Polynomial.C 32 * Polynomial.X ^ 8 +
        (Polynomial.C 96 * Polynomial.X ^ 7 +
         Polynomial.C (148 - 4 * K) * Polynomial.X ^ 6 +
         Polynomial.C 36 * Polynomial.X ^ 5 +
         Polynomial.C (8 * K - 61) * Polynomial.X ^ 4 +
         Polynomial.C (-96) * Polynomial.X ^ 3 +
         Polynomial.C (30 - 4 * K) * Polynomial.X ^ 2 +
         Polynomial.C (-36) * Polynomial.X + Polynomial.C 27) := by
      unfold g8bReal; simp only [map_sub, map_mul, map_neg, map_ofNat]; ring
    have hc8 : (g8bReal K).coeff 8 = 32 := by
      rw [hexp]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    have hdeg_le : (g8bReal K).natDegree ≤ 8 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs <;> first | omega | ring
    have hdeg : (g8bReal K).natDegree = 8 :=
      le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hc8]; norm_num))
    rw [Polynomial.leadingCoeff, hdeg, hc8]
  have hevm2 : (g8bReal K).eval (-2) < 0 := by
    unfold g8bReal
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    linarith
  obtain ⟨b4, hroot, hodd⟩ :=
    exists_odd_rootMultiplicity_of_eval_neg (g8bReal K) (by rw [hlc]; norm_num) hevm2
  rw [hmap] at hroot hodd
  have hb0 : b4 ≠ 0 := by
    rintro rfl
    have : (g8bPoly (K : ℂ)).eval 0 = 0 := hroot
    unfold g8bPoly at this; simp at this
  have hb1 : b4 ≠ 1 := by
    rintro rfl
    have : (g8bPoly (K : ℂ)).eval 1 = 0 := hroot
    unfold g8bPoly at this; simp at this; norm_num at this
  have hbm1 : b4 ≠ -1 := by
    rintro rfl
    have : (g8bPoly (K : ℂ)).eval (-1) = 0 := hroot
    unfold g8bPoly at this; simp at this; norm_num at this
  have hh9 : (h9bPoly (K : ℂ)).eval b4 ≠ 0 := by
    intro hh0
    have hb := bezout_a0_eval b4 K
    have hg0 : (g8bPoly (K : ℂ)).eval b4 = 0 := hroot
    rw [hg0, hh0, mul_zero, mul_zero, add_zero] at hb
    exact (Complex.ofReal_ne_zero.mpr (ra0Real_pos hK).ne') hb.symm
  exact ⟨b4, hroot, hodd, hb0, hb1, hbm1, hh9⟩

/-! ### PowerSeries Branches at `P_1, P_2, P_3, P_4` & Non-Squareness of `∏_{j ∈ S} H_j` -/

noncomputable def bivH : Fin 4 → BivPoly
  | 0 => 2 * (bivA + 1) * (bivB + 1) * (bivA + bivB)
  | 1 => 2 * (bivA - 1) * (bivB - 1) * (bivA + bivB)
  | 2 => bivA * bivB
  | 3 => bivI * bivA * (bivA + bivB)

private noncomputable def innerShiftPS (a0 : ℂ) : Polynomial ℂ →+* PowerSeries ℂ :=
  Polynomial.coeToPowerSeries.ringHom.comp
    (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C a0 + Polynomial.X))

private lemma innerShiftPS_X (a0 : ℂ) :
    innerShiftPS a0 Polynomial.X = PowerSeries.C a0 + PowerSeries.X := by
  simp [innerShiftPS]

private lemma innerShiftPS_C (a0 c : ℂ) :
    innerShiftPS a0 (Polynomial.C c) = PowerSeries.C c := by
  simp [innerShiftPS]

private lemma constantCoeff_innerShiftPS (a0 : ℂ) (p : Polynomial ℂ) :
    PowerSeries.constantCoeff (innerShiftPS a0 p) = p.eval a0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, Polynomial.eval_add, ih₁, ih₂]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        innerShiftPS_C, innerShiftPS_X, map_mul, map_pow, map_add,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero,
        PowerSeries.constantCoeff_C,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma innerShiftPS_ne_zero (a0 : ℂ) {p : Polynomial ℂ} (hp : p ≠ 0) :
    innerShiftPS a0 p ≠ 0 := by
  dsimp only [innerShiftPS]
  change (((p.eval₂ Polynomial.C (Polynomial.C a0 + Polynomial.X) : Polynomial ℂ) : PowerSeries ℂ)) ≠ 0
  rw [ne_eq, Polynomial.coe_eq_zero_iff]
  intro h0
  let sh : ℂ → Polynomial ℂ →+* Polynomial ℂ := fun c =>
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c + Polynomial.X)
  have hcomp_id : (sh (-a0)).comp (sh a0) = RingHom.id (Polynomial ℂ) := by
    apply Polynomial.ringHom_ext'
    · ext c; simp [sh]
    · simp [sh]
  have hp_eq : (sh (-a0)) ((sh a0) p) = p := DFunLike.congr_fun hcomp_id p
  have hsh0 : (sh a0) p = 0 := h0
  rw [hsh0, map_zero] at hp_eq
  exact hp hp_eq.symm

private lemma order_eq_zero_of_constantCoeff_ne_zero {φ : PowerSeries ℂ}
    (h : PowerSeries.constantCoeff φ ≠ 0) : φ.order = 0 :=
  not_ne_iff.mp (fun hne => h (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hne))

private lemma order_innerShiftPS (a0 : ℂ) {p : Polynomial ℂ} (hp : p ≠ 0) :
    (innerShiftPS a0 p).order = (p.rootMultiplicity a0 : ℕ∞) := by
  let m := p.rootMultiplicity a0
  obtain ⟨r, hr_fac⟩ := Polynomial.pow_rootMultiplicity_dvd p a0
  have hm_def : p.rootMultiplicity a0 = m := rfl
  rw [hm_def] at hr_fac
  have hnot_root : ¬r.IsRoot a0 := by
    intro hroot
    rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨r', hr'⟩
    exact Polynomial.pow_rootMultiplicity_not_dvd hp a0
      ⟨r', by rw [pow_succ, hm_def, hr_fac, hr']; ring⟩
  conv_lhs => rw [hr_fac]
  rw [map_mul, map_pow, map_sub, innerShiftPS_X, innerShiftPS_C, add_sub_cancel_left,
      PowerSeries.order_mul, PowerSeries.order_X_pow]
  have hr_ord0 : (innerShiftPS a0 r).order = 0 := by
    refine order_eq_zero_of_constantCoeff_ne_zero ?_
    rw [constantCoeff_innerShiftPS]
    exact hnot_root
  rw [hr_ord0, add_zero]

private lemma poly_mod_X_sq {R : Type*} [CommRing R] (F : Polynomial R) :
    ∃ Q : Polynomial R,
      F = Polynomial.C (F.coeff 0) + Polynomial.C (F.coeff 1) * Polynomial.X +
        Polynomial.X ^ 2 * Q := by
  induction F using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rcases ihp with ⟨Qp, hp⟩
    rcases ihq with ⟨Qq, hq⟩
    refine ⟨Qp + Qq, ?_⟩
    simp only [Polynomial.coeff_add, map_add]
    conv_lhs => rw [hp, hq]
    ring
  | monomial n c =>
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ n1 =>
      cases n1 with
      | zero =>
        refine ⟨0, ?_⟩
        simp [← Polynomial.C_mul_X_pow_eq_monomial]
      | succ n2 =>
        refine ⟨Polynomial.monomial n2 c, ?_⟩
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
        have hc0 : (Polynomial.C c * Polynomial.X ^ (n2 + 1 + 1)).coeff 0 = 0 := by
          simp [Polynomial.coeff_X_pow]
        have hc1 : (Polynomial.C c * Polynomial.X ^ (n2 + 1 + 1)).coeff 1 = 0 := by
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [hc0, hc1, map_zero, zero_mul, add_zero, zero_add]
        ring

private lemma exists_local_branch_at_inner {F : BivPoly} (hF_irr : Irreducible F)
    (hF_deg : 1 ≤ F.natDegree) (a0 b0 : ℂ)
    (hF0 : evalBiv a0 b0 F = 0)
    (hdF0 : evalBiv a0 b0 (derivB F) ≠ 0) :
    ∃ (β : PowerSeries ℂ),
      PowerSeries.constantCoeff β = b0 ∧
      let ψ : BivPoly →+* PowerSeries ℂ := Polynomial.eval₂RingHom (innerShiftPS a0) β
      RingHom.ker ψ = Ideal.span {F} ∧
      ψ bivA = PowerSeries.C a0 + PowerSeries.X ∧
      ψ bivB = β ∧
      ∀ c : ℂ, ψ (Polynomial.C (Polynomial.C c)) = PowerSeries.C c := by
  let fPS : Polynomial (PowerSeries ℂ) := F.map (innerShiftPS a0)
  have hcc_eval : ∀ G : BivPoly,
      PowerSeries.constantCoeff ((G.map (innerShiftPS a0)).eval (PowerSeries.C b0)) =
        evalBiv a0 b0 G := by
    intro G
    induction G using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [Polynomial.map_add, Polynomial.eval_add, map_add, ihp, ihq]
    | monomial n p =>
      simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow,
        constantCoeff_innerShiftPS, PowerSeries.constantCoeff_C]
      unfold evalBiv
      simp [Polynomial.eval_monomial]
  have hfPS0 : PowerSeries.constantCoeff (fPS.eval (PowerSeries.C b0)) = 0 := by
    dsimp only [fPS]; rw [hcc_eval]; exact hF0
  have hdfPS0 : PowerSeries.constantCoeff (fPS.derivative.eval (PowerSeries.C b0)) ≠ 0 := by
    have hder_map : fPS.derivative = (derivB F).map (innerShiftPS a0) := by
      dsimp only [fPS, derivB]; exact Polynomial.derivative_map F (innerShiftPS a0)
    rw [hder_map, hcc_eval]; exact hdF0
  obtain ⟨β, hβ_cc, hβ_root⟩ := exists_powerSeries_root_of_simple fPS b0 hfPS0 hdfPS0
  let ψ : BivPoly →+* PowerSeries ℂ := Polynomial.eval₂RingHom (innerShiftPS a0) β
  have hψF : ψ F = 0 := by
    dsimp only [ψ]
    rw [Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map]; exact hβ_root
  have hψC : ∀ p : Polynomial ℂ, p ≠ 0 → ψ (Polynomial.C p) ≠ 0 := by
    intro p hp
    dsimp only [ψ]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact innerShiftPS_ne_zero a0 hp
  have hker := ker_eq_span_of_irreducible_of_disjoint_C hF_irr hF_deg ψ hψF hψC
  refine ⟨β, hβ_cc, hker, ?_, ?_, ?_⟩
  · unfold bivA; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, innerShiftPS_X]
  · unfold bivB; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  · intro c; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, innerShiftPS_C]

private lemma order_parity_of_sq_relation {F : BivPoly} (ψ : BivPoly →+* PowerSeries ℂ)
    (hker : RingHom.ker ψ = Ideal.span {F})
    (o : Fin 4 → ℕ) (ho : ∀ j : Fin 4, (ψ (bivH j)).order = (o j : ℕ∞))
    {S : Finset (Fin 4)} {N D : BivPoly} (hD : ¬(F ∣ D))
    (hrel : F ∣ D ^ 2 * (∏ j ∈ S, bivH j) - N ^ 2) :
    (∑ j ∈ S, o j) % 2 = 0 := by
  have hψD_ne : ψ D ≠ 0 := fun h0 =>
    hD (Ideal.mem_span_singleton.mp (hker ▸ RingHom.mem_ker.mpr h0))
  have hψ_eq : (ψ D) ^ 2 * (∏ j ∈ S, ψ (bivH j)) = (ψ N) ^ 2 := by
    have h0 : ψ (D ^ 2 * (∏ j ∈ S, bivH j) - N ^ 2) = 0 :=
      RingHom.mem_ker.mp (hker.symm ▸ Ideal.mem_span_singleton.mpr hrel)
    rw [map_sub, map_mul, map_pow, map_prod, map_pow] at h0
    exact sub_eq_zero.mp h0
  have hH_ne : ∀ j : Fin 4, ψ (bivH j) ≠ 0 := fun j =>
    PowerSeries.order_eq_top.not.mp (by rw [ho j]; exact ENat.natCast_ne_top _)
  have hprod_ne : (∏ j ∈ S, ψ (bivH j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hH_ne j
  have hlhs_ne : (ψ D) ^ 2 * (∏ j ∈ S, ψ (bivH j)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hψD_ne) hprod_ne
  have hψN_ne : ψ N ≠ 0 := fun h0 => hlhs_ne (by rw [hψ_eq, h0, zero_pow (by decide)])
  have hd_fin : (ψ D).order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hψD_ne
  have hn_fin : (ψ N).order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hψN_ne
  let od : ℕ := (ψ D).order.toNat
  let on_ : ℕ := (ψ N).order.toNat
  have hod : (ψ D).order = (od : ℕ∞) := (ENat.natCast_toNat hd_fin).symm
  have hon : (ψ N).order = (on_ : ℕ∞) := (ENat.natCast_toNat hn_fin).symm
  have hord := congrArg PowerSeries.order hψ_eq
  rw [PowerSeries.order_mul, PowerSeries.order_pow, PowerSeries.order_prod,
      PowerSeries.order_pow, hod, hon] at hord
  simp only [ho, nsmul_eq_mul, Nat.cast_ofNat] at hord
  have hord_nat : 2 * od + ∑ j ∈ S, o j = 2 * on_ := by
    have hcast : (((2 * od + ∑ j ∈ S, o j : ℕ) : ℕ∞)) = (((2 * on_ : ℕ) : ℕ∞)) := by
      push_cast; exact hord
    exact ENat.natCast_inj.mp hcast
  omega

private noncomputable def evA (a0 : ℂ) : BivPoly →+* Polynomial ℂ :=
  Polynomial.mapRingHom (Polynomial.evalRingHom a0)

private lemma evA_bivA (a0 : ℂ) : evA a0 bivA = Polynomial.C a0 := by
  simp [evA, bivA]

private lemma evA_bivB (a0 : ℂ) : evA a0 bivB = Polynomial.X := by
  simp [evA, bivB]

private lemma evA_C_C (a0 c : ℂ) : evA a0 (Polynomial.C (Polynomial.C c)) = Polynomial.C c := by
  simp [evA]

private lemma evalBiv_eq_evA (a0 b0 : ℂ) (F : BivPoly) :
    evalBiv a0 b0 F = (evA a0 F).eval b0 := rfl

private lemma evalBiv_derivB_eq_evA (a0 b0 : ℂ) (F : BivPoly) :
    evalBiv a0 b0 (derivB F) = (Polynomial.derivative (evA a0 F)).eval b0 := by
  change ((Polynomial.derivative F).map (Polynomial.evalRingHom a0)).eval b0 =
    (Polynomial.derivative (F.map (Polynomial.evalRingHom a0))).eval b0
  rw [Polynomial.derivative_map]

private lemma evA_sliceBPencil_one_and_neg_one (K : ℂ) :
    evA 1 (sliceBPencil K) =
      -16 * (Polynomial.X - 1) ^ 4 * (Polynomial.X + 1) ^ 4 *
        (11 * Polynomial.X ^ 2 + 10 * Polynomial.X + 11) ∧
    evA (-1) (sliceBPencil K) =
      -16 * (Polynomial.X - 1) ^ 4 * (Polynomial.X + 1) ^ 4 *
        (11 * Polynomial.X ^ 2 - 10 * Polynomial.X + 11) := by
  constructor
  · unfold sliceBPencil
    rw [sliceBQ1_factored_eq, sliceBF0_factored_eq]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      evA_bivA, evA_bivB, evA_C_C]
    ring
  · unfold sliceBPencil
    rw [sliceBQ1_factored_eq, sliceBF0_factored_eq]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      evA_bivA, evA_bivB, evA_C_C]
    ring

private lemma exists_axis_branch_order {F : BivPoly} (hF_irr : Irreducible F)
    (hF_deg : 1 ≤ F.natDegree) {g8 h9 : Polynomial ℂ} {z0 : ℂ}
    (hc0 : F.coeff 0 = -Polynomial.X ^ 2 * g8)
    (hc1 : F.coeff 1 = -2 * Polynomial.X * h9)
    (hg8_0 : g8.eval 0 ≠ 0)
    (hroot : g8.IsRoot z0) (hz0 : z0 ≠ 0) (hh9 : h9.eval z0 ≠ 0) :
    ∃ (β : PowerSeries ℂ),
      PowerSeries.constantCoeff β = 0 ∧
      β.order = (g8.rootMultiplicity z0 : ℕ∞) ∧
      let ψ : BivPoly →+* PowerSeries ℂ := Polynomial.eval₂RingHom (innerShiftPS z0) β
      RingHom.ker ψ = Ideal.span {F} ∧
      ψ bivA = PowerSeries.C z0 + PowerSeries.X ∧
      ψ bivB = β ∧
      ∀ c : ℂ, ψ (Polynomial.C (Polynomial.C c)) = PowerSeries.C c := by
  have hF0 : evalBiv z0 0 F = 0 := by
    rw [evalBiv_eq_evA, ← Polynomial.coeff_zero_eq_eval_zero,
        evA, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
        hc0, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X,
        show g8.eval z0 = 0 from hroot, mul_zero]
  have hdF0 : evalBiv z0 0 (derivB F) ≠ 0 := by
    rw [evalBiv_derivB_eq_evA, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
        evA, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
        Nat.zero_add, Nat.cast_zero, zero_add, mul_one, hc1]
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_X]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hz0) hh9
  obtain ⟨β, hβ_cc, hker, hψA, hψB, hψC⟩ :=
    exists_local_branch_at_inner hF_irr hF_deg z0 0 hF0 hdF0
  let ψ : BivPoly →+* PowerSeries ℂ := Polynomial.eval₂RingHom (innerShiftPS z0) β
  obtain ⟨Q, hQ_mod⟩ := poly_mod_X_sq F
  have hψF0 : ψ F = 0 := RingHom.mem_ker.mp (hker.symm ▸ Ideal.mem_span_singleton_self F)
  have hψ_mod := congrArg ψ hQ_mod
  have hψ_c : ∀ p : Polynomial ℂ, ψ (Polynomial.C p) = innerShiftPS z0 p := fun p => by
    dsimp only [ψ]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hψ_X : ψ Polynomial.X = β := hψB
  rw [hψF0, map_add, map_add, map_mul, map_mul, map_pow, hψ_c, hψ_c, hψ_X] at hψ_mod
  have hrel_β : innerShiftPS z0 (-F.coeff 0) =
      β * (innerShiftPS z0 (F.coeff 1) + β * ψ Q) := by
    rw [map_neg]
    linear_combination hψ_mod
  have hg8_ne : g8 ≠ 0 := fun h0 => hg8_0 (by rw [h0, Polynomial.eval_zero])
  have hlhs_ord : (innerShiftPS z0 (-F.coeff 0)).order = (g8.rootMultiplicity z0 : ℕ∞) := by
    have hneg_c0 : -F.coeff 0 = Polynomial.X ^ 2 * g8 := by rw [hc0]; ring
    rw [hneg_c0, map_mul, PowerSeries.order_mul, order_innerShiftPS z0 hg8_ne]
    have hx2_ord : (innerShiftPS z0 (Polynomial.X ^ 2)).order = 0 := by
      refine order_eq_zero_of_constantCoeff_ne_zero ?_
      rw [constantCoeff_innerShiftPS, Polynomial.eval_pow, Polynomial.eval_X]
      exact pow_ne_zero 2 hz0
    rw [hx2_ord, zero_add]
  have hrhs_unit_ord : (innerShiftPS z0 (F.coeff 1) + β * ψ Q).order = 0 := by
    refine order_eq_zero_of_constantCoeff_ne_zero ?_
    rw [map_add, map_mul, constantCoeff_innerShiftPS, hβ_cc, zero_mul, add_zero, hc1]
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_X]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hz0) hh9
  have hβ_ord : β.order = (g8.rootMultiplicity z0 : ℕ∞) := by
    have hord := congrArg PowerSeries.order hrel_β
    rw [hlhs_ord, PowerSeries.order_mul, hrhs_unit_ord, add_zero] at hord
    exact hord.symm
  exact ⟨β, hβ_cc, hβ_ord, hker, hψA, hψB, hψC⟩

private lemma irreducible_swapBivHom {F : BivPoly} (h : Irreducible F) :
    Irreducible (swapBivHom F) := by
  refine ⟨fun hu => h.not_isUnit ?_, fun a b hab => ?_⟩
  · rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
    refine isUnit_iff_exists_inv.mpr ⟨swapBivHom v, ?_⟩
    rw [← swapBivHom_involutive F, ← map_mul, hv, map_one]
  · have hF_ab : F = swapBivHom a * swapBivHom b := by
      rw [← swapBivHom_involutive F, hab, map_mul]
    rcases h.isUnit_or_isUnit hF_ab with hua | hub
    · left
      rcases isUnit_iff_exists_inv.mp hua with ⟨v, hv⟩
      refine isUnit_iff_exists_inv.mpr ⟨swapBivHom v, ?_⟩
      rw [← swapBivHom_involutive a, ← map_mul, hv, map_one]
    · right
      rcases isUnit_iff_exists_inv.mp hub with ⟨v, hv⟩
      refine isUnit_iff_exists_inv.mpr ⟨swapBivHom v, ?_⟩
      rw [← swapBivHom_involutive b, ← map_mul, hv, map_one]

private lemma no_subset_H_sq_mod_sliceBPencil {K : ℝ} (hK : 234 ≤ K)
    {S : Finset (Fin 4)} (hS : S.Nonempty) {N D : BivPoly}
    (hD : ¬(sliceBPencil (K : ℂ) ∣ D)) :
    ¬(sliceBPencil (K : ℂ) ∣ D ^ 2 * (∏ j ∈ S, bivH j) - N ^ 2) := by
  intro hrel
  have hKC_ne : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hirr : Irreducible (sliceBPencil (K : ℂ)) := irreducible_sliceBPencil (K : ℂ) hKC_ne
  have hdeg : 1 ≤ (sliceBPencil (K : ℂ)).natDegree := by
    rw [sliceBPencil_natDegree]; decide
  let s6 : ℂ := ((Real.sqrt 6 : ℝ) : ℂ)
  have hs6_sq : s6 ^ 2 = 6 := by
    dsimp only [s6]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hs6_ne : s6 ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at hs6_sq; norm_num at hs6_sq
  -- 1. Smooth branch `P_1 = (-1, b_1)` with `11 b_1^2 - 10 b_1 + 11 = 0`: proves `0 ∉ S`
  have h0_notMem : (0 : Fin 4) ∉ S := by
    let b1 : ℂ := (5 + 4 * s6 * Complex.I) / 11
    have hb1_quad : 11 * b1 ^ 2 - 10 * b1 + 11 = 0 := by
      dsimp only [b1]
      calc 11 * ((5 + 4 * s6 * Complex.I) / 11) ^ 2 - 10 * ((5 + 4 * s6 * Complex.I) / 11) + 11
          = (96 - 16 * s6 ^ 2 * (-Complex.I ^ 2)) / 11 := by ring
        _ = 0 := by rw [Complex.I_sq, hs6_sq]; norm_num
    have hb1_ne0 : b1 ≠ 0 := fun h0 => by rw [h0] at hb1_quad; norm_num at hb1_quad
    have hb1_m1 : b1 - 1 ≠ 0 := fun h0 => by
      rw [sub_eq_zero.mp h0] at hb1_quad; norm_num at hb1_quad
    have hb1_p1 : b1 + 1 ≠ 0 := fun h0 => by
      rw [eq_neg_of_add_eq_zero_left h0] at hb1_quad; norm_num at hb1_quad
    have hP1_0 : evalBiv (-1) b1 (sliceBPencil (K : ℂ)) = 0 := by
      rw [evalBiv_eq_evA, (evA_sliceBPencil_one_and_neg_one (K : ℂ)).2]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat, hb1_quad, mul_zero]
    have hdP1_ne : evalBiv (-1) b1 (derivB (sliceBPencil (K : ℂ))) ≠ 0 := by
      rw [evalBiv_derivB_eq_evA, (evA_sliceBPencil_one_and_neg_one (K : ℂ)).2]
      let A_p : Polynomial ℂ := -16 * (Polynomial.X - 1) ^ 4 * (Polynomial.X + 1) ^ 4
      let B_p : Polynomial ℂ := 11 * Polynomial.X ^ 2 - 10 * Polynomial.X + 11
      change (Polynomial.derivative (A_p * B_p)).eval b1 ≠ 0
      rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
      have hB0 : B_p.eval b1 = 0 := by
        dsimp only [B_p]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
        exact hb1_quad
      rw [hB0, mul_zero, zero_add]
      have hdB : (Polynomial.derivative B_p).eval b1 = 8 * s6 * Complex.I := by
        dsimp only [B_p]
        simp only [map_add, map_sub, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_X, Polynomial.derivative_ofNat, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_zero,
          Nat.cast_ofNat]
        dsimp only [b1]; ring
      have hA_ne : A_p.eval b1 ≠ 0 := by
        dsimp only [A_p]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_ofNat]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hb1_m1)) (pow_ne_zero 4 hb1_p1)
      rw [hdB]
      exact mul_ne_zero hA_ne (mul_ne_zero (mul_ne_zero (by norm_num) hs6_ne) Complex.I_ne_zero)
    obtain ⟨β1, hβ1_cc, hker1, hψ1A, hψ1B, hψ1C⟩ :=
      exists_local_branch_at_inner hirr hdeg (-1) b1 hP1_0 hdP1_ne
    let ψ1 : BivPoly →+* PowerSeries ℂ := Polynomial.eval₂RingHom (innerShiftPS (-1)) β1
    change ψ1 bivA = _ at hψ1A
    change ψ1 bivB = _ at hψ1B
    let o1 : Fin 4 → ℕ := ![1, 0, 0, 0]
    have ho1 : ∀ j : Fin 4, (ψ1 (bivH j)).order = (o1 j : ℕ∞) := by
      intro j
      fin_cases j
      · change (ψ1 (bivH 0)).order = (1 : ℕ∞)
        simp only [bivH, map_mul, map_add, map_one, map_ofNat, hψ1A, hψ1B]
        have hA1 : PowerSeries.C (-1 : ℂ) + PowerSeries.X + 1 = PowerSeries.X := by
          have : (1 : PowerSeries ℂ) = PowerSeries.C 1 := (map_one PowerSeries.C).symm
          rw [this, add_comm (PowerSeries.C (-1 : ℂ)), add_assoc, ← map_add]; norm_num
        have hmul : 2 * (PowerSeries.C (-1 : ℂ) + PowerSeries.X + 1) * (β1 + 1) *
            (PowerSeries.C (-1 : ℂ) + PowerSeries.X + β1) =
            PowerSeries.X * (2 * (β1 + 1) * (PowerSeries.C (-1 : ℂ) + PowerSeries.X + β1)) := by
          rw [hA1]; ring
        rw [hmul, PowerSeries.order_mul, PowerSeries.order_X]
        have hu : (2 * (β1 + 1) * (PowerSeries.C (-1 : ℂ) + PowerSeries.X + β1)).order = 0 := by
          refine order_eq_zero_of_constantCoeff_ne_zero ?_
          simp only [map_mul, map_add, map_one, map_ofNat, PowerSeries.constantCoeff_C,
            PowerSeries.constantCoeff_X, hβ1_cc, add_zero]
          have hsub : -1 + b1 = b1 - 1 := by ring
          rw [hsub]
          exact mul_ne_zero (mul_ne_zero two_ne_zero hb1_p1) hb1_m1
        rw [hu, add_zero]
      · change (ψ1 (bivH 1)).order = (0 : ℕ∞)
        simp only [bivH, map_mul, map_sub, map_add, map_one, map_ofNat, hψ1A, hψ1B]
        refine order_eq_zero_of_constantCoeff_ne_zero ?_
        simp only [map_mul, map_sub, map_add, map_one, map_ofNat, PowerSeries.constantCoeff_C,
          PowerSeries.constantCoeff_X, hβ1_cc, add_zero]
        have hsub : -1 + b1 = b1 - 1 := by ring
        rw [hsub]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hb1_m1) hb1_m1
      · change (ψ1 (bivH 2)).order = (0 : ℕ∞)
        simp only [bivH, map_mul, hψ1A, hψ1B]
        refine order_eq_zero_of_constantCoeff_ne_zero ?_
        simp only [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          hβ1_cc, add_zero]
        exact mul_ne_zero (by norm_num) hb1_ne0
      · change (ψ1 (bivH 3)).order = (0 : ℕ∞)
        simp only [bivH, map_mul, map_add,
          show ψ1 bivI = PowerSeries.C Complex.I from hψ1C Complex.I, hψ1A, hψ1B]
        refine order_eq_zero_of_constantCoeff_ne_zero ?_
        simp only [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          hβ1_cc, add_zero]
        have hsub : -1 + b1 = b1 - 1 := by ring
        rw [hsub]
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by norm_num)) hb1_m1
    have hpar := order_parity_of_sq_relation ψ1 hker1 o1 ho1 hD hrel
    intro h0S
    have hsum1 : ∑ j ∈ S, o1 j = 1 := by
      rw [Finset.sum_eq_single 0]
      · rfl
      · intro j _ hj0; fin_cases j <;> first | exact absurd rfl hj0 | rfl
      · intro h; exact absurd h0S h
    rw [hsum1] at hpar; norm_num at hpar
  -- 2. Smooth branch `P_2 = (1, b_2)` with `11 b_2^2 + 10 b_2 + 11 = 0`: proves `1 ∉ S`
  have h1_notMem : (1 : Fin 4) ∉ S := by
    let b2 : ℂ := (-5 + 4 * s6 * Complex.I) / 11
    have hb2_quad : 11 * b2 ^ 2 + 10 * b2 + 11 = 0 := by
      dsimp only [b2]
      calc 11 * ((-5 + 4 * s6 * Complex.I) / 11) ^ 2 + 10 * ((-5 + 4 * s6 * Complex.I) / 11) + 11
          = (96 - 16 * s6 ^ 2 * (-Complex.I ^ 2)) / 11 := by ring
        _ = 0 := by rw [Complex.I_sq, hs6_sq]; norm_num
    have hb2_ne0 : b2 ≠ 0 := fun h0 => by rw [h0] at hb2_quad; norm_num at hb2_quad
    have hb2_m1 : b2 - 1 ≠ 0 := fun h0 => by
      rw [sub_eq_zero.mp h0] at hb2_quad; norm_num at hb2_quad
    have hb2_p1 : b2 + 1 ≠ 0 := fun h0 => by
      rw [eq_neg_of_add_eq_zero_left h0] at hb2_quad; norm_num at hb2_quad
    have hP2_0 : evalBiv 1 b2 (sliceBPencil (K : ℂ)) = 0 := by
      rw [evalBiv_eq_evA, (evA_sliceBPencil_one_and_neg_one (K : ℂ)).1]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat, hb2_quad, mul_zero]
    have hdP2_ne : evalBiv 1 b2 (derivB (sliceBPencil (K : ℂ))) ≠ 0 := by
      rw [evalBiv_derivB_eq_evA, (evA_sliceBPencil_one_and_neg_one (K : ℂ)).1]
      let A_p : Polynomial ℂ := -16 * (Polynomial.X - 1) ^ 4 * (Polynomial.X + 1) ^ 4
      let B_p : Polynomial ℂ := 11 * Polynomial.X ^ 2 + 10 * Polynomial.X + 11
      change (Polynomial.derivative (A_p * B_p)).eval b2 ≠ 0
      rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
      have hB0 : B_p.eval b2 = 0 := by
        dsimp only [B_p]
        simp only [Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
        exact hb2_quad
      rw [hB0, mul_zero, zero_add]
      have hdB : (Polynomial.derivative B_p).eval b2 = 8 * s6 * Complex.I := by
        dsimp only [B_p]
        simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_X, Polynomial.derivative_ofNat, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_zero, Nat.cast_ofNat]
        dsimp only [b2]; ring
      have hA_ne : A_p.eval b2 ≠ 0 := by
        dsimp only [A_p]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_ofNat]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hb2_m1)) (pow_ne_zero 4 hb2_p1)
      rw [hdB]
      exact mul_ne_zero hA_ne (mul_ne_zero (mul_ne_zero (by norm_num) hs6_ne) Complex.I_ne_zero)
    obtain ⟨β2, hβ2_cc, hker2, hψ2A, hψ2B, hψ2C⟩ :=
      exists_local_branch_at_inner hirr hdeg 1 b2 hP2_0 hdP2_ne
    let ψ2 : BivPoly →+* PowerSeries ℂ := Polynomial.eval₂RingHom (innerShiftPS 1) β2
    change ψ2 bivA = _ at hψ2A
    change ψ2 bivB = _ at hψ2B
    let o2 : Fin 4 → ℕ := ![0, 1, 0, 0]
    have ho2 : ∀ j : Fin 4, (ψ2 (bivH j)).order = (o2 j : ℕ∞) := by
      intro j
      fin_cases j
      · change (ψ2 (bivH 0)).order = (0 : ℕ∞)
        simp only [bivH, map_mul, map_add, map_one, map_ofNat, hψ2A, hψ2B]
        refine order_eq_zero_of_constantCoeff_ne_zero ?_
        simp only [map_mul, map_add, map_one, map_ofNat,
          PowerSeries.constantCoeff_X, hβ2_cc, add_zero]
        have hadd : 1 + b2 = b2 + 1 := by ring
        rw [hadd]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hb2_p1) hb2_p1
      · change (ψ2 (bivH 1)).order = (1 : ℕ∞)
        simp only [bivH, map_mul, map_sub, map_add, map_one, map_ofNat, hψ2A, hψ2B]
        have hmul : 2 * (1 + PowerSeries.X - 1) * (β2 - 1) * (1 + PowerSeries.X + β2) =
            PowerSeries.X * (2 * (β2 - 1) * (1 + PowerSeries.X + β2)) := by ring
        rw [hmul, PowerSeries.order_mul, PowerSeries.order_X]
        have hu : (2 * (β2 - 1) * (1 + PowerSeries.X + β2)).order = 0 := by
          refine order_eq_zero_of_constantCoeff_ne_zero ?_
          simp only [map_mul, map_sub, map_add, map_one, map_ofNat,
            PowerSeries.constantCoeff_X, hβ2_cc, add_zero]
          have hadd : 1 + b2 = b2 + 1 := by ring
          rw [hadd]
          exact mul_ne_zero (mul_ne_zero two_ne_zero hb2_m1) hb2_p1
        rw [hu, add_zero]
      · change (ψ2 (bivH 2)).order = (0 : ℕ∞)
        simp only [bivH, map_mul, hψ2A, hψ2B]
        refine order_eq_zero_of_constantCoeff_ne_zero ?_
        simp only [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          hβ2_cc, add_zero, one_mul]
        exact hb2_ne0
      · change (ψ2 (bivH 3)).order = (0 : ℕ∞)
        simp only [bivH, map_mul, map_add,
          show ψ2 bivI = PowerSeries.C Complex.I from hψ2C Complex.I, hψ2A, hψ2B]
        refine order_eq_zero_of_constantCoeff_ne_zero ?_
        simp only [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          hβ2_cc, add_zero, mul_one]
        have hadd : 1 + b2 = b2 + 1 := by ring
        rw [hadd]
        exact mul_ne_zero Complex.I_ne_zero hb2_p1
    have hpar := order_parity_of_sq_relation ψ2 hker2 o2 ho2 hD hrel
    intro h1S
    have hsum2 : ∑ j ∈ S, o2 j = 1 := by
      rw [Finset.sum_eq_single 1]
      · rfl
      · intro j _ hj1; fin_cases j <;> first | exact absurd rfl hj1 | rfl
      · intro h; exact absurd h1S h
    rw [hsum2] at hpar; norm_num at hpar
  -- 3. Smooth odd-multiplicity branch `P_3 = (a_3, 0)` on `{b = 0}`: proves `2 ∉ S`
  have h2_notMem : (2 : Fin 4) ∉ S := by
    obtain ⟨a3, hroot3, hodd3, ha3_0, ha3_1, ha3_m1, hh9_3⟩ := exists_smooth_odd_root_g8a hK
    have hg8a_0 : (g8aPoly (K : ℂ)).eval 0 ≠ 0 := by unfold g8aPoly; simp
    have hcoeffs := sliceBPencil_coeff0_and_coeff1 (K : ℂ)
    obtain ⟨β3, hβ3_cc, hβ3_ord, hker3, hψ3A, hψ3B, hψ3C⟩ :=
      exists_axis_branch_order hirr hdeg hcoeffs.1 hcoeffs.2.1 hg8a_0 hroot3 ha3_0 hh9_3
    let ψ3 : BivPoly →+* PowerSeries ℂ := Polynomial.eval₂RingHom (innerShiftPS a3) β3
    let m3 : ℕ := (g8aPoly (K : ℂ)).rootMultiplicity a3
    change ψ3 bivA = _ at hψ3A
    change ψ3 bivB = _ at hψ3B
    change β3.order = (m3 : ℕ∞) at hβ3_ord
    let o3 : Fin 4 → ℕ := ![0, 0, m3, 0]
    have ho3 : ∀ j : Fin 4, (ψ3 (bivH j)).order = (o3 j : ℕ∞) := by
      intro j
      fin_cases j
      · change (ψ3 (bivH 0)).order = (0 : ℕ∞)
        simp only [bivH, map_mul, map_add, map_one, map_ofNat, hψ3A, hψ3B]
        refine order_eq_zero_of_constantCoeff_ne_zero ?_
        simp only [map_mul, map_add, map_one, map_ofNat, PowerSeries.constantCoeff_C,
          PowerSeries.constantCoeff_X, hβ3_cc, zero_add, add_zero, mul_one]
        exact mul_ne_zero (mul_ne_zero two_ne_zero (fun h => ha3_m1 (eq_neg_of_add_eq_zero_left h))) ha3_0
      · change (ψ3 (bivH 1)).order = (0 : ℕ∞)
        simp only [bivH, map_mul, map_sub, map_add, map_one, map_ofNat, hψ3A, hψ3B]
        refine order_eq_zero_of_constantCoeff_ne_zero ?_
        simp only [map_mul, map_sub, map_add, map_one, map_ofNat, PowerSeries.constantCoeff_C,
          PowerSeries.constantCoeff_X, hβ3_cc, add_zero, zero_sub]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ha3_1)) (by norm_num)) ha3_0
      · change (ψ3 (bivH 2)).order = (m3 : ℕ∞)
        simp only [bivH, map_mul, hψ3A, hψ3B]
        rw [PowerSeries.order_mul, hβ3_ord]
        have hA_ord : (PowerSeries.C a3 + PowerSeries.X).order = 0 := by
          refine order_eq_zero_of_constantCoeff_ne_zero ?_
          simp [ha3_0]
        rw [hA_ord, zero_add]
      · change (ψ3 (bivH 3)).order = (0 : ℕ∞)
        simp only [bivH, map_mul, map_add,
          show ψ3 bivI = PowerSeries.C Complex.I from hψ3C Complex.I, hψ3A, hψ3B]
        refine order_eq_zero_of_constantCoeff_ne_zero ?_
        simp only [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          hβ3_cc, add_zero]
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero ha3_0) ha3_0
    have hpar := order_parity_of_sq_relation ψ3 hker3 o3 ho3 hD hrel
    intro h2S
    have hsum3 : ∑ j ∈ S, o3 j = m3 := by
      rw [Finset.sum_eq_single 2]
      · rfl
      · intro j _ hj2; fin_cases j <;> first | exact absurd rfl hj2 | rfl
      · intro h; exact absurd h2S h
    rw [hsum3] at hpar
    change m3 % 2 = 1 at hodd3
    omega
  -- 4. Smooth odd-multiplicity branch `P_4 = (0, b_4)` on `{a = 0}`: proves `3 ∉ S`
  have h3_notMem : (3 : Fin 4) ∉ S := by
    obtain ⟨b4, hroot4, hodd4, hb4_0, hb4_1, hb4_m1, hh9_4⟩ := exists_smooth_odd_root_g8b hK
    have hg8b_0 : (g8bPoly (K : ℂ)).eval 0 ≠ 0 := by unfold g8bPoly; simp
    have hcoeffs := sliceBPencil_coeff0_and_coeff1 (K : ℂ)
    have hirr_sw : Irreducible (swapBivHom (sliceBPencil (K : ℂ))) := irreducible_swapBivHom hirr
    have hdeg_sw : 1 ≤ (swapBivHom (sliceBPencil (K : ℂ))).natDegree := by
      rw [sliceBPencil_swap_natDegree]; decide
    obtain ⟨α4, hα4_cc, hα4_ord, hker4', hψ4'A, hψ4'B, hψ4'C⟩ :=
      exists_axis_branch_order hirr_sw hdeg_sw hcoeffs.2.2.1 hcoeffs.2.2.2 hg8b_0 hroot4 hb4_0 hh9_4
    let ψ4' : BivPoly →+* PowerSeries ℂ := Polynomial.eval₂RingHom (innerShiftPS b4) α4
    let ψ4 : BivPoly →+* PowerSeries ℂ := ψ4'.comp swapBivHom
    have hker4 : RingHom.ker ψ4 = Ideal.span {sliceBPencil (K : ℂ)} := by
      ext Q
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, hker4',
          Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      exact ⟨fun ⟨R, hR⟩ => ⟨swapBivHom R, by
          have := congrArg swapBivHom hR
          simpa [map_mul, swapBivHom_involutive] using this⟩,
        fun ⟨R, hR⟩ => ⟨swapBivHom R, by rw [hR, map_mul]⟩⟩
    have hψ4A : ψ4 bivA = α4 := by
      change ψ4' (swapBivHom bivA) = α4; rw [swapBivHom_bivA]; exact hψ4'B
    have hψ4B : ψ4 bivB = PowerSeries.C b4 + PowerSeries.X := by
      change ψ4' (swapBivHom bivB) = _; rw [swapBivHom_bivB]; exact hψ4'A
    have hψ4I : ψ4 bivI = PowerSeries.C Complex.I := by
      change ψ4' (swapBivHom (Polynomial.C (Polynomial.C Complex.I))) = _
      rw [swapBivHom_C_C]; exact hψ4'C Complex.I
    let m4 : ℕ := (g8bPoly (K : ℂ)).rootMultiplicity b4
    change α4.order = (m4 : ℕ∞) at hα4_ord
    let o4 : Fin 4 → ℕ := ![0, 0, m4, m4]
    have ho4 : ∀ j : Fin 4, (ψ4 (bivH j)).order = (o4 j : ℕ∞) := by
      intro j
      fin_cases j
      · change (ψ4 (bivH 0)).order = (0 : ℕ∞)
        simp only [bivH, map_mul, map_add, map_one, map_ofNat, hψ4A, hψ4B]
        refine order_eq_zero_of_constantCoeff_ne_zero ?_
        simp only [map_mul, map_add, map_one, map_ofNat, PowerSeries.constantCoeff_C,
          PowerSeries.constantCoeff_X, hα4_cc, zero_add, add_zero, mul_one]
        exact mul_ne_zero (mul_ne_zero two_ne_zero (fun h => hb4_m1 (eq_neg_of_add_eq_zero_left h))) hb4_0
      · change (ψ4 (bivH 1)).order = (0 : ℕ∞)
        simp only [bivH, map_mul, map_sub, map_add, map_one, map_ofNat, hψ4A, hψ4B]
        refine order_eq_zero_of_constantCoeff_ne_zero ?_
        simp only [map_mul, map_sub, map_add, map_one, map_ofNat, PowerSeries.constantCoeff_C,
          PowerSeries.constantCoeff_X, hα4_cc, zero_sub, zero_add, add_zero]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hb4_1)) hb4_0
      · change (ψ4 (bivH 2)).order = (m4 : ℕ∞)
        simp only [bivH, map_mul, hψ4A, hψ4B]
        rw [PowerSeries.order_mul, hα4_ord]
        have hB_ord : (PowerSeries.C b4 + PowerSeries.X).order = 0 := by
          refine order_eq_zero_of_constantCoeff_ne_zero ?_
          simp [hb4_0]
        rw [hB_ord, add_zero]
      · change (ψ4 (bivH 3)).order = (m4 : ℕ∞)
        simp only [bivH, map_mul, map_add, hψ4I, hψ4A, hψ4B]
        have hmul : PowerSeries.C Complex.I * α4 * (α4 + (PowerSeries.C b4 + PowerSeries.X)) =
            α4 * (PowerSeries.C Complex.I * (α4 + (PowerSeries.C b4 + PowerSeries.X))) := by ring
        rw [hmul, PowerSeries.order_mul, hα4_ord]
        have hu : (PowerSeries.C Complex.I * (α4 + (PowerSeries.C b4 + PowerSeries.X))).order = 0 := by
          refine order_eq_zero_of_constantCoeff_ne_zero ?_
          simp only [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
            hα4_cc, zero_add, add_zero]
          exact mul_ne_zero Complex.I_ne_zero hb4_0
        rw [hu, add_zero]
    have hpar := order_parity_of_sq_relation ψ4 hker4 o4 ho4 hD hrel
    intro h3S
    have hsum4 : ∑ j ∈ S, o4 j = m4 := by
      rw [Finset.sum_eq_single 3]
      · rfl
      · intro j hjS hj3
        fin_cases j
        · rfl
        · rfl
        · exact absurd hjS h2_notMem
        · exact absurd rfl hj3
      · intro h; exact absurd h3S h
    rw [hsum4] at hpar
    change m4 % 2 = 1 at hodd4
    omega
  rcases hS with ⟨j, hjS⟩
  fin_cases j
  · exact h0_notMem hjS
  · exact h1_notMem hjS
  · exact h2_notMem hjS
  · exact h3_notMem hjS

/-! ## 5. Elementary 16-Dimensional Multiquadratic Kummer Linear Independence -/

private structure IsSubfieldSet {E : Type*} [Field E] (L : Set E) : Prop where
  zero_mem : (0 : E) ∈ L
  one_mem : (1 : E) ∈ L
  add_mem : ∀ {x y}, x ∈ L → y ∈ L → x + y ∈ L
  neg_mem : ∀ {x}, x ∈ L → -x ∈ L
  mul_mem : ∀ {x y}, x ∈ L → y ∈ L → x * y ∈ L
  inv_mem : ∀ {x}, x ∈ L → x⁻¹ ∈ L

private lemma IsSubfieldSet.sub_mem {E : Type*} [Field E] {L : Set E} (hL : IsSubfieldSet L)
    {x y : E} (hx : x ∈ L) (hy : y ∈ L) : x - y ∈ L := by
  rw [sub_eq_add_neg]; exact hL.add_mem hx (hL.neg_mem hy)

private lemma IsSubfieldSet.pow_mem {E : Type*} [Field E] {L : Set E} (hL : IsSubfieldSet L)
    {x : E} (hx : x ∈ L) : ∀ n : ℕ, x ^ n ∈ L
  | 0 => by rw [pow_zero]; exact hL.one_mem
  | n + 1 => by rw [pow_succ]; exact hL.mul_mem (hL.pow_mem hx n) hx

private lemma IsSubfieldSet.sum_mem {E : Type*} [Field E] {L : Set E} (hL : IsSubfieldSet L)
    {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ L) :
    (∑ i ∈ s, f i) ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hL.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hL.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma IsSubfieldSet.prod_mem {E : Type*} [Field E] {L : Set E} (hL : IsSubfieldSet L)
    {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ L) :
    (∏ i ∈ s, f i) ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hL.one_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hL.mul_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private def quadExtSet {E : Type*} [Field E] (L : Set E) (α : E) : Set E :=
  {z : E | ∃ a ∈ L, ∃ b ∈ L, z = a + b * α}

private lemma subset_quadExtSet {E : Type*} [Field E] {L : Set E} (hL : IsSubfieldSet L) (α : E) :
    L ⊆ quadExtSet L α := fun x hx => ⟨x, hx, 0, hL.zero_mem, by ring⟩

private lemma mem_quadExtSet_self {E : Type*} [Field E] {L : Set E} (hL : IsSubfieldSet L) (α : E) :
    α ∈ quadExtSet L α := ⟨0, hL.zero_mem, 1, hL.one_mem, by ring⟩

private lemma quadExtSet_linIndep {E : Type*} [Field E] {L : Set E} (hL : IsSubfieldSet L)
    {α : E} (hno : ∀ x ∈ L, α ^ 2 ≠ x ^ 2) {a b : E} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a + b * α = 0) : a = 0 ∧ b = 0 := by
  have hb0 : b = 0 := by
    by_contra hne
    have hα : α = (-a) * b⁻¹ := by
      apply mul_left_cancel₀ hne
      calc b * α = -a := eq_neg_of_add_eq_zero_right hab
        _ = b * ((-a) * b⁻¹) := by rw [← mul_assoc, mul_comm b (-a), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    have hmem : (-a) * b⁻¹ ∈ L := hL.mul_mem (hL.neg_mem ha) (hL.inv_mem hb)
    exact hno ((-a) * b⁻¹) hmem (by rw [hα])
  rw [hb0, zero_mul, add_zero] at hab
  exact ⟨hab, hb0⟩

private lemma isSubfieldSet_quadExtSet {E : Type*} [Field E] {L : Set E} (hL : IsSubfieldSet L)
    {α : E} (hsq : α ^ 2 ∈ L) (hno : ∀ x ∈ L, α ^ 2 ≠ x ^ 2) :
    IsSubfieldSet (quadExtSet L α) where
  zero_mem := ⟨0, hL.zero_mem, 0, hL.zero_mem, by ring⟩
  one_mem := ⟨1, hL.one_mem, 0, hL.zero_mem, by ring⟩
  add_mem := by
    rintro _ _ ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, rfl⟩
    exact ⟨a1 + a2, hL.add_mem ha1 ha2, b1 + b2, hL.add_mem hb1 hb2, by ring⟩
  neg_mem := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, hL.neg_mem ha, -b, hL.neg_mem hb, by ring⟩
  mul_mem := by
    rintro _ _ ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, rfl⟩
    exact ⟨a1 * a2 + b1 * b2 * α ^ 2,
      hL.add_mem (hL.mul_mem ha1 ha2) (hL.mul_mem (hL.mul_mem hb1 hb2) hsq),
      a1 * b2 + b1 * a2, hL.add_mem (hL.mul_mem ha1 hb2) (hL.mul_mem hb1 ha2), by ring⟩
  inv_mem := by
    rintro z ⟨a, ha, b, hb, rfl⟩
    by_cases hz : a + b * α = 0
    · rw [hz, inv_zero]; exact ⟨0, hL.zero_mem, 0, hL.zero_mem, by ring⟩
    · let d := a ^ 2 - b ^ 2 * α ^ 2
      have hd_mem : d ∈ L :=
        hL.sub_mem (hL.pow_mem ha 2) (hL.mul_mem (hL.pow_mem hb 2) hsq)
      have hd_ne : d ≠ 0 := by
        intro hd0
        have heq : a ^ 2 = b ^ 2 * α ^ 2 := sub_eq_zero.mp hd0
        by_cases hb0 : b = 0
        · rw [hb0, zero_pow (by decide), zero_mul] at heq
          have ha0 : a = 0 := sq_eq_zero_iff.mp heq
          exact hz (by rw [ha0, hb0, zero_mul, add_zero])
        · have hα_sq : α ^ 2 = (a * b⁻¹) ^ 2 := by
            apply mul_left_cancel₀ (pow_ne_zero 2 hb0)
            calc b ^ 2 * α ^ 2 = a ^ 2 := heq.symm
              _ = a ^ 2 * (b * b⁻¹) ^ 2 := by rw [mul_inv_cancel₀ hb0, one_pow, mul_one]
              _ = b ^ 2 * (a * b⁻¹) ^ 2 := by ring
          exact hno (a * b⁻¹) (hL.mul_mem ha (hL.inv_mem hb)) hα_sq
      refine ⟨a * d⁻¹, hL.mul_mem ha (hL.inv_mem hd_mem),
        (-b) * d⁻¹, hL.mul_mem (hL.neg_mem hb) (hL.inv_mem hd_mem), ?_⟩
      have hprod : (a + b * α) * (a * d⁻¹ + (-b) * d⁻¹ * α) = 1 := by
        calc (a + b * α) * (a * d⁻¹ + (-b) * d⁻¹ * α)
            = (a ^ 2 - b ^ 2 * α ^ 2) * d⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ hd_ne
      exact inv_eq_of_mul_eq_one_right hprod

private lemma quadExtSet_no_sq {E : Type*} [Field E] [CharZero E] {L : Set E}
    (hL : IsSubfieldSet L) {α d : E} (hsq : α ^ 2 ∈ L) (hd : d ∈ L)
    (hno_α : ∀ x ∈ L, α ^ 2 ≠ x ^ 2)
    (hno_d : ∀ x ∈ L, d ≠ x ^ 2)
    (hno_dα : ∀ x ∈ L, d * α ^ 2 ≠ x ^ 2) :
    ∀ z ∈ quadExtSet L α, d ≠ z ^ 2 := by
  rintro _ ⟨a, ha, b, hb, rfl⟩ heq
  have hrel : (a ^ 2 + b ^ 2 * α ^ 2 - d) + (2 * a * b) * α = 0 := by
    linear_combination -heq
  have ha_coeff : a ^ 2 + b ^ 2 * α ^ 2 - d ∈ L :=
    hL.sub_mem (hL.add_mem (hL.pow_mem ha 2) (hL.mul_mem (hL.pow_mem hb 2) hsq)) hd
  have hb_coeff : 2 * a * b ∈ L := by
    have h2 : (2 : E) ∈ L := by
      have : (2 : E) = 1 + 1 := by norm_num
      rw [this]; exact hL.add_mem hL.one_mem hL.one_mem
    exact hL.mul_mem (hL.mul_mem h2 ha) hb
  obtain ⟨h1, h2⟩ := quadExtSet_linIndep hL hno_α ha_coeff hb_coeff hrel
  have hab0 : a = 0 ∨ b = 0 := by
    rcases mul_eq_zero.mp h2 with h2a | hb0
    · exact Or.inl ((mul_eq_zero.mp h2a).resolve_left two_ne_zero)
    · exact Or.inr hb0
  rcases hab0 with rfl | rfl
  · rw [zero_pow (by decide), zero_add] at h1
    have hd_eq : d = b ^ 2 * α ^ 2 := (sub_eq_zero.mp h1).symm
    exact hno_dα (b * α ^ 2) (hL.mul_mem hb hsq) (by rw [hd_eq]; ring)
  · rw [zero_pow (by decide), zero_mul, add_zero] at h1
    exact hno_d a ha (sub_eq_zero.mp h1).symm

private def kummerTowerSet {E : Type*} [Field E] (L0 : Set E) (s : Fin 4 → E) : ℕ → Set E
  | 0 => L0
  | m + 1 =>
    if hm : m < 4 then quadExtSet (kummerTowerSet L0 s m) (s ⟨m, hm⟩)
    else kummerTowerSet L0 s m

private lemma kummer16_linIndep {E : Type*} [Field E] [CharZero E] {L0 : Set E}
    (hL0 : IsSubfieldSet L0) {s : Fin 4 → E}
    (hs_sq : ∀ j : Fin 4, s j ^ 2 ∈ L0)
    (hno_sq : ∀ S : Finset (Fin 4), S.Nonempty → ∀ x ∈ L0, (∏ j ∈ S, s j ^ 2) ≠ x ^ 2)
    (c : Finset (Fin 4) → E) (hc : ∀ S, c S ∈ L0)
    (hsum : ∑ S : Finset (Fin 4), c S * (∏ j ∈ S, s j) = 0) :
    ∀ S : Finset (Fin 4), c S = 0 := by
  have htower : ∀ (m : ℕ) (hm : m ≤ 4),
      IsSubfieldSet (kummerTowerSet L0 s m) ∧
      (L0 ⊆ kummerTowerSet L0 s m) ∧
      (∀ j : Fin 4, (j : ℕ) < m → s j ∈ kummerTowerSet L0 s m) ∧
      (∀ S : Finset (Fin 4), S.Nonempty → (∀ j ∈ S, m ≤ (j : ℕ)) →
        ∀ x ∈ kummerTowerSet L0 s m, (∏ j ∈ S, s j ^ 2) ≠ x ^ 2) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨hL0, Set.Subset.rfl, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
      intro S hSne _; exact hno_sq S hSne
    | succ m ih =>
      intro hm_succ
      have hm_lt : m < 4 := by omega
      obtain ⟨hLm, hsub_m, hs_mem_m, hno_m⟩ := ih (by omega)
      let k : Fin 4 := ⟨m, hm_lt⟩
      have hLm1_eq : kummerTowerSet L0 s (m + 1) = quadExtSet (kummerTowerSet L0 s m) (s k) := by
        simp [kummerTowerSet, hm_lt, k]
      have hk_sq_mem : (s k) ^ 2 ∈ kummerTowerSet L0 s m := hsub_m (hs_sq k)
      have hk_no_sq : ∀ x ∈ kummerTowerSet L0 s m, (s k) ^ 2 ≠ x ^ 2 := by
        have h1 := hno_m {k} (Finset.singleton_nonempty k)
          (fun j hj => by rw [Finset.mem_singleton.mp hj])
        simpa using h1
      have hLm1 : IsSubfieldSet (kummerTowerSet L0 s (m + 1)) := by
        rw [hLm1_eq]; exact isSubfieldSet_quadExtSet hLm hk_sq_mem hk_no_sq
      have hsub_m1 : L0 ⊆ kummerTowerSet L0 s (m + 1) := by
        rw [hLm1_eq]; exact hsub_m.trans (subset_quadExtSet hLm (s k))
      have hs_mem_m1 : ∀ j : Fin 4, (j : ℕ) < m + 1 → s j ∈ kummerTowerSet L0 s (m + 1) := by
        intro j hj
        rw [hLm1_eq]
        by_cases hjm : (j : ℕ) < m
        · exact subset_quadExtSet hLm (s k) (hs_mem_m j hjm)
        · have hjk : j = k := Fin.ext (by dsimp [k]; omega)
          rw [hjk]; exact mem_quadExtSet_self hLm (s k)
      refine ⟨hLm1, hsub_m1, hs_mem_m1, ?_⟩
      intro S hSne hS_ge
      rw [hLm1_eq]
      have hk_notMem : k ∉ S := fun hkS => by
        have := hS_ge k hkS; dsimp [k] at this; omega
      have hd_mem : (∏ j ∈ S, s j ^ 2) ∈ kummerTowerSet L0 s m :=
        hLm.prod_mem S (fun j => s j ^ 2) (fun j _ => hsub_m (hs_sq j))
      refine quadExtSet_no_sq hLm hk_sq_mem hd_mem hk_no_sq
        (hno_m S hSne fun j hj => (Nat.le_succ m).trans (hS_ge j hj)) ?_
      intro x hx
      have hmul_ins : (∏ j ∈ S, s j ^ 2) * (s k) ^ 2 = ∏ j ∈ insert k S, s j ^ 2 := by
        rw [Finset.prod_insert hk_notMem, mul_comm]
      rw [hmul_ins]
      refine hno_m (insert k S) (Finset.insert_nonempty k S) (fun j hj => ?_) x hx
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact le_rfl
      · exact (Nat.le_succ m).trans (hS_ge j hjS)
  let bMask : ℕ → Finset (Fin 4) → Prop := fun m S => ∀ j ∈ S, (j : ℕ) < m
  have hLI_step : ∀ (m : ℕ) (hm : m ≤ 4) (f : Finset (Fin 4) → E),
      (∀ S, bMask m S → f S ∈ L0) →
      (∑ S ∈ Finset.univ.filter (bMask m), f S * (∏ j ∈ S, s j)) = 0 →
      ∀ S, bMask m S → f S = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ f _ hf0 S hS0
      have hS_emp : S = ∅ := by
        ext j; simp only [Finset.notMem_empty, iff_false]
        intro hj; exact Nat.not_lt_zero _ (hS0 j hj)
      have hfilt : Finset.univ.filter (bMask 0) = ({∅} : Finset (Finset (Fin 4))) := by
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hT => by ext j; simp only [Finset.notMem_empty, iff_false]; exact fun hj => Nat.not_lt_zero _ (hT j hj),
          fun hT => by subst hT; intro j hj; exact absurd hj (Finset.notMem_empty j)⟩
      rw [hfilt, Finset.sum_singleton, Finset.prod_empty, mul_one] at hf0
      rwa [hS_emp]
    | succ m ih =>
      intro hm_succ f hf_mem hf_sum
      have hm_lt : m < 4 := by omega
      let k : Fin 4 := ⟨m, hm_lt⟩
      obtain ⟨hLm, hsub_m, hs_mem_m, hno_m⟩ := htower m (by omega)
      have hk_no_sq : ∀ x ∈ kummerTowerSet L0 s m, (s k) ^ 2 ≠ x ^ 2 := by
        have h1 := hno_m {k} (Finset.singleton_nonempty k)
          (fun j hj => by rw [Finset.mem_singleton.mp hj])
        simpa using h1
      let F_m := Finset.univ.filter (bMask m)
      let F_m1 := Finset.univ.filter (bMask (m + 1))
      have hk_notMem_Fm : ∀ T ∈ F_m, k ∉ T := fun T hT hkT => by
        have := (Finset.mem_filter.mp hT).2 k hkT; dsimp [k] at this; omega
      have hsplit_set :
          F_m1 = F_m ∪ F_m.image (insert k) := by
        ext S
        simp only [F_m1, F_m, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · intro hS
          by_cases hkS : k ∈ S
          · right
            refine ⟨S.erase k, ⟨fun j hj => ?_, Finset.insert_erase hkS⟩⟩
            have hj_ne : j ≠ k := (Finset.mem_erase.mp hj).1
            have hj_lt : (j : ℕ) < m + 1 := hS j (Finset.mem_erase.mp hj).2
            have hne_nat : (j : ℕ) ≠ m := fun h => hj_ne (Fin.ext h)
            omega
          · left
            intro j hj
            have hj_lt : (j : ℕ) < m + 1 := hS j hj
            have hne_nat : (j : ℕ) ≠ m := fun h => hkS (by rwa [show k = j from Fin.ext h.symm])
            omega
        · rintro (hS | ⟨T, ⟨hT, rfl⟩⟩)
          · exact fun j hj => (hS j hj).trans (Nat.lt_succ_self m)
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hjT
            · exact Nat.lt_succ_self m
            · exact (hT j hjT).trans (Nat.lt_succ_self m)
      have hdisj : Disjoint F_m (F_m.image (insert k)) := by
        rw [Finset.disjoint_left]
        intro S hS hS_img
        rcases Finset.mem_image.mp hS_img with ⟨T, _, rfl⟩
        exact hk_notMem_Fm (insert k T) hS (Finset.mem_insert_self k T)
      have hinj_ins : Set.InjOn (insert k) (F_m : Set (Finset (Fin 4))) := by
        intro T1 hT1 T2 hT2 hEq
        have hk1 : k ∉ T1 := hk_notMem_Fm T1 hT1
        have hk2 : k ∉ T2 := hk_notMem_Fm T2 hT2
        have he := congrArg (fun U : Finset (Fin 4) => U.erase k) hEq
        rwa [Finset.erase_insert hk1, Finset.erase_insert hk2] at he
      have hsum_split :
          (∑ S ∈ F_m1, f S * (∏ j ∈ S, s j)) =
            (∑ T ∈ F_m, f T * (∏ j ∈ T, s j)) +
            (∑ T ∈ F_m, f (insert k T) * (∏ j ∈ T, s j)) * s k := by
        rw [hsplit_set, Finset.sum_union hdisj, Finset.sum_image hinj_ins, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.prod_insert (hk_notMem_Fm T hT)]
        ring
      change ∑ S ∈ F_m1, f S * (∏ j ∈ S, s j) = 0 at hf_sum
      rw [hsum_split] at hf_sum
      have hA_mem : (∑ T ∈ F_m, f T * (∏ j ∈ T, s j)) ∈ kummerTowerSet L0 s m := by
        refine hLm.sum_mem F_m _ fun T hT => ?_
        have hTm : bMask m T := (Finset.mem_filter.mp hT).2
        have hTm1 : bMask (m + 1) T := fun j hj => (hTm j hj).trans (Nat.lt_succ_self m)
        exact hLm.mul_mem (hsub_m (hf_mem T hTm1))
          (hLm.prod_mem T _ fun j hj => hs_mem_m j (hTm j hj))
      have hB_mem : (∑ T ∈ F_m, f (insert k T) * (∏ j ∈ T, s j)) ∈ kummerTowerSet L0 s m := by
        refine hLm.sum_mem F_m _ fun T hT => ?_
        have hTm : bMask m T := (Finset.mem_filter.mp hT).2
        have hIns_m1 : bMask (m + 1) (insert k T) := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjT
          · exact Nat.lt_succ_self m
          · exact (hTm j hjT).trans (Nat.lt_succ_self m)
        exact hLm.mul_mem (hsub_m (hf_mem (insert k T) hIns_m1))
          (hLm.prod_mem T _ fun j hj => hs_mem_m j (hTm j hj))
      obtain ⟨hA0, hB0⟩ := quadExtSet_linIndep hLm hk_no_sq hA_mem hB_mem hf_sum
      have hf_T0 := ih (by omega) f
        (fun T hTm => hf_mem T fun j hj => (hTm j hj).trans (Nat.lt_succ_self m)) hA0
      have hf_ins0 := ih (by omega) (fun T => f (insert k T))
        (fun T hTm => hf_mem (insert k T) fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hjT
          · exact Nat.lt_succ_self m
          · exact (hTm j hjT).trans (Nat.lt_succ_self m)) hB0
      intro S hSm1
      by_cases hkS : k ∈ S
      · have hEr_m : bMask m (S.erase k) := by
          intro j hj
          have hj_ne : j ≠ k := (Finset.mem_erase.mp hj).1
          have hj_lt : (j : ℕ) < m + 1 := hSm1 j (Finset.mem_erase.mp hj).2
          have hne_nat : (j : ℕ) ≠ m := fun h => hj_ne (Fin.ext h)
          omega
        rw [← Finset.insert_erase hkS]
        exact hf_ins0 (S.erase k) hEr_m
      · refine hf_T0 S fun j hj => ?_
        have hj_lt : (j : ℕ) < m + 1 := hSm1 j hj
        have hne_nat : (j : ℕ) ≠ m := fun h => hkS (by rwa [show k = j from Fin.ext h.symm])
        omega
  have hfilt4 : Finset.univ.filter (bMask 4) = Finset.univ :=
    Finset.filter_true_of_mem fun S _ j _ => j.2
  intro S
  exact hLI_step 4 le_rfl c (fun T _ => hc T) (by rwa [hfilt4]) S (fun j _ => j.2)

/-! ## 6. Degree-12 Base Extension `q12PolyK0` & `[192 : 4] = 48` Kummer Tower in `AdjoinRoot R_1` -/

private def K0Field : Type := FractionRing (Polynomial ℂ)

private noncomputable instance : Field K0Field :=
  inferInstanceAs (Field (FractionRing (Polynomial ℂ)))

private instance : CharZero K0Field :=
  inferInstanceAs (CharZero (FractionRing (Polynomial ℂ)))

private noncomputable def ofFracK0 : FractionRing (Polynomial ℂ) ≃+* K0Field := RingEquiv.refl _

private noncomputable def ι0K0 : Polynomial ℂ →+* K0Field :=
  ofFracK0.toRingHom.comp (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))

private lemma ι0K0_injective : Function.Injective ι0K0 :=
  ofFracK0.injective.comp (IsFractionRing.injective (Polynomial ℂ) (FractionRing (Polynomial ℂ)))

private noncomputable def W0K0 : K0Field := ι0K0 Polynomial.X

private noncomputable def linLK0 : Polynomial K0Field :=
  2 * Polynomial.X - Polynomial.C W0K0

private noncomputable def linNK0 : Polynomial K0Field :=
  Polynomial.C W0K0 * Polynomial.X - 2

private noncomputable def mQuotK0 : Polynomial K0Field :=
  Polynomial.C (10 * W0K0 ^ 3 + 24 * W0K0 ^ 2 - 40 * W0K0 - 32) * Polynomial.X ^ 4 +
  Polynomial.C (-2 * W0K0 ^ 4 - 24 * W0K0 ^ 3 - 32 * W0K0 ^ 2 - 32 * W0K0 + 160) * Polynomial.X ^ 3 +
  Polynomial.C (12 * W0K0 ^ 3 + 96 * W0K0 ^ 2 - 48 * W0K0) * Polynomial.X ^ 2 +
  Polynomial.C (-2 * W0K0 ^ 4 - 8 * W0K0 ^ 3 + 32 * W0K0 ^ 2 - 96 * W0K0 - 96) * Polynomial.X +
  Polynomial.C (-6 * W0K0 ^ 3 + 8 * W0K0 ^ 2 + 24 * W0K0 + 32)

private noncomputable def q12Q1K0 : Polynomial K0Field :=
  Polynomial.C (64 * (W0K0 ^ 2 - 4) ^ 2) * (Polynomial.X ^ 2 - 1) ^ 2 *
    (Polynomial.X ^ 2 - Polynomial.C W0K0 * Polynomial.X + 1) ^ 2 *
    (Polynomial.C W0K0 * (Polynomial.X ^ 2 + 1) - 4 * Polynomial.X) ^ 2

private noncomputable def q12F0K0 : Polynomial K0Field :=
  -(3 * (Polynomial.C W0K0 * (Polynomial.X ^ 2 + 1) - 4 * Polynomial.X) ^ 2 +
    32 * (Polynomial.X ^ 2 - 1) ^ 2) * mQuotK0 ^ 2

private noncomputable def q12PolyK0 (K : ℂ) : Polynomial K0Field :=
  Polynomial.C (ι0K0 (Polynomial.C K)) * q12Q1K0 + q12F0K0

private lemma isCoprime_X_sub_C_of_eval_ne_zero {F : Type*} [Field F] (r : F) (Q : Polynomial F)
    (hne : Q.eval r ≠ 0) : IsCoprime (Polynomial.X - Polynomial.C r) Q := by
  have hdvd : Polynomial.X - Polynomial.C r ∣ Q - Polynomial.C (Q.eval r) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp)
  rcases hdvd with ⟨R, hR⟩
  refine ⟨Polynomial.C (-(Q.eval r)⁻¹) * R, Polynomial.C ((Q.eval r)⁻¹), ?_⟩
  have hQ : (Polynomial.X - Polynomial.C r) * R = Q - Polynomial.C (Q.eval r) := hR.symm
  calc Polynomial.C (-(Q.eval r)⁻¹) * R * (Polynomial.X - Polynomial.C r) +
          Polynomial.C ((Q.eval r)⁻¹) * Q
      = Polynomial.C (-(Q.eval r)⁻¹) * ((Polynomial.X - Polynomial.C r) * R) +
          Polynomial.C ((Q.eval r)⁻¹) * Q := by ring
    _ = Polynomial.C ((Q.eval r)⁻¹ * Q.eval r) := by
          rw [hQ]; simp only [Polynomial.C_neg, Polynomial.C_mul]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

private lemma q12PolyK0_props (K : ℂ) :
    (q12PolyK0 K).natDegree = 12 ∧
    IsCoprime (Polynomial.X - 1) (q12PolyK0 K) ∧
    IsCoprime (Polynomial.X + 1) (q12PolyK0 K) ∧
    IsCoprime linLK0 (q12PolyK0 K) := by
  have hι_ne : ∀ p : Polynomial ℂ, p.eval 0 ≠ 0 → ι0K0 p ≠ 0 := fun p hp0 h0 =>
    hp0 (by rw [ι0K0_injective (h0.trans (map_zero ι0K0).symm), Polynomial.eval_zero])
  have hx2m1 : (Polynomial.X ^ 2 - 1 : Polynomial K0Field).natDegree ≤ 2 ∧
      (Polynomial.X ^ 2 - 1 : Polynomial K0Field).coeff 2 = 1 := by
    refine ⟨(Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow_le 2) (natDeg_one_le 2)), ?_⟩
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hquad1 : (Polynomial.X ^ 2 - Polynomial.C W0K0 * Polynomial.X + 1 : Polynomial K0Field).natDegree ≤ 2 ∧
      (Polynomial.X ^ 2 - Polynomial.C W0K0 * Polynomial.X + 1 : Polynomial K0Field).coeff 2 = 1 := by
    refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le 2)
        (((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by decide))))
      (natDeg_one_le 2)), ?_⟩
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; norm_num
  have hquad2 : (Polynomial.C W0K0 * (Polynomial.X ^ 2 + 1) - 4 * Polynomial.X : Polynomial K0Field).natDegree ≤ 2 ∧
      (Polynomial.C W0K0 * (Polynomial.X ^ 2 + 1) - 4 * Polynomial.X : Polynomial K0Field).coeff 2 = W0K0 := by
    have heq : (Polynomial.C W0K0 * (Polynomial.X ^ 2 + 1) - 4 * Polynomial.X : Polynomial K0Field) =
        Polynomial.C W0K0 * Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C W0K0 := by
      simp only [map_ofNat]; ring
    rw [heq]
    refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2))
        (((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by decide))))
      (natDeg_C_le _ _)), ?_⟩
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte]; norm_num
  have hmQ : mQuotK0.natDegree ≤ 4 ∧
      mQuotK0.coeff 4 = 10 * W0K0 ^ 3 + 24 * W0K0 ^ 2 - 40 * W0K0 - 32 := by
    unfold mQuotK0
    refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ?_ (natDeg_C_le _ _)), ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
        (((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by decide)))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
        (((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)).trans (by decide)))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 4))
        (((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 3)).trans (by decide)))
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte]; norm_num
  have hQ1 : q12Q1K0.natDegree ≤ 12 ∧
      q12Q1K0.coeff 12 = 64 * (W0K0 ^ 2 - 4) ^ 2 * W0K0 ^ 2 := by
    unfold q12Q1K0
    have ha := biv_top_mul hx2m1.1 hx2m1.1
    have hb := biv_top_mul hquad1.1 hquad1.1
    have hc := biv_top_mul hquad2.1 hquad2.1
    have hc0 : (Polynomial.C (64 * (W0K0 ^ 2 - 4) ^ 2) : Polynomial K0Field).natDegree ≤ 0 :=
      natDeg_C_le _ 0
    have h1 := biv_top_mul hc0 ha.1
    have h2 := biv_top_mul h1.1 hb.1
    have h3 := biv_top_mul h2.1 hc.1
    rw [sq (Polynomial.X ^ 2 - 1), sq (Polynomial.X ^ 2 - Polynomial.C W0K0 * Polynomial.X + 1),
        sq (Polynomial.C W0K0 * (Polynomial.X ^ 2 + 1) - 4 * Polynomial.X)]
    refine ⟨h3.1, ?_⟩
    change (_ : Polynomial K0Field).coeff (0 + (2 + 2) + (2 + 2) + (2 + 2)) = _
    rw [h3.2, h2.2, h1.2, ha.2, hb.2, hc.2, hx2m1.2, hquad1.2, hquad2.2, Polynomial.coeff_C_zero]
    ring
  have hF0_pre : (-(3 * (Polynomial.C W0K0 * (Polynomial.X ^ 2 + 1) - 4 * Polynomial.X) ^ 2 +
      32 * (Polynomial.X ^ 2 - 1) ^ 2) : Polynomial K0Field).natDegree ≤ 4 ∧
      (-(3 * (Polynomial.C W0K0 * (Polynomial.X ^ 2 + 1) - 4 * Polynomial.X) ^ 2 +
      32 * (Polynomial.X ^ 2 - 1) ^ 2) : Polynomial K0Field).coeff 4 = -(3 * W0K0 ^ 2 + 32) := by
    have hc := biv_top_mul hquad2.1 hquad2.1
    have ha := biv_top_mul hx2m1.1 hx2m1.1
    have h3c : (Polynomial.C (3 : K0Field) * ((Polynomial.C W0K0 * (Polynomial.X ^ 2 + 1) - 4 * Polynomial.X) ^ 2)).natDegree ≤ 4 := by
      rw [sq]; exact (Polynomial.natDegree_C_mul_le _ _).trans hc.1
    have h32a : (Polynomial.C (32 : K0Field) * ((Polynomial.X ^ 2 - 1) ^ 2)).natDegree ≤ 4 := by
      rw [sq]; exact (Polynomial.natDegree_C_mul_le _ _).trans ha.1
    have hrew : (3 : Polynomial K0Field) * (Polynomial.C W0K0 * (Polynomial.X ^ 2 + 1) - 4 * Polynomial.X) ^ 2 +
        32 * (Polynomial.X ^ 2 - 1) ^ 2 =
        Polynomial.C (3 : K0Field) * (Polynomial.C W0K0 * (Polynomial.X ^ 2 + 1) - 4 * Polynomial.X) ^ 2 +
        Polynomial.C (32 : K0Field) * (Polynomial.X ^ 2 - 1) ^ 2 := by simp [map_ofNat]
    refine ⟨by rw [Polynomial.natDegree_neg, hrew]; exact (Polynomial.natDegree_add_le _ _).trans (max_le h3c h32a), ?_⟩
    rw [Polynomial.coeff_neg, hrew, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        sq (Polynomial.C W0K0 * (Polynomial.X ^ 2 + 1) - 4 * Polynomial.X), sq (Polynomial.X ^ 2 - 1)]
    change -(3 * (_ : Polynomial K0Field).coeff (2 + 2) + 32 * (_ : Polynomial K0Field).coeff (2 + 2)) = _
    rw [hc.2, ha.2, hquad2.2, hx2m1.2]; ring
  have hF0 : q12F0K0.natDegree ≤ 12 ∧
      q12F0K0.coeff 12 = -(3 * W0K0 ^ 2 + 32) *
        (10 * W0K0 ^ 3 + 24 * W0K0 ^ 2 - 40 * W0K0 - 32) ^ 2 := by
    unfold q12F0K0
    have hm2 := biv_top_mul hmQ.1 hmQ.1
    have htot := biv_top_mul hF0_pre.1 hm2.1
    rw [sq mQuotK0]
    refine ⟨htot.1, ?_⟩
    change (_ : Polynomial K0Field).coeff (4 + (4 + 4)) = _
    rw [htot.2, hF0_pre.2, hm2.2, hmQ.2]; ring
  have hdeg12 : (q12PolyK0 K).natDegree = 12 := by
    have hle : (q12PolyK0 K).natDegree ≤ 12 := by
      unfold q12PolyK0
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hQ1.1) hF0.1)
    have hlc_ne : (q12PolyK0 K).coeff 12 ≠ 0 := by
      unfold q12PolyK0
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hQ1.2, hF0.2]
      let p_lc : Polynomial ℂ :=
        Polynomial.C K * (64 * (Polynomial.X ^ 2 - 4) ^ 2 * Polynomial.X ^ 2) -
        (3 * Polynomial.X ^ 2 + 32) *
          (10 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 - 40 * Polynomial.X - 32) ^ 2
      have hmap_lc : ι0K0 (Polynomial.C K) * (64 * (W0K0 ^ 2 - 4) ^ 2 * W0K0 ^ 2) +
          -(3 * W0K0 ^ 2 + 32) * (10 * W0K0 ^ 3 + 24 * W0K0 ^ 2 - 40 * W0K0 - 32) ^ 2 =
          ι0K0 p_lc := by
        dsimp only [p_lc, W0K0]
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
        ring
      rw [hmap_lc]
      refine hι_ne p_lc ?_
      dsimp only [p_lc]; simp
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hlc_ne)
  have hev1 : (q12PolyK0 K).eval 1 ≠ 0 := by
    let p1 : Polynomial ℂ :=
      -(3 * (Polynomial.X * 2 - 4) ^ 2) *
        ((10 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 - 40 * Polynomial.X - 32) +
         (-2 * Polynomial.X ^ 4 - 24 * Polynomial.X ^ 3 - 32 * Polynomial.X ^ 2 - 32 * Polynomial.X + 160) +
         (12 * Polynomial.X ^ 3 + 96 * Polynomial.X ^ 2 - 48 * Polynomial.X) +
         (-2 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 3 + 32 * Polynomial.X ^ 2 - 96 * Polynomial.X - 96) +
         (-6 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 + 24 * Polynomial.X + 32)) ^ 2
    have hmap1 : (q12PolyK0 K).eval 1 = ι0K0 p1 := by
      unfold q12PolyK0 q12Q1K0 q12F0K0 mQuotK0
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      dsimp only [p1, W0K0]
      simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
      ring
    rw [hmap1]
    refine hι_ne p1 ?_
    dsimp only [p1]; simp; norm_num
  have hevm1 : (q12PolyK0 K).eval (-1) ≠ 0 := by
    let pm1 : Polynomial ℂ :=
      -(3 * (Polynomial.X * 2 + 4) ^ 2) *
        ((10 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 - 40 * Polynomial.X - 32) -
         (-2 * Polynomial.X ^ 4 - 24 * Polynomial.X ^ 3 - 32 * Polynomial.X ^ 2 - 32 * Polynomial.X + 160) +
         (12 * Polynomial.X ^ 3 + 96 * Polynomial.X ^ 2 - 48 * Polynomial.X) -
         (-2 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 3 + 32 * Polynomial.X ^ 2 - 96 * Polynomial.X - 96) +
         (-6 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 + 24 * Polynomial.X + 32)) ^ 2
    have hmapm1 : (q12PolyK0 K).eval (-1) = ι0K0 pm1 := by
      unfold q12PolyK0 q12Q1K0 q12F0K0 mQuotK0
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      dsimp only [pm1, W0K0]
      simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
      ring
    rw [hmapm1]
    refine hι_ne pm1 ?_
    dsimp only [pm1]; simp; norm_num
  have hev_half : (q12PolyK0 K).eval (W0K0 / 2) ≠ 0 := by
    intro h0
    have h4096 : (4096 : K0Field) * (q12PolyK0 K).eval (W0K0 / 2) = 0 := by rw [h0, mul_zero]
    let ph : Polynomial ℂ :=
      Polynomial.C K * (64 * (Polynomial.X ^ 2 - 4) ^ 8 * Polynomial.X ^ 2) -
      (3 * Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 4) ^ 2 + 32 * (Polynomial.X ^ 2 - 4) ^ 2) *
        ((10 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 - 40 * Polynomial.X - 32) * Polynomial.X ^ 4 +
         2 * (-2 * Polynomial.X ^ 4 - 24 * Polynomial.X ^ 3 - 32 * Polynomial.X ^ 2 - 32 * Polynomial.X + 160) * Polynomial.X ^ 3 +
         4 * (12 * Polynomial.X ^ 3 + 96 * Polynomial.X ^ 2 - 48 * Polynomial.X) * Polynomial.X ^ 2 +
         8 * (-2 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 3 + 32 * Polynomial.X ^ 2 - 96 * Polynomial.X - 96) * Polynomial.X +
         16 * (-6 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 + 24 * Polynomial.X + 32)) ^ 2
    have hmaph : (4096 : K0Field) * (q12PolyK0 K).eval (W0K0 / 2) = ι0K0 ph := by
      unfold q12PolyK0 q12Q1K0 q12F0K0 mQuotK0
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      dsimp only [ph, W0K0]
      simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
      ring
    rw [hmaph] at h4096
    refine hι_ne ph ?_ h4096
    dsimp only [ph]; simp
  have hcop1 : IsCoprime (Polynomial.X - 1) (q12PolyK0 K) := by
    simpa using isCoprime_X_sub_C_of_eval_ne_zero (1 : K0Field) (q12PolyK0 K) hev1
  have hcopm1 : IsCoprime (Polynomial.X + 1) (q12PolyK0 K) := by
    have hrew : (Polynomial.X + 1 : Polynomial K0Field) = Polynomial.X - Polynomial.C (-1) := by
      simp [sub_neg_eq_add]
    rw [hrew]
    exact isCoprime_X_sub_C_of_eval_ne_zero (-1 : K0Field) (q12PolyK0 K) hevm1
  have hcopL : IsCoprime linLK0 (q12PolyK0 K) := by
    rcases isCoprime_X_sub_C_of_eval_ne_zero (W0K0 / 2) (q12PolyK0 K) hev_half with ⟨u, v, huv⟩
    refine ⟨Polynomial.C ((2 : K0Field)⁻¹) * u, v, ?_⟩
    have hL : Polynomial.C ((2 : K0Field)⁻¹) * linLK0 = Polynomial.X - Polynomial.C (W0K0 / 2) := by
      unfold linLK0
      have h2c : (2 : Polynomial K0Field) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
      rw [mul_sub, h2c, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
          inv_mul_cancel₀ (two_ne_zero : (2 : K0Field) ≠ 0), map_one, one_mul, div_eq_inv_mul]
    calc Polynomial.C ((2 : K0Field)⁻¹) * u * linLK0 + v * q12PolyK0 K
        = u * (Polynomial.C ((2 : K0Field)⁻¹) * linLK0) + v * q12PolyK0 K := by ring
      _ = 1 := by rw [hL, huv]
  exact ⟨hdeg12, hcop1, hcopm1, hcopL⟩

private noncomputable def homogW (N : ℕ) (p : Polynomial ℂ) : BivPoly :=
  ∑ j ∈ Finset.range (N + 1),
    Polynomial.C (Polynomial.C (p.coeff j)) *
      (2 * (bivA * bivB + 1)) ^ j * (bivA + bivB) ^ (N - j)

private lemma eval_homogW_eq {S : Type*} [Field S] [Algebra ℂ S] (φ : BivPoly →+* S) (w : S)
    (hc : ∀ c : ℂ, φ (Polynomial.C (Polynomial.C c)) = algebraMap ℂ S c)
    (hw : φ (2 * (bivA * bivB + 1)) = w * φ (bivA + bivB))
    {N : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ N) :
    φ (homogW N p) = φ (bivA + bivB) ^ N * Polynomial.aeval w p := by
  unfold homogW
  rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul, map_mul, map_pow, map_pow, hc, hw, mul_pow, Algebra.smul_def]
  have hpow : φ (bivA + bivB) ^ j * φ (bivA + bivB) ^ (N - j) = φ (bivA + bivB) ^ N := by
    rw [← pow_add, Nat.add_sub_of_le hj_le]
  calc (algebraMap ℂ S) (p.coeff j) * (w ^ j * φ (bivA + bivB) ^ j) * φ (bivA + bivB) ^ (N - j)
      = (φ (bivA + bivB) ^ j * φ (bivA + bivB) ^ (N - j)) * ((algebraMap ℂ S) (p.coeff j) * w ^ j) := by ring
    _ = φ (bivA + bivB) ^ N * ((algebraMap ℂ S) (p.coeff j) * w ^ j) := by rw [hpow]

private noncomputable def jRatK0 : Polynomial K0Field →+* FractionRing (Polynomial K0Field) :=
  algebraMap (Polynomial K0Field) (FractionRing (Polynomial K0Field))

private noncomputable def cToPK0 : ℂ →+* Polynomial K0Field :=
  Polynomial.C.comp (ι0K0.comp Polynomial.C)

private noncomputable def aToPK0 : Polynomial ℂ →+* Polynomial K0Field :=
  Polynomial.eval₂RingHom cToPK0 Polynomial.X

private noncomputable def cToRatK0 : ℂ →+* FractionRing (Polynomial K0Field) :=
  jRatK0.comp cToPK0

private noncomputable def aToRatK0 : Polynomial ℂ →+* FractionRing (Polynomial K0Field) :=
  Polynomial.eval₂RingHom cToRatK0 (jRatK0 Polynomial.X)

private noncomputable def evalRatK0 : BivPoly →+* FractionRing (Polynomial K0Field) :=
  Polynomial.eval₂RingHom aToRatK0 (jRatK0 linNK0 / jRatK0 linLK0)

private lemma sliceBPencil_q12_identity (K : ℂ) :
    (jRatK0 linLK0) ^ 10 * evalRatK0 (sliceBPencil K) =
      jRatK0 ((Polynomial.X ^ 2 - 1) ^ 4 * q12PolyK0 K) := by
  have hL_ne : linLK0 ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun p : Polynomial K0Field => p.coeff 1) h0
    unfold linLK0 at hc1; simp at hc1
  have hjL_ne : jRatK0 linLK0 ≠ 0 := fun h0 =>
    hL_ne ((IsFractionRing.injective (Polynomial K0Field) (FractionRing (Polynomial K0Field)))
      (h0.trans (map_zero jRatK0).symm))
  have hA : evalRatK0 bivA = jRatK0 Polynomial.X := by
    dsimp [evalRatK0, aToRatK0, bivA]; simp
  have hB : evalRatK0 bivB = jRatK0 linNK0 / jRatK0 linLK0 := by
    dsimp [evalRatK0, bivB]; simp
  have hC : ∀ c : ℂ, evalRatK0 (Polynomial.C (Polynomial.C c)) =
      jRatK0 (Polynomial.C (ι0K0 (Polynomial.C c))) := fun c => by
    dsimp [evalRatK0, aToRatK0, cToRatK0, cToPK0]; simp
  unfold sliceBPencil
  rw [sliceBQ1_factored_eq, sliceBF0_factored_eq]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hA, hB, hC]
  have h2 : (2 : FractionRing (Polynomial K0Field)) = jRatK0 2 := (map_ofNat jRatK0 2).symm
  have h3 : (3 : FractionRing (Polynomial K0Field)) = jRatK0 3 := (map_ofNat jRatK0 3).symm
  have h4 : (4 : FractionRing (Polynomial K0Field)) = jRatK0 4 := (map_ofNat jRatK0 4).symm
  have h5 : (5 : FractionRing (Polynomial K0Field)) = jRatK0 5 := (map_ofNat jRatK0 5).symm
  have h6 : (6 : FractionRing (Polynomial K0Field)) = jRatK0 6 := (map_ofNat jRatK0 6).symm
  have h8 : (8 : FractionRing (Polynomial K0Field)) = jRatK0 8 := (map_ofNat jRatK0 8).symm
  have h1 : (1 : FractionRing (Polynomial K0Field)) = jRatK0 1 := (map_one jRatK0).symm
  field_simp [hjL_ne]
  rw [h1, h2, h3, h4, h5, h6, h8]
  simp only [← map_pow, ← map_mul, ← map_add, ← map_sub, ← map_neg]
  congr 1
  unfold q12PolyK0 q12Q1K0 q12F0K0 mQuotK0 linLK0 linNK0
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  ring

private lemma exists_algClosed_root_of_aeval_zero {E : Type*} [Field E] [Algebra ℂ E]
    {a : E} {p : Polynomial ℂ} (hp_ne : p ≠ 0) (hp0 : Polynomial.aeval a p = 0) :
    ∃ r : ℂ, a = algebraMap ℂ E r := by
  suffices ∀ n : ℕ, ∀ q : Polynomial ℂ, q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval a q = 0 →
      ∃ r : ℂ, a = algebraMap ℂ E r from this p.natDegree p le_rfl hp_ne hp0
  intro n
  induction n with
  | zero =>
    intro q hdeg hq_ne hq0
    have h0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq_ne hq0
    rw [Polynomial.aeval_C] at hq0
    have hc_ne : q.coeff 0 ≠ 0 := fun hc => hq_ne (by rw [hc, map_zero])
    exact absurd hq0 ((map_ne_zero_iff (algebraMap ℂ E) (algebraMap ℂ E).injective).mpr hc_ne)
  | succ n ih =>
    intro q hdeg hq_ne hq0
    by_cases h0 : q.natDegree = 0
    · exact ih q (h0.le.trans (Nat.zero_le n)) hq_ne hq0
    · have hdeg_ne : q.degree ≠ 0 := fun hd =>
        h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
      rcases Polynomial.dvd_iff_isRoot.mpr hr with ⟨q', hq_fac⟩
      have hlin_ne : (Polynomial.X - Polynomial.C r) ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hq'_ne : q' ≠ 0 := fun h => hq_ne (by rw [hq_fac, h, mul_zero])
      have hq'_deg : q'.natDegree ≤ n := by
        have hsum := Polynomial.natDegree_mul hlin_ne hq'_ne
        rw [← hq_fac, Polynomial.natDegree_X_sub_C] at hsum
        omega
      rw [hq_fac, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hq0
      rcases mul_eq_zero.mp hq0 with ha_eq | hq'0
      · exact ⟨r, sub_eq_zero.mp ha_eq⟩
      · exact ih q' hq'_deg hq'_ne hq'0

private lemma aeval_w1K1_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    let K1 := FractionRing (Polynomial ℂ)
    let ι1 : Polynomial ℂ →+* K1 := algebraMap (Polynomial ℂ) K1
    let X1 : K1 := ι1 Polynomial.X
    let w1K1 : K1 := (X1 ^ 4 + 1) / X1 ^ 2
    (Polynomial.aeval w1K1 p : K1) ≠ 0 := by
  intro K1 ι1 X1 w1K1 hp0
  have hX_ne : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
  have hX1_ne : X1 ≠ 0 := fun h0 =>
    hX_ne ((IsFractionRing.injective (Polynomial ℂ) K1) (h0.trans (map_zero ι1).symm))
  let d := p.natDegree
  have hp_lc : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  let Q : Polynomial ℂ :=
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (p.coeff k) * (Polynomial.X ^ 4 + 1) ^ k * Polynomial.X ^ (2 * (d - k))
  have hclear : (X1 ^ 2) ^ d * Polynomial.aeval w1K1 p = ι1 Q := by
    dsimp only [Q]
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Algebra.smul_def]
    have hc_alg : algebraMap ℂ K1 (p.coeff k) = ι1 (Polynomial.C (p.coeff k)) := rfl
    rw [hc_alg]
    dsimp only [w1K1, X1]
    rw [div_pow]
    have hpow_split : (ι1 Polynomial.X ^ 2) ^ d =
        (ι1 Polynomial.X ^ 2) ^ k * ι1 Polynomial.X ^ (2 * (d - k)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1; omega
    have hpow_ne : (ι1 Polynomial.X ^ 2) ^ k ≠ 0 := pow_ne_zero k (pow_ne_zero 2 hX1_ne)
    rw [hpow_split, map_mul, map_mul, map_pow, map_pow, map_add, map_pow, map_one]
    calc (ι1 Polynomial.X ^ 2) ^ k * ι1 Polynomial.X ^ (2 * (d - k)) *
            (ι1 (Polynomial.C (p.coeff k)) * ((ι1 Polynomial.X ^ 4 + 1) ^ k / (ι1 Polynomial.X ^ 2) ^ k))
        = ι1 (Polynomial.C (p.coeff k)) *
            (((ι1 Polynomial.X ^ 2) ^ k * ((ι1 Polynomial.X ^ 4 + 1) ^ k / (ι1 Polynomial.X ^ 2) ^ k)) *
              ι1 Polynomial.X ^ (2 * (d - k))) := by ring
      _ = ι1 (Polynomial.C (p.coeff k)) * (ι1 Polynomial.X ^ 4 + 1) ^ k *
            ι1 Polynomial.X ^ (2 * (d - k)) := by
          rw [mul_div_cancel₀ _ hpow_ne]; ring
  rw [hp0, mul_zero] at hclear
  have hQ0 : Q = 0 :=
    (IsFractionRing.injective (Polynomial ℂ) K1) (hclear.symm.trans (map_zero ι1).symm)
  have hQd : Q.coeff (4 * d) = p.coeff d := by
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · simp only [Nat.sub_self, Nat.mul_zero, pow_zero, mul_one, Polynomial.coeff_C_mul]
      have hx4 : (Polynomial.X ^ 4 + 1 : Polynomial ℂ).natDegree ≤ 4 ∧
          (Polynomial.X ^ 4 + 1 : Polynomial ℂ).coeff 4 = 1 := by
        refine ⟨(Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_X_pow_le 4) (natDeg_one_le 4)), ?_⟩
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
      have hpow_d : ∀ m : ℕ, ((Polynomial.X ^ 4 + 1 : Polynomial ℂ) ^ m).natDegree ≤ 4 * m ∧
          ((Polynomial.X ^ 4 + 1 : Polynomial ℂ) ^ m).coeff (4 * m) = 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]
          have hm := biv_top_mul ih.1 hx4.1
          refine ⟨by simpa [Nat.mul_succ] using hm.1, ?_⟩
          rw [show 4 * (m + 1) = 4 * m + 4 by ring, hm.2, ih.2, hx4.2, mul_one]
      rw [(hpow_d d).2, mul_one]
    · intro k hk hkd
      have hk_lt : k < d := by have := Finset.mem_range.mp hk; omega
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      refine ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add
        ((Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left k
            ((Polynomial.natDegree_add_le _ _).trans
              (max_le (Polynomial.natDegree_X_pow_le 4) (natDeg_one_le 4))))))
        (Polynomial.natDegree_X_pow_le (2 * (d - k))))).trans_lt ?_
      omega
    · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  rw [hQ0, Polynomial.coeff_zero] at hQd
  exact hp_lc hQd.symm

private noncomputable def ι01Hom : K0Field →+* FractionRing (Polynomial ℂ) :=
  let K1 := FractionRing (Polynomial ℂ)
  let ι1 : Polynomial ℂ →+* K1 := algebraMap (Polynomial ℂ) K1
  let X1 : K1 := ι1 Polynomial.X
  let w1K1 : K1 := (X1 ^ 4 + 1) / X1 ^ 2
  let g : Polynomial ℂ →+* K1 := (Polynomial.aeval w1K1).toRingHom
  (IsLocalization.lift (M := nonZeroDivisors (Polynomial ℂ)) (g := g)
    (fun y => isUnit_iff_ne_zero.mpr (aeval_w1K1_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp y.2)))).comp
    ofFracK0.symm.toRingHom

private lemma ι01Hom_ι0K0 (p : Polynomial ℂ) :
    let K1 := FractionRing (Polynomial ℂ)
    let ι1 : Polynomial ℂ →+* K1 := algebraMap (Polynomial ℂ) K1
    let X1 : K1 := ι1 Polynomial.X
    let w1K1 : K1 := (X1 ^ 4 + 1) / X1 ^ 2
    ι01Hom (ι0K0 p) = Polynomial.aeval w1K1 p := by
  unfold ι01Hom ι0K0
  simp only [RingHom.comp_apply, RingEquiv.symm_toRingHom_apply_toRingHom_apply,
    IsLocalization.lift_eq]
  rfl

private lemma ι01Hom_W0K0 :
    let K1 := FractionRing (Polynomial ℂ)
    let ι1 : Polynomial ℂ →+* K1 := algebraMap (Polynomial ℂ) K1
    let X1 : K1 := ι1 Polynomial.X
    ι01Hom W0K0 = (X1 ^ 4 + 1) / X1 ^ 2 := by
  unfold W0K0
  rw [ι01Hom_ι0K0]
  simp

set_option linter.style.haveILetI false in
private lemma exists_k1_span_four (z : FractionRing (Polynomial ℂ)) :
    let K1 := FractionRing (Polynomial ℂ)
    let ι1 : Polynomial ℂ →+* K1 := algebraMap (Polynomial ℂ) K1
    let X1 : K1 := ι1 Polynomial.X
    ∃ f : Fin 4 → K0Field, z = ∑ r : Fin 4, ι01Hom (f r) * X1 ^ (r : ℕ) := by
  intro K1 ι1 X1
  letI : Algebra K0Field K1 := ι01Hom.toAlgebra
  have hsmul : ∀ (c : K0Field) (y : K1), c • y = ι01Hom c * y := fun _ _ => rfl
  have hX_ne : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
  have hX1_ne : X1 ≠ 0 := fun h0 =>
    hX_ne ((IsFractionRing.injective (Polynomial ℂ) K1) (h0.trans (map_zero ι1).symm))
  let L4 : (Fin 4 → K0Field) →ₗ[K0Field] K1 :=
    { toFun := fun f => ∑ r : Fin 4, f r • X1 ^ (r : ℕ)
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hsmul, map_mul, Finset.mul_sum, mul_assoc] }
  let V4 := LinearMap.range L4
  have hmem_pow_lt4 : ∀ (r : Fin 4), X1 ^ (r : ℕ) ∈ V4 := fun r => by
    refine ⟨fun s => if s = r then 1 else 0, ?_⟩
    change ∑ s : Fin 4, (if s = r then (1 : K0Field) else 0) • X1 ^ (s : ℕ) = X1 ^ (r : ℕ)
    simp
  have hX1_4 : X1 ^ 4 = W0K0 • X1 ^ 2 - (1 : K0Field) • X1 ^ 0 := by
    rw [hsmul, hsmul, map_one, one_mul, pow_zero, ι01Hom_W0K0]
    dsimp only [X1]
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hX1_ne)]
    ring
  have hX1_pow_mem : ∀ n : ℕ, X1 ^ n ∈ V4 := by
    intro n
    induction n with
    | zero => exact hmem_pow_lt4 0
    | succ n ih =>
      rcases ih with ⟨f, hf⟩
      rw [pow_succ, ← hf]
      change (∑ r : Fin 4, f r • X1 ^ (r : ℕ)) * X1 ∈ V4
      rw [Finset.sum_mul]
      refine V4.sum_mem fun r _ => ?_
      have hmul_r : (f r • X1 ^ (r : ℕ)) * X1 = f r • X1 ^ ((r : ℕ) + 1) := by
        rw [hsmul, hsmul, mul_assoc, ← pow_succ]
      rw [hmul_r]
      refine V4.smul_mem (f r) ?_
      fin_cases r
      · exact hmem_pow_lt4 1
      · exact hmem_pow_lt4 2
      · exact hmem_pow_lt4 3
      · change X1 ^ 4 ∈ V4
        rw [hX1_4]
        exact V4.sub_mem (V4.smul_mem W0K0 (hmem_pow_lt4 2)) (V4.smul_mem 1 (hmem_pow_lt4 0))
  have hmul_V4 : ∀ {x y : K1}, x ∈ V4 → y ∈ V4 → x * y ∈ V4 := by
    rintro _ _ ⟨fx, rfl⟩ ⟨fy, rfl⟩
    change (∑ r : Fin 4, fx r • X1 ^ (r : ℕ)) * (∑ s : Fin 4, fy s • X1 ^ (s : ℕ)) ∈ V4
    rw [Finset.sum_mul]
    refine V4.sum_mem fun r _ => ?_
    rw [Finset.mul_sum]
    refine V4.sum_mem fun s _ => ?_
    have hprod_rs : (fx r • X1 ^ (r : ℕ)) * (fy s • X1 ^ (s : ℕ)) =
        (fx r * fy s) • X1 ^ ((r : ℕ) + (s : ℕ)) := by
      rw [hsmul, hsmul, hsmul, map_mul, pow_add]; ring
    rw [hprod_rs]
    exact V4.smul_mem (fx r * fy s) (hX1_pow_mem _)
  have h1_V4 : (1 : K1) ∈ V4 := by simpa using hX1_pow_mem 0
  let V4Alg : Subalgebra K0Field K1 :=
    { carrier := V4
      mul_mem' := hmul_V4
      one_mem' := h1_V4
      add_mem' := V4.add_mem
      zero_mem' := V4.zero_mem
      algebraMap_mem' := fun c => by
        change ι01Hom c ∈ V4
        have : ι01Hom c = c • (1 : K1) := by rw [hsmul, mul_one]
        rw [this]; exact V4.smul_mem c h1_V4 }
  have : Module.Finite K0Field V4Alg :=
    show FiniteDimensional K0Field V4 from inferInstance
  have hIsField : IsField V4Alg := IsField.of_isDomain_of_finite K0Field V4Alg
  have hinv_V4 : ∀ {y : K1}, y ∈ V4 → y ≠ 0 → y⁻¹ ∈ V4 := by
    intro y hy hy_ne
    have hy_alg_ne : (⟨y, hy⟩ : V4Alg) ≠ 0 := fun h0 => hy_ne (congrArg Subtype.val h0)
    obtain ⟨w, hw⟩ := hIsField.mul_inv_cancel hy_alg_ne
    have hval : y * w.1 = 1 := congrArg Subtype.val hw
    have hinv_eq : y⁻¹ = w.1 := inv_eq_of_mul_eq_one_right hval
    rw [hinv_eq]; exact w.2
  have hpoly_V4 : ∀ p : Polynomial ℂ, ι1 p ∈ V4 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => rw [map_add]; exact V4.add_mem ih1 ih2
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hc_eq : ι1 (Polynomial.C c) = (ι0K0 (Polynomial.C c)) • (1 : K1) := by
        rw [hsmul, ι01Hom_ι0K0, Polynomial.aeval_C, mul_one]; rfl
      rw [hc_eq]
      exact hmul_V4 (V4.smul_mem _ h1_V4) (hX1_pow_mem n)
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) z
  have hq_ne : (q : Polynomial ℂ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.2
  have hιq_ne : ι1 (q : Polynomial ℂ) ≠ 0 := fun h0 =>
    hq_ne ((IsFractionRing.injective (Polynomial ℂ) K1) (h0.trans (map_zero ι1).symm))
  have hz_eq : z = ι1 p * (ι1 (q : Polynomial ℂ))⁻¹ := by
    apply mul_right_cancel₀ hιq_ne
    rw [mul_assoc, inv_mul_cancel₀ hιq_ne, mul_one]
    exact hpq
  have hz_V4 : z ∈ V4 := by
    rw [hz_eq]; exact hmul_V4 (hpoly_V4 p) (hinv_V4 (hpoly_V4 q) hιq_ne)
  rcases hz_V4 with ⟨f, hf⟩
  exact ⟨f, hf.symm⟩

/-! ### Main `[192 : 4] = 48` Degree Bound on Every Irreducible Factor `R_1` of `q64Poly (K : ℂ)` -/

private lemma ak_scale_ring_id {R : Type*} [CommRing R]
    (x1 x2 w1m4 v2 kC ns5T ni5T nsigT : R) :
    -16 * x1 ^ 4 * x2 ^ 4 * (x1 ^ 4 * w1m4) ^ 2 * (x2 ^ 2 * v2) ^ 2 *
        (kC * (x1 ^ 4 * x2 ^ 4 * ns5T) - x1 ^ 4 * x2 ^ 4 * ni5T) -
      (x1 ^ 4 * x2 ^ 4 * ni5T) * (x1 ^ 4 * x2 ^ 2 * nsigT) ^ 2 * (x1 ^ 4 * x2 ^ 4 * ns5T) =
    x1 ^ 16 * x2 ^ 12 *
      (-16 * w1m4 ^ 2 * v2 ^ 2 * (kC * ns5T - ni5T) - ni5T * nsigT ^ 2 * ns5T) := by
  ring

private lemma bp_scale_ring_id {R : Type*} [CommRing R]
    (x1 x2 w1m4 v2 ni5T nsigT : R) :
    8 * x1 ^ 2 * x2 ^ 2 * (x1 ^ 4 * w1m4) * (x2 ^ 2 * v2) *
        (x1 ^ 4 * x2 ^ 4 * ni5T) * (x1 ^ 4 * x2 ^ 2 * nsigT) =
      x1 ^ 14 * x2 ^ 10 * (8 * w1m4 * v2 * ni5T * nsigT) := by
  ring

private lemma q64_scale_ring_id {R : Type*} [CommRing R]
    (x1 x2 akT bpT ns5T : R) :
    x1 ^ 32 * x2 ^ 24 * (akT ^ 2 + bpT ^ 2 * ns5T) =
      (x1 ^ 16 * x2 ^ 12 * akT) ^ 2 + (x1 ^ 14 * x2 ^ 10 * bpT) ^ 2 * (x1 ^ 4 * x2 ^ 4 * ns5T) := by
  ring

set_option maxHeartbeats 800000 in
private lemma exists_sliceBPencil_kummer_lift
    {E : Type*} [Field E] [CharZero E] [Algebra ℂ E]
    {K : ℝ} (hK : 234 ≤ K)
    (evE : BivPoly →+* E)
    (hevE_q64 : evE (q64Poly (K : ℂ)) = 0)
    (hevE_C_ne : ∀ p : Polynomial ℂ, p ≠ 0 → evE (Polynomial.C p) ≠ 0)
    (hevE_CC : ∀ c : ℂ, evE (Polynomial.C (Polynomial.C c)) = algebraMap ℂ E c) :
    ∃ (aE bE : E) (sE : Fin 4 → E),
      let x1 : E := evE bivA
      let w1 : E := (x1 ^ 4 + 1) / x1 ^ 2
      let φ0 : BivPoly →+* E := Polynomial.eval₂RingHom (Polynomial.aeval aE).toRingHom bE
      aE + bE ≠ 0 ∧
      (aE + bE) * w1 = 2 * (aE * bE + 1) ∧
      φ0 (sliceBPencil (K : ℂ)) = 0 ∧
      RingHom.ker φ0 = Ideal.span {sliceBPencil (K : ℂ)} ∧
      ∀ j : Fin 4, (sE j) ^ 2 = φ0 (bivH j) := by
  let x1 : E := evE bivA
  let x2 : E := evE bivB
  let iE : E := evE bivI
  have hiE_sq : iE ^ 2 = -1 := by
    dsimp only [iE]; rw [← map_pow, bivI_sq, map_neg, map_one]
  have hx1_ne : x1 ≠ 0 := hevE_C_ne Polynomial.X Polynomial.X_ne_zero
  have hx1_4m1_ne : x1 ^ 4 - 1 ≠ 0 := by
    have heq : x1 ^ 4 - 1 = evE (Polynomial.C (Polynomial.X ^ 4 - 1)) := by
      dsimp [x1, bivA]; simp
    rw [heq]
    refine hevE_C_ne _ fun h0 => ?_
    have hc0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h0
    simp at hc0
  have hKC_ne : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hKC_m3_ne : (K : ℂ) - 3 ≠ 0 := by
    have : ((K - 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    simpa using this
  have hiE_alg : iE = algebraMap ℂ E Complex.I := hevE_CC Complex.I
  let ns5E := evE q64NS5
  let ni5E := evE q64NI5
  let nsigE := evE q64NSig4
  let akE := evE (q64AK (K : ℂ))
  let bpE := evE q64BP
  have hns5_def : ns5E = (x2 ^ 4 - x1 ^ 4) * (x1 ^ 4 * x2 ^ 4 - 1) := by
    dsimp [ns5E, x1, x2]; unfold q64NS5
    simp only [map_mul, map_sub, map_pow, map_one]
  have hni5_def : ni5E = 3 * x1 ^ 4 * (x2 ^ 4 - 1) ^ 2 - 3 * (x1 ^ 4 + 1) ^ 2 * x2 ^ 4 -
      20 * x1 ^ 4 * x2 ^ 4 := by
    dsimp [ni5E, x1, x2]; unfold q64NI5
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
  have hnsig_def : nsigE = ((x1 ^ 4 - 1) ^ 2 + 8 * x1 ^ 2 * (x1 ^ 4 + 1)) * (x2 ^ 4 - 1) -
      8 * iE * (x1 ^ 4 - 1) ^ 2 * x2 ^ 2 := by
    dsimp [nsigE, x1, x2, iE]; unfold q64NSig4
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
  have hak_def : akE = -16 * x1 ^ 4 * x2 ^ 4 * (x1 ^ 4 - 1) ^ 4 * (x2 ^ 4 - 1) ^ 2 *
      (algebraMap ℂ E (K : ℂ) * ns5E - ni5E) - ni5E * nsigE ^ 2 * ns5E := by
    dsimp [akE, ns5E, ni5E, nsigE, x1, x2]; unfold q64AK
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hevE_CC]
  have hbp_def : bpE = 8 * x1 ^ 2 * x2 ^ 2 * (x1 ^ 4 - 1) ^ 2 * (x2 ^ 4 - 1) * ni5E * nsigE := by
    dsimp [bpE, ni5E, nsigE, x1, x2]; unfold q64BP
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat]
  have hq64_eq : akE ^ 2 + bpE ^ 2 * ns5E = 0 := by
    dsimp [akE, bpE, ns5E]; rw [← map_pow, ← map_pow, ← map_mul, ← map_add]; exact hevE_q64
  -- Non-vanishing of `x2`, `x2^4 - 1`, `ns5E`, `ni5E`, `nsigE`, `bpE`:
  have hx2_ne : x2 ≠ 0 := by
    intro hx20
    have hbp0 : bpE = 0 := by rw [hbp_def, hx20]; ring
    have hak0 : akE = 0 := sq_eq_zero_iff.mp (by rw [hbp0, zero_pow (by decide), zero_mul, add_zero] at hq64_eq; exact hq64_eq)
    rw [hak_def, hns5_def, hni5_def, hnsig_def, hx20] at hak0
    have hC0 : evE (Polynomial.C (-3 * Polynomial.X ^ 8 *
        ((Polynomial.X ^ 4 - 1) ^ 2 + 8 * Polynomial.X ^ 2 * (Polynomial.X ^ 4 + 1)) ^ 2)) = 0 := by
      dsimp only [x1, bivA] at hak0
      simp only [map_mul, map_neg, map_pow, map_add, map_sub, map_one, map_ofNat]
      linear_combination hak0
    refine hevE_C_ne _ (fun h0 => ?_) hC0
    have hc8 := congrArg (fun p : Polynomial ℂ => p.coeff 8) h0
    have hmul : (-3 : Polynomial ℂ) * Polynomial.X ^ 8 *
        ((Polynomial.X ^ 4 - 1) ^ 2 + 8 * Polynomial.X ^ 2 * (Polynomial.X ^ 4 + 1)) ^ 2 =
        ((-3 : Polynomial ℂ) * ((Polynomial.X ^ 4 - 1) ^ 2 + 8 * Polynomial.X ^ 2 * (Polynomial.X ^ 4 + 1)) ^ 2) *
          Polynomial.X ^ 8 := by ring
    rw [hmul, Polynomial.coeff_mul_X_pow, Polynomial.coeff_zero, Polynomial.coeff_zero_eq_eval_zero] at hc8
    simp at hc8
  have hx2_4m1_ne : x2 ^ 4 - 1 ≠ 0 := by
    intro hx24
    have hbp0 : bpE = 0 := by rw [hbp_def, hx24]; ring
    have hak0 : akE = 0 := sq_eq_zero_iff.mp (by rw [hbp0, zero_pow (by decide), zero_mul, add_zero] at hq64_eq; exact hq64_eq)
    have hx2_4 : x2 ^ 4 = 1 := sub_eq_zero.mp hx24
    have hnsig2 : nsigE ^ 2 = -64 * (x1 ^ 4 - 1) ^ 4 := by
      rw [hnsig_def, hx24, mul_zero, zero_sub]
      calc (- (8 * iE * (x1 ^ 4 - 1) ^ 2 * x2 ^ 2)) ^ 2
          = 64 * iE ^ 2 * (x1 ^ 4 - 1) ^ 4 * x2 ^ 4 := by ring
        _ = -64 * (x1 ^ 4 - 1) ^ 4 := by rw [hiE_sq, hx2_4]; ring
    rw [hak_def, hnsig2, hns5_def, hni5_def, hx24, hx2_4] at hak0
    have hC0 : evE (Polynomial.C (64 * (Polynomial.X ^ 4 - 1) ^ 6 *
        (3 * Polynomial.X ^ 8 + 26 * Polynomial.X ^ 4 + 3))) = 0 := by
      dsimp only [x1, bivA] at hak0
      simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat]
      linear_combination hak0
    refine hevE_C_ne _ (fun h0 => ?_) hC0
    have hev0 := congrArg (fun p : Polynomial ℂ => p.eval 0) h0
    simp at hev0
  have hns5_ne : ns5E ≠ 0 := by
    intro hns5_0
    have hak0 : akE = 0 := sq_eq_zero_iff.mp (by rw [hns5_0, mul_zero, add_zero] at hq64_eq; exact hq64_eq)
    simp only [hak_def, hns5_0, mul_zero, zero_sub, mul_neg, sub_zero] at hak0
    have hpre_ne : -16 * x1 ^ 4 * x2 ^ 4 * (x1 ^ 4 - 1) ^ 4 * (x2 ^ 4 - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hx1_ne))
        (pow_ne_zero 4 hx2_ne)) (pow_ne_zero 4 hx1_4m1_ne)) (pow_ne_zero 2 hx2_4m1_ne)
    have hni5_0 : ni5E = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hak0)).resolve_left hpre_ne
    rw [hns5_def] at hns5_0
    rw [hni5_def] at hni5_0
    rcases mul_eq_zero.mp hns5_0 with h1 | h2
    · have hx2_eq : x2 ^ 4 = x1 ^ 4 := sub_eq_zero.mp h1
      rw [hx2_eq] at hni5_0
      have h32 : -32 * x1 ^ 8 = 0 := by linear_combination hni5_0
      exact mul_ne_zero (by norm_num) (pow_ne_zero 8 hx1_ne) h32
    · have h32 : -32 * x1 ^ 4 = 0 := by
        calc -32 * x1 ^ 4
            = x1 ^ 4 * (3 * x1 ^ 4 * (x2 ^ 4 - 1) ^ 2 - 3 * (x1 ^ 4 + 1) ^ 2 * x2 ^ 4 -
                20 * x1 ^ 4 * x2 ^ 4) -
              (3 * x1 ^ 4 * x2 ^ 4 - 3 * x1 ^ 8 - 32 * x1 ^ 4) * (x1 ^ 4 * x2 ^ 4 - 1) := by ring
          _ = 0 := by rw [hni5_0, h2]; ring
      exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hx1_ne) h32
  have hni5_ne : ni5E ≠ 0 := by
    intro hni5_0
    have hbp0 : bpE = 0 := by rw [hbp_def, hni5_0]; ring
    have hak0 : akE = 0 := sq_eq_zero_iff.mp (by rw [hbp0, zero_pow (by decide), zero_mul, add_zero] at hq64_eq; exact hq64_eq)
    rw [hak_def, hni5_0] at hak0
    simp only [sub_zero, zero_mul] at hak0
    have hprod_ne : -16 * x1 ^ 4 * x2 ^ 4 * (x1 ^ 4 - 1) ^ 4 * (x2 ^ 4 - 1) ^ 2 *
        (algebraMap ℂ E (K : ℂ) * ns5E) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 4 hx1_ne)) (pow_ne_zero 4 hx2_ne)) (pow_ne_zero 4 hx1_4m1_ne))
        (pow_ne_zero 2 hx2_4m1_ne)) (mul_ne_zero ((map_ne_zero_iff (algebraMap ℂ E) (algebraMap ℂ E).injective).mpr hKC_ne) hns5_ne)
    exact hprod_ne hak0
  have hnsig_ne : nsigE ≠ 0 := by
    intro hnsig_0
    have hbp0 : bpE = 0 := by rw [hbp_def, hnsig_0]; ring
    have hak0 : akE = 0 := sq_eq_zero_iff.mp (by rw [hbp0, zero_pow (by decide), zero_mul, add_zero] at hq64_eq; exact hq64_eq)
    rw [hak_def, hnsig_0, zero_pow (by decide), mul_zero, zero_mul, sub_zero] at hak0
    have hpre_ne : -16 * x1 ^ 4 * x2 ^ 4 * (x1 ^ 4 - 1) ^ 4 * (x2 ^ 4 - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hx1_ne))
        (pow_ne_zero 4 hx2_ne)) (pow_ne_zero 4 hx1_4m1_ne)) (pow_ne_zero 2 hx2_4m1_ne)
    have hKdiff : algebraMap ℂ E (K : ℂ) * ns5E - ni5E = 0 :=
      (mul_eq_zero.mp hak0).resolve_left hpre_ne
    let S1E : E := (x1 ^ 4 - 1) ^ 2 + 8 * x1 ^ 2 * (x1 ^ 4 + 1)
    have hS1_u : S1E ^ 2 * (x2 ^ 4 - 1) ^ 2 = -64 * (x1 ^ 4 - 1) ^ 4 * x2 ^ 4 := by
      have h1 : S1E * (x2 ^ 4 - 1) = 8 * iE * (x1 ^ 4 - 1) ^ 2 * x2 ^ 2 :=
        sub_eq_zero.mp (by dsimp [S1E]; rw [← hnsig_def]; exact hnsig_0)
      calc S1E ^ 2 * (x2 ^ 4 - 1) ^ 2
          = (S1E * (x2 ^ 4 - 1)) ^ 2 := by ring
        _ = 64 * iE ^ 2 * (x1 ^ 4 - 1) ^ 4 * x2 ^ 4 := by rw [h1]; ring
        _ = -64 * (x1 ^ 4 - 1) ^ 4 * x2 ^ 4 := by rw [hiE_sq]; ring
    have hpoly_x1 : x2 ^ 4 * (-64 * (algebraMap ℂ E (K : ℂ) - 3) * x1 ^ 4 * (x1 ^ 4 - 1) ^ 4 -
        ((algebraMap ℂ E (K : ℂ) - 3) * (x1 ^ 4 - 1) ^ 2 - 32 * x1 ^ 4) * S1E ^ 2) = 0 := by
      rw [hns5_def, hni5_def] at hKdiff
      linear_combination S1E ^ 2 * hKdiff - (algebraMap ℂ E (K : ℂ) - 3) * x1 ^ 4 * hS1_u
    have hbr_0 := (mul_eq_zero.mp hpoly_x1).resolve_left (pow_ne_zero 4 hx2_ne)
    let P24 : Polynomial ℂ :=
      -64 * Polynomial.C ((K : ℂ) - 3) * Polynomial.X ^ 4 * (Polynomial.X ^ 4 - 1) ^ 4 -
      (Polynomial.C ((K : ℂ) - 3) * (Polynomial.X ^ 4 - 1) ^ 2 - 32 * Polynomial.X ^ 4) *
        ((Polynomial.X ^ 4 - 1) ^ 2 + 8 * Polynomial.X ^ 2 * (Polynomial.X ^ 4 + 1)) ^ 2
    have hevP24 : evE (Polynomial.C P24) = 0 := by
      dsimp only [P24]
      simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, hevE_CC]
      dsimp only [S1E, x1, bivA] at hbr_0
      simpa [map_sub, map_add, map_one, map_ofNat] using hbr_0
    refine hevE_C_ne P24 (fun h0 => ?_) hevP24
    have hev0 := congrArg (fun p : Polynomial ℂ => p.eval 0) h0
    dsimp only [P24] at hev0
    simp at hev0
    exact hKC_m3_ne (by linear_combination -hev0)
  have hbp_ne : bpE ≠ 0 := by
    rw [hbp_def]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (pow_ne_zero 2 hx1_ne)) (pow_ne_zero 2 hx2_ne)) (pow_ne_zero 2 hx1_4m1_ne))
      hx2_4m1_ne) hni5_ne) hnsig_ne
  -- Reduced `(w1, v2, r5)` and `(a_E, b_E)` coordinates in `E` (opaque FVars to prevent `let`-DAG `whnf` blowup):
  let w1 : E := (x1 ^ 4 + 1) / x1 ^ 2
  obtain ⟨v2, hv2_def⟩ : ∃ v2 : E, v2 = (x2 ^ 4 - 1) / x2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨ns5T, hns5T_def⟩ : ∃ ns5T : E, ns5T = v2 ^ 2 - w1 ^ 2 + 4 := ⟨_, rfl⟩
  obtain ⟨ni5T, hni5T_def⟩ : ∃ ni5T : E, ni5T = 3 * v2 ^ 2 - 3 * w1 ^ 2 - 20 := ⟨_, rfl⟩
  obtain ⟨nsigT, hnsigT_def⟩ : ∃ nsigT : E,
    nsigT = (w1 ^ 2 + 8 * w1 - 4) * v2 - 8 * iE * (w1 ^ 2 - 4) := ⟨_, rfl⟩
  obtain ⟨akT, hakT_def⟩ : ∃ akT : E,
    akT = -16 * (w1 ^ 2 - 4) ^ 2 * v2 ^ 2 * (algebraMap ℂ E (K : ℂ) * ns5T - ni5T) -
      ni5T * nsigT ^ 2 * ns5T := ⟨_, rfl⟩
  obtain ⟨bpT, hbpT_def⟩ : ∃ bpT : E, bpT = 8 * (w1 ^ 2 - 4) * v2 * ni5T * nsigT := ⟨_, rfl⟩
  have hns5_scale : ns5E = x1 ^ 4 * x2 ^ 4 * ns5T := by
    rw [hns5T_def, hv2_def, hns5_def]; dsimp only [w1]; field_simp [hx1_ne, hx2_ne]; try ring
  have hni5_scale : ni5E = x1 ^ 4 * x2 ^ 4 * ni5T := by
    rw [hni5T_def, hv2_def, hni5_def]; dsimp only [w1]; field_simp [hx1_ne, hx2_ne]
  have hnsig_scale : nsigE = x1 ^ 4 * x2 ^ 2 * nsigT := by
    rw [hnsigT_def, hv2_def, hnsig_def]; dsimp only [w1]; field_simp [hx1_ne, hx2_ne]; try ring
  have hw1m4 : (x1 ^ 4 - 1) ^ 2 = x1 ^ 4 * (w1 ^ 2 - 4) := by
    dsimp only [w1]; field_simp [hx1_ne]; try ring
  have hv2_f : x2 ^ 4 - 1 = x2 ^ 2 * v2 := by
    rw [hv2_def]; field_simp [hx2_ne]
  have hak_scale : akE = x1 ^ 16 * x2 ^ 12 * akT := by
    have hpow4 : (x1 ^ 4 - 1) ^ 4 = (x1 ^ 4 * (w1 ^ 2 - 4)) ^ 2 := by
      calc (x1 ^ 4 - 1) ^ 4 = ((x1 ^ 4 - 1) ^ 2) ^ 2 := by ring
        _ = (x1 ^ 4 * (w1 ^ 2 - 4)) ^ 2 := by rw [hw1m4]
    rw [hak_def, hakT_def, hns5_scale, hni5_scale, hnsig_scale, hv2_f, hpow4]
    exact ak_scale_ring_id x1 x2 (w1 ^ 2 - 4) v2 (algebraMap ℂ E (K : ℂ)) ns5T ni5T nsigT
  have hbp_scale : bpE = x1 ^ 14 * x2 ^ 10 * bpT := by
    rw [hbp_def, hbpT_def, hni5_scale, hnsig_scale, hw1m4, hv2_f]
    exact bp_scale_ring_id x1 x2 (w1 ^ 2 - 4) v2 ni5T nsigT
  have hbpT_ne : bpT ≠ 0 := fun h0 => hbp_ne (by rw [hbp_scale, h0, mul_zero])
  have hnsigT_ne : nsigT ≠ 0 := fun h0 => hnsig_ne (by rw [hnsig_scale, h0, mul_zero])
  have hni5T_ne : ni5T ≠ 0 := fun h0 => hni5_ne (by rw [hni5_scale, h0, mul_zero])
  have hq64T_eq : akT ^ 2 + bpT ^ 2 * ns5T = 0 := by
    have hscale : x1 ^ 32 * x2 ^ 24 * (akT ^ 2 + bpT ^ 2 * ns5T) = 0 := by
      calc x1 ^ 32 * x2 ^ 24 * (akT ^ 2 + bpT ^ 2 * ns5T)
          = (x1 ^ 16 * x2 ^ 12 * akT) ^ 2 + (x1 ^ 14 * x2 ^ 10 * bpT) ^ 2 * (x1 ^ 4 * x2 ^ 4 * ns5T) :=
              q64_scale_ring_id x1 x2 akT bpT ns5T
        _ = akE ^ 2 + bpE ^ 2 * ns5E := by rw [← hak_scale, ← hbp_scale, ← hns5_scale]
        _ = 0 := hq64_eq
    exact (mul_eq_zero.mp hscale).resolve_left
      (mul_ne_zero (pow_ne_zero 32 hx1_ne) (pow_ne_zero 24 hx2_ne))
  obtain ⟨r5, hr5_def⟩ : ∃ r5 : E, r5 = -akT / bpT := ⟨_, rfl⟩
  have hak_r5 : akT + r5 * bpT = 0 := by
    rw [hr5_def, div_mul_cancel₀ _ hbpT_ne]; ring
  have hr5_sq : r5 ^ 2 = w1 ^ 2 - v2 ^ 2 - 4 := by
    have h1 : bpT ^ 2 * (r5 ^ 2 + ns5T) = 0 := by
      rw [hr5_def, div_pow, neg_sq, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hbpT_ne)]
      exact hq64T_eq
    have h2 : r5 ^ 2 + ns5T = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hbpT_ne)
    rw [hns5T_def] at h2
    linear_combination h2
  obtain ⟨DE, hDE_def⟩ : ∃ DE : E, DE = w1 - r5 := ⟨_, rfl⟩
  have hDE_ne : DE ≠ 0 := by
    intro hD0
    have hr5_w1 : r5 = w1 := (sub_eq_zero.mp (hDE_def ▸ hD0)).symm
    have hv2_sq : v2 ^ 2 + 4 = 0 := by
      rw [hr5_w1] at hr5_sq; linear_combination hr5_sq
    have hv2_cases : v2 = 2 * iE ∨ v2 = -2 * iE := by
      have hfac : (v2 - 2 * iE) * (v2 + 2 * iE) = 0 := by
        calc (v2 - 2 * iE) * (v2 + 2 * iE) = v2 ^ 2 - 4 * iE ^ 2 := by ring
          _ = v2 ^ 2 + 4 := by rw [hiE_sq]; ring
          _ = 0 := hv2_sq
      rcases mul_eq_zero.mp hfac with hm | hp
      · exact Or.inl (sub_eq_zero.mp hm)
      · exact Or.inr (by linear_combination hp)
    have hns5_w : ns5T = -w1 ^ 2 := by rw [hns5T_def]; linear_combination hv2_sq
    have hni5_w : ni5T = -3 * w1 ^ 2 - 32 := by rw [hni5T_def]; linear_combination 3 * hv2_sq
    have hrel_w := hak_r5
    rw [hr5_w1, hakT_def, hbpT_def, hns5_w, hni5_w] at hrel_w
    have hevE_X : evE (Polynomial.C Polynomial.X) = x1 := rfl
    rcases hv2_cases with hv2_p | hv2_m
    · have hnsig_p : nsigT = iE * (-6 * w1 ^ 2 + 16 * w1 + 24) := by
        rw [hnsigT_def, hv2_p]; ring
      rw [hnsig_p, hv2_p] at hrel_w
      have hpoly_w : 108 * w1 ^ 8 - 864 * w1 ^ 7 +
          (2016 - 64 * algebraMap ℂ E (K : ℂ)) * w1 ^ 6 - 4608 * w1 ^ 5 +
          (6336 + 512 * algebraMap ℂ E (K : ℂ)) * w1 ^ 4 + 44544 * w1 ^ 3 +
          (-27648 - 1024 * algebraMap ℂ E (K : ℂ)) * w1 ^ 2 - 49152 * w1 + 32768 = 0 := by
        have hv2_p2 : (2 * iE) ^ 2 = -4 := by calc (2 * iE) ^ 2 = 4 * iE ^ 2 := by ring
          _ = -4 := by rw [hiE_sq]; ring
        have hnsig_p2 : (iE * (-6 * w1 ^ 2 + 16 * w1 + 24)) ^ 2 =
            -(-6 * w1 ^ 2 + 16 * w1 + 24) ^ 2 := by
          calc (iE * (-6 * w1 ^ 2 + 16 * w1 + 24)) ^ 2
              = iE ^ 2 * (-6 * w1 ^ 2 + 16 * w1 + 24) ^ 2 := by ring
            _ = -(-6 * w1 ^ 2 + 16 * w1 + 24) ^ 2 := by rw [hiE_sq]; ring
        have hiE2 : (2 * iE) * (iE * (-6 * w1 ^ 2 + 16 * w1 + 24)) =
            -2 * (-6 * w1 ^ 2 + 16 * w1 + 24) := by
          calc (2 * iE) * (iE * (-6 * w1 ^ 2 + 16 * w1 + 24))
              = 2 * iE ^ 2 * (-6 * w1 ^ 2 + 16 * w1 + 24) := by ring
            _ = -2 * (-6 * w1 ^ 2 + 16 * w1 + 24) := by rw [hiE_sq]; ring
        have hrel_step : -16 * (w1 ^ 2 - 4) ^ 2 * (-4) * (algebraMap ℂ E (K : ℂ) * (-w1 ^ 2) - (-3 * w1 ^ 2 - 32)) -
            (-3 * w1 ^ 2 - 32) * (-(-6 * w1 ^ 2 + 16 * w1 + 24) ^ 2) * (-w1 ^ 2) +
            w1 * (8 * (w1 ^ 2 - 4) * (-3 * w1 ^ 2 - 32) * (-2 * (-6 * w1 ^ 2 + 16 * w1 + 24))) = 0 := by
          have h3rd : w1 * (8 * (w1 ^ 2 - 4) * (2 * iE) * (-3 * w1 ^ 2 - 32) * (iE * (-6 * w1 ^ 2 + 16 * w1 + 24))) =
              w1 * (8 * (w1 ^ 2 - 4) * (-3 * w1 ^ 2 - 32) * ((2 * iE) * (iE * (-6 * w1 ^ 2 + 16 * w1 + 24)))) := by ring
          rw [hv2_p2, hnsig_p2, h3rd, hiE2] at hrel_w
          exact hrel_w
        linear_combination hrel_step
      let P32 : Polynomial ℂ :=
        108 * (Polynomial.X ^ 4 + 1) ^ 8 -
        864 * (Polynomial.X ^ 4 + 1) ^ 7 * Polynomial.X ^ 2 +
        Polynomial.C (2016 - 64 * (K : ℂ)) * (Polynomial.X ^ 4 + 1) ^ 6 * Polynomial.X ^ 4 -
        4608 * (Polynomial.X ^ 4 + 1) ^ 5 * Polynomial.X ^ 6 +
        Polynomial.C (6336 + 512 * (K : ℂ)) * (Polynomial.X ^ 4 + 1) ^ 4 * Polynomial.X ^ 8 +
        44544 * (Polynomial.X ^ 4 + 1) ^ 3 * Polynomial.X ^ 10 +
        Polynomial.C (-27648 - 1024 * (K : ℂ)) * (Polynomial.X ^ 4 + 1) ^ 2 * Polynomial.X ^ 12 -
        49152 * (Polynomial.X ^ 4 + 1) * Polynomial.X ^ 14 +
        32768 * Polynomial.X ^ 16
      have hev32 : evE (Polynomial.C P32) = 0 := by
        have hmul16 : x1 ^ 16 * (108 * w1 ^ 8 - 864 * w1 ^ 7 +
            (2016 - 64 * algebraMap ℂ E (K : ℂ)) * w1 ^ 6 - 4608 * w1 ^ 5 +
            (6336 + 512 * algebraMap ℂ E (K : ℂ)) * w1 ^ 4 + 44544 * w1 ^ 3 +
            (-27648 - 1024 * algebraMap ℂ E (K : ℂ)) * w1 ^ 2 - 49152 * w1 + 32768) = 0 := by
          rw [hpoly_w, mul_zero]
        have hrew : evE (Polynomial.C P32) =
            x1 ^ 16 * (108 * w1 ^ 8 - 864 * w1 ^ 7 +
              (2016 - 64 * algebraMap ℂ E (K : ℂ)) * w1 ^ 6 - 4608 * w1 ^ 5 +
              (6336 + 512 * algebraMap ℂ E (K : ℂ)) * w1 ^ 4 + 44544 * w1 ^ 3 +
              (-27648 - 1024 * algebraMap ℂ E (K : ℂ)) * w1 ^ 2 - 49152 * w1 + 32768) := by
          dsimp only [P32]
          simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hevE_CC, hevE_X]
          dsimp only [w1]
          field_simp [hx1_ne]
        rw [hrew]; exact hmul16
      refine hevE_C_ne P32 (fun h0 => ?_) hev32
      have hev0 := congrArg (fun p : Polynomial ℂ => p.eval 0) h0
      dsimp only [P32] at hev0; simp at hev0
    · have hnsig_m : nsigT = iE * (-10 * w1 ^ 2 - 16 * w1 + 40) := by
        rw [hnsigT_def, hv2_m]; ring
      rw [hnsig_m, hv2_m] at hrel_w
      have hpoly_w : 300 * w1 ^ 8 + 1440 * w1 ^ 7 +
          (2528 - 64 * algebraMap ℂ E (K : ℂ)) * w1 ^ 6 + 7680 * w1 ^ 5 +
          (-6976 + 512 * algebraMap ℂ E (K : ℂ)) * w1 ^ 4 - 74240 * w1 ^ 3 +
          (5120 - 1024 * algebraMap ℂ E (K : ℂ)) * w1 ^ 2 + 81920 * w1 + 32768 = 0 := by
        have hv2_m2 : (-2 * iE) ^ 2 = -4 := by calc (-2 * iE) ^ 2 = 4 * iE ^ 2 := by ring
          _ = -4 := by rw [hiE_sq]; ring
        have hnsig_m2 : (iE * (-10 * w1 ^ 2 - 16 * w1 + 40)) ^ 2 =
            -(-10 * w1 ^ 2 - 16 * w1 + 40) ^ 2 := by
          calc (iE * (-10 * w1 ^ 2 - 16 * w1 + 40)) ^ 2
              = iE ^ 2 * (-10 * w1 ^ 2 - 16 * w1 + 40) ^ 2 := by ring
            _ = -(-10 * w1 ^ 2 - 16 * w1 + 40) ^ 2 := by rw [hiE_sq]; ring
        have hiE2 : (-2 * iE) * (iE * (-10 * w1 ^ 2 - 16 * w1 + 40)) =
            2 * (-10 * w1 ^ 2 - 16 * w1 + 40) := by
          calc (-2 * iE) * (iE * (-10 * w1 ^ 2 - 16 * w1 + 40))
              = -2 * iE ^ 2 * (-10 * w1 ^ 2 - 16 * w1 + 40) := by ring
            _ = 2 * (-10 * w1 ^ 2 - 16 * w1 + 40) := by rw [hiE_sq]; ring
        have hrel_step : -16 * (w1 ^ 2 - 4) ^ 2 * (-4) * (algebraMap ℂ E (K : ℂ) * (-w1 ^ 2) - (-3 * w1 ^ 2 - 32)) -
            (-3 * w1 ^ 2 - 32) * (-(-10 * w1 ^ 2 - 16 * w1 + 40) ^ 2) * (-w1 ^ 2) +
            w1 * (8 * (w1 ^ 2 - 4) * (-3 * w1 ^ 2 - 32) * (2 * (-10 * w1 ^ 2 - 16 * w1 + 40))) = 0 := by
          have h3rd : w1 * (8 * (w1 ^ 2 - 4) * (-2 * iE) * (-3 * w1 ^ 2 - 32) * (iE * (-10 * w1 ^ 2 - 16 * w1 + 40))) =
              w1 * (8 * (w1 ^ 2 - 4) * (-3 * w1 ^ 2 - 32) * ((-2 * iE) * (iE * (-10 * w1 ^ 2 - 16 * w1 + 40)))) := by ring
          rw [hv2_m2, hnsig_m2, h3rd, hiE2] at hrel_w
          exact hrel_w
        linear_combination hrel_step
      let P32m : Polynomial ℂ :=
        300 * (Polynomial.X ^ 4 + 1) ^ 8 +
        1440 * (Polynomial.X ^ 4 + 1) ^ 7 * Polynomial.X ^ 2 +
        Polynomial.C (2528 - 64 * (K : ℂ)) * (Polynomial.X ^ 4 + 1) ^ 6 * Polynomial.X ^ 4 +
        7680 * (Polynomial.X ^ 4 + 1) ^ 5 * Polynomial.X ^ 6 +
        Polynomial.C (-6976 + 512 * (K : ℂ)) * (Polynomial.X ^ 4 + 1) ^ 4 * Polynomial.X ^ 8 -
        74240 * (Polynomial.X ^ 4 + 1) ^ 3 * Polynomial.X ^ 10 +
        Polynomial.C (5120 - 1024 * (K : ℂ)) * (Polynomial.X ^ 4 + 1) ^ 2 * Polynomial.X ^ 12 +
        81920 * (Polynomial.X ^ 4 + 1) * Polynomial.X ^ 14 +
        32768 * Polynomial.X ^ 16
      have hev32m : evE (Polynomial.C P32m) = 0 := by
        have hmul16 : x1 ^ 16 * (300 * w1 ^ 8 + 1440 * w1 ^ 7 +
            (2528 - 64 * algebraMap ℂ E (K : ℂ)) * w1 ^ 6 + 7680 * w1 ^ 5 +
            (-6976 + 512 * algebraMap ℂ E (K : ℂ)) * w1 ^ 4 - 74240 * w1 ^ 3 +
            (5120 - 1024 * algebraMap ℂ E (K : ℂ)) * w1 ^ 2 + 81920 * w1 + 32768) = 0 := by
          rw [hpoly_w, mul_zero]
        have hrew : evE (Polynomial.C P32m) =
            x1 ^ 16 * (300 * w1 ^ 8 + 1440 * w1 ^ 7 +
              (2528 - 64 * algebraMap ℂ E (K : ℂ)) * w1 ^ 6 + 7680 * w1 ^ 5 +
              (-6976 + 512 * algebraMap ℂ E (K : ℂ)) * w1 ^ 4 - 74240 * w1 ^ 3 +
              (5120 - 1024 * algebraMap ℂ E (K : ℂ)) * w1 ^ 2 + 81920 * w1 + 32768) := by
          dsimp only [P32m]
          simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hevE_CC, hevE_X]
          dsimp only [w1]
          field_simp [hx1_ne]
        rw [hrew]; exact hmul16
      refine hevE_C_ne P32m (fun h0 => ?_) hev32m
      have hev0 := congrArg (fun p : Polynomial ℂ => p.eval 0) h0
      dsimp only [P32m] at hev0; simp at hev0
  obtain ⟨aE, haE_def⟩ : ∃ aE : E, aE = (2 + iE * v2) / DE := ⟨_, rfl⟩
  obtain ⟨bE, hbE_def⟩ : ∃ bE : E, bE = (2 - iE * v2) / DE := ⟨_, rfl⟩
  have hab_sum : aE + bE = 4 / DE := by rw [haE_def, hbE_def]; ring
  have hab_sum_ne : aE + bE ≠ 0 := by rw [hab_sum]; exact div_ne_zero (by norm_num) hDE_ne
  have hab_diff : aE - bE = 2 * iE * v2 / DE := by rw [haE_def, hbE_def]; ring
  have hab_prod : aE * bE = (w1 + r5) / DE := by
    rw [haE_def, hbE_def]
    have hnum : (2 + iE * v2) * (2 - iE * v2) = DE * (w1 + r5) := by
      rw [hDE_def]
      calc (2 + iE * v2) * (2 - iE * v2)
          = 4 - iE ^ 2 * v2 ^ 2 := by ring
        _ = 4 + v2 ^ 2 := by rw [hiE_sq]; ring
        _ = (w1 - r5) * (w1 + r5) := by linear_combination hr5_sq
    rw [div_mul_div_comm, hnum, mul_div_mul_left _ _ hDE_ne]
  have hw1_ab : (aE + bE) * w1 = 2 * (aE * bE + 1) := by
    rw [hab_sum, hab_prod]; field_simp [hDE_ne]; rw [hDE_def]; ring
  have hv2_ab : (aE + bE) * v2 = -2 * iE * (aE - bE) := by
    rw [hab_sum, hab_diff]; field_simp [hDE_ne]; linear_combination (4 * v2) * hiE_sq
  have hr5_ab : (aE + bE) * r5 = 2 * (aE * bE - 1) := by
    rw [hab_sum, hab_prod]; field_simp [hDE_ne]; rw [hDE_def]; ring
  let φ0 : BivPoly →+* E := Polynomial.eval₂RingHom (Polynomial.aeval aE).toRingHom bE
  have hφ0_A : φ0 bivA = aE := by dsimp [φ0, bivA]; simp
  have hφ0_B : φ0 bivB = bE := by dsimp [φ0, bivB]; simp
  have hφ0_CC : ∀ c : ℂ, φ0 (Polynomial.C (Polynomial.C c)) = algebraMap ℂ E c := fun c => by
    dsimp [φ0]; simp
  have hφ0_I : φ0 bivI = iE := by
    unfold bivI; rw [hφ0_CC, hiE_alg]
  have hφ0_PK : φ0 (sliceBPencil (K : ℂ)) = 0 := by
    have hns5_ab : (aE + bE) ^ 2 * ns5T = -4 * (aE * bE - 1) ^ 2 := by
      rw [hns5T_def]
      have h1 : ((aE + bE) * v2) ^ 2 = -4 * (aE - bE) ^ 2 := by
        rw [hv2_ab]; calc (-2 * iE * (aE - bE)) ^ 2 = 4 * iE ^ 2 * (aE - bE) ^ 2 := by ring
          _ = -4 * (aE - bE) ^ 2 := by rw [hiE_sq]; ring
      calc (aE + bE) ^ 2 * (v2 ^ 2 - w1 ^ 2 + 4)
          = ((aE + bE) * v2) ^ 2 - ((aE + bE) * w1) ^ 2 + 4 * (aE + bE) ^ 2 := by ring
        _ = -4 * (aE * bE - 1) ^ 2 := by rw [h1, hw1_ab]; ring
    have hni5_ab : (aE + bE) ^ 2 * ni5T = -12 * (aE * bE - 1) ^ 2 - 32 * (aE + bE) ^ 2 := by
      rw [hni5T_def]
      have h1 : ((aE + bE) * v2) ^ 2 = -4 * (aE - bE) ^ 2 := by
        rw [hv2_ab]; calc (-2 * iE * (aE - bE)) ^ 2 = 4 * iE ^ 2 * (aE - bE) ^ 2 := by ring
          _ = -4 * (aE - bE) ^ 2 := by rw [hiE_sq]; ring
      calc (aE + bE) ^ 2 * (3 * v2 ^ 2 - 3 * w1 ^ 2 - 20)
          = 3 * ((aE + bE) * v2) ^ 2 - 3 * ((aE + bE) * w1) ^ 2 - 20 * (aE + bE) ^ 2 := by ring
        _ = -12 * (aE * bE - 1) ^ 2 - 32 * (aE + bE) ^ 2 := by rw [h1, hw1_ab]; ring
    let N_ev : E :=
      5 * aE ^ 3 * bE ^ 2 + 4 * aE ^ 3 * bE - 5 * aE ^ 3 +
      3 * aE ^ 2 * bE ^ 3 - 3 * aE ^ 2 * bE + 4 * aE ^ 2 -
      4 * aE * bE ^ 3 - 5 * aE * bE ^ 2 + 5 * aE -
      3 * bE ^ 3 - 4 * bE ^ 2 + 3 * bE
    have hnsig_ab : (aE + bE) ^ 3 * nsigT = -8 * iE * N_ev := by
      dsimp only [N_ev]
      rw [hnsigT_def]
      calc (aE + bE) ^ 3 * ((w1 ^ 2 + 8 * w1 - 4) * v2 - 8 * iE * (w1 ^ 2 - 4))
          = (((aE + bE) * w1) ^ 2 + 8 * ((aE + bE) * w1) * (aE + bE) - 4 * (aE + bE) ^ 2) *
              ((aE + bE) * v2) -
            8 * iE * (aE + bE) * (((aE + bE) * w1) ^ 2 - 4 * (aE + bE) ^ 2) := by ring
        _ = _ := by rw [hw1_ab, hv2_ab]; ring
    have hpull : (aE + bE) ^ 10 * (akT + r5 * bpT) = -1024 * φ0 (sliceBPencil (K : ℂ)) := by
      have hPK_ev : φ0 (sliceBPencil (K : ℂ)) =
          algebraMap ℂ E (K : ℂ) *
            (4 * (aE - 1) ^ 2 * (aE + 1) ^ 2 * (aE - bE) ^ 2 * (aE + bE) ^ 2 *
              (bE - 1) ^ 2 * (bE + 1) ^ 2 * (aE * bE - 1) ^ 2) +
          (-(3 * (aE * bE - 1) ^ 2 + 8 * (aE + bE) ^ 2) *
            (5 * aE ^ 4 * bE ^ 3 + 6 * aE ^ 4 * bE ^ 2 - 5 * aE ^ 4 * bE - 2 * aE ^ 4 +
             3 * aE ^ 3 * bE ^ 4 - 8 * aE ^ 3 * bE ^ 2 + 5 * aE ^ 3 -
             6 * aE ^ 2 * bE ^ 4 - 8 * aE ^ 2 * bE ^ 3 + 8 * aE ^ 2 * bE - 2 * aE ^ 2 -
             3 * aE * bE ^ 4 + 8 * aE * bE ^ 2 - 5 * aE +
             2 * bE ^ 4 + 3 * bE ^ 3 + 2 * bE ^ 2 - 3 * bE) ^ 2) := by
        unfold sliceBPencil
        rw [sliceBQ1_factored_eq, sliceBF0_factored_eq]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
          hφ0_A, hφ0_B, hφ0_CC]
      rw [hPK_ev]
      calc (aE + bE) ^ 10 * (akT + r5 * bpT)
          = -16 * (aE + bE) ^ 2 * (((aE + bE) * w1) ^ 2 - 4 * (aE + bE) ^ 2) ^ 2 *
              ((aE + bE) * v2) ^ 2 *
              (algebraMap ℂ E (K : ℂ) * ((aE + bE) ^ 2 * ns5T) - ((aE + bE) ^ 2 * ni5T)) -
            ((aE + bE) ^ 2 * ni5T) * ((aE + bE) ^ 3 * nsigT) ^ 2 * ((aE + bE) ^ 2 * ns5T) +
            ((aE + bE) * r5) * (8 * (aE + bE) * (((aE + bE) * w1) ^ 2 - 4 * (aE + bE) ^ 2) *
              ((aE + bE) * v2) * ((aE + bE) ^ 2 * ni5T) * ((aE + bE) ^ 3 * nsigT)) := by
              rw [hakT_def, hbpT_def]; ring
        _ = _ := by
              rw [hw1_ab, hv2_ab, hr5_ab, hns5_ab, hni5_ab, hnsig_ab]
              have hi1 : (-2 * iE * (aE - bE)) ^ 2 = -4 * (aE - bE) ^ 2 := by
                calc (-2 * iE * (aE - bE)) ^ 2 = 4 * iE ^ 2 * (aE - bE) ^ 2 := by ring
                  _ = -4 * (aE - bE) ^ 2 := by rw [hiE_sq]; ring
              have hi2 : (-8 * iE * N_ev) ^ 2 = -64 * N_ev ^ 2 := by
                calc (-8 * iE * N_ev) ^ 2 = 64 * iE ^ 2 * N_ev ^ 2 := by ring
                  _ = -64 * N_ev ^ 2 := by rw [hiE_sq]; ring
              have hi3 : (-2 * iE * (aE - bE)) * (-8 * iE * N_ev) = -16 * (aE - bE) * N_ev := by
                calc (-2 * iE * (aE - bE)) * (-8 * iE * N_ev)
                    = 16 * iE ^ 2 * (aE - bE) * N_ev := by ring
                  _ = -16 * (aE - bE) * N_ev := by rw [hiE_sq]; ring
              have h3rd : (2 * (aE * bE - 1)) *
                  (8 * (aE + bE) * ((2 * (aE * bE + 1)) ^ 2 - 4 * (aE + bE) ^ 2) *
                    (-2 * iE * (aE - bE)) * (-12 * (aE * bE - 1) ^ 2 - 32 * (aE + bE) ^ 2) *
                    (-8 * iE * N_ev)) =
                  (2 * (aE * bE - 1)) *
                  (8 * (aE + bE) * ((2 * (aE * bE + 1)) ^ 2 - 4 * (aE + bE) ^ 2) *
                    (-12 * (aE * bE - 1) ^ 2 - 32 * (aE + bE) ^ 2) *
                    (-16 * (aE - bE) * N_ev)) := by
                calc (2 * (aE * bE - 1)) *
                    (8 * (aE + bE) * ((2 * (aE * bE + 1)) ^ 2 - 4 * (aE + bE) ^ 2) *
                      (-2 * iE * (aE - bE)) * (-12 * (aE * bE - 1) ^ 2 - 32 * (aE + bE) ^ 2) *
                      (-8 * iE * N_ev))
                    = (2 * (aE * bE - 1)) *
                      (8 * (aE + bE) * ((2 * (aE * bE + 1)) ^ 2 - 4 * (aE + bE) ^ 2) *
                        (-12 * (aE * bE - 1) ^ 2 - 32 * (aE + bE) ^ 2) *
                        ((-2 * iE * (aE - bE)) * (-8 * iE * N_ev))) := by ring
                  _ = _ := by rw [hi3]
              rw [hi1, hi2, h3rd]
              dsimp only [N_ev]
              ring
    rw [hak_r5, mul_zero] at hpull
    exact (mul_eq_zero.mp hpull.symm).resolve_left (by norm_num)
  -- `aE` is transcendental over `ℂ`, hence `RingHom.ker φ0 = Ideal.span {sliceBPencil (K : ℂ)}`:
  have hφ0_C_ne : ∀ p : Polynomial ℂ, p ≠ 0 → φ0 (Polynomial.C p) ≠ 0 := by
    intro p hp hφp0
    have haev_a : Polynomial.aeval aE p = 0 := by
      dsimp only [φ0] at hφp0
      rwa [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at hφp0
    obtain ⟨a0, ha0_eq⟩ := exists_algClosed_root_of_aeval_zero hp haev_a
    let qb : Polynomial ℂ := evA a0 (sliceBPencil (K : ℂ))
    have hqb_ne : qb ≠ 0 := by
      intro hqb0
      have hdvd_a : Polynomial.C (Polynomial.X - Polynomial.C a0) ∣ sliceBPencil (K : ℂ) := by
        have hEach : ∀ jb : ℕ, Polynomial.X - Polynomial.C a0 ∣ (sliceBPencil (K : ℂ)).coeff jb := by
          intro jb
          rw [Polynomial.dvd_iff_isRoot]
          have hjb0 := congrArg (fun q : Polynomial ℂ => q.coeff jb) hqb0
          dsimp only [qb, evA] at hjb0
          simpa using hjb0
        choose g hg using hEach
        refine ⟨∑ jb ∈ (sliceBPencil (K : ℂ)).support, Polynomial.C (g jb) * Polynomial.X ^ jb, ?_⟩
        conv_lhs => rw [poly_as_sum_support (sliceBPencil (K : ℂ))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun jb _ => ?_
        rw [← mul_assoc, ← Polynomial.C_mul, hg jb]
      have hu := sliceBPencil_no_Ca_factor (K : ℂ) hdvd_a
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hdeg0
      exact one_ne_zero hdeg0
    have haev_b : Polynomial.aeval bE qb = 0 := by
      have hhom_eq : (Polynomial.aeval bE).toRingHom.comp (evA a0) = φ0 := by
        apply Polynomial.ringHom_ext'
        · apply Polynomial.ringHom_ext'
          · ext c; simp [evA, hφ0_CC]
          · change (Polynomial.aeval bE) (evA a0 bivA) = φ0 bivA
            rw [evA_bivA, Polynomial.aeval_C, hφ0_A, ha0_eq]
        · change (Polynomial.aeval bE) (evA a0 bivB) = φ0 bivB
          rw [evA_bivB, Polynomial.aeval_X, hφ0_B]
      change ((Polynomial.aeval bE).toRingHom.comp (evA a0)) (sliceBPencil (K : ℂ)) = 0
      rw [hhom_eq]; exact hφ0_PK
    obtain ⟨b0, hb0_eq⟩ := exists_algClosed_root_of_aeval_zero hqb_ne haev_b
    have ha0b0_ne : a0 + b0 ≠ 0 := fun h0 =>
      hab_sum_ne (by rw [ha0_eq, hb0_eq, ← map_add, h0, map_zero])
    let w0 : ℂ := 2 * (a0 * b0 + 1) / (a0 + b0)
    have hw1_c : w1 = algebraMap ℂ E w0 := by
      have h1 := hw1_ab
      rw [ha0_eq, hb0_eq] at h1
      have h2 : algebraMap ℂ E (a0 + b0) * w1 = algebraMap ℂ E (2 * (a0 * b0 + 1)) := by
        simpa [map_add, map_mul, map_one, map_ofNat] using h1
      apply mul_left_cancel₀ ((map_ne_zero_iff (algebraMap ℂ E) (algebraMap ℂ E).injective).mpr ha0b0_ne)
      rw [h2]; dsimp only [w0]; rw [← map_mul, mul_div_cancel₀ _ ha0b0_ne]
    have hpoly_x1_c : evE (Polynomial.C (Polynomial.X ^ 4 - Polynomial.C w0 * Polynomial.X ^ 2 + 1)) = 0 := by
      dsimp only [w1] at hw1_c
      have hx_rel : x1 ^ 4 + 1 = algebraMap ℂ E w0 * x1 ^ 2 :=
        (div_eq_iff (pow_ne_zero 2 hx1_ne)).mp hw1_c
      dsimp only [x1, bivA] at hx_rel
      simp only [map_add, map_sub, map_mul, map_pow, map_one, hevE_CC]
      linear_combination hx_rel
    refine hevE_C_ne _ (fun h0 => ?_) hpoly_x1_c
    have hc0 := congrArg (fun q : Polynomial ℂ => q.coeff 0) h0
    simp at hc0
  have hirr_PK : Irreducible (sliceBPencil (K : ℂ)) := irreducible_sliceBPencil (K : ℂ) hKC_ne
  have hdeg_PK : 1 ≤ (sliceBPencil (K : ℂ)).natDegree := by
    rw [sliceBPencil_natDegree]; decide
  have hker_φ0 : RingHom.ker φ0 = Ideal.span {sliceBPencil (K : ℂ)} :=
    ker_eq_span_of_irreducible_of_disjoint_C hirr_PK hdeg_PK φ0 hφ0_PK hφ0_C_ne
  -- Four square roots `sE 0..3 ∈ E` of `φ0 (bivH 0..3)`:
  let sE : Fin 4 → E
    | 0 => (aE + bE) * (x1 + x1⁻¹)
    | 1 => (aE + bE) * (x1 - x1⁻¹)
    | 2 => (x2 ^ 4 + 1) / (x2 ^ 2 * DE)
    | 3 => (aE + iE * ((x2 ^ 4 + 1) / (x2 ^ 2 * DE))) / x2
  have hsE_sq_eq : ∀ j : Fin 4, (sE j) ^ 2 = φ0 (bivH j) := by
    intro j
    fin_cases j
    · dsimp only [Fin.zero_eta, sE, bivH]
      simp only [map_mul, map_add, map_one, map_ofNat, hφ0_A, hφ0_B]
      have hx1_w : (x1 + x1⁻¹) ^ 2 = w1 + 2 := by
        dsimp only [w1]; field_simp [hx1_ne]; try ring
      calc ((aE + bE) * (x1 + x1⁻¹)) ^ 2
          = (aE + bE) * ((aE + bE) * w1 + 2 * (aE + bE)) := by
              rw [mul_pow, hx1_w]; ring
        _ = 2 * (aE + 1) * (bE + 1) * (aE + bE) := by rw [hw1_ab]; ring
    · dsimp only [Fin.mk_one, sE, bivH]
      simp only [map_mul, map_sub, map_add, map_one, map_ofNat, hφ0_A, hφ0_B]
      have hx1_w : (x1 - x1⁻¹) ^ 2 = w1 - 2 := by
        dsimp only [w1]; field_simp [hx1_ne]; try ring
      calc ((aE + bE) * (x1 - x1⁻¹)) ^ 2
          = (aE + bE) * ((aE + bE) * w1 - 2 * (aE + bE)) := by
              rw [mul_pow, hx1_w]; ring
        _ = 2 * (aE - 1) * (bE - 1) * (aE + bE) := by rw [hw1_ab]; ring
    · dsimp only [Fin.reduceFinMk, sE, bivH]
      simp only [map_mul, hφ0_A, hφ0_B]
      have hnum_v2 : ((x2 ^ 4 + 1) / x2 ^ 2) ^ 2 = DE * (w1 + r5) := by
        have h1 : ((x2 ^ 4 + 1) / x2 ^ 2) ^ 2 = 4 + v2 ^ 2 := by
          rw [hv2_def]; field_simp [hx2_ne]; try ring
        rw [h1, hDE_def]; linear_combination hr5_sq
      rw [hab_prod]
      calc ((x2 ^ 4 + 1) / (x2 ^ 2 * DE)) ^ 2
          = ((x2 ^ 4 + 1) / x2 ^ 2) ^ 2 / DE ^ 2 := by field_simp [hx2_ne, hDE_ne]
        _ = (w1 + r5) / DE := by rw [hnum_v2, sq, mul_div_mul_left _ _ hDE_ne]
    · dsimp only [Fin.reduceFinMk, sE, bivH]
      simp only [map_mul, map_add, hφ0_I, hφ0_A, hφ0_B]
      have hnum3 : aE + iE * ((x2 ^ 4 + 1) / (x2 ^ 2 * DE)) = 2 * (1 + iE * x2 ^ 2) / DE := by
        rw [haE_def, hv2_def]
        field_simp [hx2_ne, hDE_ne]
        try ring
      rw [hnum3, hab_sum, haE_def, hv2_def]
      have hsq_i : (1 + iE * x2 ^ 2) ^ 2 = 2 * iE * x2 ^ 2 - (x2 ^ 4 - 1) := by
        calc (1 + iE * x2 ^ 2) ^ 2 = 1 + 2 * iE * x2 ^ 2 + iE ^ 2 * x2 ^ 4 := by ring
          _ = 2 * iE * x2 ^ 2 - (x2 ^ 4 - 1) := by rw [hiE_sq]; ring
      have hiE_v : iE * (2 * x2 ^ 2 + iE * (x2 ^ 4 - 1)) = 2 * iE * x2 ^ 2 - (x2 ^ 4 - 1) := by
        calc iE * (2 * x2 ^ 2 + iE * (x2 ^ 4 - 1))
            = 2 * iE * x2 ^ 2 + iE ^ 2 * (x2 ^ 4 - 1) := by ring
          _ = 2 * iE * x2 ^ 2 - (x2 ^ 4 - 1) := by rw [hiE_sq]; ring
      field_simp [hx2_ne, hDE_ne]
      rw [hsq_i, hiE_v]; try ring
  exact ⟨aE, bE, sE, hab_sum_ne, hw1_ab, hφ0_PK, hker_φ0, hsE_sq_eq⟩

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
private lemma natDegree_ge_48_of_irreducible_dvd_q64 {K : ℝ} (hK : 234 ≤ K)
    (R1 : Polynomial (FractionRing (Polynomial ℂ)))
    (hR1_irr : Irreducible R1)
    (hR1_dvd : R1 ∣ (q64Poly (K : ℂ)).map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) :
    48 ≤ R1.natDegree := by
  let K1 := FractionRing (Polynomial ℂ)
  let ι1 : Polynomial ℂ →+* K1 := algebraMap (Polynomial ℂ) K1
  have hι1_inj : Function.Injective ι1 := IsFractionRing.injective (Polynomial ℂ) K1
  have hR1_ne : R1 ≠ 0 := hR1_irr.ne_zero
  haveI : Fact (Irreducible R1) := ⟨hR1_irr⟩
  let E := AdjoinRoot R1
  letI : Field E := inferInstanceAs (Field (AdjoinRoot R1))
  let jE : K1 →+* E := algebraMap K1 E
  haveI : CharZero E :=
    ⟨fun m n hmn => Nat.cast_injective (R := ℂ)
      ((jE.comp (ι1.comp Polynomial.C)).injective (by simpa only [map_natCast] using hmn))⟩
  let evE : BivPoly →+* E := Polynomial.eval₂RingHom (jE.comp ι1) (AdjoinRoot.root R1)
  have hevE_mk : ∀ G : BivPoly, evE G = AdjoinRoot.mk R1 (G.map ι1) := fun G => by
    induction G using Polynomial.induction_on' with
    | add p q ihp ihq => rw [map_add, Polynomial.map_add, map_add, ihp, ihq]
    | monomial n p =>
      dsimp only [evE]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.map_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rfl
  have hevE_q64 : evE (q64Poly (K : ℂ)) = 0 := by
    rw [hevE_mk]
    rcases hR1_dvd with ⟨Q1, hQ1⟩
    rw [hQ1, map_mul, AdjoinRoot.mk_self, zero_mul]
  have hevE_C_ne : ∀ p : Polynomial ℂ, p ≠ 0 → evE (Polynomial.C p) ≠ 0 := by
    intro p hp
    dsimp only [evE]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact (map_ne_zero_iff (jE.comp ι1) (jE.injective.comp hι1_inj)).mpr hp
  let cToE : ℂ →+* E := jE.comp (ι1.comp Polynomial.C)
  letI : Algebra ℂ E := cToE.toAlgebra
  have hevE_CC : ∀ c : ℂ, evE (Polynomial.C (Polynomial.C c)) = algebraMap ℂ E c := fun c => by
    dsimp [evE, bivA]; simp; rfl
  obtain ⟨aE, bE, sE, hlift⟩ :=
    exists_sliceBPencil_kummer_lift (E := E) hK evE hevE_q64 hevE_C_ne hevE_CC
  let x1 : E := evE bivA
  have hx1_eq : jE (ι1 Polynomial.X) = x1 := by dsimp [x1, evE, bivA]; simp
  let w1 : E := (x1 ^ 4 + 1) / x1 ^ 2
  let φ0 : BivPoly →+* E := Polynomial.eval₂RingHom (Polynomial.aeval aE).toRingHom bE
  rcases hlift with ⟨hab_sum_ne, hw1_ab, hφ0_PK, hker_φ0, hsE_sq_eq⟩
  have hφ0_A : φ0 bivA = aE := by dsimp [φ0, bivA]; simp
  have hφ0_B : φ0 bivB = bE := by dsimp [φ0, bivB]; simp
  have hφ0_CC : ∀ c : ℂ, φ0 (Polynomial.C (Polynomial.C c)) = algebraMap ℂ E c := fun c => by
    dsimp [φ0]; simp
  let F0Set : Set E := {z : E | ∃ n d : BivPoly, φ0 d ≠ 0 ∧ z = φ0 n * (φ0 d)⁻¹}
  have hF0_sub : IsSubfieldSet F0Set :=
    { zero_mem := ⟨0, 1, by simp, by simp⟩
      one_mem := ⟨1, 1, by simp, by simp⟩
      add_mem := by
        rintro _ _ ⟨n1, d1, hd1, rfl⟩ ⟨n2, d2, hd2, rfl⟩
        refine ⟨n1 * d2 + n2 * d1, d1 * d2, by rw [map_mul]; exact mul_ne_zero hd1 hd2, ?_⟩
        simp only [map_add, map_mul]; field_simp [hd1, hd2]
      neg_mem := by
        rintro _ ⟨n, d, hd, rfl⟩
        exact ⟨-n, d, hd, by rw [map_neg, neg_mul]⟩
      mul_mem := by
        rintro _ _ ⟨n1, d1, hd1, rfl⟩ ⟨n2, d2, hd2, rfl⟩
        refine ⟨n1 * n2, d1 * d2, by rw [map_mul]; exact mul_ne_zero hd1 hd2, ?_⟩
        simp only [map_mul]; field_simp [hd1, hd2]
      inv_mem := by
        rintro _ ⟨n, d, hd, rfl⟩
        by_cases hn : φ0 n = 0
        · rw [hn, zero_mul, inv_zero]; exact ⟨0, 1, by simp, by simp⟩
        · refine ⟨d, n, hn, ?_⟩
          field_simp [hn, hd] }
  have hsE_sq_mem : ∀ j : Fin 4, (sE j) ^ 2 ∈ F0Set := fun j =>
    ⟨bivH j, 1, by simp, by rw [hsE_sq_eq j, map_one, inv_one, mul_one]⟩
  have hsE_no_sq : ∀ S : Finset (Fin 4), S.Nonempty → ∀ y ∈ F0Set, (∏ j ∈ S, sE j ^ 2) ≠ y ^ 2 := by
    rintro S hSne _ ⟨N, D, hφD_ne, rfl⟩ hsq
    have hnot_dvd_D : ¬(sliceBPencil (K : ℂ) ∣ D) := fun hdvd =>
      hφD_ne (RingHom.mem_ker.mp (hker_φ0.symm ▸ Ideal.mem_span_singleton.mpr hdvd))
    have hprod_H : (∏ j ∈ S, sE j ^ 2) = φ0 (∏ j ∈ S, bivH j) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun j _ => hsE_sq_eq j
    rw [hprod_H, mul_pow] at hsq
    have hclear_E : φ0 (D ^ 2 * (∏ j ∈ S, bivH j) - N ^ 2) = 0 := by
      rw [map_sub, map_mul, map_pow, map_pow]
      have h1 : φ0 D ^ 2 * φ0 (∏ j ∈ S, bivH j) = φ0 N ^ 2 := by
        calc φ0 D ^ 2 * φ0 (∏ j ∈ S, bivH j)
            = φ0 D ^ 2 * (φ0 N ^ 2 * (φ0 D)⁻¹ ^ 2) := by rw [hsq]
          _ = φ0 N ^ 2 * (φ0 D * (φ0 D)⁻¹) ^ 2 := by ring
          _ = φ0 N ^ 2 := by rw [mul_inv_cancel₀ hφD_ne, one_pow, mul_one]
      exact sub_eq_zero.mpr h1
    have hdvd_rel : sliceBPencil (K : ℂ) ∣ D ^ 2 * (∏ j ∈ S, bivH j) - N ^ 2 :=
      Ideal.mem_span_singleton.mp (hker_φ0 ▸ RingHom.mem_ker.mpr hclear_E)
    exact no_subset_H_sq_mod_sliceBPencil hK hSne hnot_dvd_D hdvd_rel
  -- `K0Field` algebra structure on `E` and `[F0 : K0] ≥ 12`:
  let j0E : K0Field →+* E := jE.comp ι01Hom
  letI : Algebra K0Field E := j0E.toAlgebra
  have hj0E_smul : ∀ (c : K0Field) (y : E), c • y = j0E c * y := fun _ _ => rfl
  have hj0E_W0 : j0E W0K0 = w1 := by
    dsimp only [j0E]; rw [RingHom.comp_apply, ι01Hom_W0K0]
    simp only [map_div₀, map_add, map_pow, map_one]
    change (jE (ι1 Polynomial.X) ^ 4 + 1) / jE (ι1 Polynomial.X) ^ 2 = w1
    rw [hx1_eq]
  have hj0E_ι0 : ∀ p : Polynomial ℂ, j0E (ι0K0 p) = Polynomial.aeval w1 p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [ih1, ih2]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          map_mul, map_pow]
      have hX : j0E (ι0K0 Polynomial.X) = w1 := hj0E_W0
      have hC : j0E (ι0K0 (Polynomial.C c)) = algebraMap ℂ E c := by
        change jE (ι01Hom (ι0K0 (Polynomial.C c))) = algebraMap ℂ E c
        rw [ι01Hom_ι0K0, Polynomial.aeval_C]; rfl
      rw [hX, hC, Polynomial.aeval_C, Polynomial.aeval_X]
  have hj0E_mem_F0 : ∀ c : K0Field, j0E c ∈ F0Set := by
    intro c
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) (ofFracK0.symm c)
    have hq_ne : (q : Polynomial ℂ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.2
    have hι0q_ne : ι0K0 (q : Polynomial ℂ) ≠ 0 := (map_ne_zero_iff ι0K0 ι0K0_injective).mpr hq_ne
    have hc_eq : c = ι0K0 p * (ι0K0 (q : Polynomial ℂ))⁻¹ := by
      apply mul_right_cancel₀ hι0q_ne
      rw [mul_assoc, inv_mul_cancel₀ hι0q_ne, mul_one]
      have h1 := congrArg ofFracK0 hpq
      simpa [ι0K0, map_mul] using h1
    let N_pq := max p.natDegree (q : Polynomial ℂ).natDegree
    have hw_φ0 : φ0 (2 * (bivA * bivB + 1)) = w1 * φ0 (bivA + bivB) := by
      simp only [map_mul, map_add, map_one, map_ofNat, hφ0_A, hφ0_B]
      rw [← hw1_ab, mul_comm]
    have hp_hom := eval_homogW_eq φ0 w1 hφ0_CC hw_φ0 (le_max_left p.natDegree (q : Polynomial ℂ).natDegree)
    have hq_hom := eval_homogW_eq φ0 w1 hφ0_CC hw_φ0 (le_max_right p.natDegree (q : Polynomial ℂ).natDegree)
    have hsum_ab : φ0 (bivA + bivB) = aE + bE := by rw [map_add, hφ0_A, hφ0_B]
    have hφq_ne : φ0 (homogW N_pq (q : Polynomial ℂ)) ≠ 0 := by
      rw [hq_hom, ← hj0E_ι0, hsum_ab]
      exact mul_ne_zero (pow_ne_zero N_pq hab_sum_ne) ((map_ne_zero_iff j0E j0E.injective).mpr hι0q_ne)
    refine ⟨homogW N_pq p, homogW N_pq (q : Polynomial ℂ), hφq_ne, ?_⟩
    rw [hc_eq, map_mul, map_inv₀, hj0E_ι0, hj0E_ι0, hp_hom, hq_hom]
    have hsum_ne' : φ0 (bivA + bivB) ^ N_pq ≠ 0 := by
      rw [hsum_ab]; exact pow_ne_zero N_pq hab_sum_ne
    have haev_q_ne : Polynomial.aeval w1 (q : Polynomial ℂ) ≠ 0 := by
      rw [← hj0E_ι0]; exact (map_ne_zero_iff j0E j0E.injective).mpr hι0q_ne
    dsimp only [N_pq] at hsum_ne'
    field_simp [hsum_ne', haev_q_ne]
  have haE_mem_F0 : aE ∈ F0Set := ⟨bivA, 1, by simp, by simp [hφ0_A]⟩
  -- `K0Field`-linear independence of `{1, aE, ..., aE^11}`:
  have hLI_12 : LinearIndependent K0Field (fun m : Fin 12 => aE ^ (m : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg_sum
    by_contra hnot_all0
    have hex_m0 : ∃ m0 : Fin 12, g m0 ≠ 0 := by
      by_contra hnone
      exact hnot_all0 fun m => not_ne_iff.mp fun hne => hnone ⟨m, hne⟩
    rcases hex_m0 with ⟨m0, hm0_ne⟩
    have hsurj_each : ∀ m : Fin 12, ∃ P D : Polynomial ℂ, D ≠ 0 ∧ g m * ι0K0 D = ι0K0 P := by
      intro m
      obtain ⟨⟨Pm, Dm⟩, hPD⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) (ofFracK0.symm (g m))
      refine ⟨Pm, Dm, mem_nonZeroDivisors_iff_ne_zero.mp Dm.2, ?_⟩
      have h1 := congrArg ofFracK0 hPD
      simpa [ι0K0, map_mul] using h1
    choose P_num D_den hD_ne hPD_eq using hsurj_each
    let D_all : Polynomial ℂ := ∏ m : Fin 12, D_den m
    let C_m : Fin 12 → Polynomial ℂ := fun m =>
      P_num m * ∏ k ∈ Finset.univ.erase m, D_den k
    have hCm_eq : ∀ m : Fin 12, g m * ι0K0 D_all = ι0K0 (C_m m) := fun m => by
      dsimp only [D_all, C_m]
      rw [← Finset.mul_prod_erase Finset.univ D_den (Finset.mem_univ m),
          map_mul, ← mul_assoc, hPD_eq m, ← map_mul]
    have hD_all_ne : D_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hD_ne m
    have hCm0_ne : C_m m0 ≠ 0 := by
      intro h0
      have h1 := hCm_eq m0
      rw [h0, map_zero] at h1
      exact mul_ne_zero hm0_ne ((map_ne_zero_iff ι0K0 ι0K0_injective).mpr hD_all_ne) h1
    have hsum_Cm : (∑ m : Fin 12, Polynomial.aeval w1 (C_m m) * aE ^ (m : ℕ)) = 0 := by
      have h1 : j0E (ι0K0 D_all) * (∑ m : Fin 12, g m • aE ^ (m : ℕ)) = 0 := by
        rw [hg_sum, mul_zero]
      rw [Finset.mul_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hj0E_smul, ← mul_assoc, mul_comm (j0E (ι0K0 D_all)) (j0E (g m)), ← map_mul,
          hCm_eq m, hj0E_ι0]
    let N_max : ℕ := Finset.univ.sup fun m : Fin 12 => (C_m m).natDegree
    let G_rel : BivPoly := ∑ m : Fin 12, homogW N_max (C_m m) * bivA ^ (m : ℕ)
    have hw_φ0 : φ0 (2 * (bivA * bivB + 1)) = w1 * φ0 (bivA + bivB) := by
      simp only [map_mul, map_add, map_one, map_ofNat, hφ0_A, hφ0_B]
      rw [← hw1_ab, mul_comm]
    have hφ0_Grel : φ0 G_rel = 0 := by
      dsimp only [G_rel]
      rw [map_sum]
      have hrew : (∑ m : Fin 12, φ0 (homogW N_max (C_m m) * bivA ^ (m : ℕ))) =
          φ0 (bivA + bivB) ^ N_max * (∑ m : Fin 12, Polynomial.aeval w1 (C_m m) * aE ^ (m : ℕ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, map_pow, hφ0_A,
            eval_homogW_eq φ0 w1 hφ0_CC hw_φ0
              (Finset.le_sup (f := fun m : Fin 12 => (C_m m).natDegree) (Finset.mem_univ m)),
            mul_assoc]
      rw [hrew, hsum_Cm, mul_zero]
    have hdvd_Grel : sliceBPencil (K : ℂ) ∣ G_rel :=
      Ideal.mem_span_singleton.mp (hker_φ0 ▸ RingHom.mem_ker.mpr hφ0_Grel)
    rcases hdvd_Grel with ⟨H_quot, hGH_eq⟩
    -- Apply `evalRatK0 : BivPoly →+* FractionRing (Polynomial K0Field)` to `hGH_eq`:
    have hjRat_inj : Function.Injective jRatK0 :=
      IsFractionRing.injective (Polynomial K0Field) (FractionRing (Polynomial K0Field))
    have hL_ne : linLK0 ≠ 0 := by
      intro h0
      have hc1 := congrArg (fun p : Polynomial K0Field => p.coeff 1) h0
      unfold linLK0 at hc1; simp at hc1
    have hjL_ne : jRatK0 linLK0 ≠ 0 := (map_ne_zero_iff jRatK0 hjRat_inj).mpr hL_ne
    have hA_rat : evalRatK0 bivA = jRatK0 Polynomial.X := by dsimp [evalRatK0, aToRatK0, bivA]; simp
    have hB_rat : evalRatK0 bivB = jRatK0 linNK0 / jRatK0 linLK0 := by dsimp [evalRatK0, bivB]; simp
    have hC_rat : ∀ c : ℂ, evalRatK0 (Polynomial.C (Polynomial.C c)) =
        jRatK0 (Polynomial.C (ι0K0 (Polynomial.C c))) := fun c => by
      dsimp [evalRatK0, aToRatK0, cToRatK0, cToPK0]; simp
    letI : Algebra ℂ (FractionRing (Polynomial K0Field)) := cToRatK0.toAlgebra
    have hw_rat : evalRatK0 (2 * (bivA * bivB + 1)) =
        jRatK0 (Polynomial.C W0K0) * evalRatK0 (bivA + bivB) := by
      simp only [map_mul, map_add, map_one, map_ofNat, hA_rat, hB_rat]
      field_simp [hjL_ne]
      have hw_rat_poly : jRatK0 (2 * (Polynomial.X * linNK0 + linLK0)) =
          jRatK0 (Polynomial.C W0K0 * (Polynomial.X * linLK0 + linNK0)) :=
        congrArg jRatK0 (by unfold linLK0 linNK0; ring)
      simpa only [map_mul, map_add, map_ofNat] using hw_rat_poly
    have haev_W0_rat : ∀ p : Polynomial ℂ,
        Polynomial.aeval (jRatK0 (Polynomial.C W0K0)) p = jRatK0 (Polynomial.C (ι0K0 p)) := fun p => by
      induction p using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => simp [ih1, ih2]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
        have hc1 : algebraMap ℂ (FractionRing (Polynomial K0Field)) c =
            jRatK0 (Polynomial.C (ι0K0 (Polynomial.C c))) := rfl
        have hX1 : W0K0 = ι0K0 Polynomial.X := rfl
        rw [hc1, ← hX1]
    have hsum_rat : evalRatK0 (bivA + bivB) =
        jRatK0 (2 * (Polynomial.X ^ 2 - 1)) / jRatK0 linLK0 := by
      rw [map_add, hA_rat, hB_rat, add_div' _ _ _ hjL_ne]
      have hs_poly : jRatK0 (Polynomial.X * linLK0 + linNK0) =
          jRatK0 (2 * (Polynomial.X ^ 2 - 1)) :=
        congrArg jRatK0 (by unfold linLK0 linNK0; ring)
      rw [← hs_poly, map_add, map_mul]
    let R11 : Polynomial K0Field :=
      ∑ m : Fin 12, Polynomial.C (ι0K0 (C_m m)) * Polynomial.X ^ (m : ℕ)
    have hGrel_rat : (jRatK0 linLK0) ^ N_max * evalRatK0 G_rel =
        jRatK0 ((2 * (Polynomial.X ^ 2 - 1)) ^ N_max * R11) := by
      dsimp only [G_rel, R11]
      rw [map_sum, map_mul, map_pow, map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_pow, hA_rat,
          eval_homogW_eq evalRatK0 (jRatK0 (Polynomial.C W0K0)) hC_rat hw_rat
            (Finset.le_sup (f := fun m : Fin 12 => (C_m m).natDegree) (Finset.mem_univ m)),
          haev_W0_rat, hsum_rat, div_pow, ← mul_assoc, ← mul_assoc,
          mul_div_cancel₀ _ (pow_ne_zero N_max hjL_ne),
          map_mul jRatK0 (Polynomial.C (ι0K0 (C_m m))), map_pow jRatK0 Polynomial.X]
      dsimp only [N_max]
      ring
    let MH : ℕ := H_quot.natDegree
    let H_cl : Polynomial K0Field :=
      ∑ jb ∈ H_quot.support,
        aToPK0 (H_quot.coeff jb) * linNK0 ^ jb * linLK0 ^ (MH - jb)
    have hH_rat : (jRatK0 linLK0) ^ MH * evalRatK0 H_quot = jRatK0 H_cl := by
      dsimp only [H_cl]
      conv_lhs => rw [poly_as_sum_support H_quot]
      rw [map_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun jb hjb => ?_
      have hjb_le : jb ≤ MH := Polynomial.le_natDegree_of_mem_supp jb hjb
      rw [map_mul, map_pow]
      have hC_jb : evalRatK0 (Polynomial.C (H_quot.coeff jb)) = jRatK0 (aToPK0 (H_quot.coeff jb)) := by
        dsimp only [evalRatK0]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        have ha_eq : aToRatK0 = jRatK0.comp aToPK0 := by
          apply Polynomial.ringHom_ext'
          · ext c; simp [aToRatK0, aToPK0, cToRatK0]
          · simp [aToRatK0, aToPK0]
        rw [ha_eq]; rfl
      have hX_jb : evalRatK0 Polynomial.X = jRatK0 linNK0 / jRatK0 linLK0 := hB_rat
      rw [hC_jb, hX_jb, div_pow]
      have hpow_M : (jRatK0 linLK0) ^ MH = (jRatK0 linLK0) ^ jb * (jRatK0 linLK0) ^ (MH - jb) := by
        rw [← pow_add, Nat.add_sub_of_le hjb_le]
      rw [hpow_M, map_mul, map_mul, map_pow, map_pow]
      calc (jRatK0 linLK0 ^ jb * jRatK0 linLK0 ^ (MH - jb)) *
              (jRatK0 (aToPK0 (H_quot.coeff jb)) * (jRatK0 linNK0 ^ jb / jRatK0 linLK0 ^ jb))
          = jRatK0 (aToPK0 (H_quot.coeff jb)) *
              (jRatK0 linLK0 ^ jb * (jRatK0 linNK0 ^ jb / jRatK0 linLK0 ^ jb)) *
              jRatK0 linLK0 ^ (MH - jb) := by ring
        _ = jRatK0 (aToPK0 (H_quot.coeff jb)) * jRatK0 linNK0 ^ jb * jRatK0 linLK0 ^ (MH - jb) := by
              rw [mul_div_cancel₀ _ (pow_ne_zero jb hjL_ne)]
    have hPK_rat := sliceBPencil_q12_identity (K : ℂ)
    have hcomb_rat :
        jRatK0 (linLK0 ^ (10 + MH) * ((2 * (Polynomial.X ^ 2 - 1)) ^ N_max * R11)) =
          jRatK0 (linLK0 ^ N_max * (((Polynomial.X ^ 2 - 1) ^ 4 * q12PolyK0 (K : ℂ)) * H_cl)) := by
      rw [map_mul, map_pow, ← hGrel_rat,
          map_mul jRatK0 (linLK0 ^ N_max), map_pow jRatK0 linLK0,
          map_mul jRatK0 ((Polynomial.X ^ 2 - 1) ^ 4 * q12PolyK0 (K : ℂ)),
          ← hPK_rat, ← hH_rat, hGH_eq, map_mul, pow_add]
      ring
    have hcomb_PK0 := hjRat_inj hcomb_rat
    obtain ⟨hq12_deg, hcop1, hcopm1, hcopL⟩ := q12PolyK0_props (K : ℂ)
    have hcop2 : IsCoprime (2 : Polynomial K0Field) (q12PolyK0 (K : ℂ)) :=
      ⟨Polynomial.C ((2 : K0Field)⁻¹), 0, by
        have h2c : (2 : Polynomial K0Field) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
        rw [zero_mul, add_zero, h2c, ← Polynomial.C_mul, inv_mul_cancel₀ two_ne_zero, map_one]⟩
    have hcop_x2 : IsCoprime (2 * (Polynomial.X ^ 2 - 1)) (q12PolyK0 (K : ℂ)) := by
      have hfac : (2 * (Polynomial.X ^ 2 - 1) : Polynomial K0Field) =
          2 * ((Polynomial.X - 1) * (Polynomial.X + 1)) := by ring
      rw [hfac]
      exact hcop2.mul_left (hcop1.mul_left hcopm1)
    have hcop_pre : IsCoprime (linLK0 ^ (10 + MH) * (2 * (Polynomial.X ^ 2 - 1)) ^ N_max)
        (q12PolyK0 (K : ℂ)) :=
      (hcopL.pow_left).mul_left (hcop_x2.pow_left)
    have hdvd_mul : q12PolyK0 (K : ℂ) ∣
        (linLK0 ^ (10 + MH) * (2 * (Polynomial.X ^ 2 - 1)) ^ N_max) * R11 := by
      refine ⟨linLK0 ^ N_max * (Polynomial.X ^ 2 - 1) ^ 4 * H_cl, ?_⟩
      calc (linLK0 ^ (10 + MH) * (2 * (Polynomial.X ^ 2 - 1)) ^ N_max) * R11
          = linLK0 ^ (10 + MH) * ((2 * (Polynomial.X ^ 2 - 1)) ^ N_max * R11) := by ring
        _ = linLK0 ^ N_max * (((Polynomial.X ^ 2 - 1) ^ 4 * q12PolyK0 (K : ℂ)) * H_cl) := hcomb_PK0
        _ = q12PolyK0 (K : ℂ) * (linLK0 ^ N_max * (Polynomial.X ^ 2 - 1) ^ 4 * H_cl) := by ring
    have hdvd_R11 : q12PolyK0 (K : ℂ) ∣ R11 := hcop_pre.symm.dvd_of_dvd_mul_left hdvd_mul
    have hR11_ne : R11 ≠ 0 := by
      intro h0
      have hcm0 := congrArg (fun p : Polynomial K0Field => p.coeff (m0 : ℕ)) h0
      dsimp only [R11] at hcm0
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcm0
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcm0
      rw [Finset.sum_eq_single m0] at hcm0
      · simp only [↓reduceIte, mul_one] at hcm0
        exact (map_ne_zero_iff ι0K0 ι0K0_injective).mpr hCm0_ne hcm0
      · intro m _ hmm0
        have hne_val : (m0 : ℕ) ≠ (m : ℕ) := fun h => hmm0 (Fin.ext h.symm)
        simp [hne_val]
      · intro h; exact absurd (Finset.mem_univ m0) h
    have hR11_le11 : R11.natDegree ≤ 11 := by
      dsimp only [R11]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m _ => ?_)
      refine ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)).trans ?_
      have := m.2; omega
    have h12_le11 : 12 ≤ 11 := by
      calc 12 = (q12PolyK0 (K : ℂ)).natDegree := hq12_deg.symm
        _ ≤ R11.natDegree := Polynomial.natDegree_le_of_dvd hdvd_R11 hR11_ne
        _ ≤ 11 := hR11_le11
    omega
  -- Combine `12`-dim `aE^m` and `16`-dim Kummer `∏_{j ∈ S} sE j` into `192` `K0Field`-LI vectors in `E`:
  let fam192 : Fin 12 × Finset (Fin 4) → E := fun p => aE ^ (p.1 : ℕ) * ∏ j ∈ p.2, sE j
  have hLI_192 : LinearIndependent K0Field fam192 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg_sum
    have hreord : (∑ S : Finset (Fin 4),
        (∑ m : Fin 12, j0E (g (m, S)) * aE ^ (m : ℕ)) * (∏ j ∈ S, sE j)) = 0 := by
      rw [← hg_sum, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [fam192]; rw [hj0E_smul, mul_assoc]
    have hd_mem : ∀ S : Finset (Fin 4),
        (∑ m : Fin 12, j0E (g (m, S)) * aE ^ (m : ℕ)) ∈ F0Set := fun S =>
      hF0_sub.sum_mem Finset.univ _ fun m _ =>
        hF0_sub.mul_mem (hj0E_mem_F0 (g (m, S))) (hF0_sub.pow_mem haE_mem_F0 (m : ℕ))
    have hd_zero := kummer16_linIndep hF0_sub hsE_sq_mem hsE_no_sq
      (fun S => ∑ m : Fin 12, j0E (g (m, S)) * aE ^ (m : ℕ)) hd_mem hreord
    rintro ⟨m, S⟩
    have hm_zero := Fintype.linearIndependent_iff.mp hLI_12 (fun m' => g (m', S)) (hd_zero S)
    exact hm_zero m
  -- Surjective `K0Field`-linear map `(Fin 4 × Fin R1.natDegree → K0Field) →ₗ[K0Field] E`:
  let bPB : Module.Basis (Fin R1.natDegree) K1 E := (AdjoinRoot.powerBasis hR1_ne).basis
  let Φ : (Fin 4 × Fin R1.natDegree → K0Field) →ₗ[K0Field] E :=
    { toFun := fun f => ∑ q : Fin 4 × Fin R1.natDegree, f q • (x1 ^ (q.1 : ℕ) * bPB q.2)
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    have hy_pb : ∑ s : Fin R1.natDegree, jE (bPB.repr y s) * bPB s = y := by
      simpa [Algebra.smul_def] using bPB.sum_repr y
    choose f_k1 hf_k1 using fun s : Fin R1.natDegree => exists_k1_span_four (bPB.repr y s)
    refine ⟨fun q => f_k1 q.2 q.1, ?_⟩
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_prod_type_right, ← hy_pb]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs_eq : jE (bPB.repr y s) = ∑ r : Fin 4, j0E (f_k1 s r) * x1 ^ (r : ℕ) := by
      rw [hf_k1 s, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_pow]
      change j0E (f_k1 s r) * jE (ι1 Polynomial.X) ^ (r : ℕ) = j0E (f_k1 s r) * x1 ^ (r : ℕ)
      rw [hx1_eq]
    rw [hs_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hj0E_smul, mul_assoc]
  haveI : Module.Finite K0Field E := Module.Finite.of_surjective Φ hΦ_surj
  have h192_le : 192 ≤ Module.finrank K0Field E := by
    have hcard : Fintype.card (Fin 12 × Finset (Fin 4)) = 192 := by decide
    rw [← hcard]
    exact hLI_192.fintype_card_le_finrank
  have hfin_le : Module.finrank K0Field E ≤ 4 * R1.natDegree := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top,
        Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin] at hrk
    omega
  omega

/-! ## 7. Unconditional Irreducibility of `q64Poly (K : ℂ)` and `gKPoly (K : ℂ)` (`K ≥ 234`) -/

private lemma irreducible_q64Poly {K : ℝ} (hK : 234 ≤ K) :
    Irreducible (q64Poly (K : ℂ)) := by
  let K1 := FractionRing (Polynomial ℂ)
  let ι1 : Polynomial ℂ →+* K1 := algebraMap (Polynomial ℂ) K1
  have hprim : (q64Poly (K : ℂ)).IsPrimitive := q64Poly_isPrimitive (K : ℂ)
  rw [Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K1) hprim]
  let Q1 : Polynomial K1 := (q64Poly (K : ℂ)).map ι1
  have hι1_inj : Function.Injective ι1 := IsFractionRing.injective (Polynomial ℂ) K1
  obtain ⟨hdeg48, hlc48⟩ := q64Poly_degB_and_lc (K : ℂ)
  have hlc48_ne : (q64Poly (K : ℂ)).coeff 48 ≠ 0 := by
    rw [← hdeg48]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg48; norm_num at hdeg48)
  have hQ1_deg : Q1.natDegree = 48 := by
    apply le_antisymm
    · exact Polynomial.natDegree_map_le.trans hdeg48.le
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      dsimp only [Q1]
      rw [Polynomial.coeff_map]
      exact (map_ne_zero_iff ι1 hι1_inj).mpr hlc48_ne
  have hQ1_ne : Q1 ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hQ1_deg; norm_num at hQ1_deg
  have hQ1_nu : ¬IsUnit Q1 := fun hu => by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hQ1_nu, fun A B hAB => ?_⟩
  change Q1 = A * B at hAB
  by_contra hnot
  have hA_nu : ¬IsUnit A := fun h => hnot (Or.inl h)
  have hB_nu : ¬IsUnit B := fun h => hnot (Or.inr h)
  have hA_ne : A ≠ 0 := fun h0 => hQ1_ne (by rw [hAB, h0, zero_mul])
  have hB_ne : B ≠ 0 := fun h0 => hQ1_ne (by rw [hAB, h0, mul_zero])
  obtain ⟨R1, hR1_irr, hR1_dvdA⟩ := WfDvdMonoid.exists_irreducible_factor hA_nu hA_ne
  have hR1_dvdQ1 : R1 ∣ Q1 := dvd_trans hR1_dvdA ⟨B, hAB⟩
  have h48_le : 48 ≤ R1.natDegree :=
    natDegree_ge_48_of_irreducible_dvd_q64 hK R1 hR1_irr hR1_dvdQ1
  have hR1_le_A : R1.natDegree ≤ A.natDegree := Polynomial.natDegree_le_of_dvd hR1_dvdA hA_ne
  have hsum_AB : 48 = A.natDegree + B.natDegree := by
    rw [← hQ1_deg, hAB, Polynomial.natDegree_mul hA_ne hB_ne]
  have hB_deg0 : B.natDegree = 0 := by omega
  have hB_C : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB_deg0
  have hBc_ne : B.coeff 0 ≠ 0 := fun h0 => hB_ne (by rw [hB_C, h0, map_zero])
  exact hB_nu (by rw [hB_C]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hBc_ne))

/-- **Irreducibility of the 4-Variable Equal-Mass Level-Set Polynomial `gKPoly` (`0 sorry`):**
For every `K ≥ 234` (`K = 4 U_0^2 ≥ 256 > 234` above the square threshold), `gKPoly (K : ℂ)` is
irreducible in `MvPolynomial (Fin 4) ℂ`. -/
theorem irreducible_gKPoly {K : ℝ} (hK : 234 ≤ K) :
    Irreducible (gKPoly (K : ℂ)) :=
  irreducible_gKPoly_of_irreducible_q64Poly (irreducible_q64Poly hK)

end Saari.EqualMass
