import Saari.EqualMassDimTwo.TrdegVel
import Saari.EqualMassDimOne.Laurent

/-!
# Equal-Mass (`no_dim_two`): circular frame of a surface model (`0 sorry`)

`M.D`-level versions of the dimension-one velocity lemmas (`LaurentPhaseArc.vPlus_eq`,
`Dt_vPlus_eq`, ...), for the derivation of a `DimTwoSurfaceModel`:

* `pPlus`, `pMinus`, `vPlus`, `vMinus`: centred circular positions / velocities in `M.L`;
* `vPlus_eq`, `vMinus_eq`, `D_vPlus_eq`, `D_vMinus_eq`: covariant velocity and Newton equations;
* `sum_pPlus_mul_pMinus` (inertia), `sum_vPlus_mul_vMinus` (energy), `sum_ang` (angular momentum);
* reoriented frame `uM * pPlus`, `uP * pMinus` (`uP * uM = 1`): `ang_rel`, `sundman`;
* `frame_mem`: regularity of the frame reoriented along an edge with unit length, in any
  integrally closed subring containing the squared distances (finite shape).
-/

namespace Saari.EqualMass
namespace DimTwoInertial

open Finset DimTwoTrdeg

/-- centring of four values. -/
noncomputable def cen {K : Type*} [Field K] (f : Fin 4 → K) (i : Fin 4) : K := f i - (∑ k, f k) / 4

lemma pair_sum {K : Type*} [Field K] [CharZero K] (f g : Fin 4 → K) :
    ∑ e : Fin 6, (f (sqDistPair e).2 - f (sqDistPair e).1) * (g (sqDistPair e).2 - g (sqDistPair e).1) =
      4 * ∑ i : Fin 4, cen f i * cen g i := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_four, sqDistPair, Matrix.cons_val, cen]
  ring

lemma sum_cen {K : Type*} [Field K] [CharZero K] (f : Fin 4 → K) : ∑ i, cen f i = 0 := by
  simp only [Fin.sum_univ_four, cen]
  ring

lemma cen_add_mul {K : Type*} [Field K] (f g : Fin 4 → K) (c : K) (i : Fin 4) :
    cen (fun k => f k + c * g k) i = cen f i + c * cen g i := by
  unfold cen
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma cen_sub_mul {K : Type*} [Field K] (f g : Fin 4 → K) (c : K) (i : Fin 4) :
    cen (fun k => f k - c * g k) i = cen f i - c * cen g i := by
  unfold cen
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma cen_acc_add {K : Type*} [Field K] [CharZero K] (A V : Fin 4 → K) (c w : K)
    (hA : ∑ k, A k = 0) (i : Fin 4) :
    cen (fun k => A k - c + w * V k) i = A i + w * cen V i := by
  unfold cen
  simp only [Fin.sum_univ_four] at hA ⊢
  linear_combination (-(1 : K) / 4) * hA

lemma cen_acc_sub {K : Type*} [Field K] [CharZero K] (A V : Fin 4 → K) (c w : K)
    (hA : ∑ k, A k = 0) (i : Fin 4) :
    cen (fun k => A k - c - w * V k) i = A i - w * cen V i := by
  unfold cen
  simp only [Fin.sum_univ_four] at hA ⊢
  linear_combination (-(1 : K) / 4) * hA

lemma sum_force_zero {R : Type*} [CommRing R] (ρ : Fin 4 → Fin 4 → R) (hρ : ∀ i j, ρ i j = ρ j i)
    (f : Fin 4 → R) : ∑ i, ∑ j ∈ univ.erase i, ρ i j * (f j - f i) = 0 := by
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]
  rw [hρ 1 0, hρ 2 0, hρ 3 0, hρ 2 1, hρ 3 1, hρ 3 2]
  ring

section Frame

variable (M : DimTwoSurfaceModel)

/-- the imaginary unit of `M.L`. -/
noncomputable def iC : M.L := algebraMap ℂ M.L Complex.I

lemma iC_sq : iC M ^ 2 = -1 := by
  unfold iC
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

lemma D_iC : M.D (iC M) = 0 := M.D.map_algebraMap _

lemma D_div_four (s : M.L) : M.D (s / 4) = M.D s / 4 := by
  have h : s / 4 = (4⁻¹ : ℂ) • s := by
    rw [Algebra.smul_def, map_inv₀, map_ofNat]; ring
  rw [h, M.D.map_smul, Algebra.smul_def, map_inv₀, map_ofNat]; ring

lemma D_cen (f g : Fin 4 → M.L) (h : ∀ k, M.D (f k) = g k) (i : Fin 4) :
    M.D (cen f i) = cen g i := by
  unfold cen
  rw [map_sub, D_div_four, map_sum]
  simp only [h]

/-- centred circular positions and velocities. -/
noncomputable def pPlus (i : Fin 4) : M.L := cen (fP1 M) i + iC M * cen (fP2 M) i
noncomputable def pMinus (i : Fin 4) : M.L := cen (fP1 M) i - iC M * cen (fP2 M) i
noncomputable def vPlus (i : Fin 4) : M.L := cen (fV1 M) i + iC M * cen (fV2 M) i
noncomputable def vMinus (i : Fin 4) : M.L := cen (fV1 M) i - iC M * cen (fV2 M) i

lemma sum_pPlus : ∑ i, pPlus M i = 0 := by
  unfold pPlus
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_cen, sum_cen]; ring

lemma sum_pMinus : ∑ i, pMinus M i = 0 := by
  unfold pMinus
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_cen, sum_cen]; ring

/-- `Z_e = (p⁺_j - p⁺_i)(p⁻_j - p⁻_i)`. -/
lemma Z_eq (e : Fin 6) : M.Z e =
    (pPlus M (sqDistPair e).2 - pPlus M (sqDistPair e).1) *
      (pMinus M (sqDistPair e).2 - pMinus M (sqDistPair e).1) := by
  rw [Z_eq_frame]
  unfold pPlus pMinus cen
  linear_combination ((fP2 M (sqDistPair e).2 - fP2 M (sqDistPair e).1) ^ 2) * iC_sq M

lemma zz_comm (i j : Fin 4) : (pPlus M j - pPlus M i) * (pMinus M j - pMinus M i) =
    (pPlus M i - pPlus M j) * (pMinus M i - pMinus M j) := by ring

lemma ZZ_eq {i j : Fin 4} (hij : i ≠ j) :
    (pPlus M j - pPlus M i) * (pMinus M j - pMinus M i) = M.Z (edgeOfPair i j) := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · exact (Z_eq M 0).symm
  · exact (Z_eq M 1).symm
  · exact (Z_eq M 2).symm
  · exact (zz_comm M _ _).trans (Z_eq M 0).symm
  · exact (Z_eq M 3).symm
  · exact (Z_eq M 4).symm
  · exact (zz_comm M _ _).trans (Z_eq M 1).symm
  · exact (zz_comm M _ _).trans (Z_eq M 3).symm
  · exact (Z_eq M 5).symm
  · exact (zz_comm M _ _).trans (Z_eq M 2).symm
  · exact (zz_comm M _ _).trans (Z_eq M 4).symm
  · exact (zz_comm M _ _).trans (Z_eq M 5).symm

lemma x_recip {i j : Fin 4} (hij : i ≠ j) : M.x (jetRecipIdx i j) = M.r (edgeOfPair i j) := by
  rw [M.hr_def]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

lemma aeval_jetVel1 (i : Fin 4) :
    MvPolynomial.aeval M.x (MvPolynomial.map (algebraMap ℝ ℂ) (jetVel1 i)) = fV1 M i := by
  fin_cases i <;> simp [jetVel1, fV1]

lemma aeval_jetVel2 (i : Fin 4) :
    MvPolynomial.aeval M.x (MvPolynomial.map (algebraMap ℝ ℂ) (jetVel2 i)) = fV2 M i := by
  fin_cases i <;> simp [jetVel2, fV2]

/-- inertia. -/
lemma sum_pPlus_mul_pMinus : ∑ i, pPlus M i * pMinus M i = 1 := by
  have h1 := pair_sum (fP1 M) (fP1 M)
  have h2 := pair_sum (fP2 M) (fP2 M)
  have hZ := M.hZ_sum
  simp only [Z_eq_frame, Finset.sum_add_distrib] at hZ
  have h : ∀ i, pPlus M i * pMinus M i =
      cen (fP1 M) i * cen (fP1 M) i + cen (fP2 M) i * cen (fP2 M) i := by
    intro i
    unfold pPlus pMinus
    linear_combination (-(cen (fP2 M) i) ^ 2) * iC_sq M
  simp only [h, Finset.sum_add_distrib]
  linear_combination (1 / 4 : M.L) * hZ - (1 / 4 : M.L) * h1 - (1 / 4 : M.L) * h2

/-- energy (`2T = U`). -/
lemma sum_vPlus_mul_vMinus :
    ∑ i, vPlus M i * vMinus M i = algebraMap ℂ M.L (M.U0 : ℂ) := by
  have h1 := pair_sum (fV1 M) (fV1 M)
  have h2 := pair_sum (fV2 M) (fV2 M)
  have hK := M.hKin
  unfold jetKineticSum6 at hK
  simp only [map_sum, map_add, map_pow, map_sub, aeval_jetVel1, aeval_jetVel2,
    Finset.sum_add_distrib] at hK
  simp only [pow_two] at hK
  have h4 : algebraMap ℂ M.L ((4 * M.U0 : ℝ) : ℂ) = 4 * algebraMap ℂ M.L (M.U0 : ℂ) := by
    rw [Complex.ofReal_mul, map_mul, Complex.ofReal_ofNat, map_ofNat]
  rw [h4] at hK
  have h : ∀ i, vPlus M i * vMinus M i =
      cen (fV1 M) i * cen (fV1 M) i + cen (fV2 M) i * cen (fV2 M) i := by
    intro i
    unfold vPlus vMinus
    linear_combination (-(cen (fV2 M) i) ^ 2) * iC_sq M
  simp only [h, Finset.sum_add_distrib]
  linear_combination (1 / 4 : M.L) * hK - (1 / 4 : M.L) * h1 - (1 / 4 : M.L) * h2

/-- angular momentum. -/
lemma sum_ang : ∑ i, (pPlus M i * vMinus M i - pMinus M i * vPlus M i) =
    -2 * iC M * algebraMap ℂ M.L (M.L0 : ℂ) := by
  have h1 := pair_sum (fP1 M) (fV2 M)
  have h2 := pair_sum (fP2 M) (fV1 M)
  have hA := M.hAng
  unfold jetAngMomSum6 at hA
  simp only [map_sum, map_mul, map_sub, aeval_jetVel1, aeval_jetVel2, aeval_jetPos1,
    aeval_jetPos2, Finset.sum_sub_distrib] at hA
  have h4 : algebraMap ℂ M.L ((4 * M.L0 : ℝ) : ℂ) = 4 * algebraMap ℂ M.L (M.L0 : ℂ) := by
    rw [Complex.ofReal_mul, map_mul, Complex.ofReal_ofNat, map_ofNat]
  rw [h4] at hA
  have h : ∀ i, pPlus M i * vMinus M i - pMinus M i * vPlus M i =
      -2 * iC M * (cen (fP1 M) i * cen (fV2 M) i - cen (fP2 M) i * cen (fV1 M) i) := by
    intro i
    unfold pPlus pMinus vPlus vMinus
    ring
  simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib]
  linear_combination (-2 * iC M) * ((1 / 4 : M.L) * hA - (1 / 4 : M.L) * h1 + (1 / 4 : M.L) * h2)

/-- **Covariant velocity equation** `v⁺ = D p⁺ + i ω p⁺`. -/
theorem vPlus_eq (i : Fin 4) : vPlus M i = M.D (pPlus M i) + iC M * fOm M * pPlus M i := by
  have h1 := D_cen M (fP1 M) _ (D_fP1 M) i
  have h2 := D_cen M (fP2 M) _ (D_fP2 M) i
  rw [cen_add_mul] at h1
  rw [cen_sub_mul] at h2
  unfold vPlus pPlus
  rw [map_add, Derivation.leibniz, D_iC, h1, h2]
  simp only [smul_eq_mul]
  linear_combination (-fOm M * cen (fP2 M) i) * iC_sq M

/-- `v⁻ = D p⁻ - i ω p⁻`. -/
theorem vMinus_eq (i : Fin 4) : vMinus M i = M.D (pMinus M i) - iC M * fOm M * pMinus M i := by
  have h1 := D_cen M (fP1 M) _ (D_fP1 M) i
  have h2 := D_cen M (fP2 M) _ (D_fP2 M) i
  rw [cen_add_mul] at h1
  rw [cen_sub_mul] at h2
  unfold vMinus pMinus
  rw [map_sub, Derivation.leibniz, D_iC, h1, h2]
  simp only [smul_eq_mul]
  linear_combination (-fOm M * cen (fP2 M) i) * iC_sq M

lemma sum_fAcc1 : ∑ i, fAcc1 M i = 0 :=
  sum_force_zero (fun i j => M.x (jetRecipIdx i j) ^ 3)
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (fP1 M)

lemma sum_fAcc2 : ∑ i, fAcc2 M i = 0 :=
  sum_force_zero (fun i j => M.x (jetRecipIdx i j) ^ 3)
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (fP2 M)

lemma force_plus (i : Fin 4) :
    ∑ j ∈ univ.erase i, M.r (edgeOfPair i j) ^ 3 * (pPlus M j - pPlus M i) =
      fAcc1 M i + iC M * fAcc2 M i := by
  unfold fAcc1 fAcc2
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [x_recip M (Finset.ne_of_mem_erase hj).symm]
  unfold pPlus cen
  ring

lemma force_minus (i : Fin 4) :
    ∑ j ∈ univ.erase i, M.r (edgeOfPair i j) ^ 3 * (pMinus M j - pMinus M i) =
      fAcc1 M i - iC M * fAcc2 M i := by
  unfold fAcc1 fAcc2
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [x_recip M (Finset.ne_of_mem_erase hj).symm]
  unfold pMinus cen
  ring

/-- **Covariant Newton equation** `D v⁺ + i ω v⁺ = ∑_{j ≠ i} r_{ij}³ (p⁺_j - p⁺_i)`. -/
theorem D_vPlus_eq (i : Fin 4) :
    M.D (vPlus M i) + iC M * fOm M * vPlus M i =
      ∑ j ∈ univ.erase i, M.r (edgeOfPair i j) ^ 3 * (pPlus M j - pPlus M i) := by
  have h1 := D_cen M (fV1 M) _ (D_fV1 M) i
  have h2 := D_cen M (fV2 M) _ (D_fV2 M) i
  rw [cen_acc_add _ _ _ _ (sum_fAcc1 M)] at h1
  rw [cen_acc_sub _ _ _ _ (sum_fAcc2 M)] at h2
  rw [force_plus]
  unfold vPlus
  rw [map_add, Derivation.leibniz, D_iC, h1, h2]
  simp only [smul_eq_mul]
  linear_combination (fOm M * cen (fV2 M) i) * iC_sq M

/-- `D v⁻ - i ω v⁻ = ∑_{j ≠ i} r_{ij}³ (p⁻_j - p⁻_i)`. -/
theorem D_vMinus_eq (i : Fin 4) :
    M.D (vMinus M i) - iC M * fOm M * vMinus M i =
      ∑ j ∈ univ.erase i, M.r (edgeOfPair i j) ^ 3 * (pMinus M j - pMinus M i) := by
  have h1 := D_cen M (fV1 M) _ (D_fV1 M) i
  have h2 := D_cen M (fV2 M) _ (D_fV2 M) i
  rw [cen_acc_add _ _ _ _ (sum_fAcc1 M)] at h1
  rw [cen_acc_sub _ _ _ _ (sum_fAcc2 M)] at h2
  rw [force_minus]
  unfold vMinus
  rw [map_sub, Derivation.leibniz, D_iC, h1, h2]
  simp only [smul_eq_mul]
  linear_combination (fOm M * cen (fV2 M) i) * iC_sq M

/-! ### Reoriented frame -/

section Reorient

variable (uP uM : M.L)

/-- angular speed of the frame reoriented by the unit pair `(uP, uM)`. -/
noncomputable def iOm : M.L := uM * M.D uP + iC M * fOm M

/-- angular form `∑ (r⁺ D r⁻ - r⁻ D r⁺)` of the reoriented frame. -/
noncomputable def AX : M.L :=
  ∑ k, (uM * pPlus M k * M.D (uP * pMinus M k) - uP * pMinus M k * M.D (uM * pPlus M k))

/-- kinetic form `∑ D r⁺ · D r⁻` of the reoriented frame. -/
noncomputable def KX : M.L := ∑ k, M.D (uM * pPlus M k) * M.D (uP * pMinus M k)

variable {uP uM}

lemma hu_D (hu : uP * uM = 1) : uP * M.D uM + uM * M.D uP = 0 := by
  have h := congrArg M.D hu
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h
  simpa [smul_eq_mul] using h

lemma rvelP (hu : uP * uM = 1) (k : Fin 4) :
    uM * vPlus M k = M.D (uM * pPlus M k) + iOm M uP uM * (uM * pPlus M k) := by
  have h := hu_D M hu
  rw [vPlus_eq, Derivation.leibniz]
  simp only [smul_eq_mul, iOm]
  linear_combination -pPlus M k * uM * h + pPlus M k * M.D uM * hu

lemma rvelM (hu : uP * uM = 1) (k : Fin 4) :
    uP * vMinus M k = M.D (uP * pMinus M k) - iOm M uP uM * (uP * pMinus M k) := by
  rw [vMinus_eq, Derivation.leibniz]
  simp only [smul_eq_mul, iOm]
  linear_combination pMinus M k * M.D uP * hu

/-- **Angular equation of the reoriented frame** (TeX Section `sec:d2-tangent-binaries`). -/
theorem ang_rel (hu : uP * uM = 1) :
    2 * iOm M uP uM = AX M uP uM + 2 * iC M * algebraMap ℂ M.L (M.L0 : ℂ) := by
  have hA := sum_ang M
  have hI := sum_pPlus_mul_pMinus M
  have e1 := rvelP M hu
  have e2 := rvelM M hu
  unfold AX
  simp only [Fin.sum_univ_four] at hA hI ⊢
  linear_combination
    (uM * pPlus M 0 * e2 0 - uP * pMinus M 0 * e1 0) +
    (uM * pPlus M 1 * e2 1 - uP * pMinus M 1 * e1 1) +
    (uM * pPlus M 2 * e2 2 - uP * pMinus M 2 * e1 2) +
    (uM * pPlus M 3 * e2 3 - uP * pMinus M 3 * e1 3) -
    uP * uM * hA - 2 * iOm M uP uM * uP * uM * hI +
    (2 * iC M * algebraMap ℂ M.L (M.L0 : ℂ) - 2 * iOm M uP uM) * hu

/-- **Sundman identity of the reoriented frame**: `K + A²/4 = U - L²`. -/
theorem sundman (hu : uP * uM = 1) :
    KX M uP uM + AX M uP uM ^ 2 / 4 =
      algebraMap ℂ M.L (M.U0 : ℂ) - algebraMap ℂ M.L (M.L0 : ℂ) ^ 2 := by
  have har := ang_rel M hu
  have hK := sum_vPlus_mul_vMinus M
  have hI := sum_pPlus_mul_pMinus M
  have e1 := rvelP M hu
  have e2 := rvelM M hu
  have hi := iC_sq M
  unfold KX
  unfold AX at har ⊢
  simp only [Fin.sum_univ_four] at hK hI har ⊢
  linear_combination
    -(e1 0 * (uP * vMinus M 0) +
        (M.D (uM * pPlus M 0) + iOm M uP uM * (uM * pPlus M 0)) * e2 0) -
    (e1 1 * (uP * vMinus M 1) +
        (M.D (uM * pPlus M 1) + iOm M uP uM * (uM * pPlus M 1)) * e2 1) -
    (e1 2 * (uP * vMinus M 2) +
        (M.D (uM * pPlus M 2) + iOm M uP uM * (uM * pPlus M 2)) * e2 2) -
    (e1 3 * (uP * vMinus M 3) +
        (M.D (uM * pPlus M 3) + iOm M uP uM * (uM * pPlus M 3)) * e2 3) +
    uP * uM * hK + iOm M uP uM ^ 2 * uP * uM * hI +
    (algebraMap ℂ M.L (M.U0 : ℂ) + iOm M uP uM ^ 2) * hu +
    (1 / 2 : M.L) * (iOm M uP uM -
      (uM * pPlus M 0 * M.D (uP * pMinus M 0) - uP * pMinus M 0 * M.D (uM * pPlus M 0) +
        (uM * pPlus M 1 * M.D (uP * pMinus M 1) - uP * pMinus M 1 * M.D (uM * pPlus M 1)) +
        (uM * pPlus M 2 * M.D (uP * pMinus M 2) - uP * pMinus M 2 * M.D (uM * pPlus M 2)) +
        (uM * pPlus M 3 * M.D (uP * pMinus M 3) - uP * pMinus M 3 * M.D (uM * pPlus M 3))) / 2 +
      iC M * algebraMap ℂ M.L (M.L0 : ℂ)) * har +
    algebraMap ℂ M.L (M.L0 : ℂ) ^ 2 * hi

end Reorient

/-! ### Regularity of the frame reoriented along a unit edge -/

/-- unit vectors along the edge `e0`. -/
noncomputable def uPl (e0 : Fin 6) : M.L :=
  (pPlus M (sqDistPair e0).2 - pPlus M (sqDistPair e0).1) * M.r e0
noncomputable def uMi (e0 : Fin 6) : M.L :=
  (pMinus M (sqDistPair e0).2 - pMinus M (sqDistPair e0).1) * M.r e0

lemma uPl_mul_uMi (e0 : Fin 6) : uPl M e0 * uMi M e0 = 1 := by
  have h1 := Z_eq M e0
  have h2 := M.hZr_inv e0
  unfold uPl uMi
  linear_combination h2 - M.r e0 ^ 2 * h1

/-- **Finite-shape regularity of the reoriented frame.** `Ω` is a subring of `M.L` containing the
constants, integrally closed in the sense `x + y, x y ∈ Ω → x ∈ Ω`, containing all squared distances
and the reciprocal length of the reference edge `e0`. -/
theorem frame_mem (Ω : Subring M.L) (hconst : ∀ c : ℂ, algebraMap ℂ M.L c ∈ Ω)
    (hic : ∀ x y : M.L, x + y ∈ Ω → x * y ∈ Ω → x ∈ Ω)
    (hZ : ∀ e, M.Z e ∈ Ω) (e0 : Fin 6) (hr0 : M.r e0 ∈ Ω) (k : Fin 4) :
    uMi M e0 * pPlus M k ∈ Ω ∧ uPl M e0 * pMinus M k ∈ Ω := by
  have hu := uPl_mul_uMi M e0
  have hZ0 := Z_eq M e0
  set i0 := (sqDistPair e0).1 with hi0
  set i3 := (sqDistPair e0).2 with hi3
  have hZZ : ∀ i j, (pPlus M j - pPlus M i) * (pMinus M j - pMinus M i) ∈ Ω := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [ZZ_eq M hij]; exact hZ _
  have hΔ : ∀ k, uMi M e0 * (pPlus M k - pPlus M i0) ∈ Ω ∧
      uPl M e0 * (pMinus M k - pMinus M i0) ∈ Ω := by
    intro k
    have hsum : uMi M e0 * (pPlus M k - pPlus M i0) + uPl M e0 * (pMinus M k - pMinus M i0) =
        M.r e0 * ((pPlus M k - pPlus M i0) * (pMinus M k - pMinus M i0) + M.Z e0 -
          (pPlus M k - pPlus M i3) * (pMinus M k - pMinus M i3)) := by
      unfold uPl uMi
      linear_combination (-M.r e0) * hZ0
    have hprod : uMi M e0 * (pPlus M k - pPlus M i0) * (uPl M e0 * (pMinus M k - pMinus M i0)) =
        (pPlus M k - pPlus M i0) * (pMinus M k - pMinus M i0) := by
      linear_combination ((pPlus M k - pPlus M i0) * (pMinus M k - pMinus M i0)) * hu
    have hs : uMi M e0 * (pPlus M k - pPlus M i0) + uPl M e0 * (pMinus M k - pMinus M i0) ∈ Ω := by
      rw [hsum]
      exact Ω.mul_mem hr0 (Ω.sub_mem (Ω.add_mem (hZZ _ _) (hZ e0)) (hZZ _ _))
    have hp : uMi M e0 * (pPlus M k - pPlus M i0) * (uPl M e0 * (pMinus M k - pMinus M i0)) ∈ Ω := by
      rw [hprod]; exact hZZ _ _
    exact ⟨hic _ _ hs hp, hic _ _ (by rwa [add_comm]) (by rwa [mul_comm])⟩
  have h4 : (1 / 4 : M.L) ∈ Ω := by
    have := hconst (1 / 4)
    rwa [map_div₀, map_one, map_ofNat] at this
  have hP0 : uMi M e0 * pPlus M i0 ∈ Ω := by
    have hs := sum_pPlus M
    have h : uMi M e0 * pPlus M i0 =
        -(1 / 4 : M.L) * ∑ k, uMi M e0 * (pPlus M k - pPlus M i0) := by
      simp only [Fin.sum_univ_four] at hs ⊢
      linear_combination ((1 / 4 : M.L) * uMi M e0) * hs
    rw [h]
    exact Ω.mul_mem (Ω.neg_mem h4) (Ω.sum_mem fun k _ => (hΔ k).1)
  have hM0 : uPl M e0 * pMinus M i0 ∈ Ω := by
    have hs := sum_pMinus M
    have h : uPl M e0 * pMinus M i0 =
        -(1 / 4 : M.L) * ∑ k, uPl M e0 * (pMinus M k - pMinus M i0) := by
      simp only [Fin.sum_univ_four] at hs ⊢
      linear_combination ((1 / 4 : M.L) * uPl M e0) * hs
    rw [h]
    exact Ω.mul_mem (Ω.neg_mem h4) (Ω.sum_mem fun k _ => (hΔ k).2)
  constructor
  · have h : uMi M e0 * pPlus M k = uMi M e0 * (pPlus M k - pPlus M i0) + uMi M e0 * pPlus M i0 := by
      ring
    rw [h]; exact Ω.add_mem (hΔ k).1 hP0
  · have h : uPl M e0 * pMinus M k =
        uPl M e0 * (pMinus M k - pMinus M i0) + uPl M e0 * pMinus M i0 := by ring
    rw [h]; exact Ω.add_mem (hΔ k).2 hM0

end Frame

end DimTwoInertial
end Saari.EqualMass
