import Saari.EqualMassDimTwo.TangentInertialFrame
import Saari.EqualMassDimTwo.TangentSeriesModel

/-!
# Equal-Mass (`no_dim_two`, D2.6): angular momentum of an inertial model (`0 sorry`)

For ANY inertial tangential model `T` on a flow box of a surface model `M` whose reciprocal
distances are the embedded ones and whose potential is `M.U0`, the angular form
`S = ∑ p_i D q_i` satisfies `S² = -z^{2m} L0²` (`angular_sq`).

* `TangentInertialModel.kinetic'`: kinetic identity `∑ D p_i D q_i = z^{2m} U`;
* `sum_cross`: `∑_{i,j} D(p_i q_j) D(p_j q_i)` in terms of the angular, kinetic and inertia sums;
* `mlevel`: the same double sum for the circular frame of `M` equals `2 U0 - 2 L0²`;
* `pair_transfer`: the products `D(p_i q_j) D(p_j q_i)` only depend on the mutual distances.
-/

namespace Saari.EqualMass
namespace DimTwoInertial

open Finset DimTwoTangent DimTwoGraphs

/-- kinetic identity of a regular inertial model. -/
theorem TangentInertialModel.kinetic' {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]
    {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m) :
    ∑ i, serD P.d (T.p i) * serD P.d (T.q i) =
      HahnSeries.single (2 * m) (1 : F) * HahnSeries.C (algebraMap C F T.U) := by
  have h1 := congrArg (fun x => serD P.d (serD P.d x)) T.hinertia
  simp only [Fin.sum_univ_four, map_add, Derivation.leibniz, smul_eq_mul,
    Derivation.map_one_eq_zero, map_zero] at h1
  obtain ⟨P0, P1, P2, P3⟩ := force_sum T.rr T.p
  obtain ⟨Q0, Q1, Q2, Q3⟩ := force_sum T.rr T.q
  rw [T.hNp 0, T.hNp 1, T.hNp 2, T.hNp 3, T.hNq 0, T.hNq 1, T.hNq 2, T.hNq 3,
    P0, P1, P2, P3, Q0, Q1, Q2, Q3] at h1
  have e0 : T.rr 0 ^ 2 * ((T.p 1 - T.p 0) * (T.q 1 - T.q 0)) = 1 := T.hZr 0
  have e1 : T.rr 1 ^ 2 * ((T.p 2 - T.p 0) * (T.q 2 - T.q 0)) = 1 := T.hZr 1
  have e2 : T.rr 2 ^ 2 * ((T.p 3 - T.p 0) * (T.q 3 - T.q 0)) = 1 := T.hZr 2
  have e3 : T.rr 3 ^ 2 * ((T.p 2 - T.p 1) * (T.q 2 - T.q 1)) = 1 := T.hZr 3
  have e4 : T.rr 4 ^ 2 * ((T.p 3 - T.p 1) * (T.q 3 - T.q 1)) = 1 := T.hZr 4
  have e5 : T.rr 5 ^ 2 * ((T.p 3 - T.p 2) * (T.q 3 - T.q 2)) = 1 := T.hZr 5
  have hU := T.hU
  rw [Fin.sum_univ_six] at hU
  rw [Fin.sum_univ_four]
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have h2 : (2 : LaurentSeries F) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := F)) 2]
    exact (_root_.map_ne_zero_iff _ HahnSeries.C_injective).mpr h2F
  apply mul_left_cancel₀ h2
  linear_combination h1 + 2 * HahnSeries.single (2 * m) (1 : F) *
    (T.rr 0 * e0 + T.rr 1 * e1 + T.rr 2 * e2 + T.rr 3 * e3 + T.rr 4 * e4 + T.rr 5 * e5) +
    2 * HahnSeries.single (2 * m) (1 : F) * hU

/-- the cross double sum in terms of angular, kinetic and inertia sums. -/
lemma sum_cross {R : Type*} [CommRing R] (p q dp dq : Fin 4 → R) :
    ∑ i, ∑ j, (p i * dq j + q j * dp i) * (p j * dq i + q i * dp j) =
      (∑ i, q i * dp i) ^ 2 + 2 * (∑ i, dp i * dq i) * (∑ i, p i * q i) +
        (∑ i, p i * dq i) ^ 2 := by
  simp only [Fin.sum_univ_four]
  ring

lemma scal_sundman {R : Type*} [Field R] [CharZero R] (A B K I ic ω l u : R) (hi : ic ^ 2 = -1)
    (hI : I = 1) (hdI : B + A = 0) (hang : B - A - 2 * ic * ω * I = -2 * ic * l)
    (hen : K + ic * ω * B - ic * ω * A - ic ^ 2 * ω ^ 2 * I = u) :
    A ^ 2 + 2 * K * I + B ^ 2 = 2 * u - 2 * l ^ 2 := by
  subst hI
  have hA : A = -B := by linear_combination hdI
  subst hA
  have hB : B = ic * (ω - l) := by linear_combination (1 / 2 : R) * hang
  subst hB
  linear_combination 2 * hen + 2 * l ^ 2 * hi

/-- **Sundman double sum of the circular frame**: `∑ X(P_i Q_j) X(P_j Q_i) = 2 U0 - 2 L0²`
(Leibniz-expanded form). -/
theorem mlevel (M : DimTwoSurfaceModel) :
    ∑ i, ∑ j, (pPlus M i * M.D (pMinus M j) + pMinus M j * M.D (pPlus M i)) *
        (pPlus M j * M.D (pMinus M i) + pMinus M i * M.D (pPlus M j)) =
      algebraMap ℂ M.L (2 * (M.U0 : ℂ) - 2 * (M.L0 : ℂ) ^ 2) := by
  have hI := sum_pPlus_mul_pMinus M
  have hdI := congrArg M.D hI
  rw [map_sum, Derivation.map_one_eq_zero] at hdI
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at hdI
  have hang := sum_ang M
  simp only [vPlus_eq, vMinus_eq] at hang
  have hen := sum_vPlus_mul_vMinus M
  simp only [vPlus_eq, vMinus_eq] at hen
  rw [sum_cross, map_sub, map_mul, map_mul, map_pow, map_ofNat]
  refine scal_sundman _ _ _ _ (iC M) (DimTwoTrdeg.fOm M) _ _ (iC_sq M) hI hdI ?_ ?_
  · rw [← hang]; simp only [Fin.sum_univ_four]; ring
  · rw [← hen]; simp only [Fin.sum_univ_four]; ring

lemma pair_sum_center {R : Type*} [CommRing R] (p q : Fin 4 → R) (hp : ∑ i, p i = 0)
    (hq : ∑ i, q i = 0) (hI : ∑ i, p i * q i = 1) (i : Fin 4) :
    ∑ j, (p j - p i) * (q j - q i) = 4 * (p i * q i) + 1 := by
  simp only [Fin.sum_univ_four] at *
  linear_combination -q i * hp - p i * hq + hI

/-- two centred normalized configurations with the same mutual squared distances have the same
products `D(p_i q_j) D(p_j q_i)`. -/
lemma pair_transfer {K : Type*} [Field K] (D : K → K) (hadd : ∀ a b, D (a + b) = D a + D b)
    (hsub : ∀ a b, D (a - b) = D a - D b) (hneg : ∀ a, D (-a) = -D a) (h4 : (4 : K) ≠ 0) (p q P Q : Fin 4 → K)
    (hp : ∑ i, p i = 0) (hq : ∑ i, q i = 0) (hI : ∑ i, p i * q i = 1)
    (hP : ∑ i, P i = 0) (hQ : ∑ i, Q i = 0) (hI' : ∑ i, P i * Q i = 1)
    (hZ : ∀ i j, (p j - p i) * (q j - q i) = (P j - P i) * (Q j - Q i)) (i j : Fin 4) :
    D (p i * q j) * D (p j * q i) = D (P i * Q j) * D (P j * Q i) := by
  have ha : ∀ i, p i * q i = P i * Q i := by
    intro i
    have h1 := pair_sum_center p q hp hq hI i
    have h2 := pair_sum_center P Q hP hQ hI' i
    have h3 : ∑ j, (p j - p i) * (q j - q i) = ∑ j, (P j - P i) * (Q j - Q i) :=
      Finset.sum_congr rfl fun j _ => hZ i j
    apply mul_left_cancel₀ h4
    linear_combination h3 - h1 + h2
  have hs : p i * q j + p j * q i = P i * Q j + P j * Q i := by
    linear_combination ha i + ha j - hZ i j
  have ht : (p i * q j - p j * q i) ^ 2 = (P i * Q j - P j * Q i) ^ 2 := by
    linear_combination (p i * q j + p j * q i + P i * Q j + P j * Q i) * hs -
      4 * (p j * q j) * ha i - 4 * (P i * Q i) * ha j
  have hDs := congrArg D hs
  simp only [hadd] at hDs
  apply mul_left_cancel₀ h4
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
  · have hDt := congrArg D h
    simp only [hsub] at hDt
    linear_combination (D (p i * q j) + D (p j * q i) + D (P i * Q j) + D (P j * Q i)) * hDs -
      (D (p i * q j) - D (p j * q i) + (D (P i * Q j) - D (P j * Q i))) * hDt
  · have hDt := congrArg D h
    simp only [hsub, hneg] at hDt
    linear_combination (D (p i * q j) + D (p j * q i) + D (P i * Q j) + D (P j * Q i)) * hDs -
      (D (p i * q j) - D (p j * q i) - (D (P i * Q j) - D (P j * Q i))) * hDt

lemma inv_unique {R : Type*} [CommRing R] {a b r : R} (h1 : r ^ 2 * a = 1) (h2 : b * r ^ 2 = 1) :
    a = b := by
  linear_combination b * h1 - a * h2

/-- **angular momentum of ANY inertial model on a flow box of the surface model**. -/
theorem angular_sq (M : DimTwoSurfaceModel) {F : Type*} [Field F] [Algebra ℂ F]
    (FB : TangentFlowBox ℂ F M.D) (T : TangentInertialModel FB.toFlowCoeff FB.m)
    (hT : ∀ e, T.rr e = FB.emb (M.r e)) (hU : T.U = (M.U0 : ℂ)) :
    (∑ i, T.p i * serD FB.d (T.q i)) ^ 2 =
      HahnSeries.single (2 * FB.m) (1 : F) *
        HahnSeries.C (algebraMap ℂ F (-((M.L0 : ℂ) ^ 2))) := by
  -- distances agree
  have he : ∀ e, (T.p (sqDistPair e).2 - T.p (sqDistPair e).1) *
      (T.q (sqDistPair e).2 - T.q (sqDistPair e).1) =
      (FB.emb (pPlus M (sqDistPair e).2) - FB.emb (pPlus M (sqDistPair e).1)) *
        (FB.emb (pMinus M (sqDistPair e).2) - FB.emb (pMinus M (sqDistPair e).1)) := by
    intro e
    have h2 := congrArg FB.emb (M.hZr_inv e)
    rw [Z_eq, map_mul, map_pow, ← hT e, map_mul, map_sub, map_sub, map_one] at h2
    exact inv_unique (T.hZr e) h2
  have hlt : ∀ i j : Fin 4, i < j → (T.p j - T.p i) * (T.q j - T.q i) =
      (FB.emb (pPlus M j) - FB.emb (pPlus M i)) *
        (FB.emb (pMinus M j) - FB.emb (pMinus M i)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | exact he 0 | exact he 1 | exact he 2 | exact he 3 | exact he 4 | exact he 5
  have hZ : ∀ i j : Fin 4, (T.p j - T.p i) * (T.q j - T.q i) =
      (FB.emb (pPlus M j) - FB.emb (pPlus M i)) *
        (FB.emb (pMinus M j) - FB.emb (pMinus M i)) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · exact hlt i j h
    · subst h; simp
    · linear_combination hlt j i h
  have hPs : ∑ i, FB.emb (pPlus M i) = 0 := by rw [← map_sum, sum_pPlus, map_zero]
  have hQs : ∑ i, FB.emb (pMinus M i) = 0 := by rw [← map_sum, sum_pMinus, map_zero]
  have hIs : ∑ i, FB.emb (pPlus M i) * FB.emb (pMinus M i) = 1 := by
    simp only [← map_mul]
    rw [← map_sum, sum_pPlus_mul_pMinus, map_one]
  have h4 : (4 : LaurentSeries F) ≠ 0 := by
    rw [← map_ofNat FB.emb 4]
    exact (_root_.map_ne_zero FB.emb).mpr (by norm_num : (4 : M.L) ≠ 0)
  have h2 : (2 : LaurentSeries F) ≠ 0 := by
    rw [← map_ofNat FB.emb 2]
    exact (_root_.map_ne_zero FB.emb).mpr (two_ne_zero : (2 : M.L) ≠ 0)
  have hpair := pair_transfer (serD FB.d) (map_add _) (map_sub _) (map_neg _) h4 T.p T.q _ _ T.hp_sum T.hq_sum T.hinertia hPs hQs hIs hZ
  have hDe : ∀ f, serD FB.d (FB.emb f) = HahnSeries.single FB.m (1 : F) * FB.emb (M.D f) := by
    intro f
    rw [FB.emb_X_eq, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    exact (one_mul _).symm
  have hz : HahnSeries.single (2 * FB.m) (1 : F) =
      HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) := by
    rw [HahnSeries.single_mul_single, two_mul, mul_one]
  -- the double sum, transferred from `M`
  have hM := congrArg FB.emb (mlevel M)
  rw [FB.emb_const] at hM
  simp only [map_sum, map_mul, map_add] at hM
  have hW : ∑ i, ∑ j, serD FB.d (T.p i * T.q j) * serD FB.d (T.p j * T.q i) =
      HahnSeries.single (2 * FB.m) (1 : F) *
        HahnSeries.C (algebraMap ℂ F (2 * (M.U0 : ℂ) - 2 * (M.L0 : ℂ) ^ 2)) := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpair i j, hz, ← hM]
    simp only [Derivation.leibniz, smul_eq_mul, hDe, Fin.sum_univ_four]
    ring
  -- the double sum, computed in `T`
  simp only [Derivation.leibniz, smul_eq_mul] at hW
  rw [sum_cross] at hW
  have hdI := congrArg (serD FB.d) T.hinertia
  rw [map_sum, Derivation.map_one_eq_zero] at hdI
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at hdI
  have hK := TangentInertialModel.kinetic' T
  rw [hU] at hK
  simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat] at hW ⊢
  apply mul_left_cancel₀ h2
  linear_combination hW -
    ((∑ i, T.q i * serD FB.d (T.p i)) - ∑ i, T.p i * serD FB.d (T.q i)) * hdI -
    2 * (∑ i, serD FB.d (T.p i) * serD FB.d (T.q i)) * T.hinertia - 2 * hK

end DimTwoInertial
end Saari.EqualMass
