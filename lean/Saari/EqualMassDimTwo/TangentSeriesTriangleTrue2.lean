import Saari.EqualMassDimTwo.TangentSeriesTriangle2
import Saari.EqualMassDimTwo.TangentTruePair

/-!
# Equal-Mass (`no_dim_two`): Section 4.13 for every labelling (`0 sorry`)

`saari_equal_mass.tex` Section 4.13 (triangle with one true coincidence) for an inertial tangential
model, all labellings and both circular axes.

Proved here:
* `trueTriangleHigh_one_false`: the case `j = ℓ` (`TrueTriangleHigh P 1`, TeX Section `sec:d2-tangent-true-triangle`), square
  and non-square subcases;
* `TangentInertialModel.true_orders`: the order analysis of TeX Section `sec:d2-tangent-finite-triangle` (the two nontrue
  lengths have different orders; the true length ties the larger one);
* the variation hypothesis `h' ≠ 0` from `VarZ` (frame constants: the limiting outer separation
  is affine with constant nonzero product, hence constant);
* `TangentInertialModel.hB_lead`, `TangentInertialModel.hB`: the `hlead` of
  `hB_of_trueTriangleLeading` and the `hB` of `no_complementary_pole`.

The case `j > ℓ` (TeX Section `sec:d2-tangent-true-triangle`: `E ∝ T`, then the exterior continuation at the two targets
`h = 3w`, `h = -3w/2`) is the NAMED hypothesis `TrueTriangleFar P`, a statement about the divided
system `TriCore P t ℓ 0 (2ℓ + j)`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

section HighOne

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ι" => algebraMap C F

omit [CharZero C] in
/-- inverse of an affine function: derivative. -/
private lemma d_inv_of_d (P : FlowCoeff C F) {x xi : F} {a : C} (hx : x * xi = 1)
    (dx : P.d x = ι a) : P.d xi = -(ι a * xi ^ 2) := by
  have e := congrArg P.d hx
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dx, Derivation.map_one_eq_zero] at e
  linear_combination xi * e - (P.d xi) * hx

/-- **Logarithmic derivative of `G = β³ ν`** (`G² B = -h² Cv³`). -/
private lemma high_log (P : FlowCoeff C F) {h B Cv hi Bi Ci G : F} {a a' α : C}
    (hh : h * hi = 1) (hB : B * Bi = 1) (hC : Cv * Ci = 1)
    (dh : P.d h = ι a) (dB : P.d B = ι a') (dC : P.d Cv = ι α)
    (hG0 : G ≠ 0) (hG : G ^ 2 * B = -(h ^ 2 * Cv ^ 3)) :
    P.d G = (ι a * hi + 3 / 2 * (ι α * Ci) - 1 / 2 * (ι a' * Bi)) * G := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hB0 : B ≠ 0 := left_ne_zero_of_mul_eq_one hB
  have e := congrArg P.d hG
  have e1 : P.d (G ^ 2 * B) = 2 * G * P.d G * B + G ^ 2 * ι a' := by
    rw [pow_two, Derivation.leibniz, Derivation.leibniz, dB]
    simp only [smul_eq_mul]; ring
  have e2 : P.d (-(h ^ 2 * Cv ^ 3)) = -(2 * h * ι a * Cv ^ 3 + h ^ 2 * (3 * Cv ^ 2 * ι α)) := by
    have e3 : h ^ 2 * Cv ^ 3 = h * h * (Cv * Cv * Cv) := by ring
    rw [map_neg, e3]
    simp only [Derivation.leibniz, smul_eq_mul, dh, dC]; ring
  rw [e1, e2] at e
  have h2 : (2 * G * B : F) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hG0) hB0
  apply mul_left_cancel₀ h2
  linear_combination e + (G ^ 2 * ι a') * hB - (2 * ι a * hi + 3 * ι α * Ci) * hG +
    (2 * ι a * h * Cv ^ 3) * hh + (3 * ι α * h ^ 2 * Cv ^ 2) * hC


omit [CharZero C] in
/-- third derivative from a logarithmic derivative. -/
private lemma third_of_logd (d : Derivation C F F) {G L : F} (h : d G = L * G) :
    d (d (d G)) = (d (d L) + 3 * L * d L + L ^ 3) * G := by
  have h2 : d (d G) = (d L + L ^ 2) * G := by
    rw [h, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h]; ring
  rw [h2, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h, map_add, pow_two, Derivation.leibniz]
  simp only [smul_eq_mul]; ring

/-- **Section 4.13, `j = ℓ`** (TeX Section `sec:d2-tangent-true-triangle`): the identity
`2 (E^{3/2}/√(-T))''' = 4 T' E^{-3/2} - 3 T E^{-5/2} E'` is impossible, both when `T = hB` is not a
square (distinct square-root classes, then `4T'E = 3TE'`) and when it is (`B ∝ h`: explicit
computation, `(E^{3/2}/√(-T))''' = 3 W³ /(8 h³ Cv³) · E^{3/2}/√(-T)` with the constant Wronskian
`W = h' Cv - h Cv'`). -/
theorem trueTriangleHigh_one_false (P : FlowCoeff C F) (H : TrueTriangleHigh P 1) : False := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨h, B, β, ν, hh0, hB0, hβ0, hdh, hh, hB, hCv, -, hν, hid⟩ := H
  rw [map_one, one_mul] at hid
  obtain ⟨a, b, eh⟩ := P.exists_aff hh
  obtain ⟨a', b', eB⟩ := P.exists_aff hB
  obtain ⟨α, γ, eC⟩ := P.exists_aff hCv
  obtain ⟨Cv, hCvdef⟩ : ∃ Cv, Cv = β ^ 2 / h := ⟨_, rfl⟩
  rw [← hCvdef] at eC
  have hE : β ^ 2 = h * Cv := by rw [hCvdef]; field_simp
  have hCv0 : Cv ≠ 0 := by rw [hCvdef]; exact div_ne_zero (pow_ne_zero 2 hβ0) hh0
  have dh : P.d h = ι a := by rw [eh, P.d_aeval_aff]
  have dB : P.d B = ι a' := by rw [eB, P.d_aeval_aff]
  have dC : P.d Cv = ι α := by rw [eC, P.d_aeval_aff]
  have ha : a ≠ 0 := by rintro rfl; exact hdh (by rw [dh, map_zero])
  have hιa : ι a ≠ 0 := fun h0 => ha ((map_eq_zero _).mp h0)
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hν
  obtain ⟨G, hGdef⟩ : ∃ G, G = β ^ 3 * ν := ⟨_, rfl⟩
  have hG0 : G ≠ 0 := by rw [hGdef]; exact mul_ne_zero (pow_ne_zero 3 hβ0) hν0
  have hGsq : G ^ 2 * B = -(h ^ 2 * Cv ^ 3) := by
    have e : G ^ 2 * B * h = -(h ^ 2 * Cv ^ 3) * h := by
      rw [hGdef]
      linear_combination (ν ^ 2 * B * h * (β ^ 4 + β ^ 2 * (h * Cv) + (h * Cv) ^ 2)) * hE -
        (h * Cv) ^ 3 * hν
    exact mul_right_cancel₀ hh0 e
  have hhi : h * h⁻¹ = 1 := mul_inv_cancel₀ hh0
  have hBi : B * B⁻¹ = 1 := mul_inv_cancel₀ hB0
  have hCi : Cv * Cv⁻¹ = 1 := mul_inv_cancel₀ hCv0
  obtain ⟨L, hL⟩ : ∃ L, L = ι a * h⁻¹ + 3 / 2 * (ι α * Cv⁻¹) - 1 / 2 * (ι a' * B⁻¹) := ⟨_, rfl⟩
  have dG : P.d G = L * G := by rw [hL]; exact high_log P hhi hBi hCi dh dB dC hG0 hGsq
  have d3 := third_of_logd P.d dG
  obtain ⟨R, hR⟩ : ∃ R, R = P.d (P.d L) + 3 * L * P.d L + L ^ 3 := ⟨_, rfl⟩
  have dE : P.d (β ^ 2) = ι a * Cv + h * ι α := by
    rw [hE, Derivation.leibniz, dh, dC]; simp only [smul_eq_mul]; ring
  have dT : P.d (h * B) = h * ι a' + B * ι a := by
    rw [Derivation.leibniz, dh, dB]; simp only [smul_eq_mul]
  obtain ⟨N, hN⟩ : ∃ N, N = 4 * (h * ι a' + B * ι a) * (h * Cv) -
      3 * (h * B) * (ι a * Cv + h * ι α) := ⟨_, rfl⟩
  have hI : 2 * R * (h * Cv) ^ 4 * ν = N := by
    rw [← hGdef, d3, ← hR, dT, dE] at hid
    have hb3 : β ^ 5 * β⁻¹ ^ 3 = β ^ 2 := by field_simp
    have hb5 : β ^ 5 * β⁻¹ ^ 5 = 1 := by field_simp
    have t1 : β ^ 5 * (2 * (R * G)) = 4 * (h * ι a' + B * ι a) * β ^ 2 -
        3 * (h * B) * (ι a * Cv + h * ι α) := by
      rw [hid]
      linear_combination (4 * (h * ι a' + B * ι a)) * hb3 -
        (3 * (h * B) * (ι a * Cv + h * ι α)) * hb5
    rw [hGdef] at t1
    have t2 : 2 * R * (β ^ 2) ^ 4 * ν = 4 * (h * ι a' + B * ι a) * β ^ 2 -
        3 * (h * B) * (ι a * Cv + h * ι α) := by linear_combination t1
    rw [hE] at t2
    rw [hN]; exact t2
  have e12 : (1 / 2 : F) = ι (1 / 2) := by rw [map_div₀, map_one, map_ofNat]
  have e32 : (3 / 2 : F) = ι (3 / 2) := by rw [map_div₀, map_ofNat, map_ofNat]
  by_cases hsq : a * b' = a' * b
  · -- `B ∝ h`
    have hsq' : ι a * ι b' = ι a' * ι b := by rw [← map_mul, ← map_mul, hsq]
    have hBh : ι a * B = ι a' * h := by
      rw [eB, eh]
      simp only [aff, map_add, map_mul, aeval_C, aeval_X]
      linear_combination hsq'
    have ha' : a' ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at hBh
      exact (mul_ne_zero hιa hB0) hBh
    have hιa' : ι a' ≠ 0 := fun h0 => ha' ((map_eq_zero _).mp h0)
    have hLs : L = 1 / 2 * (ι a * h⁻¹) + 3 / 2 * (ι α * Cv⁻¹) := by
      have e : ι a' * B⁻¹ = ι a * h⁻¹ := by
        linear_combination (-(h⁻¹ * B⁻¹)) * hBh + (ι a * h⁻¹) * hBi - (ι a' * B⁻¹) * hhi
      rw [hL, e]; ring
    have dhi := d_inv_of_d P hhi dh
    have dCi := d_inv_of_d P hCi dC
    have dL : P.d L = -(1 / 2 * (ι a * ι a * (h⁻¹ * h⁻¹))) -
        3 / 2 * (ι α * ι α * (Cv⁻¹ * Cv⁻¹)) := by
      rw [hLs, e12, e32]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, dhi, dCi, P.d_algebraMap]; ring
    have ddL : P.d (P.d L) = ι a ^ 3 * h⁻¹ ^ 3 + 3 * (ι α ^ 3 * Cv⁻¹ ^ 3) := by
      rw [dL, e12, e32]
      simp only [map_sub, map_neg, Derivation.leibniz, smul_eq_mul, dhi, dCi, P.d_algebraMap]
      rw [← e12, ← e32]; ring
    have hRW : R * (8 * (h * Cv) ^ 3) = 3 * (ι a * Cv - ι α * h) ^ 3 := by
      rw [hR, ddL, dL, hLs]
      field_simp
      ring
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = h * ν := ⟨_, rfl⟩
    have hκ2 : κ ^ 2 * ι a' = -ι a := by
      rw [hκ]; linear_combination (-(h * ν ^ 2)) * hBh - (ι a) * hν
    have hκc : ∃ e : C, κ = ι e := by
      have hκ0 : κ ≠ 0 := by rw [hκ]; exact mul_ne_zero hh0 hν0
      have e1 : P.d (κ * κ * ι a') = 0 := by
        rw [← pow_two, hκ2, map_neg, P.d_algebraMap, neg_zero]
      rw [Derivation.leibniz, Derivation.leibniz, P.d_algebraMap] at e1
      simp only [smul_eq_mul, mul_zero, zero_add] at e1
      have e2 : (2 * κ * ι a') * P.d κ = 0 := by linear_combination e1
      have e3 : P.d κ = 0 :=
        (mul_eq_zero.mp e2).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hκ0) hιa')
      obtain ⟨e, he⟩ := P.const κ e3
      exact ⟨e, he.symm⟩
    obtain ⟨e, he⟩ := hκc
    have key : 3 / 4 * ι a * ι e * (ι a * Cv - ι α * h) ^ 3 * Cv =
        ι a' * h ^ 2 * (5 * ι a * Cv - 3 * ι α * h) := by
      have hc : (h * Cv) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero hh0 hCv0)
      apply mul_left_cancel₀ hc
      rw [← he, hκ]
      rw [hN] at hI
      linear_combination (-(1 / 4) * ι a * h * ν * Cv * (h * Cv) ^ 3) * hRW +
        (ι a * (h * Cv) ^ 3) * hI +
        ((h * Cv) ^ 3 * (4 * ι a * h * Cv - 3 * h * (ι a * Cv + h * ι α))) * hBh
    have hpoly : Polynomial.C (3 / 4 * a * e) * (Polynomial.C a * aff α γ -
        Polynomial.C α * aff a b) ^ 3 * aff α γ =
        Polynomial.C a' * aff a b ^ 2 * (Polynomial.C (5 * a) * aff α γ -
          Polynomial.C (3 * α) * aff a b) := by
      apply P.aeval_xi_injective
      simp only [map_mul, map_pow, map_sub, aeval_C, ← eh, ← eC, map_ofNat, map_div₀]
      linear_combination key
    have hpt : ∀ x : C, 3 / 4 * a * e * (a * (α * x + γ) - α * (a * x + b)) ^ 3 * (α * x + γ) =
        a' * (a * x + b) ^ 2 * (5 * a * (α * x + γ) - 3 * α * (a * x + b)) := by
      intro x
      have := congrArg (Polynomial.eval x) hpoly
      simpa only [eval_mul, eval_pow, eval_sub, eval_C, eval_aff] using this
    have hα : α = 0 := by
      have e3 : a' * a ^ 3 * α = 0 := by
        linear_combination (-1 / 12 : C) * hpt 2 + (1 / 4 : C) * hpt 1 - (1 / 4 : C) * hpt 0 +
          (1 / 12 : C) * hpt (-1)
      rcases mul_eq_zero.mp e3 with e4 | e4
      · exact absurd e4 (mul_ne_zero ha' (pow_ne_zero 3 ha))
      · exact e4
    have hγ : γ = 0 := by
      have e3 : a' * a ^ 3 * γ = 0 := by
        have h1 := hpt 1
        have h0 := hpt 0
        have hm := hpt (-1)
        rw [hα] at h1 h0 hm
        linear_combination (-1 / 10 : C) * h1 + (1 / 5 : C) * h0 - (1 / 10 : C) * hm
      rcases mul_eq_zero.mp e3 with e4 | e4
      · exact absurd e4 (mul_ne_zero ha' (pow_ne_zero 3 ha))
      · exact e4
    apply hCv0
    rw [eC, hα, hγ]; simp [aff]
  · -- `T = hB` has a simple root at the root of `h`: not a square in `C(ξ)`
    obtain ⟨K, hK⟩ : ∃ K, K = IntermediateField.adjoin C {P.ξ} := ⟨_, rfl⟩
    have hcl : ∀ x ∈ K, P.d x ∈ K := by rw [hK]; exact adjoin_xi_d_mem P
    have hcK : ∀ c : C, ι c ∈ K := K.algebraMap_mem
    have hhK : h ∈ K := by rw [eh, hK]; exact aeval_mem_adjoin_xi P _
    have hBK : B ∈ K := by rw [eB, hK]; exact aeval_mem_adjoin_xi P _
    have hCK : Cv ∈ K := by rw [eC, hK]; exact aeval_mem_adjoin_xi P _
    have h32 : (3 / 2 : F) ∈ K := by rw [e32]; exact hcK _
    have h12 : (1 / 2 : F) ∈ K := by rw [e12]; exact hcK _
    have hn : ∀ n : ℕ, (n : F) ∈ K := fun n => by
      rw [show (n : F) = ι (n : C) by simp]; exact hcK _
    have hLK : L ∈ K := by
      rw [hL]
      exact K.sub_mem (K.add_mem (K.mul_mem (hcK a) (K.inv_mem hhK))
        (K.mul_mem h32 (K.mul_mem (hcK α) (K.inv_mem hCK))))
        (K.mul_mem h12 (K.mul_mem (hcK a') (K.inv_mem hBK)))
    have hRK : R ∈ K := by
      rw [hR]
      have h3 : (3 : F) ∈ K := by exact_mod_cast hn 3
      exact K.add_mem (K.add_mem (hcl _ (hcl _ hLK)) (K.mul_mem (K.mul_mem h3 hLK) (hcl _ hLK)))
        (pow_mem hLK 3)
    have hNK : N ∈ K := by
      rw [hN]
      have h3 : (3 : F) ∈ K := by exact_mod_cast hn 3
      have h4 : (4 : F) ∈ K := by exact_mod_cast hn 4
      exact K.sub_mem (K.mul_mem (K.mul_mem h4 (K.add_mem (K.mul_mem hhK (hcK a'))
        (K.mul_mem hBK (hcK a)))) (K.mul_mem hhK hCK))
        (K.mul_mem (K.mul_mem h3 (K.mul_mem hhK hBK)) (K.add_mem (K.mul_mem (hcK a) hCK)
          (K.mul_mem hhK (hcK α))))
    have hhp : aff a b ≠ 0 := aff_ne_zero (fun h0 => ha h0.1)
    have hBp : aff a' b' ≠ 0 := by
      intro h0; apply hB0; rw [eB, h0, map_zero]
    have hCp : aff α γ ≠ 0 := by
      intro h0; apply hCv0; rw [eC, h0, map_zero]
    by_cases hR0 : R = 0
    · -- `N = 0`: `4 T' E = 3 T E'`
      rw [hR0, mul_zero, zero_mul, zero_mul] at hI
      refine no_log_derivative_balance (E := aff a b * aff α γ) (T := aff a b * aff a' b')
        (mul_ne_zero hhp hCp) ?_ ?_ ?_ ?_
      · exact (natDegree_mul_le).trans (add_le_add natDegree_linear_le natDegree_linear_le)
      · rw [natDegree_mul hhp hBp]
        have : (aff a b).natDegree = 1 := natDegree_linear ha
        omega
      · exact (natDegree_mul_le).trans (add_le_add natDegree_linear_le natDegree_linear_le)
      · apply P.aeval_xi_injective
        have e1 : aeval P.ξ (derivative (aff a b)) = ι a := by simp [aff]
        have e2 : aeval P.ξ (derivative (aff a' b')) = ι a' := by simp [aff]
        have e3 : aeval P.ξ (derivative (aff α γ)) = ι α := by simp [aff]
        simp only [map_mul, derivative_mul, map_add, map_ofNat, e1, e2, e3, ← eh, ← eB, ← eC]
        rw [hN] at hI
        linear_combination -hI
    · -- `ν ∈ C(ξ)`
      have hden : (2 * R * (h * Cv) ^ 4 : F) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hR0) (pow_ne_zero 4 (mul_ne_zero hh0 hCv0))
      have hνK : ν ∈ K := by
        have e : ν = N * (2 * R * (h * Cv) ^ 4)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hden]; linear_combination hI
        rw [e]
        have h2 : (2 : F) ∈ K := by exact_mod_cast hn 2
        exact K.mul_mem hNK (K.inv_mem (K.mul_mem (K.mul_mem h2 hRK)
          (pow_mem (K.mul_mem hhK hCK) 4)))
      have hwK : h * B * ν ∈ IntermediateField.adjoin C {P.ξ} := by
        rw [← hK]; exact K.mul_mem (K.mul_mem hhK hBK) hνK
      have hw2 : (h * B * ν) ^ 2 = aeval P.ξ (aff (-a) (-b) * aff a' b') := by
        have e : aeval P.ξ (aff (-a) (-b)) = -h := by
          rw [eh]; simp [aff]; ring
        rw [map_mul, e, ← eB]
        linear_combination (-(h * B)) * hν
      have hnp : aff (-a) (-b) ≠ 0 := aff_ne_zero (fun h0 => ha (neg_eq_zero.mp h0.1))
      refine not_sq_of_odd_root P (R := aff (-a) (-b) * aff a' b') (r := -b / a) ?_
        (mul_ne_zero hnp hBp) hwK hw2
      rw [rootMultiplicity_mul (mul_ne_zero hnp hBp)]
      have m1 : (aff (-a) (-b)).rootMultiplicity (-b / a) = 1 := by
        have hle := rootMultiplicity_aff_le_one hnp (-b / a)
        have hpos : 0 < (aff (-a) (-b)).rootMultiplicity (-b / a) := by
          rw [rootMultiplicity_pos hnp, IsRoot.def, eval_aff]; field_simp; ring
        omega
      have m2 : (aff a' b').rootMultiplicity (-b / a) = 0 := by
        rw [rootMultiplicity_eq_zero_iff]
        intro hroot
        exfalso
        rw [IsRoot.def, eval_aff] at hroot
        apply hsq
        field_simp at hroot
        linear_combination hroot
      rw [m1, m2]; exact odd_one

end HighOne

open Finset DimTwoGraphs

section Core

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

/-- **Named hypothesis (not proved in this file): Section 4.13 with `j = δ - 2ℓ > ℓ`** (TeX Section `sec:d2-tangent-true-triangle`). For the
divided system of a triangle `{0,1,2}` with true pair `{0,1}` (lengths `{0,1}`, `{0,2}` of order
`t + ℓ`, `{1,2}` of order `t`, Newton's equations `D² x = z^{2ℓ+j} · force`) with nonconstant
limiting separation `h = (p₂ - p₀)|₀`, there is a contradiction. -/
def TrueTriangleFar (P : FlowCoeff C F) : Prop :=
  ∀ (t ℓ j : ℕ) (K : TriCore P t ℓ 0 (0 + 2 * ℓ + j)), 0 < ℓ → ℓ < j →
    ev (K.pp 2 - K.pp 0) ≠ 0 → ev (K.pp 1 - K.pp 0) = 0 → P.d (ev (K.pp 2 - K.pp 0)) ≠ 0 → False

omit [CharZero C] in
/-- Leading positions are affine when the forces start at positive order. -/
theorem TriCore.dd_ev_pp {P : FlowCoeff C F} {t ℓ b : ℕ} (K : TriCore P t ℓ 0 b) (hb : 0 < b)
    (i : Fin 4) : P.d (P.d (ev (K.pp i))) = 0 := by
  have e := congrArg ev (K.hNp i)
  rw [pow_zero, one_mul, constantCoeff_psD, constantCoeff_psD, map_mul, map_pow,
    PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul] at e
  exact e

omit [CharZero C] in
theorem TriCore.dd_ev_qq {P : FlowCoeff C F} {t ℓ b : ℕ} (K : TriCore P t ℓ 0 b) (hb : 0 < b)
    (i : Fin 4) : P.d (P.d (ev (K.qq i))) = 0 := by
  have e := congrArg ev (K.hNq i)
  rw [pow_zero, one_mul, constantCoeff_psD, constantCoeff_psD, map_mul, map_pow,
    PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul] at e
  exact e

omit [CharZero C] in
/-- Two affine functions with constant nonzero product are constant (TeX Section `sec:d2-tangent-true-triangle`). -/
theorem const_of_affine_mul (d : Derivation C F F) [CharZero F] {x y : F} (hx : d (d x) = 0)
    (hy : d (d y) = 0) (hc : d (x * y) = 0) (hxy : x * y ≠ 0) : d x = 0 ∧ d y = 0 := by
  have e1 : x * d y + y * d x = 0 := by
    rw [Derivation.leibniz] at hc; simpa only [smul_eq_mul] using hc
  have e2 := congrArg d e1
  rw [map_add, Derivation.leibniz, Derivation.leibniz, hx, hy, map_zero] at e2
  simp only [smul_eq_mul, mul_zero, zero_add] at e2
  have e3 : (2 * d x) * d y = 0 := by linear_combination e2
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
  rcases mul_eq_zero.mp e3 with h | h
  · have dx : d x = 0 := (mul_eq_zero.mp h).resolve_left two_ne_zero
    rw [dx, mul_zero, add_zero] at e1
    exact ⟨dx, (mul_eq_zero.mp e1).resolve_left hx0⟩
  · rw [h, mul_zero, zero_add] at e1
    exact ⟨(mul_eq_zero.mp e1).resolve_left hy0, h⟩

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

/-- **Section 4.13 for a fixed labelling and known orders**: true pair `{0,1}`, lengths `{0,1}`,
`{0,2}` of order `t + ℓ`, `{1,2}` of order `t`, `ℓ > 0`. -/
theorem trueTriangle_fixed (hvar : T.VarZ) (hfar : TrueTriangleFar P) {t ℓ : ℕ} (ht : 0 < t)
    (hℓ : 0 < ℓ)
    (hr0 : (T.rr 0).orderTop = ((-((t + ℓ : ℕ) : ℤ) : ℤ) : WithTop ℤ))
    (hr1 : (T.rr 1).orderTop = ((-((t + ℓ : ℕ) : ℤ) : ℤ) : WithTop ℤ))
    (hr3 : (T.rr 3).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ))
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 3 → 0 ≤ (T.rr e).orderTop)
    (h2 : T.Pc 2 - T.Pc 0 ≠ 0) (h01 : T.Pc 1 - T.Pc 0 = 0) : False := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (3 * ((t + ℓ : ℕ) : ℤ) - 2 * m).toNat := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = (2 * m - 3 * ((t + ℓ : ℕ) : ℤ)).toNat := ⟨_, rfl⟩
  obtain ⟨K, hp, hq⟩ := T.exists_triCore ht hr0 hr1 hr3 hext a b (by omega)
  have hh : ev (K.pp 2 - K.pp 0) ≠ 0 := by
    rw [map_sub, T.ev_eq_Pc (hp 2), T.ev_eq_Pc (hp 0)]; exact h2
  have hz : ev (K.pp 1 - K.pp 0) = 0 := by
    rw [map_sub, T.ev_eq_Pc (hp 1), T.ev_eq_Pc (hp 0)]; exact h01
  have ho := K.true_order hℓ hh hz
  have ha0 : a = 0 := by omega
  subst ha0
  obtain ⟨j, hj⟩ : ∃ j : ℕ, b = 0 + 2 * ℓ + j := ⟨b - 2 * ℓ, by omega⟩
  subst hj
  rcases Nat.eq_zero_or_pos j with rfl | hjp
  · exact K.true_crit_false hℓ hh hz
  have hv : P.d (ev (K.pp 2 - K.pp 0)) ≠ 0 := by
    intro hd
    have e10 : T.Pc 1 = T.Pc 0 := sub_eq_zero.mp h01
    have hp1 : (T.rr 1).orderTop < 0 := by
      rw [hr1]; exact_mod_cast (by omega : -((t + ℓ : ℕ) : ℤ) < 0)
    have hp3 : (T.rr 3).orderTop < 0 := by
      rw [hr3]; exact_mod_cast (by omega : -(t : ℤ) < 0)
    have h12 : T.Pc 2 - T.Pc 1 ≠ 0 := by rw [e10]; exact h2
    have hM2 : T.Mc 2 = T.Mc 0 := T.Mc_eq_of_pole 1 hp1 h2
    have hM21 : T.Mc 2 = T.Mc 1 := T.Mc_eq_of_pole 3 hp3 h12
    have hM1 : T.Mc 1 = T.Mc 0 := hM21.symm.trans hM2
    have ddP3 : P.d (P.d (T.Pc 3)) = 0 := by
      rw [← T.ev_eq_Pc (hp 3)]; exact K.dd_ev_pp (by omega) 3
    have ddM0 : P.d (P.d (T.Mc 0)) = 0 := by
      rw [← T.ev_eq_Mc (hq 0)]; exact K.dd_ev_qq (by omega) 0
    have sP := T.sum_Pc
    have sM := T.sum_Mc
    have sI := T.sum_Pc_mul_Mc
    rw [Fin.sum_univ_four] at sP sM sI
    rw [hM1, hM2] at sM sI
    have hI : T.Pc 3 * T.Mc 0 = -(1 / 4) := by
      linear_combination (-1 / 4 : F) * sI + (T.Mc 0 / 4) * sP + (T.Pc 3 / 4) * sM
    have hI0 : T.Pc 3 * T.Mc 0 ≠ 0 := by rw [hI]; norm_num
    have hIc : P.d (T.Pc 3 * T.Mc 0) = 0 := by
      rw [hI, show (-(1 / 4) : F) = algebraMap C F (-(1 / 4)) by
        rw [map_neg, map_div₀, map_one, map_ofNat]]
      exact P.d_algebraMap _
    have hP3 : P.d (T.Pc 3) = 0 := (const_of_affine_mul P.d ddP3 ddM0 hIc hI0).1
    have dP20 : P.d (T.Pc 2 - T.Pc 0) = 0 := by
      rw [← T.ev_eq_Pc (hp 2), ← T.ev_eq_Pc (hp 0), ← map_sub]; exact hd
    have dP0 : P.d (T.Pc 0) = 0 := by
      have e : (3 : F) * T.Pc 0 = -(T.Pc 2 - T.Pc 0) - T.Pc 3 := by
        rw [e10] at sP; linear_combination sP
      have e' := congrArg P.d e
      rw [map_sub, map_neg, dP20, hP3, Derivation.leibniz,
        show (3 : F) = algebraMap C F 3 by rw [map_ofNat], P.d_algebraMap] at e'
      simp only [smul_eq_mul, mul_zero, add_zero, neg_zero, sub_zero] at e'
      rw [map_ofNat] at e'
      exact (mul_eq_zero.mp e').resolve_left (by norm_num)
    have dP2 : P.d (T.Pc 2) = 0 := by
      have e : T.Pc 2 = (T.Pc 2 - T.Pc 0) + T.Pc 0 := by ring
      rw [e, map_add, dP20, dP0, add_zero]
    have hPc : ∀ i, P.d (T.Pc i) = 0 := by
      intro i
      fin_cases i
      · exact dP0
      · show P.d (T.Pc 1) = 0
        rw [e10]; exact dP0
      · exact dP2
      · exact hP3
    exact hvar.not_const ⟨hPc, T.Mc_const_of_Pc_const hM1 hM2 hP3⟩
  rcases lt_trichotomy j ℓ with hlt | heq | hgt
  · exact (K.trueTriangleLeading_of_lt hℓ hjp hlt hh hz hv).false
  · have H := K.trueTriangleHigh hℓ hjp heq.ge hh hz hv
    simp only [heq, ↓reduceIte] at H
    exact trueTriangleHigh_one_false P H
  · exact hfar t ℓ j K hℓ hgt hh hz hv

omit [CharZero C] in
/-- **Orders at a triangle with one true coincidence** (TeX Section `sec:d2-tangent-finite-triangle`): true pair `{0,1}`,
pole orders `n0, n1, n3` of the reciprocals of `{0,1}`, `{0,2}`, `{1,2}`. The two nontrue orders
differ and the true order equals the larger one. -/
theorem true_orders {n0 n1 n3 : ℕ}
    (hr0 : (T.rr 0).orderTop = ((-(n0 : ℤ) : ℤ) : WithTop ℤ))
    (hr1 : (T.rr 1).orderTop = ((-(n1 : ℤ) : ℤ) : WithTop ℤ))
    (hr3 : (T.rr 3).orderTop = ((-(n3 : ℤ) : ℤ) : WithTop ℤ))
    (hn0 : 0 < n0) (hn1 : 0 < n1) (hn3 : 0 < n3)
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 3 → 0 ≤ (T.rr e).orderTop)
    (h01 : T.Pc 1 - T.Pc 0 = 0) (h02 : T.Pc 2 - T.Pc 0 ≠ 0) :
    (n0 = n1 ∧ n3 < n0) ∨ (n0 = n3 ∧ n1 < n0) := by
  have h12 : T.Pc 2 - T.Pc 1 ≠ 0 := by rw [sub_eq_zero.mp h01]; exact h02
  have d1 : (T.q 2 - T.q 0).orderTop = ((2 * (n1 : ℤ) : ℤ) : WithTop ℤ) := T.dq_order 1 hr1 h02
  have d3 : (T.q 2 - T.q 1).orderTop = ((2 * (n3 : ℤ) : ℤ) : WithTop ℤ) := T.dq_order 3 hr3 h12
  have pot := T.potential_orders hext
  have M0 : ¬(n1 < n0 ∧ n3 < n0) := by
    rintro ⟨a, b⟩
    refine no_sole_pole (x := T.rr 0) (y := T.rr 1) (w := T.rr 3) ?_ ?_ ?_ pot
    · rw [hr0, hr1]; exact_mod_cast (by omega : -(n0 : ℤ) < -(n1 : ℤ))
    · rw [hr0, hr3]; exact_mod_cast (by omega : -(n0 : ℤ) < -(n3 : ℤ))
    · rw [hr0]; exact_mod_cast (by omega : -(n0 : ℤ) < 0)
  have M1 : ¬(n0 < n1 ∧ n3 < n1) := by
    rintro ⟨a, b⟩
    have e : T.rr 0 + (T.rr 1 + T.rr 3) = T.rr 1 + (T.rr 0 + T.rr 3) := by ring
    rw [e] at pot
    refine no_sole_pole ?_ ?_ ?_ pot
    · rw [hr0, hr1]; exact_mod_cast (by omega : -(n1 : ℤ) < -(n0 : ℤ))
    · rw [hr1, hr3]; exact_mod_cast (by omega : -(n1 : ℤ) < -(n3 : ℤ))
    · rw [hr1]; exact_mod_cast (by omega : -(n1 : ℤ) < 0)
  have M3 : ¬(n0 < n3 ∧ n1 < n3) := by
    rintro ⟨a, b⟩
    have e : T.rr 0 + (T.rr 1 + T.rr 3) = T.rr 3 + (T.rr 0 + T.rr 1) := by ring
    rw [e] at pot
    refine no_sole_pole ?_ ?_ ?_ pot
    · rw [hr0, hr3]; exact_mod_cast (by omega : -(n3 : ℤ) < -(n0 : ℤ))
    · rw [hr1, hr3]; exact_mod_cast (by omega : -(n3 : ℤ) < -(n1 : ℤ))
    · rw [hr3]; exact_mod_cast (by omega : -(n3 : ℤ) < 0)
  -- the true edge
  have hZ0 : ((T.p 1 - T.p 0) * (T.q 1 - T.q 0)).orderTop = ((2 * (n0 : ℤ) : ℤ) : WithTop ℤ) :=
    orderTop_of_sq_mul (T.hZr 0) hr0
  have hXY : (T.p 1 - T.p 0) * (T.q 1 - T.q 0) ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at hZ0; exact WithTop.top_ne_coe hZ0
  have hX := left_ne_zero_of_mul hXY
  have hY := right_ne_zero_of_mul hXY
  have hp10 : ((1 : ℤ) : WithTop ℤ) ≤ (T.p 1 - T.p 0).orderTop :=
    one_le_orderTop_of_coeff (orderTop_sub_nonneg (T.hp_reg 1) (T.hp_reg 0))
      (by rw [HahnSeries.coeff_sub]; exact h01)
  have oX := HahnSeries.order_eq_orderTop_of_ne_zero hX
  have oY := HahnSeries.order_eq_orderTop_of_ne_zero hY
  rw [HahnSeries.orderTop_mul, ← oX, ← oY] at hZ0
  rw [← oX] at hp10
  have s1 : (T.p 1 - T.p 0).order + (T.q 1 - T.q 0).order = 2 * (n0 : ℤ) := by exact_mod_cast hZ0
  have s2 : (1 : ℤ) ≤ (T.p 1 - T.p 0).order := by exact_mod_cast hp10
  rcases lt_trichotomy n1 n3 with hlt | heq | hgt
  · -- `ord (q₁ - q₀) = 2 n1`
    right
    have e : T.q 1 - T.q 0 = (T.q 2 - T.q 0) - (T.q 2 - T.q 1) := by ring
    have h := HahnSeries.orderTop_sub (x := T.q 2 - T.q 0) (y := T.q 2 - T.q 1)
      (by rw [d1, d3]; exact_mod_cast (by omega : 2 * (n1 : ℤ) < 2 * (n3 : ℤ)))
    rw [← e, d1, ← oY] at h
    have h' : (T.q 1 - T.q 0).order = 2 * (n1 : ℤ) := by exact_mod_cast h
    omega
  · exfalso
    have e : T.q 1 - T.q 0 = (T.q 2 - T.q 0) - (T.q 2 - T.q 1) := by ring
    have h := le_orderTop_sub (k := ((2 * (n1 : ℤ) : ℤ) : WithTop ℤ))
      (x := T.q 2 - T.q 0) (y := T.q 2 - T.q 1) (by rw [d1])
      (by rw [d3, heq])
    rw [← e, ← oY] at h
    have h' : 2 * (n1 : ℤ) ≤ (T.q 1 - T.q 0).order := by exact_mod_cast h
    exact M0 ⟨by omega, by omega⟩
  · left
    have e : -(T.q 1 - T.q 0) = (T.q 2 - T.q 1) - (T.q 2 - T.q 0) := by ring
    have h := HahnSeries.orderTop_sub (x := T.q 2 - T.q 1) (y := T.q 2 - T.q 0)
      (by rw [d1, d3]; exact_mod_cast (by omega : 2 * (n3 : ℤ) < 2 * (n1 : ℤ)))
    rw [← e, HahnSeries.orderTop_neg, d3, ← oY] at h
    have h' : (T.q 1 - T.q 0).order = 2 * (n3 : ℤ) := by exact_mod_cast h
    omega

/-- **Section 4.13 for a fixed labelling**: triangle `{0,1,2}` (poles of `rr 0`, `rr 1`, `rr 3`
only) with true pair `{0,1}`. -/
theorem trueTriangle_poles (hvar : T.VarZ) (hfar : TrueTriangleFar P)
    (hp0 : (T.rr 0).orderTop < 0) (hp1 : (T.rr 1).orderTop < 0) (hp3 : (T.rr 3).orderTop < 0)
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 3 → 0 ≤ (T.rr e).orderTop)
    (h2 : T.Pc 2 - T.Pc 0 ≠ 0) (h01 : T.Pc 1 - T.Pc 0 = 0) : False := by
  obtain ⟨n0, hn0, hr0⟩ := T.exists_pole_order hp0
  obtain ⟨n1, hn1, hr1⟩ := T.exists_pole_order hp1
  obtain ⟨n3, hn3, hr3⟩ := T.exists_pole_order hp3
  rcases T.true_orders hr0 hr1 hr3 hn0 hn1 hn3 hext h01 h2 with ⟨e, hlt⟩ | ⟨e, hlt⟩
  · rw [← e] at hr1
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, n0 = n3 + ℓ := ⟨n0 - n3, by omega⟩
    subst hℓ
    exact T.trueTriangle_fixed hvar hfar hn3 (by omega) hr0 hr1 hr3 hext h2 h01
  · -- exchange the two bodies of the true pair
    rw [← e] at hr3
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, n0 = n1 + ℓ := ⟨n0 - n1, by omega⟩
    subst hℓ
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), σ = Equiv.swap 0 1 := ⟨_, rfl⟩
    have em0 : edgeMap σ 0 = 0 := by rw [hσ]; decide
    have em1 : edgeMap σ 1 = 3 := by rw [hσ]; decide
    have em2 : edgeMap σ 2 = 4 := by rw [hσ]; decide
    have em3 : edgeMap σ 3 = 1 := by rw [hσ]; decide
    have em4 : edgeMap σ 4 = 2 := by rw [hσ]; decide
    have em5 : edgeMap σ 5 = 5 := by rw [hσ]; decide
    have s0 : σ 0 = 1 := by rw [hσ]; decide
    have s1 : σ 1 = 0 := by rw [hσ]; decide
    have s2 : σ 2 = 2 := by rw [hσ]; decide
    have e10 : T.Pc 1 = T.Pc 0 := sub_eq_zero.mp h01
    refine (T.relabel σ).trueTriangle_fixed (t := n1) (ℓ := ℓ) ((T.varZ_relabel σ).mpr hvar) hfar hn1
      (by omega)
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [relabel_rr, em0]; exact hr0
    · rw [relabel_rr, em1]; exact hr3
    · rw [relabel_rr, em3]; exact hr1
    · intro e h0 h1 h3
      fin_cases e
      · exact absurd rfl h0
      · exact absurd rfl h1
      · show 0 ≤ ((T.relabel σ).rr 2).orderTop
        rw [relabel_rr, em2]; exact hext 4 (by decide) (by decide) (by decide)
      · exact absurd rfl h3
      · show 0 ≤ ((T.relabel σ).rr 4).orderTop
        rw [relabel_rr, em4]; exact hext 2 (by decide) (by decide) (by decide)
      · show 0 ≤ ((T.relabel σ).rr 5).orderTop
        rw [relabel_rr, em5]; exact hext 5 (by decide) (by decide) (by decide)
    · rw [relabel_Pc, relabel_Pc, s2, s0, e10]; exact h2
    · rw [relabel_Pc, relabel_Pc, s1, s0, e10, sub_self]

/-- Section 4.13 for bodies `i, j, k` sharing the limiting minus coordinate, `{i,j}` true. -/
theorem trueTriangle_labelled (hvar : T.VarZ) (hfar : TrueTriangleFar P) (i j k l : Fin 4)
    (hd : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)
    (hM1 : T.Mc i = T.Mc j) (hM2 : T.Mc i = T.Mc k)
    (hMl : T.Mc i ≠ T.Mc l ∧ T.Mc j ≠ T.Mc l ∧ T.Mc k ≠ T.Mc l)
    (hP1 : T.Pc i = T.Pc j) (hP2 : T.Pc i ≠ T.Pc k)
    (hPl : T.Pc i ≠ T.Pc l ∧ T.Pc j ≠ T.Pc l ∧ T.Pc k ≠ T.Pc l) : False := by
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := hd
  obtain ⟨σ, s0, s1, s2, s3⟩ := exists_perm_of_ne i j k l hij hik hil hjk hjl hkl
  have P0 : (T.relabel σ).Pc 0 = T.Pc i := by rw [relabel_Pc, s0]
  have P1 : (T.relabel σ).Pc 1 = T.Pc j := by rw [relabel_Pc, s1]
  have P2 : (T.relabel σ).Pc 2 = T.Pc k := by rw [relabel_Pc, s2]
  have P3 : (T.relabel σ).Pc 3 = T.Pc l := by rw [relabel_Pc, s3]
  have M0 : (T.relabel σ).Mc 0 = T.Mc i := by rw [relabel_Mc, s0]
  have M1 : (T.relabel σ).Mc 1 = T.Mc j := by rw [relabel_Mc, s1]
  have M2 : (T.relabel σ).Mc 2 = T.Mc k := by rw [relabel_Mc, s2]
  have M3 : (T.relabel σ).Mc 3 = T.Mc l := by rw [relabel_Mc, s3]
  have pole : ∀ e : Fin 6, (T.relabel σ).Mc (sqDistPair e).2 = (T.relabel σ).Mc (sqDistPair e).1 →
      ((T.relabel σ).rr e).orderTop < 0 := by
    intro e h
    rw [(T.relabel σ).pole_iff_coeff, (T.relabel σ).coeff_Zs, h, sub_self, mul_zero]
  have reg : ∀ e : Fin 6,
      (T.relabel σ).Pc (sqDistPair e).2 ≠ (T.relabel σ).Pc (sqDistPair e).1 →
      (T.relabel σ).Mc (sqDistPair e).2 ≠ (T.relabel σ).Mc (sqDistPair e).1 →
      0 ≤ ((T.relabel σ).rr e).orderTop := by
    intro e h1 h2
    by_contra hlt
    rw [not_le, (T.relabel σ).pole_iff_coeff, (T.relabel σ).coeff_Zs] at hlt
    rcases mul_eq_zero.mp hlt with h | h
    · exact h1 (sub_eq_zero.mp h)
    · exact h2 (sub_eq_zero.mp h)
  refine (T.relabel σ).trueTriangle_poles ((T.varZ_relabel σ).mpr hvar) hfar
    (pole 0 ?_) (pole 1 ?_) (pole 3 ?_) ?_ ?_ ?_
  · show (T.relabel σ).Mc 1 = (T.relabel σ).Mc 0
    rw [M0, M1]; exact hM1.symm
  · show (T.relabel σ).Mc 2 = (T.relabel σ).Mc 0
    rw [M0, M2]; exact hM2.symm
  · show (T.relabel σ).Mc 2 = (T.relabel σ).Mc 1
    rw [M1, M2]; exact hM2.symm.trans hM1
  · intro e h0 h1 h3
    fin_cases e
    · exact absurd rfl h0
    · exact absurd rfl h1
    · refine reg 2 ?_ ?_
      · show (T.relabel σ).Pc 3 ≠ (T.relabel σ).Pc 0
        rw [P0, P3]; exact hPl.1.symm
      · show (T.relabel σ).Mc 3 ≠ (T.relabel σ).Mc 0
        rw [M0, M3]; exact hMl.1.symm
    · exact absurd rfl h3
    · refine reg 4 ?_ ?_
      · show (T.relabel σ).Pc 3 ≠ (T.relabel σ).Pc 1
        rw [P1, P3]; exact hPl.2.1.symm
      · show (T.relabel σ).Mc 3 ≠ (T.relabel σ).Mc 1
        rw [M1, M3]; exact hMl.2.1.symm
    · refine reg 5 ?_ ?_
      · show (T.relabel σ).Pc 3 ≠ (T.relabel σ).Pc 2
        rw [P2, P3]; exact hPl.2.2.symm
      · show (T.relabel σ).Mc 3 ≠ (T.relabel σ).Mc 2
        rw [M2, M3]; exact hMl.2.2.symm
  · rw [P0, P2]; exact sub_ne_zero.mpr hP2.symm
  · rw [P0, P1, hP1, sub_self]

/-- Section 4.13 when the limiting MINUS coordinates carry the triangle and the limiting PLUS
coordinates the true pair. -/
theorem trueTriangle_minus [DecidableEq F] (hvar : T.VarZ) (hfar : TrueTriangleFar P)
    (h3 : maskCount (eqMask T.Mc) = 3) (htr : IsTransMask (eqMask T.Mc))
    (h1 : maskCount (eqMask T.Pc) = 1)
    (hsub : ∀ e, eqMask T.Pc e = true → eqMask T.Mc e = true) : False := by
  have hcM : maskOfCode (codeOfMask (eqMask T.Mc)) = eqMask T.Mc :=
    funext (maskOfCode_codeOfMask _)
  have hcP : maskOfCode (codeOfMask (eqMask T.Pc)) = eqMask T.Pc :=
    funext (maskOfCode_codeOfMask _)
  obtain ⟨i, j, k, l, hd, a1, a2, a3, a4, a5, a6⟩ :=
    tri_labels (codeOfMask (eqMask T.Mc)) (by rw [hcM]; exact h3) (by rw [hcM]; exact htr)
  rw [hcM] at a1 a2 a3 a4 a5 a6
  obtain ⟨e0, he0, huniq⟩ := count_one_unique (codeOfMask (eqMask T.Pc)) (by rw [hcP]; exact h1)
  rw [hcP] at he0 huniq
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := hd
  have nl : ∀ a : Fin 4, a ≠ l → eqMask T.Mc (edgeOfPair a l) = false → T.Pc a ≠ T.Pc l := by
    intro a hal hm hP
    have h := hsub (edgeOfPair a l) (by rw [eqMask_edgeOfPair _ hal, decide_eq_true_iff]; exact hP)
    rw [hm] at h; exact Bool.false_ne_true h
  have hPl := And.intro (nl i hil a4) (And.intro (nl j hjl a5) (nl k hkl a6))
  have b1 := a1
  have b2 := a2
  have b4 := a4
  have b5 := a5
  have b6 := a6
  rw [eqMask_edgeOfPair _ hij, decide_eq_true_iff] at b1
  rw [eqMask_edgeOfPair _ hik, decide_eq_true_iff] at b2
  rw [eqMask_edgeOfPair _ hil, decide_eq_false_iff_not] at b4
  rw [eqMask_edgeOfPair _ hjl, decide_eq_false_iff_not] at b5
  rw [eqMask_edgeOfPair _ hkl, decide_eq_false_iff_not] at b6
  obtain ⟨n1, n2, n3⟩ := edgeOfPair_ne_of_ne i j k hij hik hjk
  have Ptrue : ∀ a b : Fin 4, a ≠ b → T.Pc a = T.Pc b → edgeOfPair a b = e0 := fun a b hab hP =>
    huniq _ (by rw [eqMask_edgeOfPair _ hab, decide_eq_true_iff]; exact hP)
  have Pof : ∀ a b : Fin 4, a ≠ b → e0 = edgeOfPair a b → T.Pc a = T.Pc b := fun a b hab h => by
    rw [h, eqMask_edgeOfPair _ hab, decide_eq_true_iff] at he0; exact he0
  have notl : ∀ a : Fin 4, a ≠ l → eqMask T.Mc (edgeOfPair a l) = false → e0 ≠ edgeOfPair a l := by
    intro a hal hm h
    have := hsub e0 he0
    rw [h, hm] at this; exact Bool.false_ne_true this
  rcases edge_cases i j k l hij hik hil hjk hjl hkl e0 with h | h | h | h | h | h
  · exact T.trueTriangle_labelled hvar hfar i j k l ⟨hij, hik, hil, hjk, hjl, hkl⟩ b1 b2
      ⟨b4, b5, b6⟩ (Pof i j hij h) (fun hP => n1 (h.symm.trans (Ptrue i k hik hP).symm))
      hPl
  · exact T.trueTriangle_labelled hvar hfar i k j l ⟨hik, hij, hil, hjk.symm, hkl, hjl⟩ b2 b1
      ⟨b4, b6, b5⟩ (Pof i k hik h) (fun hP => n1 ((Ptrue i j hij hP).trans h))
      ⟨hPl.1, hPl.2.2, hPl.2.1⟩
  · exact T.trueTriangle_labelled hvar hfar j k i l ⟨hjk, hij.symm, hjl, hik.symm, hkl, hil⟩
      (b1.symm.trans b2) b1.symm ⟨b5, b6, b4⟩ (Pof j k hjk h)
      (fun hP => n2 ((Ptrue i j hij hP.symm).trans h)) ⟨hPl.2.1, hPl.2.2, hPl.1⟩
  · exact (notl i hil a4 h).elim
  · exact (notl j hjl a5 h).elim
  · exact (notl k hkl a6 h).elim

/-- **`hB` of `no_complementary_pole`** for an inertial tangential model (`P := T.Pc`,
`M := T.Mc`), conditional on `VarZ` (proved at curve places, `DimTwoCount.varZ_of_distanceCurve`)
and on the named case `TrueTriangleFar P` (`j > ℓ`). -/
theorem hB [DecidableEq F] (hvar : T.VarZ) (hfar : TrueTriangleFar P) :
    PatternB (eqMask T.Pc) (eqMask T.Mc) → False := by
  rintro (⟨h3, htr, h1, hsub⟩ | ⟨h3, htr, h1, hsub⟩)
  · exact T.swap.trueTriangle_minus (T.varZ_swap.mpr hvar) hfar h3 htr h1 hsub
  · exact T.trueTriangle_minus hvar hfar h3 htr h1 hsub

/-- The `hlead` of `hB_of_trueTriangleLeading` (same hypotheses as `hB`). -/
theorem hB_lead [DecidableEq F] (hvar : T.VarZ) (hfar : TrueTriangleFar P) :
    PatternB (eqMask T.Pc) (eqMask T.Mc) → TrueTriangleLeading P :=
  fun h => (T.hB hvar hfar h).elim

end TangentInertialModel

end Core

end DimTwoTangent
end Saari.EqualMass
