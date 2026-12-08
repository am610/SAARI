import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic
import SaariVerification.FiniteTrueTriangleHigherRatio

namespace SaariVerification

open Polynomial

/-- A rational square ratio preserves the parity of each finite root multiplicity. -/
theorem root_multiplicity_parity_of_rational_square_ratio {K : Type*} [Field K]
    (P Q : K[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (x : K)
    (hSquare : IsSquare (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q)) :
    rootMultiplicity x P % 2 = rootMultiplicity x Q % 2 := by
  let j : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  have hj : Function.Injective j := IsFractionRing.injective K[X] (RatFunc K)
  obtain ⟨r, hr⟩ := hSquare
  obtain ⟨u, v, hvNZ, hrv⟩ := IsFractionRing.div_surjective (A := K[X]) r
  have hv : v ≠ 0 := nonZeroDivisors.ne_zero hvNZ
  have hvj : j v ≠ 0 := (map_ne_zero_iff j hj).mpr hv
  have hQj : j Q ≠ 0 := (map_ne_zero_iff j hj).mpr hQ
  have hr' : j P / j Q = r * r := hr
  have hrv' : j u / j v = r := hrv
  rw [← hrv', ← pow_two, div_pow] at hr'
  have hEq : P * v ^ 2 = Q * u ^ 2 := by
    apply hj
    rw [map_mul, map_mul, map_pow, map_pow]
    exact ((div_eq_div_iff hQj (pow_ne_zero _ hvj)).mp hr').trans (mul_comm _ _)
  have hLeft : P * v ^ 2 ≠ 0 := mul_ne_zero hP (pow_ne_zero _ hv)
  have hRight : Q * u ^ 2 ≠ 0 := hEq ▸ hLeft
  have hu : u ≠ 0 := by
    intro he
    exact hRight (by rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
  have hMultSq (p : K[X]) (hp : p ≠ 0) :
      rootMultiplicity x (p ^ 2) = rootMultiplicity x p + rootMultiplicity x p := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero hp hp)]
  have he := congrArg (rootMultiplicity x) hEq
  rw [rootMultiplicity_mul hLeft, rootMultiplicity_mul hRight, hMultSq v hv, hMultSq u hu] at he
  omega

private theorem affine_root_multiplicity_one {K : Type*} [Field K]
    (a b : K) (ha : a ≠ 0) :
    rootMultiplicity (-b / a) (C a * X + C b) = 1 := by
  let x := -b / a
  have hCoeff : a * x = -b := by
    change a * (-b / a) = -b
    field_simp [ha]
    ring
  have hAff : C a * X + C b = C a * (X - C x) := by
    rw [mul_sub, ← C_mul, hCoeff, C_neg, sub_neg_eq_add]
  have hP : C a * (X - C x) ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) (X_sub_C_ne_zero x)
  rw [hAff, rootMultiplicity_mul hP, rootMultiplicity_C, rootMultiplicity_X_sub_C_self, zero_add]

/-- Two nonzero affine polynomials whose ratio is square in the
rational function field are proportional. -/
theorem rational_square_ratio_of_affines_proportional {K : Type*} [Field K]
    (a b c d : K) (hP : (C a * X + C b : K[X]) ≠ 0) (hQ : (C c * X + C d : K[X]) ≠ 0)
    (hSquare : IsSquare (algebraMap K[X] (RatFunc K) (C a * X + C b) /
      algebraMap K[X] (RatFunc K) (C c * X + C d))) :
    ∃ μ : K, μ ≠ 0 ∧ a = μ * c ∧ b = μ * d := by
  let P : K[X] := C a * X + C b
  let Q : K[X] := C c * X + C d
  have hParity (x : K) := root_multiplicity_parity_of_rational_square_ratio P Q hP hQ x hSquare
  have hCross : a * d = b * c := by
    by_cases ha : a = 0
    · by_cases hc : c = 0
      · simp only [ha, hc, zero_mul, mul_zero]
      · have h := hParity (-d / c)
        have hP' : P = C b := by simp only [P, ha, C_0, zero_mul, zero_add]
        have hQ' : rootMultiplicity (-d / c) Q = 1 := affine_root_multiplicity_one c d hc
        rw [hP', rootMultiplicity_C, hQ'] at h
        omega
    · let x := -b / a
      have h := hParity x
      have hP' : rootMultiplicity x P = 1 := affine_root_multiplicity_one a b ha
      have hQRoot : IsRoot Q x := by
        exact Classical.byContradiction fun he => by
          rw [hP', rootMultiplicity_eq_zero he] at h
          omega
      change eval x Q = 0 at hQRoot
      have he : c * (-b / a) + d = 0 := by simpa only [Q, eval_add, eval_mul, eval_C, eval_X, x] using hQRoot
      field_simp [ha] at he
      linear_combination he
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by
      intro he
      apply hQ
      simp only [hc, he, C_0, zero_mul, add_zero]
    have ha : a = 0 := by
      rw [hc, mul_zero] at hCross
      exact (mul_eq_zero.mp hCross).resolve_right hd
    have hb : b ≠ 0 := by
      intro he
      apply hP
      simp only [ha, he, C_0, zero_mul, add_zero]
    exact ⟨b / d, div_ne_zero hb hd, by rw [ha, hc, mul_zero], (div_mul_cancel₀ _ hd).symm⟩
  · have ha : a ≠ 0 := by
      intro he
      rw [he, zero_mul] at hCross
      have hb := (mul_eq_zero.mp hCross.symm).resolve_right hc
      apply hP
      simp only [he, hb, C_0, zero_mul, add_zero]
    refine ⟨a / c, div_ne_zero ha hc, (div_mul_cancel₀ _ hc).symm, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hc]
    exact hCross.symm

/-- In the higher-order case the common divided square is proportional
to the product of the two large circular components. -/
theorem finite_true_triangle_higher_products_proportional {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (x : F) (hx : D x = 1)
    (f : RatFunc (derivationConstantSubfield D) →ₐ[derivationConstantSubfield D] F)
    (hf : ∀ p : (derivationConstantSubfield D)[X],
      f (algebraMap _ (RatFunc (derivationConstantSubfield D)) p) = aeval x p)
    (H : RatFunc (derivationConstantSubfield D))
    (a b c d : derivationConstantSubfield D) (β γ : F) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hE : β ^ 2 = f H * ((a : F) * x + (b : F)))
    (hT : γ ^ 2 = -(f H * ((c : F) * x + (d : F))))
    (hThird : D (D (D (2 * β ^ 3 / γ))) = 0) :
    ∃ μ : derivationConstantSubfield D, μ ≠ 0 ∧ β ^ 2 = (μ : F) * (-γ ^ 2) := by
  let K := derivationConstantSubfield D
  let j : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  let P : K[X] := C a * X + C b
  let Q : K[X] := C c * X + C d
  let E := H * j P
  let T := H * j Q
  have hAff (u v : K) : f (j (C u * X + C v)) = (u : F) * x + (v : F) := by
    change f (algebraMap K[X] (RatFunc K) (C u * X + C v)) = _
    rw [hf, map_add, map_mul, aeval_X, aeval_C, aeval_C]
    rfl
  have hfE : f E = β ^ 2 := by
    rw [hE]
    change f (H * j P) = _
    rw [map_mul, show f (j P) = _ from hAff a b]
  have hfT : f (-T) = γ ^ 2 := by
    rw [hT, map_neg]
    change -f (H * j Q) = _
    rw [map_mul, show f (j Q) = _ from hAff c d]
  have hE₀ : E ≠ 0 := fun he => pow_ne_zero 2 hβ (by rw [← hfE, he, map_zero])
  have hT₀ : T ≠ 0 := fun he => pow_ne_zero 2 hγ (by rw [← hfT, he, neg_zero, map_zero])
  have hH : H ≠ 0 := fun he => hE₀ (by simp only [E, he, zero_mul])
  have hP : P ≠ 0 := fun he => hE₀ (by simp only [E, he, map_zero, mul_zero])
  have hQ : Q ≠ 0 := fun he => hT₀ (by simp only [T, he, map_zero, mul_zero])
  have hSquare := finite_true_triangle_higher_ratio_square D x hx f hf E T hE₀ hT₀
    β γ hfE.symm hfT.symm hThird
  have hNegP' : (C (-a) * X + C (-b) : K[X]) = -P := by
    simp only [P, map_neg, neg_mul, neg_add]
  have hRatio : E / (-T) = j (C (-a) * X + C (-b)) / j Q := by
    rw [hNegP', map_neg, div_neg, neg_div]
    dsimp only [E, T]
    rw [mul_div_mul_left _ _ hH]
  rw [hRatio] at hSquare
  have hNegP : (C (-a) * X + C (-b) : K[X]) ≠ 0 := by
    rw [hNegP']
    exact neg_ne_zero.mpr hP
  obtain ⟨μ, hμ, ha, hb⟩ := rational_square_ratio_of_affines_proportional (-a) (-b) c d hNegP hQ hSquare
  have ha' : a = -μ * c := by linear_combination -ha
  have hb' : b = -μ * d := by linear_combination -hb
  refine ⟨-μ, neg_ne_zero.mpr hμ, ?_⟩
  rw [hE, hT, neg_neg, ha', hb']
  push_cast
  ring


/-- Rescaling a derivation by one of its constants rescales each
iterate by the corresponding power. -/
theorem derivation_iterate_constant_smul {k F : Type*}
    [CommRing k] [Field F] [Algebra k F]
    (D : Derivation k F F) (c : F) (hc : D c = 0) (n : ℕ) (x : F) :
    (((c • D : Derivation k F F) : F → F)^[n]) x = c ^ n * ((D : F → F)^[n]) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    change c * D (c ^ n * ((D : F → F)^[n]) x) =
      c ^ (n + 1) * D (((D : F → F)^[n]) x)
    rw [D.leibniz, D.leibniz_pow, hc]
    simp only [smul_eq_mul, smul_zero, mul_zero, add_zero, pow_succ]
    ring

/-- Normalize time by the nonconstant affine large component of the
triangle. The affine residues, third-derivative condition, and field of
constants are preserved by this normalization. -/
theorem finite_true_triangle_normalized_residue_dynamics {k F ι : Type*}
    [CommRing k] [Field F] [Algebra k F]
    (D : Derivation k F F) (h : F) (hVar : D h ≠ 0) (hAff : D (D h) = 0)
    (p : ι → F) (hAffine : ∀ i, D (D (p i)) = 0)
    (C : F) (hThird : D (D (D C)) = 0) :
    let d : Derivation k F F := (D h)⁻¹ • D
    d h = 1 ∧ (∀ i, d (d (p i)) = 0) ∧ d (d (d C)) = 0 ∧
      derivationConstantSubfield d = derivationConstantSubfield D := by
  intro d
  let a := (D h)⁻¹
  have ha₀ : a ≠ 0 := inv_ne_zero hVar
  have ha : D a = 0 := by
    have he := congrArg D (inv_mul_cancel₀ hVar)
    change D (a * D h) = D 1 at he
    rw [D.leibniz, D.map_one_eq_zero, hAff, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left hVar
  refine ⟨inv_mul_cancel₀ hVar, ?_, ?_, ?_⟩
  · intro i
    have he := derivation_iterate_constant_smul D a ha 2 (p i)
    change d (d (p i)) = a ^ 2 * D (D (p i)) at he
    simpa only [hAffine i, mul_zero] using he
  · have he := derivation_iterate_constant_smul D a ha 3 C
    change d (d (d C)) = a ^ 3 * D (D (D C)) at he
    simpa only [hThird, mul_zero] using he
  · ext x
    change a * D x = 0 ↔ D x = 0
    exact ⟨fun he => (mul_eq_zero.mp he).resolve_left ha₀, fun he => by rw [he, mul_zero]⟩

end SaariVerification
