import SaariVerification.FiniteTrueTriangleCritical
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic
import SaariVerification.AdjacentTangentialLowerOrder
import SaariVerification.DifferentialPolynomials
import SaariVerification.DifferentialRationalParameter
import SaariVerification.FiniteTrueTriangleCriticalSquare

namespace SaariVerification

open Polynomial

/-- A polynomial with a simple root at zero is not a square in the
rational function field. In particular the affine factor must also
vanish at zero if its product with the parameter is a square. -/
theorem rational_square_parameter_mul_affine_constant_zero {K : Type*} [Field K]
    (a b c : K) (hc : c ≠ 0)
    (h : IsSquare (algebraMap K[X] (RatFunc K) (X * (C c * (C a * X + C b))))) :
    b = 0 := by
  by_contra hb
  let L : K[X] := C c * (C a * X + C b)
  let j : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  have hj : Function.Injective j := IsFractionRing.injective K[X] (RatFunc K)
  have hRootL : ¬IsRoot L (0 : K) := by
    intro he
    change eval 0 L = 0 at he
    have hEval : eval 0 L = c * b := by simp [L]
    exact mul_ne_zero hc hb (hEval.symm.trans he)
  have hL : L ≠ 0 := by
    intro he
    apply hRootL
    simp only [he, IsRoot, eval_zero]
  have hXL : X * L ≠ 0 := mul_ne_zero X_ne_zero hL
  obtain ⟨r, hr⟩ := h
  obtain ⟨p, q, hq, hr'⟩ := IsFractionRing.div_surjective (A := K[X]) r
  have hq₀ : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hqJ : j q ≠ 0 := (map_ne_zero_iff j hj).mpr hq₀
  have hr₀ : j (X * L) = r * r := hr
  have hrPQ : j p / j q = r := hr'
  have hEq : (X * L) * q ^ 2 = p ^ 2 := by
    apply hj
    rw [map_mul j (X * L), map_pow, map_pow, hr₀, ← pow_two, ← hrPQ, div_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hqJ)
  have hLeft : (X * L) * q ^ 2 ≠ 0 := mul_ne_zero hXL (pow_ne_zero _ hq₀)
  have hp : p ≠ 0 := by
    intro he
    exact hLeft (by rw [hEq, he, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  have hMultX : rootMultiplicity (0 : K) (X : K[X]) = 1 := by
    simpa using rootMultiplicity_X_sub_C_self (x := (0 : K))
  have hMultSq (p : K[X]) (hp : p ≠ 0) :
      rootMultiplicity (0 : K) (p ^ 2) = rootMultiplicity 0 p + rootMultiplicity 0 p := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero hp hp)]
  have he := congrArg (rootMultiplicity (0 : K)) hEq
  rw [rootMultiplicity_mul hLeft, rootMultiplicity_mul hXL, hMultX,
    rootMultiplicity_eq_zero hRootL, hMultSq q hq₀, hMultSq p hp] at he
  omega

private theorem derivative_three_affine_times_square_root {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (β L E : F) (hE : β ^ 2 = E)
    (hL : D (D L) = 0) (hE₃ : D (D (D E)) = 0) :
    8 * D (D (D (β * L))) * β ^ 5 =
      3 * L * (D E) ^ 3 - 6 * L * D E * D (D E) * E +
      12 * D L * D (D E) * E ^ 2 - 6 * D L * (D E) ^ 2 * E := by
  have hTwo : D (2 : F) = 0 := D.map_natCast 2
  have h₁ : D E = 2 * β * D β := by
    rw [← hE, pow_two, D.leibniz]
    simp only [smul_eq_mul]
    ring
  have h₂ : D (D E) = 2 * (D β) ^ 2 + 2 * β * D (D β) := by
    rw [h₁, D.leibniz, D.leibniz, hTwo]
    simp only [smul_eq_mul]
    ring
  have h₃ : 2 * β * D (D (D β)) = -6 * D β * D (D β) := by
    have he := congrArg D h₂
    simp only [hE₃, map_add, D.leibniz, D.leibniz_pow, hTwo, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
    linear_combination -he
  rw [derivation_three_apply_mul, hL, map_zero, mul_zero, mul_zero, add_zero, add_zero,
    h₂, h₁, ← hE]
  linear_combination (4 * L * β ^ 4) * h₃

set_option maxHeartbeats 3000000 in
/-- When the smaller signed coefficient is proportional to the varying
affine component, the critical force identity is impossible. -/
private theorem finite_true_triangle_critical_affine_square_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (x β γ : F) (hx : D x = 1) (hβ : β ≠ 0)
    (a b g : derivationConstantSubfield D) (hg : g ≠ 0)
    (hγ : γ = (g : F) * x) (hE : β ^ 2 = x * ((a : F) * x + (b : F))) :
    D (D (D (2 * β ^ 3 / γ))) * β ^ 5 ≠
      4 * D (-γ ^ 2) * β ^ 2 - 3 * (-γ ^ 2) * D (β ^ 2) := by
  intro hCritical
  let K := derivationConstantSubfield D
  have hgc : D (g : F) = 0 := g.property
  have hac : D (a : F) = 0 := a.property
  have hbc : D (b : F) = 0 := b.property
  have hTwo : D (2 : F) = 0 := D.map_natCast 2
  have hg₀ : (g : F) ≠ 0 := fun he => hg (Subtype.ext he)
  have hx₀ : x ≠ 0 := by
    intro he
    rw [he, map_zero] at hx
    exact zero_ne_one hx
  let L := (a : F) * x + (b : F)
  let E := x * L
  let E₁ := 2 * (a : F) * x + (b : F)
  let E₂ := 2 * (a : F)
  let T := -(g : F) ^ 2 * x ^ 2
  let T₁ := -2 * (g : F) ^ 2 * x
  have hL₁ : D L = (a : F) := by
    simp only [L, map_add, D.leibniz, smul_eq_mul, hx, hac, hbc, mul_zero, mul_one, zero_add, add_zero]
  have hL₂ : D (D L) = 0 := by rw [hL₁, hac]
  have hE₁ : D E = E₁ := by
    change D (x * L) = E₁
    rw [D.leibniz, hx, hL₁]
    simp only [smul_eq_mul, one_mul]
    dsimp only [L, E₁]
    ring
  have hE₂ : D (D E) = E₂ := by
    rw [hE₁]
    simp only [E₁, E₂, map_add, D.leibniz, smul_eq_mul, hx, hac, hbc, hTwo,
      mul_zero, mul_one, zero_add, add_zero]
  have hE₃ : D (D (D E)) = 0 := by
    rw [hE₂]
    simp only [E₂, D.leibniz, smul_eq_mul, hTwo, hac, mul_zero, add_zero]
  have hT₀ : -γ ^ 2 = T := by rw [hγ, mul_pow]; dsimp only [T]; ring
  have hT₁ : D T = T₁ := by
    simp only [T, T₁, D.leibniz, D.leibniz_pow, smul_eq_mul, map_neg, hx, hgc,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, mul_zero,
      neg_zero, add_zero, zero_add]
    ring
  let c := 2 / (g : F)
  have hc : D c = 0 := by
    simp only [c, D.leibniz_div, hTwo, hgc, smul_eq_mul, mul_zero, sub_zero]
  have hC : 2 * β ^ 3 / γ = c * (β * L) := by
    rw [hγ]
    dsimp only [c]
    field_simp [hg₀, hx₀]
    rw [show β ^ 3 = β * β ^ 2 by ring, hE]
    dsimp only [L]
    ring
  have hCD (v : F) : D (c * v) = c * D v := by
    simp only [D.leibniz, smul_eq_mul, hc, mul_zero, add_zero]
  have hThird := derivative_three_affine_times_square_root D β L E hE hL₂ hE₃
  rw [hL₁, hE₂, hE₁] at hThird
  have hCrit := hCritical
  rw [hC, hCD, hCD, hCD, hT₀, show β ^ 2 = E from hE, hT₁, hE₁] at hCrit
  have hBalance : 3 * L * E₁ ^ 3 - 6 * L * E₁ * E₂ * E +
      12 * (a : F) * E₂ * E ^ 2 - 6 * (a : F) * E₁ ^ 2 * E =
      4 * (g : F) * (4 * T₁ * E - 3 * T * E₁) := by
    rw [← hThird, ← hCrit]
    dsimp only [c]
    field_simp [hg₀]
    ring
  let PL : K[X] := C a * X + C b
  let PE : K[X] := X * PL
  let P₁ : K[X] := 2 * C a * X + C b
  let P₂ : K[X] := 2 * C a
  let PT : K[X] := -(C g) ^ 2 * X ^ 2
  let PT₁ : K[X] := -2 * (C g) ^ 2 * X
  let P : K[X] := 3 * PL * P₁ ^ 3 - 6 * PL * P₁ * P₂ * PE +
      12 * C a * P₂ * PE ^ 2 - 6 * C a * P₁ ^ 2 * PE -
      4 * C g * (4 * PT₁ * PE - 3 * PT * P₁)
  let evaluate : K[X] →ₐ[K] F := aeval x
  have hEvalC (v : K) : evaluate (C v) = (v : F) := by
    change aeval x (C v) = _
    rw [aeval_C]
    rfl
  have hEvalA : evaluate (C a) = (a : F) := hEvalC a
  have hEvalB : evaluate (C b) = (b : F) := hEvalC b
  have hEvalG : evaluate (C g) = (g : F) := hEvalC g
  have hEvalX : evaluate X = x := aeval_X _
  have hPoly : evaluate P = 0 := by
    simp only [P, PL, PE, P₁, P₂, PT, PT₁, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      hEvalX]
    rw [hEvalA, hEvalB, hEvalG]
    exact sub_eq_zero.mpr hBalance
  have hP : P = 0 := aeval_injective_over_derivation_constants D x hx (hPoly.trans (map_zero _).symm)
  have hb₄ : 3 * b * b ^ 3 = 0 := by
    let ev0 : K[X] →+* K := evalRingHom 0
    have hEv0B : ev0 (C b) = b := eval_C
    have hEv0X : ev0 X = 0 := eval_X
    have he := congrArg ev0 hP
    simp only [P, PL, PE, P₁, P₂, PT, PT₁, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      map_zero, hEv0X, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul,
      zero_add, add_zero, sub_zero] at he
    rw [hEv0B] at he
    exact he
  have hB : b = 0 := by
    rcases mul_eq_zero.mp hb₄ with h | h
    · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    · exact Classical.byContradiction (fun hb' => (pow_ne_zero 3 hb') h)
  have hb₀ : (b : F) = 0 := by rw [hB]; rfl
  have ha₀ : (a : F) ≠ 0 := by
    intro he
    rw [he, hb₀, zero_mul, zero_add, mul_zero] at hE
    exact (pow_ne_zero _ hβ) hE
  have hEq : 8 * (g : F) ^ 3 * (a : F) * x ^ 3 = 0 := by
    dsimp only [L, E, E₁, E₂, T, T₁] at hBalance
    rw [hb₀, add_zero, add_zero] at hBalance
    linear_combination hBalance
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hg₀)) ha₀)
    (pow_ne_zero 3 hx₀)) hEq

/-- The critical true-triangle force identity contradicts the affine
leading dynamics when the large circular component varies. -/
theorem finite_true_triangle_critical_identity_false {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (h b p q β γ : F)
    (hVar : D h ≠ 0) (hβ : β ≠ 0)
    (hAff : D (D h) = 0) (bAff : D (D b) = 0) (pAff : D (D p) = 0) (qAff : D (D q) = 0)
    (hBP : b * p = β ^ 2) (hHQ : h * q = β ^ 2) (hγ : γ ^ 2 = -(h * b)) :
    D (D (D (2 * β ^ 3 / γ))) * β ^ 5 ≠
      4 * D (h * b) * β ^ 2 - 3 * (h * b) * D (β ^ 2) := by
  intro hCritical
  have hh : h ≠ 0 := fun he => hVar (by rw [he, map_zero])
  have hb : b ≠ 0 := fun he => pow_ne_zero 2 hβ (by rw [← hBP, he, zero_mul])
  have hγ₀ : γ ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hγ
    exact (neg_ne_zero.mpr (mul_ne_zero hh hb)) hγ.symm
  let k₀ := derivationConstantSubfield D
  let x := h / D h
  have hx : D x = 1 := by
    dsimp only [x]
    rw [D.leibniz_div_const _ _ hAff, smul_eq_mul, inv_mul_cancel₀ hVar]
  have hx₀ : x ≠ 0 := div_ne_zero hh hVar
  let aH : k₀ := ⟨D h, hAff⟩
  have hH : h = (aH : F) * x := by
    change h = D h * (h / D h)
    field_simp [hVar]
  let slope (u : F) (hu : D (D u) = 0) : k₀ := ⟨D u, hu⟩
  let offset (u : F) (hu : D (D u) = 0) : k₀ := ⟨u - D u * x, by
    change D (u - D u * x) = 0
    rw [map_sub, D.leibniz, smul_eq_mul, smul_eq_mul, hu, hx, mul_zero, add_zero, mul_one, sub_self]⟩
  have hAffine (u : F) (hu : D (D u) = 0) :
      u = (slope u hu : F) * x + (offset u hu : F) := by
    change u = D u * x + (u - D u * x)
    ring
  let aB := slope b bAff
  let bB := offset b bAff
  let aQ := slope q qAff
  let bQ := offset q qAff
  obtain ⟨f, hf, hfStable⟩ := exists_rational_parameter_derivation_closed D x hx
  let j : k₀[X] →+* RatFunc k₀ := algebraMap k₀[X] (RatFunc k₀)
  have hEvalX : f (j X) = x := by
    change f (algebraMap k₀[X] (RatFunc k₀) X) = x
    rw [hf, aeval_X]
  have hEvalC (r : k₀) : f (j (C r)) = (r : F) := by
    change f (algebraMap k₀[X] (RatFunc k₀) (C r)) = (r : F)
    rw [hf, aeval_C]
    rfl
  let affine (a c : k₀) : RatFunc k₀ := j (C a * X + C c)
  have hEvalAffine (a c : k₀) : f (affine a c) = (a : F) * x + (c : F) := by
    simp only [affine, map_add, map_mul, hEvalX, hEvalC]
  let T := j X * j (C aH) * affine aB bB
  let E := j X * j (C aH) * affine aQ bQ
  have hfT : f T = h * b := by
    simp only [T, map_mul, hEvalX, hEvalC, hEvalAffine, ← hAffine b bAff]
    rw [hH]
    ring
  have hfE : f E = β ^ 2 := by
    rw [← hHQ]
    simp only [E, map_mul, hEvalX, hEvalC, hEvalAffine, ← hAffine q qAff]
    rw [hH]
    ring
  have hT₀ : T ≠ 0 := by
    intro he
    exact (mul_ne_zero hh hb) (by rw [← hfT, he, map_zero])
  have hE₀ : E ≠ 0 := by
    intro he
    exact (pow_ne_zero 2 hβ) (by rw [← hfE, he, map_zero])
  have hρT : γ ^ 2 = f (-T) := by rw [map_neg, hfT, hγ]
  have hSq := finite_true_triangle_critical_requires_square D f.toRingHom hfStable E T hE₀ hT₀
    β γ h b p hfE.symm hρT hfT.symm (hBP.trans hfE.symm) hVar hAff bAff pAff
    (by simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hfT, hfE] using hCritical)
  have hNegT : j (X * (C (-aH) * (C aB * X + C bB))) = -T := by
    dsimp only [T, affine]
    simp only [map_mul, map_neg]
    ring
  have haH : aH ≠ 0 := fun he => hVar (by exact congrArg Subtype.val he)
  have hOffset : bB = 0 := rational_square_parameter_mul_affine_constant_zero aB bB (-aH)
    (neg_ne_zero.mpr haH) (hNegT.symm ▸ hSq)
  have hB : b = (aB : F) * x := by
    have he : b = (aB : F) * x + (bB : F) := hAffine b bAff
    rw [hOffset] at he
    exact he.trans (add_zero _)
  have hRatio : (γ / x) ^ 2 = -((aH : F) * (aB : F)) := by
    rw [div_pow, hγ, hH, hB]
    field_simp [hx₀]
    ring
  have hRatio₀ : γ / x ≠ 0 := div_ne_zero hγ₀ hx₀
  have hRatioD : D (γ / x) = 0 := by
    have hA : D (aH : F) = 0 := aH.property
    have hB' : D (aB : F) = 0 := aB.property
    have he := congrArg D hRatio
    simp only [pow_two, D.leibniz, map_neg, smul_eq_mul, hA, hB', mul_zero, add_zero, neg_zero] at he
    have he' : (2 * (γ / x)) * D (γ / x) = 0 := by linear_combination he
    exact (mul_eq_zero.mp he').resolve_left (mul_ne_zero (by norm_num) hRatio₀)
  let g : k₀ := ⟨γ / x, hRatioD⟩
  have hg : g ≠ 0 := fun he => hRatio₀ (by exact congrArg Subtype.val he)
  have hG : γ = (g : F) * x := by
    change γ = γ / x * x
    rw [div_mul_cancel₀ _ hx₀]
  have hE' : β ^ 2 = x * ((↑(aH * aQ) : F) * x + ↑(aH * bQ)) := by
    rw [← hHQ, hH, show q = (aQ : F) * x + (bQ : F) from hAffine q qAff]
    push_cast
    ring
  have hT' : -γ ^ 2 = h * b := by rw [hγ, neg_neg]
  exact finite_true_triangle_critical_affine_square_false D x β γ hx hβ
    (aH * aQ) (aH * bQ) g hg hG hE' (by simpa only [hT'] using hCritical)

set_option maxHeartbeats 5000000 in
/-- The relative Newton equations force an order strictly above the
signed-length gap. The third derivative of the potential coefficient
therefore vanishes on the divisor. -/
theorem finite_true_triangle_newtonian_strict_gap {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0)
    (m s t : ℕ) (ht : 0 < t) (hst : t < s)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (u v r H B : Aˣ) (P Q exteriorP exteriorH exteriorB exteriorQ : A)
    (hProductP : P * (B : A) = (u : A) ^ 2)
    (hProductQ : Q * (H : A) = (v : A) ^ 2)
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A))
    (hSquare : ((H : A) - z ^ (2 * (s - t)) * P) *
      (z ^ (2 * s) * Q - z ^ (2 * t) * (B : A)) = (z ^ t * (r : A)) ^ 2)
    (hPotential : (f (z ^ s * (u : A)))⁻¹ + (f (z ^ s * (v : A)))⁻¹ +
      (f (z ^ t * (r : A)))⁻¹ ∈ f.toRingHom.range)
    (hVar : d (IsLocalRing.residue A (H : A)) ≠ 0) :
    let a := 2 * (s - t)
    let r₁ := f z ^ s * f (u : A)
    let r₂ := f z ^ s * f (v : A)
    let r₃ := f z ^ t * f (r : A)
    let px := f z ^ a * f P
    let qx := f (H : A)
    let py := f z ^ (2 * t) * f (B : A)
    let qy := f z ^ (2 * s) * f Q
    let ρ := IsLocalRing.residue A
    let c := 2 * ρ (u : A) ^ 3 / ρ (r : A)
    Dtime (Dtime px) = triangleRelativeNewtonForce px qx r₁ r₂ r₃ (f exteriorP) →
    Dtime (Dtime qx) = triangleRelativeNewtonForce qx px r₂ r₁ r₃ (f exteriorH) →
    Dtime (Dtime py) = triangleRelativeNewtonForce py qy r₁ r₂ r₃ (f exteriorB) →
    Dtime (Dtime qy) = triangleRelativeNewtonForce qy py r₂ r₁ r₃ (f exteriorQ) →
    3 * s + 3 * (s - t) < 2 * m ∧ d (d (d c)) = 0 := by
  intro a r₁ r₂ r₃ px qx py qy ρ c hForceP hForceH hForceB hForceQ
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  obtain ⟨hAff, hBff, hPff, hQff, hResidue⟩ :=
    finite_true_triangle_newtonian_higher_order_residue f hf Dtime D d hd hz hDz m s t hst hD
      u v r H B P Q exteriorP exteriorH exteriorB exteriorQ hProductP hProductQ hOpp ht
      hPotential hVar hForceP hForceH hForceB hForceQ
  let n := 3 * s + 3 * (s - t)
  let β := ρ (u : A)
  let γ := ρ (r : A)
  let h := ρ (H : A)
  let b := ρ (B : A)
  let p := ρ P
  let q := ρ Q
  change d (d (d c)) * β ^ 5 =
      ρ (z ^ (2 * m - n)) * (4 * d (b * h) * β ^ 2 - 3 * (b * h) * d (β ^ 2)) at hResidue
  have hβ : β ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  have hBP : b * p = β ^ 2 := by
    rw [mul_comm b p]
    simpa only [map_mul, map_pow] using congrArg ρ hProductP
  have hHQ : h * q = β ^ 2 := by
    have he := congrArg ρ hProductQ
    have hOpp' : ρ (v : A) = -β := hOpp
    rw [mul_comm h q]
    simpa only [map_mul, map_pow, hOpp', neg_sq] using he
  have hγ : γ ^ 2 = -(h * b) := by
    rw [mul_comm h b]
    exact finite_true_triangle_smaller_residue_square hz s t hst H B r P Q hSquare
  rw [mul_comm b h] at hResidue
  have hStrict : n < 2 * m := by
    apply lt_of_not_ge
    intro he
    have hZero : 2 * m - n = 0 := Nat.sub_eq_zero_of_le he
    have hImpossible := finite_true_triangle_critical_identity_false d h b p q β γ hVar hβ
      hAff hBff hPff hQff hBP hHQ hγ
    apply hImpossible
    simpa only [hZero, pow_zero, map_one, one_mul] using hResidue
  refine ⟨hStrict, ?_⟩
  have hzρ : ρ z = 0 := by
    exact Classical.byContradiction fun he => hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp he)
  rw [map_pow, hzρ, zero_pow (by omega : 2 * m - n ≠ 0), zero_mul] at hResidue
  exact (mul_eq_zero.mp hResidue).resolve_right (pow_ne_zero _ hβ)

end SaariVerification
