import SaariVerification.AdjacentTangentialHigherOrder
import SaariVerification.DerivationModuloPowers
import SaariVerification.DifferentialPolynomials
import SaariVerification.FiniteBinaryBoundary
import SaariVerification.HorizontalAffineResidue
import SaariVerification.SignedReciprocalPole
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
The divided small-component equations imply eventual vanishing of
the derivatives of the exterior contribution in the residue field.
-/
namespace SaariVerification

open Function Polynomial
open scoped BigOperators

/-- The four regular signed lengths and the inertia polynomial for
    two adjacent zeros of opposite circular types. -/
theorem adjacent_exterior_geometry {F : Type*} [Field F] (u v : Fin 4 → F)
    (r : Fin 6 → F) (I : F) (hX : u 2 = u 0) (hY : v 1 = v 0)
    (hSq : ∀ e, r e ^ 2 =
      (u (fourPairs e).1 - u (fourPairs e).2) * (v (fourPairs e).1 - v (fourPairs e).2))
    (hSum : (∑ e, r e ^ 2) = 4 * I) :
    let h := u 1 - u 0
    let l := v 2 - v 0
    let x := u 3 - u 0
    let y := v 3 - v 0
    (3 * x * y - h * y - l * x - h * l = 4 * I) ∧
    ∀ e : Fin 4, r ((![3, 2, 4, 5] : Fin 4 → Fin 6) e) ^ 2 =
      (![ -(h * l), x * y, (x - h) * y, x * (y - l)] : Fin 4 → F) e := by
  let h := u 1 - u 0
  let l := v 2 - v 0
  let x := u 3 - u 0
  let y := v 3 - v 0
  have h₀ : r 0 ^ 2 = 0 := by
    rw [hSq]
    change (u 0 - u 1) * (v 0 - v 1) = 0
    simp only [hY, sub_self, mul_zero]
  have h₁ : r 1 ^ 2 = 0 := by
    rw [hSq]
    change (u 0 - u 2) * (v 0 - v 2) = 0
    simp only [hX, sub_self, zero_mul]
  have h₂ : r 2 ^ 2 = x * y := by
    rw [hSq]
    change (u 0 - u 3) * (v 0 - v 3) = x * y
    dsimp only [x, y]
    ring
  have h₃ : r 3 ^ 2 = -(h * l) := by
    rw [hSq]
    change (u 1 - u 2) * (v 1 - v 2) = -(h * l)
    rw [hX, hY]
    dsimp only [h, l]
    ring
  have h₄ : r 4 ^ 2 = (x - h) * y := by
    rw [hSq]
    change (u 1 - u 3) * (v 1 - v 3) = (x - h) * y
    rw [hY]
    dsimp only [x, h, y]
    ring
  have h₅ : r 5 ^ 2 = x * (y - l) := by
    rw [hSq]
    change (u 2 - u 3) * (v 2 - v 3) = x * (y - l)
    rw [hX]
    dsimp only [x, y, l]
    ring
  refine ⟨?_, ?_⟩
  · have hTotal : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 + r 5 ^ 2 = 4 * I := by
      simpa [Fin.sum_univ_succ, add_assoc] using hSum
    rw [h₀, h₁, h₂, h₃, h₄, h₅] at hTotal
    change 3 * x * y - h * y - l * x - h * l = 4 * I
    linear_combination hTotal
  · intro e
    fin_cases e
    · exact h₃
    · exact h₂
    · exact h₄
    · exact h₅

/-- When the limiting triple is fixed, variation of a signed length
    forces the exterior body to vary in at least one circular column. -/
theorem adjacent_exterior_moves_of_length_variation {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (u v : Fin 4 → F) (r : Fin 6 → F)
    (hu : u 2 = u 0) (hv : v 1 = v 0)
    (hH : D (u 1 - u 0) = 0) (hL : D (v 2 - v 0) = 0)
    (hSq : ∀ e, r e ^ 2 =
      (u (fourPairs e).1 - u (fourPairs e).2) * (v (fourPairs e).1 - v (fourPairs e).2))
    (hVar : ∃ e, D (r e) ≠ 0) : D (u 3 - u 0) ≠ 0 ∨ D (v 3 - v 0) ≠ 0 := by
  by_contra! h
  obtain ⟨hu₃, hv₃⟩ := h
  have hu' (i : Fin 4) : D (u i - u 0) = 0 := by
    fin_cases i
    · simp
    · exact hH
    · change D (u 2 - u 0) = 0
      rw [hu, sub_self, map_zero]
    · exact hu₃
  have hv' (i : Fin 4) : D (v i - v 0) = 0 := by
    fin_cases i
    · simp
    · change D (v 1 - v 0) = 0
      rw [hv, sub_self, map_zero]
    · exact hL
    · exact hv₃
  have hDiff (w : Fin 4 → F) (hw : ∀ i, D (w i - w 0) = 0) (i j : Fin 4) :
      D (w i - w j) = 0 := by
    rw [show w i - w j = (w i - w 0) - (w j - w 0) by ring, map_sub, hw, hw, sub_self]
  obtain ⟨e, he⟩ := hVar
  have hSquareZero : D (r e ^ 2) = 0 := by
    rw [hSq, D.leibniz, hDiff u hu', hDiff v hv', smul_zero, smul_zero, add_zero]
  rw [D.leibniz_pow] at hSquareZero
  norm_num [smul_eq_mul, nsmul_eq_mul] at hSquareZero
  rcases hSquareZero with hZero | hZero
  · exact he (by rw [hZero, map_zero])
  · exact he hZero

/-- When the leading units have constant residue, the small-component
    equations make the divided product difference eventually
    differentiably zero after reduction. -/
theorem adjacent_exterior_iterate_eq_zero {k A : Type*} [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz₀ : z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A) (hz : D z = 0)
    (j n : ℕ) (hj : j ≠ 0) (h l a b e₁ e₂ w : A) (u v : Aˣ)
    (hLarge : z ^ (n + 1) ∣ D (D h)) (lLarge : z ^ (n + 1) ∣ D (D l))
    (ha : D (D a) = z ^ j * (-(l * (↑v⁻¹ : A) ^ 3)) + z ^ (n + 1) * e₁)
    (hb : D (D b) = z ^ j * (-(h * (↑u⁻¹ : A) ^ 3)) + z ^ (n + 1) * e₂)
    (hSquare : (u : A) ^ 2 = h * a) (lSquare : (v : A) ^ 2 = l * b)
    (hDu : z ∣ D (u : A)) (hDv : z ∣ D (v : A))
    (hPotential : h * a - l * b = z ^ n * w) :
    ∃ N, ((d : IsLocalRing.ResidueField A → IsLocalRing.ResidueField A)^[N])
      (IsLocalRing.residue A w) = 0 := by
  let I (m : ℕ) := Ideal.span {z ^ m}
  have hStable (m : ℕ) {a : A} (ha : a ∈ I m) : D a ∈ I m :=
    derivation_preserves_horizontal_power D hz m ha
  have hLargeNil (x : A) (hx : z ^ (n + 1) ∣ D (D x)) :
      DerivationNilpotentMod D (I (n + 1)) x := by
    refine ⟨2, ?_⟩
    simpa only [Function.iterate_succ_apply', Function.iterate_one] using
      (Ideal.mem_span_singleton.mpr hx : D (D x) ∈ I (n + 1))
  have hh := hLargeNil h hLarge
  have hl := hLargeNil l lLarge
  have hNil (m : ℕ) (hm : m ≤ n + 1) :
      DerivationNilpotentMod D (I m) a ∧ DerivationNilpotentMod D (I m) b := by
    induction m with
    | zero =>
      constructor <;> exact ⟨0, by simp [I, Ideal.mem_span_singleton]⟩
    | succ m ih =>
      obtain ⟨ha', hb'⟩ := ih (by omega)
      have hh' := derivation_nilpotent_mod_power_of_le D z (show m ≤ n + 1 by omega) hh
      have hl' := derivation_nilpotent_mod_power_of_le D z (show m ≤ n + 1 by omega) hl
      have hInv (u : Aˣ) (hNil : DerivationNilpotentMod D (I m) ((u : A) ^ 2))
          (hDu : z ∣ D (u : A)) : DerivationNilpotentMod D (I m) ((↑u⁻¹ : A) ^ 3) :=
        derivation_nilpotent_mod_pow D _ (hStable m)
          (derivation_nilpotent_mod_pow_unit_inv D hz₀ hz m u
            (derivation_nilpotent_mod_pow_of_unit_sq D hz₀ hz m u hNil hDu) hDu) 3
      have hu : DerivationNilpotentMod D (I m) ((↑u⁻¹ : A) ^ 3) := by
        apply hInv u _ hDu
        rw [hSquare]
        exact derivation_nilpotent_mod_mul D _ (hStable m) hh' ha'
      have hv : DerivationNilpotentMod D (I m) ((↑v⁻¹ : A) ^ 3) := by
        apply hInv v _ hDv
        rw [lSquare]
        exact derivation_nilpotent_mod_mul D _ (hStable m) hl' hb'
      have hStep (x q e : A) (hTerm : DerivationNilpotentMod D (I m) q)
          (hEq : D (D x) = z ^ j * q + z ^ (n + 1) * e) :
          DerivationNilpotentMod D (I (m + 1)) x := by
        apply derivation_nilpotent_mod_of_derivative D
        apply derivation_nilpotent_mod_of_derivative D
        rw [hEq]
        apply derivation_nilpotent_mod_add D _ (hStable (m + 1))
        · exact derivation_nilpotent_mod_power_of_le D z (show m + 1 ≤ j + m by omega)
            (derivation_nilpotent_mod_horizontal_scale D hz j m hTerm)
        · refine ⟨0, Ideal.mem_span_singleton.mpr ?_⟩
          exact (pow_dvd_pow z hm).trans (dvd_mul_right _ _)
      exact ⟨hStep a _ e₁ (derivation_nilpotent_mod_neg D _
          (derivation_nilpotent_mod_mul D _ (hStable m) hl' hv)) ha,
        hStep b _ e₂ (derivation_nilpotent_mod_neg D _
          (derivation_nilpotent_mod_mul D _ (hStable m) hh' hu)) hb⟩
  obtain ⟨haN, hbN⟩ := hNil (n + 1) le_rfl
  have hProd : DerivationNilpotentMod D (I (n + 1)) (z ^ n * w) := by
    rw [← hPotential, sub_eq_add_neg]
    exact derivation_nilpotent_mod_add D _ (hStable (n + 1))
      (derivation_nilpotent_mod_mul D _ (hStable (n + 1)) hh haN)
      (derivation_nilpotent_mod_neg D _ (derivation_nilpotent_mod_mul D _ (hStable (n + 1)) hl hbN))
  obtain ⟨N, hN⟩ := derivation_nilpotent_mod_unscale_horizontal D hz₀ hz n 1 hProd
  let ρ := IsLocalRing.residue A
  have hComm (i : ℕ) (a : A) :
      ((d : IsLocalRing.ResidueField A → IsLocalRing.ResidueField A)^[i]) (ρ a) =
        ρ (((D : A → A)^[i]) a) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hd]
  refine ⟨N, ?_⟩
  change ((d : IsLocalRing.ResidueField A → IsLocalRing.ResidueField A)^[N]) (ρ w) = 0
  rw [hComm]
  apply (IsLocalRing.residue_eq_zero_iff _).mpr
  exact (Ideal.span_singleton_le_iff_mem (IsLocalRing.maximalIdeal A)).mpr hzM
    (by simpa only [pow_one] using hN)

/-- Along the null separation from a fixed triple, the exterior sum
    has a pole at the position of the off-center body. Consequently
    none of its iterated derivatives vanishes. -/
theorem adjacent_exterior_reciprocal_iterate_ne_zero {k F : Type*} [Field k] [Field F]
    [Algebra k F] [CharZero F] (D : Derivation k F F) (h l x : F)
    (hh : h ≠ 0) (hl : l ≠ 0) (hDh : D h = 0) (hDl : D l = 0)
    (hDx : D x ≠ 0) (hDxx : D (D x) = 0)
    (r : Fin 4 → F) (hr : ∀ e, r e ≠ 0)
    (hSquare : ∀ e, r e ^ 2 =
      (![ -(h * l), x * (l / 3), (x - h) * (l / 3), x * (l / 3 - l)] : Fin 4 → F) e)
    (N : ℕ) : ((D : F → F)^[N]) (∑ e, (r e)⁻¹) ≠ 0 := by
  intro hNil
  let K := derivationConstantSubfield D
  let H : K := ⟨h, hDh⟩
  let L : K := ⟨l, hDl⟩
  let c : K := ⟨D x, hDxx⟩
  let t := x / D x
  have hH : H ≠ 0 := fun h => hh (congrArg Subtype.val h)
  have hL : L ≠ 0 := fun h => hl (congrArg Subtype.val h)
  have hc : c ≠ 0 := fun h => hDx (congrArg Subtype.val h)
  have hDt : D t = 1 := by
    rw [show t = x / D x by rfl, D.leibniz_div_const _ _ hDxx, smul_eq_mul,
      inv_mul_cancel₀ hDx]
  let xP : K[X] := C c * X
  let p : Fin 4 → K[X] :=
    ![C (-(H * L)), xP * C (L / 3), (xP - C H) * C (L / 3), xP * C (L / 3 - L)]
  have hxP : aeval t xP = x := by
    simp only [xP, map_mul, aeval_C, aeval_X]
    change D x * (x / D x) = x
    rw [mul_comm, div_mul_cancel₀ _ hDx]
  have hH' : algebraMap K F H = h := rfl
  have hL' : algebraMap K F L = l := rfl
  have hThree : algebraMap K F (3 : K) = (3 : F) := map_ofNat _ _
  have hEq (e : Fin 4) : r e ^ 2 = aeval t (p e) := by
    rw [hSquare]
    fin_cases e <;>
      simp [p, hxP, hH', hL', map_div₀, hThree]
  let a : K := H / c
  have hxEval : xP.eval a = H := by
    simp only [xP, eval_mul, eval_C, eval_X, a]
    rw [mul_comm, div_mul_cancel₀ _ hc]
  have hz : (p 2).eval a = 0 := by simp [p, hxEval]
  have hL₃ : L / 3 ≠ 0 := div_ne_zero hL (by norm_num)
  have hLm : L / 3 - L ≠ 0 := by
    have h : L / 3 - L = -(2 : K) * L / 3 := by ring
    rw [h]
    exact div_ne_zero (mul_ne_zero (by norm_num) hL) (by norm_num)
  have hOther (e : Fin 4) (he : e ≠ 2) : (p e).eval a ≠ 0 := by
    fin_cases e
    · simpa [p, hxEval] using (neg_ne_zero.mpr (mul_ne_zero hH hL))
    · simpa [p, hxEval] using (mul_ne_zero hH hL₃)
    · exact (he rfl).elim
    · simpa [p, hxEval] using (mul_ne_zero hH hLm)
  obtain ⟨P, hP⟩ := exists_polynomial_of_iterate_derivation_eq_zero D t hDt N hNil
  exact signed_reciprocal_sum_not_polynomial t
    (aeval_injective_over_derivation_constants D t hDt) r hr p hEq a 2 hz hOther P hP.symm

/-- The exterior sum varies under every derivative order when the
    fixed triple and an affine exterior body satisfy the inertia
    equation and the exterior body varies. -/
theorem adjacent_fixed_triple_exterior_iterate_ne_zero {k F : Type*} [Field k] [Field F]
    [Algebra k F] [CharZero F] (D : Derivation k F F) (h l x y I : F)
    (hh : h ≠ 0) (hl : l ≠ 0) (hDh : D h = 0) (hDl : D l = 0) (hI : D I = 0)
    (hx : D (D x) = 0) (hy : D (D y) = 0) (hMove : D x ≠ 0 ∨ D y ≠ 0)
    (hInertia : 3 * x * y - h * y - l * x - h * l = 4 * I)
    (r : Fin 4 → F) (hr : ∀ e, r e ≠ 0)
    (hSquare : ∀ e, r e ^ 2 = (![ -(h * l), x * y, (x - h) * y, x * (y - l)] : Fin 4 → F) e)
    (N : ℕ) : ((D : F → F)^[N]) (∑ e, (r e)⁻¹) ≠ 0 := by
  obtain ⟨hCase, _⟩ := adjacent_fixed_triple_null_separation D h l x y I hDh hDl hI
    hx hy hMove hInertia
  rcases hCase with ⟨hy', hx'⟩ | ⟨hx', hy'⟩
  · exact adjacent_exterior_reciprocal_iterate_ne_zero D h l x hh hl hDh hDl hx' hx
      r hr (by simpa only [hy'] using hSquare) N
  · let σ := Equiv.swap (2 : Fin 4) 3
    let r' (e : Fin 4) := r (σ e)
    have hσ₀ : σ 0 = 0 := by decide
    have hσ₁ : σ 1 = 1 := by decide
    have hσ₂ : σ 2 = 3 := by decide
    have hσ₃ : σ 3 = 2 := by decide
    have hSquare' (e : Fin 4) : r' e ^ 2 =
        (![ -(l * h), y * (h / 3), (y - l) * (h / 3), y * (h / 3 - h)] : Fin 4 → F) e := by
      fin_cases e
      · simpa [r', hσ₀, mul_comm] using hSquare (0 : Fin 4)
      · simpa [r', hσ₁, hx', mul_comm] using hSquare (1 : Fin 4)
      · simpa [r', hσ₂, hx', mul_comm] using hSquare (3 : Fin 4)
      · simpa [r', hσ₃, hx', mul_comm] using hSquare (2 : Fin 4)
    have hSum : (∑ e, (r' e)⁻¹) = ∑ e, (r e)⁻¹ :=
      Equiv.sum_comp σ (fun e => (r e)⁻¹)
    have h := adjacent_exterior_reciprocal_iterate_ne_zero D l h y hl hh hDl hDh hy' hy
      r' (fun e => hr (σ e)) hSquare' N
    rwa [hSum] at h

private theorem iterate_const_mul_sub_ne_zero {k F : Type*} [Field k] [Field F]
    [Algebra k F] (D : Derivation k F F) (U c a w : F) (hU : D U = 0) (hc : D c = 0)
    (hc₀ : c ≠ 0) (ha : ∀ N, ((D : F → F)^[N]) a ≠ 0)
    (hw : w = c * (U - a)) (N : ℕ) : ((D : F → F)^[N]) w ≠ 0 := by
  intro hNil
  have hNext : ((D : F → F)^[N + 1]) w = 0 := by
    rw [Function.iterate_succ_apply', hNil, map_zero]
  have hConst : ((D : F → F)^[N + 1]) U = 0 := by
    rw [Function.iterate_succ_apply, hU, Function.iterate_fixed D.map_zero]
  have hFactor : ((D : F → F)^[N + 1]) w = c * ((D : F → F)^[N + 1]) (U - a) := by
    rw [hw]
    simpa only [pow_one] using iterate_derivation_mul_horizontal_pow D hc 1 (N + 1) (U - a)
  rw [hFactor, iterate_derivation_sub, hConst, zero_sub] at hNext
  exact ha (N + 1) (neg_eq_zero.mp ((mul_eq_zero.mp hNext).resolve_left hc₀))

/-- A nonzero constant multiple of the exterior contribution minus a
    constant still has no vanishing iterated derivative. -/
theorem adjacent_exterior_coefficient_iterate_ne_zero {k F : Type*} [Field k] [Field F]
    [Algebra k F] [CharZero F] (D : Derivation k F F) (h l x : F)
    (hh : h ≠ 0) (hl : l ≠ 0) (hDh : D h = 0) (hDl : D l = 0)
    (hDx : D x ≠ 0) (hDxx : D (D x) = 0)
    (r : Fin 4 → F) (hr : ∀ e, r e ≠ 0)
    (hSquare : ∀ e, r e ^ 2 =
      (![ -(h * l), x * (l / 3), (x - h) * (l / 3), x * (l / 3 - l)] : Fin 4 → F) e)
    (U c w : F) (hU : D U = 0) (hc : D c = 0) (hc₀ : c ≠ 0)
    (hw : w = c * (U - ∑ e, (r e)⁻¹)) (N : ℕ) :
    ((D : F → F)^[N]) w ≠ 0 :=
  iterate_const_mul_sub_ne_zero D U c _ w hU hc hc₀
    (adjacent_exterior_reciprocal_iterate_ne_zero D h l x hh hl hDh hDl hDx hDxx r hr hSquare) hw N

/-- The adjacent-edge balance with first divided acceleration order
    (0<j<n) contradicts the exterior reciprocal pole. -/
theorem adjacent_horizontal_lower_order_exclusion {k A : Type*} [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz₀ : z ≠ 0) (hz : D z = 0) (hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z})
    (j n : ℕ) (hj : j ≠ 0) (hjn : j < n) (h l a b e₁ e₂ c : A) (u v : Aˣ)
    (hLarge : z ^ (n + 1) ∣ D (D h)) (lLarge : z ^ (n + 1) ∣ D (D l))
    (ha : D (D a) = z ^ j * (-(l * (↑v⁻¹ : A) ^ 3)) + z ^ (n + 1) * e₁)
    (hb : D (D b) = z ^ j * (-(h * (↑u⁻¹ : A) ^ 3)) + z ^ (n + 1) * e₂)
    (hSquare : (u : A) ^ 2 = h * a) (lSquare : (v : A) ^ 2 = l * b)
    (hPotential : h * a - l * b = z ^ n * (c * (u : A) * (v : A) * ((u : A) - (v : A))))
    (x y I U : IsLocalRing.ResidueField A) (r : Fin 4 → IsLocalRing.ResidueField A)
    (hr : ∀ e, r e ≠ 0) (hI : d I = 0) (hU : d U = 0)
    (hx : d (d x) = 0) (hy : d (d y) = 0) (hMove : d x ≠ 0 ∨ d y ≠ 0) :
    let ρ := IsLocalRing.residue A
    ρ h ≠ 0 → ρ l ≠ 0 → ρ (v : A) = -ρ (u : A) →
    3 * x * y - ρ h * y - ρ l * x - ρ h * ρ l = 4 * I →
    (∀ e, r e ^ 2 =
      (![ -(ρ h * ρ l), x * y, (x - ρ h) * y, x * (y - ρ l)] :
        Fin 4 → IsLocalRing.ResidueField A) e) →
    ρ c = U - ∑ e, (r e)⁻¹ → False := by
  intro ρ hh hl hOpp hInertia hSquares hc
  let F := IsLocalRing.ResidueField A
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let β := ρ (u : A)
  let w := c * (u : A) * (v : A) * ((u : A) - (v : A))
  let p := -(l * (↑v⁻¹ : A) ^ 3) + z ^ (n + 1 - j) * e₁
  let q := -(h * (↑u⁻¹ : A) ^ 3) + z ^ (n + 1 - j) * e₂
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hSpan.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hβ₀ : β ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  have hPower : z ^ (n + 1) = z ^ j * z ^ (n + 1 - j) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have ha' : D (D a) = z ^ j * p := by
    dsimp only [p]
    rw [ha, hPower, mul_add, mul_assoc]
  have hb' : D (D b) = z ^ j * q := by
    dsimp only [q]
    rw [hb, hPower, mul_add, mul_assoc]
  have hp : ρ p = ρ l / β ^ 3 := by
    simp only [p, map_add, map_mul, map_neg, map_pow, map_units_inv, hOpp, hzρ,
      zero_pow (by omega : n + 1 - j ≠ 0), zero_mul, add_zero, inv_neg, neg_pow,
      show (-1 : F) ^ 3 = -1 by norm_num, neg_one_mul, mul_neg, neg_neg, div_eq_mul_inv, inv_pow, β]
  have hq : ρ q = -ρ h / β ^ 3 := by
    simp only [q, map_add, map_mul, map_neg, map_pow, map_units_inv, hzρ,
      zero_pow (by omega : n + 1 - j ≠ 0), zero_mul, add_zero, div_eq_mul_inv, inv_pow, neg_mul, β]
  have hLength : ρ h * ρ a = β ^ 2 := by
    simpa only [map_mul, map_pow, β] using (congrArg ρ hSquare).symm
  have hDvd : z ^ n ∣ h * a - l * b := ⟨w, hPotential⟩
  have hjDvd : z ^ (j + 1) ∣ z ^ (n + 1) := pow_dvd_pow z (by omega)
  obtain ⟨hDh, hDl, hDL⟩ := adjacent_tangential_lower_order_residue_constants
    D d hd hz₀ hzM hz j n hj hjn h l a b p q (hjDvd.trans hLarge) (hjDvd.trans lLarge)
    ha' hb' hDvd β hβ₀ hh hl hp hq hLength
  have hDβ : d β = 0 := by
    rw [hLength, d.leibniz_pow] at hDL
    norm_num [smul_eq_mul, nsmul_eq_mul] at hDL
    exact hDL.resolve_left hβ₀
  have hDu : z ∣ D (u : A) := by
    have h : ρ (D (u : A)) = 0 := (hd _).symm.trans hDβ
    have hu := (IsLocalRing.residue_eq_zero_iff _).mp h
    rwa [hSpan, Ideal.mem_span_singleton] at hu
  have hDv : z ∣ D (v : A) := by
    have h : d (ρ (v : A)) = 0 := by rw [hOpp, map_neg]; exact neg_eq_zero.mpr hDβ
    have hv := (IsLocalRing.residue_eq_zero_iff _).mp ((hd _).symm.trans h)
    rwa [hSpan, Ideal.mem_span_singleton] at hv
  obtain ⟨N, hN⟩ := adjacent_exterior_iterate_eq_zero D d hd hz₀ hzM hz j n hj
    h l a b e₁ e₂ w u v hLarge lLarge ha hb hSquare lSquare hDu hDv hPotential
  let c₀ : F := -2 * β ^ 3
  have hC₀ : c₀ ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hβ₀)
  have hDc₀ : d c₀ = 0 := by
    have hTwo : d (2 : F) = 0 := d.map_natCast 2
    simp only [c₀, d.leibniz, map_neg, hTwo, d.leibniz_pow, hDβ, smul_zero, add_zero, neg_zero]
  have hW : ρ w = c₀ * (U - ∑ e, (r e)⁻¹) := by
    simp only [w, c₀, β, map_mul, map_sub, hOpp, hc]
    ring
  exact iterate_const_mul_sub_ne_zero d U c₀ _ (ρ w) hU hDc₀ hC₀
    (adjacent_fixed_triple_exterior_iterate_ne_zero d (ρ h) (ρ l) x y I hh hl hDh hDl hI
      hx hy hMove hInertia r hr hSquares) hW N hN

/-- In a horizontal frame the small-component force equations and
    the exterior geometry exclude (0<2m-5n<n). -/
theorem adjacent_horizontal_force_exclusion {k A F : Type*} [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz₀ : z ≠ 0) (hz : D z = 0) (hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z})
    (m n : ℕ) (hn : n ≠ 0) (hOrder : 5 * n < 2 * m) (hLower : 2 * m - 5 * n < n)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (h l a b exterior₁ exterior₂ c : A) (u v : Aˣ)
    (hLarge : ∀ a ∈ ({h, l} : Set A), (f z ^ n) ^ 3 * Dtime (Dtime (f a)) ∈ f.toRingHom.range)
    (ha : Dtime (Dtime (f z ^ (2 * n) * f a)) =
      -2 * (f z ^ (2 * n) * f a) / (f z ^ n * f (u : A)) ^ 3 -
      f l / (f z ^ n * f (v : A)) ^ 3 + f exterior₁)
    (hb : Dtime (Dtime (f z ^ (2 * n) * f b)) =
      -2 * (f z ^ (2 * n) * f b) / (f z ^ n * f (v : A)) ^ 3 -
      f h / (f z ^ n * f (u : A)) ^ 3 + f exterior₂)
    (hSquare : (u : A) ^ 2 = h * a) (lSquare : (v : A) ^ 2 = l * b)
    (hPotential : f c = (f (z ^ n * (u : A)))⁻¹ + (f (z ^ n * (v : A)))⁻¹)
    (x y I U : IsLocalRing.ResidueField A) (r : Fin 4 → IsLocalRing.ResidueField A)
    (hr : ∀ e, r e ≠ 0) (hI : d I = 0) (hU : d U = 0)
    (hx : d (d x) = 0) (hy : d (d y) = 0) (hMove : d x ≠ 0 ∨ d y ≠ 0) :
    let ρ := IsLocalRing.residue A
    ρ h ≠ 0 → ρ l ≠ 0 → ρ (v : A) = -ρ (u : A) →
    3 * x * y - ρ h * y - ρ l * x - ρ h * ρ l = 4 * I →
    (∀ e, r e ^ 2 =
      (![ -(ρ h * ρ l), x * y, (x - ρ h) * y, x * (y - ρ l)] :
        Fin 4 → IsLocalRing.ResidueField A) e) →
    ρ c = U - ∑ e, (r e)⁻¹ → False := by
  intro ρ hh hl hOpp hInertia hSquares hc
  let j := 2 * m - 5 * n
  have hj : j ≠ 0 := by dsimp only [j]; omega
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz₀
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hSpan.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hLarge' (a : A) (ha : a ∈ ({h, l} : Set A)) : z ^ (n + 1) ∣ D (D a) := by
    obtain ⟨s, hs⟩ := hLarge a ha
    have hs' : f s = f z ^ (3 * n) * Dtime (Dtime (f z ^ (0 : ℕ) * f a)) := by
      simpa only [pow_zero, one_mul, ← pow_mul, Nat.mul_comm n 3] using hs
    have h := horizontal_scaled_acceleration_coefficient f hf Dtime D hzF hz m hD a s 0
      (3 * n) (j + 2 * n) (by dsimp only [j]; omega) hs'
    rw [h]
    exact (pow_dvd_pow z (by omega)).trans (dvd_mul_right _ _)
  obtain ⟨e₁, ha'⟩ :=
    horizontal_adjacent_force_expansion f hf Dtime D hzF hzM hz m n hn hOrder hD u v a l exterior₁ ha
  obtain ⟨e₂, hb'⟩ :=
    horizontal_adjacent_force_expansion f hf Dtime D hzF hzM hz m n hn hOrder hD v u b h exterior₂ hb
  have hProduct : h * a - l * b = z ^ n * (c * (u : A) * (v : A) * ((u : A) - (v : A))) := by
    rw [← hSquare, ← lSquare]
    exact binary_boundary_unit_square_difference_eq f.toRingHom hf hz₀ n u v c hPotential
  exact adjacent_horizontal_lower_order_exclusion D d hd hz₀ hz hSpan j n hj hLower
    h l a b e₁ e₂ c u v (hLarge' h (by simp)) (hLarge' l (by simp)) ha' hb'
    hSquare lSquare hProduct x y I U r hr hI hU hx hy hMove hh hl hOpp hInertia hSquares hc

/-- Affine circular components and the higher force identity at a
    finite horizontal boundary with two adjacent singular edges. -/
structure AdjacentHigherResidue {k F : Type*} [CommRing k] [Field F] [Algebra k F]
    (d : Derivation k F F) (I U : F) where
  h : F
  l : F
  x : F
  y : F
  a : F
  b : F
  β : F
  ε : F
  r : Fin 4 → F
  h_ne : h ≠ 0
  l_ne : l ≠ 0
  β_ne : β ≠ 0
  r_ne : ∀ i, r i ≠ 0
  h_affine : d (d h) = 0
  l_affine : d (d l) = 0
  x_affine : d (d x) = 0
  y_affine : d (d y) = 0
  a_affine : d (d a) = 0
  b_affine : d (d b) = 0
  square_h : β ^ 2 = h * a
  square_l : β ^ 2 = l * b
  inertia_constant : d I = 0
  potential_constant : d U = 0
  ε_constant : d ε = 0
  inertia : 3 * x * y - h * y - l * x - h * l = 4 * I
  squares : ∀ i, r i ^ 2 = (![ -(h * l), x * y, (x - h) * y, x * (y - l)] : Fin 4 → F) i
  varies : d h ≠ 0 ∨ d l ≠ 0 ∨ d x ≠ 0 ∨ d y ≠ 0
  force :
    let T := h * l
    let P := -2 * β ^ 3 * (U - ∑ i, (r i)⁻¹)
    d (d (d P)) * β ^ 5 = ε * (4 * d T * β ^ 2 - 3 * T * d (β ^ 2))

/-- At a finite inertial boundary with opposite-type adjacent zeros,
    horizontal time and variation give the higher order bound and the
    affine residue equations. -/
theorem adjacent_horizontal_inertial_residue_data {k A F : Type*} [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz₀ : z ≠ 0) (hz : D z = 0) (hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z})
    (m n : ℕ) (hn : n ≠ 0) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → F)
    (hX : ∀ a, Dtime (Dtime (f (x a))) = ∑ b, (f (x b) - f (x a)) * w a b ^ 3)
    (hY : ∀ a, Dtime (Dtime (f (y a))) = ∑ b, (f (y b) - f (y a)) * w a b ^ 3)
    (u v : Aˣ) (r : Fin 6 → A)
    (h01 : w 0 1 = (f z ^ n * f (u : A))⁻¹) (h02 : w 0 2 = (f z ^ n * f (v : A))⁻¹)
    (h10 : w 1 0 = w 0 1) (h20 : w 2 0 = w 0 2)
    (hR : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} :
      Finset (Fin 4 × Fin 4)) → w a b ∈ f.toRingHom.range)
    (hR₀ : r 0 = z ^ n * (u : A)) (hR₁ : r 1 = z ^ n * (v : A))
    (hSq : ∀ e, r e ^ 2 =
      (x (fourPairs e).1 - x (fourPairs e).2) * (y (fourPairs e).1 - y (fourPairs e).2))
    (c : A) (hPotential : f c = (f (z ^ n * (u : A)))⁻¹ + (f (z ^ n * (v : A)))⁻¹)
    (I U : IsLocalRing.ResidueField A) (hI : d I = 0) (hU : d U = 0) :
    let ρ := IsLocalRing.residue A
    let rExt (i : Fin 4) := ρ (r ((![3, 2, 4, 5] : Fin 4 → Fin 6) i))
    ρ (x 1 - x 0) ≠ 0 → ρ (y 2 - y 0) ≠ 0 → ρ (v : A) = -ρ (u : A) →
    (∑ e, (ρ (r e)) ^ 2) = 4 * I → (∀ e, rExt e ≠ 0) →
    ρ c = U - ∑ e, (rExt e)⁻¹ → (∃ e, d (ρ (r e)) ≠ 0) →
    6 * n ≤ 2 * m ∧ Nonempty (AdjacentHigherResidue d I U) := by
  intro ρ rExt hh hl hOpp hInertia hr hc hVar
  let F₀ := IsLocalRing.ResidueField A
  letI : CharZero F₀ := Algebra.charZero_of_charZero k F₀
  let h := x 1 - x 0
  let l := y 2 - y 0
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz₀
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hSpan.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hLoc₀ : (x 1 - x 0) * (y 1 - y 0) = r 0 ^ 2 := calc
    _ = (x 0 - x 1) * (y 0 - y 1) := by ring
    _ = _ := (hSq 0).symm
  have hLoc₁ : (x 2 - x 0) * (y 2 - y 0) = r 1 ^ 2 := calc
    _ = (x 0 - x 2) * (y 0 - y 2) := by ring
    _ = _ := (hSq 1).symm
  have hL₁ : f (x 1 - x 0) * f (y 1 - y 0) = (f z ^ n * f (u : A)) ^ 2 := by
    simpa only [map_mul, map_pow, hR₀] using congrArg f hLoc₀
  have hL₂ : f (x 2 - x 0) * f (y 2 - y 0) = (f z ^ n * f (v : A)) ^ 2 := by
    simpa only [map_mul, map_pow, hR₁] using congrArg f hLoc₁
  obtain ⟨a, b, e₁, e₂, ha, hb, hForce₁, hForce₂, hx, hy⟩ :=
    adjacent_force_equations_of_inertial_lengths f Dtime hzF n x y w hX hY u v
      h01 h02 h10 h20 hR hL₁ hL₂ hh hl
  have hRegular (a : A) (ha : a ∈ ({h, l} : Set A)) :
      (f z ^ n) ^ 3 * Dtime (Dtime (f a)) ∈ f.toRingHom.range := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact hx 1 0
    · exact hy 2 0
  have ha' : ρ a * ρ h = (ρ (u : A)) ^ 2 := by
    simpa only [map_mul, map_pow, mul_comm] using (congrArg ρ ha).symm
  have hb' : ρ b * ρ l = (ρ (v : A)) ^ 2 := by
    simpa only [map_mul, map_pow, mul_comm] using (congrArg ρ hb).symm
  have hD' (a : A) : f (D a) = f z ^ (m : ℤ) * Dtime (f a) := by
    simpa only [zpow_natCast] using hD a
  have hOrder := adjacent_tangential_order_of_force_equations f hf Dtime D hzF hzM m n hn hD'
    0 (by rw [hz, mul_zero]) d hd u v a b h l e₁ e₂ hForce₁ hForce₂ hRegular hh hl hOpp ha' hb'
  have hAffine (a : A) (ha : (f z ^ n) ^ 3 * Dtime (Dtime (f a)) ∈ f.toRingHom.range) :
      d (d (ρ a)) = 0 := by
    obtain ⟨s, hs⟩ := ha
    have hs' : f s = f z ^ (3 * n) * Dtime (Dtime (f z ^ (0 : ℕ) * f a)) := by
      simpa only [pow_zero, one_mul, ← pow_mul, Nat.mul_comm n 3] using hs
    exact horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hzF hzM hz m hD
      a s 0 (3 * n) (by omega) hs'
  let X (i : Fin 4) := ρ (x i)
  let Y (i : Fin 4) := ρ (y i)
  have hRad (e : Fin 6) : ρ (r e) ^ 2 =
      (X (fourPairs e).1 - X (fourPairs e).2) * (Y (fourPairs e).1 - Y (fourPairs e).2) := by
    simpa only [X, Y, map_sub, map_mul, map_pow] using congrArg ρ (hSq e)
  have hY₁ : Y 1 = Y 0 := by
    have he : ρ (x 1 - x 0) * ρ (y 1 - y 0) = 0 := by
      simpa only [hR₀, map_mul, map_pow, hzρ, zero_pow hn, zero_mul, zero_pow (by decide : 2 ≠ 0)]
        using congrArg ρ hLoc₀
    exact sub_eq_zero.mp (by simpa only [map_sub, Y] using (mul_eq_zero.mp he).resolve_left hh)
  have hX₂ : X 2 = X 0 := by
    have he : ρ (x 2 - x 0) * ρ (y 2 - y 0) = 0 := by
      simpa only [hR₁, map_mul, map_pow, hzρ, zero_pow hn, zero_mul, zero_pow (by decide : 2 ≠ 0)]
        using congrArg ρ hLoc₁
    exact sub_eq_zero.mp (by simpa only [map_sub, X] using (mul_eq_zero.mp he).resolve_right hl)
  obtain ⟨hInertia', hSquares⟩ :=
    adjacent_exterior_geometry X Y (fun e => ρ (r e)) I hX₂ hY₁ hRad hInertia
  have hMove (hDh : d (ρ h) = 0) (hDl : d (ρ l) = 0) :
      d (ρ (x 3 - x 0)) ≠ 0 ∨ d (ρ (y 3 - y 0)) ≠ 0 := by
    simpa only [X, Y, map_sub] using
      adjacent_exterior_moves_of_length_variation d X Y (fun e => ρ (r e))
        hX₂ hY₁ (by simpa only [h, map_sub, X] using hDh)
        (by simpa only [l, map_sub, Y] using hDl) hRad hVar
  have hExteriorInertia :
      3 * ρ (x 3 - x 0) * ρ (y 3 - y 0) - ρ h * ρ (y 3 - y 0) -
        ρ l * ρ (x 3 - x 0) - ρ h * ρ l = 4 * I := by
    simpa only [X, Y, h, l, map_sub] using hInertia'
  have hExteriorSquares : ∀ e, rExt e ^ 2 =
      (![ -(ρ h * ρ l), ρ (x 3 - x 0) * ρ (y 3 - y 0), (ρ (x 3 - x 0) - ρ h) * ρ (y 3 - y 0),
        ρ (x 3 - x 0) * (ρ (y 3 - y 0) - ρ l)] : Fin 4 → F₀) e := by
    simpa only [X, Y, h, l, map_sub, rExt] using hSquares
  have hBig : 6 * n ≤ 2 * m := by
    refine le_of_not_gt (fun hUpper => ?_)
    have hLower : 2 * m - 5 * n < n := by omega
    have hDiv : z ^ n ∣ h * a - l * b := by
      rw [← ha, ← hb]
      exact ⟨_, binary_boundary_unit_square_difference_eq f.toRingHom hf hz₀ n u v c hPotential⟩
    have ha'' : ρ h * ρ a = (ρ (u : A)) ^ 2 := (mul_comm (ρ h) (ρ a)).trans ha'
    obtain ⟨hDh, hDl, _⟩ := adjacent_tangential_lower_order_of_horizontal_forces f hf Dtime D
      hz₀ hzM hz m n hn hOrder hLower hD d hd u v a b h l e₁ e₂ hForce₁ hForce₂
      hRegular hDiv hh hl hOpp ha''
    exact adjacent_horizontal_force_exclusion f hf Dtime D d hd hz₀ hz hSpan m n hn hOrder hLower hD
      h l a b e₁ e₂ c u v hRegular hForce₁ hForce₂ ha hb hPotential
      (ρ (x 3 - x 0)) (ρ (y 3 - y 0)) I U rExt hr hI hU
      (hAffine _ (hx 3 0)) (hAffine _ (hy 3 0)) (hMove hDh hDl)
      hh hl hOpp hExteriorInertia hExteriorSquares hc
  refine ⟨hBig, ⟨{
    h := ρ h
    l := ρ l
    x := ρ (x 3 - x 0)
    y := ρ (y 3 - y 0)
    a := ρ a
    b := ρ b
    β := ρ (u : A)
    ε := ρ (z ^ (2 * m - 6 * n))
    r := rExt
    h_ne := hh
    l_ne := hl
    β_ne := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
    r_ne := hr
    h_affine := hAffine _ (hx 1 0)
    l_affine := hAffine _ (hy 2 0)
    x_affine := hAffine _ (hx 3 0)
    y_affine := hAffine _ (hy 3 0)
    a_affine := adjacent_divided_component_residue_affine f hf Dtime D d hd hzF hzM hz m n hn hBig
      hD u v a l e₁ hForce₁
    b_affine := adjacent_divided_component_residue_affine f hf Dtime D d hd hzF hzM hz m n hn hBig
      hD v u b h e₂ hForce₂
    square_h := ha'.symm.trans (mul_comm _ _)
    square_l := ?_
    inertia_constant := hI
    potential_constant := hU
    ε_constant := ?_
    inertia := hExteriorInertia
    squares := hExteriorSquares
    varies := ?_
    force := ?_
  }⟩⟩
  · rw [mul_comm, hb', hOpp, neg_sq]
  · rw [show d (ρ (z ^ (2 * m - 6 * n))) = ρ (D (z ^ (2 * m - 6 * n))) from hd _,
      D.leibniz_pow, hz, smul_zero, nsmul_zero, map_zero]
  · by_cases hDh : d (ρ h) = 0
    · by_cases hDl : d (ρ l) = 0
      · exact Or.inr (Or.inr (hMove hDh hDl))
      · exact Or.inr (Or.inl hDl)
    · exact Or.inl hDh
  · have hForce := adjacent_higher_order_horizontal_force_identity f hf Dtime D d hd
      hz₀ hzM hz m n hn hBig hD h l a b e₁ e₂ c u v hRegular hForce₁ hForce₂
      ha.symm hb.symm hPotential hOpp
    change d (d (d (-2 * (ρ (u : A)) ^ 3 * ρ c))) * (ρ (u : A)) ^ 5 =
      ρ (z ^ (2 * m - 6 * n)) * (4 * d (ρ h * ρ l) * (ρ (u : A)) ^ 2 -
        3 * (ρ h * ρ l) * d ((ρ (u : A)) ^ 2)) at hForce
    rw [hc] at hForce
    exact hForce

/-- The higher order bound for a varying finite adjacent boundary in horizontal time. -/
theorem adjacent_horizontal_inertial_order_ge {k A F : Type*} [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz₀ : z ≠ 0) (hz : D z = 0) (hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z})
    (m n : ℕ) (hn : n ≠ 0) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → F)
    (hX : ∀ a, Dtime (Dtime (f (x a))) = ∑ b, (f (x b) - f (x a)) * w a b ^ 3)
    (hY : ∀ a, Dtime (Dtime (f (y a))) = ∑ b, (f (y b) - f (y a)) * w a b ^ 3)
    (u v : Aˣ) (r : Fin 6 → A)
    (h01 : w 0 1 = (f z ^ n * f (u : A))⁻¹) (h02 : w 0 2 = (f z ^ n * f (v : A))⁻¹)
    (h10 : w 1 0 = w 0 1) (h20 : w 2 0 = w 0 2)
    (hR : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} :
      Finset (Fin 4 × Fin 4)) → w a b ∈ f.toRingHom.range)
    (hR₀ : r 0 = z ^ n * (u : A)) (hR₁ : r 1 = z ^ n * (v : A))
    (hSq : ∀ e, r e ^ 2 =
      (x (fourPairs e).1 - x (fourPairs e).2) * (y (fourPairs e).1 - y (fourPairs e).2))
    (c : A) (hPotential : f c = (f (z ^ n * (u : A)))⁻¹ + (f (z ^ n * (v : A)))⁻¹)
    (I U : IsLocalRing.ResidueField A) (hI : d I = 0) (hU : d U = 0) :
    let ρ := IsLocalRing.residue A
    let rExt (i : Fin 4) := ρ (r ((![3, 2, 4, 5] : Fin 4 → Fin 6) i))
    ρ (x 1 - x 0) ≠ 0 → ρ (y 2 - y 0) ≠ 0 → ρ (v : A) = -ρ (u : A) →
    (∑ e, (ρ (r e)) ^ 2) = 4 * I → (∀ e, rExt e ≠ 0) →
    ρ c = U - ∑ e, (rExt e)⁻¹ → (∃ e, d (ρ (r e)) ≠ 0) →
    6 * n ≤ 2 * m := by
  intro ρ rExt hh hl hOpp hInertia hr hc hVar
  exact (adjacent_horizontal_inertial_residue_data f hf Dtime D d hd hz₀ hz hSpan m n hn hD
    x y w hX hY u v r h01 h02 h10 h20 hR hR₀ hR₁ hSq c hPotential I U hI hU
    hh hl hOpp hInertia hr hc hVar).1

end SaariVerification
