import SaariVerification.DerivationModuloPowers
import SaariVerification.DifferentialFunctionField
import SaariVerification.AdjacentTangentialLowerOrder

/-!
Inertia, angular momentum and kinetic energy in centered four-body
circular coordinates and the resulting constant outer residues.
-/
namespace SaariVerification

open scoped BigOperators

/-- Centering the inner three bodies separates the outer and inner
contributions to the four-body bilinear pairing. -/
theorem four_centered_pairing {A : Type*} [CommRing A]
    (a b : Fin 3 → A) (p q : A) (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) :
    (∑ i : Fin 4, Fin.cons (α := fun _ => A) (3 * p) (fun j => a j - p) i *
      Fin.cons (α := fun _ => A) (3 * q) (fun j => b j - q) i) =
      12 * (p * q) + ∑ i, a i * b i := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  simp only [Fin.sum_univ_three] at ha hb ⊢
  linear_combination -q * ha - p * hb

/-- Differentiating a centered circular column preserves its decomposition. -/
theorem derivation_four_centered_column {k A : Type*}
    [CommRing k] [CommRing A] [Algebra k A] (D : Derivation k A A) (a : Fin 3 → A) (p : A) :
    D ∘ Fin.cons (α := fun _ => A) (3 * p) (fun j => a j - p) =
      Fin.cons (α := fun _ => A) (3 * D p) (fun j => D (a j) - D p) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change D (3 * p) = 3 * D p
    rw [D.leibniz, show D (3 : A) = 0 from D.map_natCast 3, smul_eq_mul, smul_zero, add_zero]
  · exact map_sub D _ _

set_option maxHeartbeats 1800000 in
/-- The field conservation identities lift into the local ring after
    scaling the derivatives. Separating the centered inner triangle
    leaves its explicit `z^(2*n)` contributions. -/
theorem horizontal_triangle_centered_invariants {k A F : Type*}
    [Field k] [CommRing A] [Field F] [Algebra k A] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hDz : D z = 0) (m n : ℕ)
    (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (X Y : Fin 4 → A) (x y : Fin 3 → A) (wPlus wMinus : A)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hX : X = Fin.cons (α := fun _ => A) (3 * wPlus) (fun j => x j - wPlus))
    (hY : Y = Fin.cons (α := fun _ => A) (3 * wMinus) (fun j => z ^ (2 * n) * y j - wMinus))
    (I L E : k)
    (hInertia : (∑ i, f (X i) * f (Y i)) = algebraMap k F I)
    (hAngular : (∑ i, (f (X i) * Dtime (f (Y i)) - Dtime (f (X i)) * f (Y i))) = algebraMap k F L)
    (hKinetic : (∑ i, Dtime (f (X i)) * Dtime (f (Y i))) = algebraMap k F E) :
    (12 * (wPlus * wMinus) + z ^ (2 * n) * (∑ i, x i * y i) = algebraMap k A I) ∧
    (12 * (wPlus * D wMinus - D wPlus * wMinus) +
      z ^ (2 * n) * (∑ i, (x i * D (y i) - D (x i) * y i)) = z ^ m * algebraMap k A L) ∧
    (∑ i, D (X i) * D (Y i)) = z ^ (2 * m) * algebraMap k A E := by
  let z₂ := z ^ (2 * n)
  have hXc : ∑ i, D (x i) = 0 := by rw [← map_sum D, hx, map_zero]
  have hYc : ∑ i, D (y i) = 0 := by rw [← map_sum D, hy, map_zero]
  have hY₁ : ∑ i, z₂ * y i = 0 := by rw [← Finset.mul_sum, hy, mul_zero]
  have hY₂ : ∑ i, z₂ * D (y i) = 0 := by rw [← Finset.mul_sum, hYc, mul_zero]
  have hDX : (D ∘ X) = Fin.cons (α := fun _ => A) (3 * D wPlus) (fun j => D (x j) - D wPlus) := by
    rw [hX, derivation_four_centered_column]
  have hDY : (D ∘ Y) = Fin.cons (α := fun _ => A) (3 * D wMinus) (fun j => z₂ * D (y j) - D wMinus) := by
    rw [hY, derivation_four_centered_column]
    simp only [derivation_mul_horizontal_pow D hDz, z₂]
  have hScaleI : (∑ i, x i * (z₂ * y i)) = z₂ * (∑ i, x i * y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hLiftI : (∑ i, X i * Y i) = algebraMap k A I := by
    apply hf
    simpa only [map_sum, map_mul, f.commutes] using hInertia
  have hLiftL : (∑ i, (X i * D (Y i) - D (X i) * Y i)) = z ^ m * algebraMap k A L := by
    apply hf
    rw [map_mul, map_pow, f.commutes, ← hAngular, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_sub, map_mul, hD]
    ring
  have hLiftE : (∑ i, D (X i) * D (Y i)) = z ^ (2 * m) * algebraMap k A E := by
    apply hf
    rw [map_mul, map_pow, f.commutes, ← hKinetic, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul, hD, two_mul, pow_add]
    ring
  refine ⟨?_, ?_, hLiftE⟩
  · rw [hX, hY, four_centered_pairing x (fun i => z₂ * y i) wPlus wMinus hx hY₁, hScaleI] at hLiftI
    exact hLiftI
  · rw [Finset.sum_sub_distrib] at hLiftL
    have hXY : (∑ i, X i * (D ∘ Y) i) = 12 * (wPlus * D wMinus) +
        ∑ i, x i * (z₂ * D (y i)) := by
      rw [hX, hDY]
      exact four_centered_pairing _ _ _ _ hx hY₂
    have hYX : (∑ i, (D ∘ X) i * Y i) = 12 * (D wPlus * wMinus) +
        ∑ i, D (x i) * (z₂ * y i) := by
      rw [hDX, hY]
      exact four_centered_pairing _ _ _ _ hXc hY₁
    change (∑ i, X i * (D ∘ Y) i) - (∑ i, (D ∘ X) i * Y i) = _ at hLiftL
    rw [hXY, hYX] at hLiftL
    rw [Finset.mul_sum]
    have he : (∑ i, z₂ * (x i * D (y i) - D (x i) * y i)) =
        (∑ i, x i * (z₂ * D (y i))) - (∑ i, D (x i) * (z₂ * y i)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    linear_combination hLiftL

/-- Two affine coordinates with a nonzero constant product are both
    constant for the given derivation. -/
theorem derivation_affine_pair_of_constant_product {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : D (D a) = 0) (hB : D (D b) = 0) (hP : D (a * b) = 0) :
    D a = 0 ∧ D b = 0 := by
  have h₁ : a * D b + b * D a = 0 := by simpa only [D.leibniz, smul_eq_mul] using hP
  have h₂ := congrArg D h₁
  simp only [map_add, D.leibniz, smul_eq_mul, hA, hB, mul_zero, zero_add, map_zero] at h₂
  have h₃ : (2 : F) * (D a * D b) = 0 := by linear_combination h₂
  have h₄ := mul_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left (by norm_num))
  rcases h₄ with h | h
  · rw [h, mul_zero, add_zero] at h₁
    exact ⟨h, (mul_eq_zero.mp h₁).resolve_left ha⟩
  · rw [h, mul_zero, zero_add] at h₁
    exact ⟨(mul_eq_zero.mp h₁).resolve_left hb, h⟩

set_option maxHeartbeats 1700000 in
/-- Regular physical acceleration of the exterior body implies affine
    outer residues. Constant inertia makes their product a nonzero
    constant, so each outer residue is a differential constant. -/
theorem horizontal_triangle_outer_residues_constant {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsLocalRing A] [Algebra k A]
    [Field F] [Algebra k F] (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : f z ≠ 0) (hzR : IsLocalRing.residue A z = 0) (hDz : D z = 0)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hD : ∀ a, f (D a) = f z ^ m * Dtime (f a))
    (a b p : A) (I : k) (hI : I ≠ 0)
    (hInertia : 12 * (a * b) + z ^ (2 * n) * p = algebraMap k A I)
    (ha : Dtime (Dtime (f a)) ∈ f.toRingHom.range)
    (hb : Dtime (Dtime (f b)) ∈ f.toRingHom.range) :
    let ρ := IsLocalRing.residue A
    IsUnit a ∧ IsUnit b ∧ d (ρ a) = 0 ∧ d (ρ b) = 0 := by
  intro ρ
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hC : 12 * (ρ a * ρ b) = algebraMap k K I := by
    have he := congrArg ρ hInertia
    have hz₀ : ρ z = 0 := hzR
    have hGround : ρ (algebraMap k A I) = algebraMap k K I := rfl
    simpa only [map_add, map_mul, map_pow, map_ofNat, hz₀, zero_pow (by omega : 2 * n ≠ 0),
      zero_mul, add_zero, hGround] using he
  have hProd : ρ a * ρ b = algebraMap k K ((12 : k)⁻¹ * I) := by
    apply mul_left_cancel₀ (by norm_num : (12 : K) ≠ 0)
    rw [hC, map_mul, ← mul_assoc, ← map_ofNat (algebraMap k K) 12, ← map_mul,
      mul_inv_cancel₀ (by norm_num : (12 : k) ≠ 0), map_one, one_mul]
  have hProd₀ : ρ a * ρ b ≠ 0 := by
    rw [hProd]
    exact (map_ne_zero_iff _ (algebraMap k K).injective).mpr
      (mul_ne_zero (inv_ne_zero (by norm_num : (12 : k) ≠ 0)) hI)
  have hNonzero₁ : ρ a ≠ 0 := fun he => hProd₀ (by rw [he, zero_mul])
  have hNonzero₂ : ρ b ≠ 0 := fun he => hProd₀ (by rw [he, mul_zero])
  have hD₂ (v : A) (hv : Dtime (Dtime (f v)) ∈ f.toRingHom.range) : d (d (ρ v)) = 0 := by
    obtain ⟨c, hc⟩ := hv
    have hc' : f c = f z ^ (0 : ℕ) * Dtime (Dtime (f z ^ (0 : ℕ) * f v)) := by
      simpa only [pow_zero, one_mul] using hc
    have he := horizontal_scaled_acceleration_coefficient f hf Dtime D hz hDz m hD v c 0 0 (2 * m)
      (by omega) hc'
    rw [hd, hd, he, map_mul, map_pow, hzR, zero_pow (by omega : 2 * m ≠ 0), zero_mul]
  have hDprod : d (ρ a * ρ b) = 0 := by rw [hProd, d.map_algebraMap]
  obtain ⟨hDa, hDb⟩ := derivation_affine_pair_of_constant_product d (ρ a) (ρ b) hNonzero₁ hNonzero₂
    (hD₂ a ha) (hD₂ b hb) hDprod
  exact ⟨(IsLocalRing.residue_ne_zero_iff_isUnit _).mp hNonzero₁,
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hNonzero₂, hDa, hDb⟩

end SaariVerification
