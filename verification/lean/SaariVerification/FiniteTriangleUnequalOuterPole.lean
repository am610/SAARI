import SaariVerification.FiniteTriangleAffinePole
import SaariVerification.FiniteTriangleCriticalZeroEnergyPole

/-!
The exterior circular constants can be balanced in the leading residue
field. The original positions, velocities and moving-edge rate remain
regular at the selected place.
-/
namespace SaariVerification

open scoped BigOperators

universe u

private theorem newton_force_mul_column {F : Type*} [Field F]
    (β x : Fin 3 → F) (s : F) (i : Fin 3) :
    triangleNewtonForce β (fun j => s * x j) i = s * triangleNewtonForce β x i := by
  fin_cases i <;> simp [triangleNewtonForce, div_eq_mul_inv] <;> ring

/-- Constant circular rescaling can be made solely on the leading
residue curve, even if the original two outer constants are unequal. -/
theorem triangle_exterior_place_of_unequal_outer_constants {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg k F ≤ 1) (L : ℕ)
    (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (hU : (∑ i, (β i)⁻¹) = 0)
    (hT : L = 0 → (∑ i, D (x i) * D (y i)) = 0)
    (hForceX : ∀ i, D (D (x i)) = if L = 0 then triangleNewtonForce β x i else 0)
    (hForceY : ∀ i, D (D (y i)) = if L = 0 then triangleNewtonForce β y i else 0)
    (hVar : L ≠ 0 → ∃ i, D (x i) ≠ 0)
    (a b : k) (ha : a ≠ 0) (hb : b ≠ 0) (r : Fin 3 → F) (hr : ∀ i, r i ≠ 0)
    (hExterior : ∀ i, r i ^ 2 = algebraMap k F b * (algebraMap k F a + x i)) :
    ∃ h l : F, ∃ P : CriticalTriangleExteriorPlace D h l (β 0) r,
      (∀ i, x i ∈ P.ring ∧ y i ∈ P.ring) ∧
      (∀ i, D (x i) ∈ P.ring ∧ D (y i) ∈ P.ring) ∧
      (∃ u : Fin 3 → P.ringˣ, ∀ i, ((u i : P.ring) : F) = β i) ∧
      ∃ τ : P.ringˣ, ((τ : P.ring) : F) = D (x 1 - x 0) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b / a) (by decide : 0 < 2)
  have hs₀ : s ≠ 0 := fun he => div_ne_zero hb ha (by rw [← hs, he]; norm_num)
  have hEq : s * a = s⁻¹ * b := by
    apply mul_left_cancel₀ hs₀
    rw [← mul_assoc, ← mul_assoc, ← pow_two, hs, div_mul_cancel₀ _ ha,
      mul_inv_cancel₀ hs₀, one_mul]
  let S := algebraMap k F s
  let T := algebraMap k F s⁻¹
  let X (i : Fin 3) := S * x i
  let Y (i : Fin 3) := T * y i
  let w := s * a
  have hS : S ≠ 0 := (map_ne_zero_iff (algebraMap k F) (algebraMap k F).injective).mpr hs₀
  have hST : S * T = 1 := by rw [← map_mul, mul_inv_cancel₀ hs₀, map_one]
  have hTS : T * S = 1 := (mul_comm _ _).trans hST
  have hCancellation (x y : F) : (S * x) * (T * y) = x * y := by rw [mul_mul_mul_comm, hST, one_mul]
  have hDX (v : F) : D (S * v) = S * D v := by
    rw [D.leibniz, show D S = 0 from D.map_algebraMap _, smul_zero, add_zero, smul_eq_mul]
  have hDY (v : F) : D (T * v) = T * D v := by
    rw [D.leibniz, show D T = 0 from D.map_algebraMap _, smul_zero, add_zero, smul_eq_mul]
  have hSquare (i : Fin 3) : β i ^ 2 = triangleEdgeProduct X Y i := by
    rw [hSq]
    fin_cases i
    · change (x 1 - x 0) * (y 1 - y 0) = (S * x 1 - S * x 0) * (T * y 1 - T * y 0)
      rw [← mul_sub, ← mul_sub, hCancellation]
    · change (x 2 - x 1) * (y 2 - y 1) = (S * x 2 - S * x 1) * (T * y 2 - T * y 1)
      rw [← mul_sub, ← mul_sub, hCancellation]
    · change (x 0 - x 2) * (y 0 - y 2) = (S * x 0 - S * x 2) * (T * y 0 - T * y 2)
      rw [← mul_sub, ← mul_sub, hCancellation]
  have hCX : (∑ i, X i) = 0 := by simp only [X, ← Finset.mul_sum, hCenterX, mul_zero]
  have hCY : (∑ i, Y i) = 0 := by simp only [Y, ← Finset.mul_sum, hCenterY, mul_zero]
  have hGeom (i : Fin 3) : r i ^ 2 = algebraMap k F w * (algebraMap k F w + X i) := by
    rw [hExterior i, show algebraMap k F w + X i = S * (algebraMap k F a + x i) by
      simp only [w, map_mul, S, X, mul_add],
      show algebraMap k F w = T * algebraMap k F b by
        change algebraMap k F (s * a) = _
        rw [hEq, map_mul]]
    rw [mul_mul_mul_comm, hTS, one_mul]
  have hw : w ≠ 0 := mul_ne_zero hs₀ ha
  have hPlace : ∃ P : CriticalTriangleExteriorPlace D (X 1 - X 0) (Y 1 - Y 0) (β 0) r,
      (∀ i, X i ∈ P.ring ∧ Y i ∈ P.ring) ∧
      (∀ i, D (X i) ∈ P.ring ∧ D (Y i) ∈ P.ring) ∧
      ∃ u : Fin 3 → P.ringˣ, ∀ i, ((u i : P.ring) : F) = β i := by
    by_cases hL : L = 0
    · have hEnergy : (∑ i, D (X i) * D (Y i)) = 0 := by
        simp only [X, Y, hDX, hDY, hCancellation]
        exact hT hL
      have hAccX (i : Fin 3) : D (D (X i)) = triangleNewtonForce β X i := by
        simp only [X, hDX, hForceX, if_pos hL, newton_force_mul_column]
      have hAccY (i : Fin 3) : D (D (Y i)) = triangleNewtonForce β Y i := by
        simp only [Y, hDY, hForceY, if_pos hL, newton_force_mul_column]
      exact critical_triangle_exterior_place_of_zero_energy (B := B) D hDim β X Y hβ hSquare
        hCX hCY hU hEnergy hAccX hAccY w hw r hr hGeom
    · have hAccX (i : Fin 3) : D (D (X i)) = 0 := by simp only [X, hDX, hForceX, if_neg hL, mul_zero]
      have hAccY (i : Fin 3) : D (D (Y i)) = 0 := by simp only [Y, hDY, hForceY, if_neg hL, mul_zero]
      obtain ⟨i, hi⟩ := hVar hL
      have hDX₀ : ∃ i, D (X i) ≠ 0 := ⟨i, by
        change D (S * x i) ≠ 0
        rw [hDX]
        exact mul_ne_zero hS hi⟩
      exact affine_triangle_exterior_place_of_zero_acceleration (B := B) D hDim β X Y hβ hSquare
        hCX hCY hU hAccX hAccY hDX₀ w hw r hr hGeom
  obtain ⟨P, hp, hv, hu⟩ := hPlace
  have hUnscaleX (x : F) (hx : S * x ∈ P.ring) : x ∈ P.ring := by
    have he := P.ring.mul_mem (P.ground s⁻¹) hx
    change T * (S * x) ∈ P.ring at he
    rwa [← mul_assoc, hTS, one_mul] at he
  have hUnscaleY (y : F) (hy : T * y ∈ P.ring) : y ∈ P.ring := by
    have he := P.ring.mul_mem (P.ground s) hy
    change S * (T * y) ∈ P.ring at he
    rwa [← mul_assoc, hST, one_mul] at he
  refine ⟨X 1 - X 0, Y 1 - Y 0, P, fun i => ⟨hUnscaleX _ (hp i).1, hUnscaleY _ (hp i).2⟩, ?_, hu, ?_⟩
  · intro i
    have h₁ := (hv i).1
    have h₂ := (hv i).2
    change D (S * x i) ∈ P.ring at h₁
    change D (T * y i) ∈ P.ring at h₂
    rw [hDX] at h₁
    rw [hDY] at h₂
    exact ⟨hUnscaleX _ h₁, hUnscaleY _ h₂⟩
  · let r₀ := (Units.mk0 s⁻¹ (inv_ne_zero hs₀)).map
      ((algebraMap k F).codRestrict P.ring P.ground).toMonoidHom
    refine ⟨r₀ * P.rate, ?_⟩
    change T * ((P.rate : P.ring) : F) = D (x 1 - x 0)
    rw [P.rate_eq, show X 1 - X 0 = S * (x 1 - x 0) by simp only [X, mul_sub], hDX,
      ← mul_assoc, hTS, one_mul]

end SaariVerification
