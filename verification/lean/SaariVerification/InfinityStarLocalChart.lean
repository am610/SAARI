import SaariVerification.InfinityStarCentered
import SaariVerification.InfinityStarGeometry
import SaariVerification.FiniteTriangleCriticalShape

namespace SaariVerification

open scoped BigOperators

set_option synthInstance.maxHeartbeats 230000 in
set_option maxHeartbeats 6900000 in
/-- The scaled local coordinates of a labeled star give one of the two
centered circular orientations. In either orientation, the normalized
pole squares are proportional to the large centered column. -/
theorem infinity_star_local_centered_chart {k A F : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz : Irreducible z)
    (n : ℕ) (hn : 0 < n) (X Y : Fin 4 → A)
    (hX : (∑ i, X i) = 0) (hY : (∑ i, Y i) = 0)
    (I : k) (hI₀ : I ≠ 0) (hI : (∑ i, X i * Y i) = z ^ (2 * n) * algebraMap k A I)
    (r : Fin 6 → A)
    (hSq : ∀ e, let i := (fourPairs e).1; let j := (fourPairs e).2
      r e ^ 2 = (X i - X j) * (Y i - Y j))
    (u₀ : Aˣ) (c : Fin 6 → IsLocalRing.ResidueField A)
    (hC : ∀ e, c e = IsLocalRing.residue A (u₀ : A) * IsLocalRing.residue A (r e))
    (hOuter : ∀ e : Fin 6, e.val < 3 → c e ≠ 0)
    (hInner : ∀ e : Fin 6, 3 ≤ e.val → c e = 0)
    (pivot : Fin 3) (hpivot : c (pivot.castLE (by decide : 3 ≤ 6)) = 1)
    (hVar : ∃ e, c e ∉ (algebraMap k (IsLocalRing.ResidueField A)).range) :
    let ρ := IsLocalRing.residue A
    let R (i : Fin 3) := r (![3, 5, 4] i)
    (∀ i, R i ≠ 0) →
    (∃ i j : Fin 3, i ≠ j ∧ z ^ (n + 1) ∣ R i ∧ z ^ (n + 1) ∣ R j) →
    (∑ i, f z ^ n * (f (R i))⁻¹) ∈ f.range →
    let Frame (U V : Fin 4 → A) :=
      ∃ (s : ℕ) (u : Fin 3 → Aˣ) (x y : Fin 3 → A) (p q : Aˣ) (scale : IsLocalRing.ResidueField A),
        0 < s ∧ (∀ i, R i = z ^ (n + s) * (u i : A)) ∧
        (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
        U = Fin.cons (α := fun _ => A) (3 * (z ^ (2 * n) * (p : A)))
          (fun j => x j - z ^ (2 * n) * (p : A)) ∧
        V = Fin.cons (α := fun _ => A) (3 * (q : A))
          (fun j => z ^ (2 * (n + s)) * y j - (q : A)) ∧
        (∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i) ∧
        (∀ i : Fin 3, c (i.castLE (by decide : 3 ≤ 6)) ^ 2 = scale * ρ (x i)) ∧ scale ≠ 0
    Frame X Y ∨ Frame Y X := by
  intro ρ R hNonzero hZeros hU Frame
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  let d := ρ (u₀ : A)
  have hd : d ≠ 0 := (u₀.map ρ.toMonoidHom).ne_zero
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr
    (hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z)
  have hXS : (∑ i, ρ (X i)) = 0 := by simpa only [map_sum, map_zero] using congrArg ρ hX
  have hYS : (∑ i, ρ (Y i)) = 0 := by simpa only [map_sum, map_zero] using congrArg ρ hY
  have hLeadI : (∑ i, ρ (X i) * ρ (Y i)) = 0 := by
    simpa only [map_sum, map_mul, map_pow, hzρ, zero_pow (show 2 * n ≠ 0 by omega), zero_mul] using congrArg ρ hI
  have hPolSq (e : Fin 6) : let i := (fourPairs e).1; let j := (fourPairs e).2
      c e ^ 2 = d ^ 2 * ((ρ (X i) - ρ (X j)) * (ρ (Y i) - ρ (Y j))) := by
    have h := congrArg ρ (hSq e)
    simp only [map_pow, map_mul, map_sub] at h
    rw [hC, mul_pow, h]
  have hTriangle (i : Fin 3) : R i ^ 2 = triangleEdgeProduct (X ∘ Fin.succ) (Y ∘ Fin.succ) i := by
    fin_cases i
    · have h : r 3 ^ 2 = (X 1 - X 2) * (Y 1 - Y 2) := hSq 3
      change r 3 ^ 2 = (X 2 - X 1) * (Y 2 - Y 1)
      linear_combination h
    · have h : r 5 ^ 2 = (X 2 - X 3) * (Y 2 - Y 3) := hSq 5
      change r 5 ^ 2 = (X 3 - X 2) * (Y 3 - Y 2)
      linear_combination h
    · exact hSq 4
  have hCross (i : Fin 3) : fourPairs (i.castLE (by decide : 3 ≤ 6)) = (0, i.succ) := by
    fin_cases i <;> rfl
  have hApply (U V : Fin 4 → A) (hUc : (∑ i, U i) = 0) (hVc : (∑ i, V i) = 0)
      (hMom : (∑ i, U i * V i) = z ^ (2 * n) * algebraMap k A I)
      (hTr : ∀ i, R i ^ 2 = triangleEdgeProduct (U ∘ Fin.succ) (V ∘ Fin.succ) i)
      (hOuterSq : ∀ i : Fin 3, c (i.castLE (by decide : 3 ≤ 6)) ^ 2 =
        d ^ 2 * ((ρ (U 0) - ρ (U i.succ)) * (ρ (V 0) - ρ (V i.succ))))
      (w : K) (hw : w ≠ 0) (hU₀ : ρ (U 0) = 0) (hV₀ : ρ (V 0) = -3 * w)
      (hV' : ∀ i : Fin 3, ρ (V i.succ) = w ∧ ρ (U i.succ) ≠ 0)
      (hInj : Function.Injective (ρ ∘ U ∘ Fin.succ)) : Frame U V := by
    have hv : IsUnit (V 0) := by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      change ρ (V 0) ≠ 0
      rw [hV₀]
      exact mul_ne_zero (by norm_num) hw
    obtain ⟨s, u, x, y, p, q, hs, hr, hx, hy, hXrep, hYrep, hS, _⟩ :=
      infinity_star_centered_coordinates (k := k) f hf hz n U V hUc hVc hInj hv R hNonzero hTr hZeros hU
        I hI₀ hMom
    have hVec (i : Fin 3) : ρ (U i.succ) = ρ (x i) := by
      rw [hXrep, Fin.cons_succ]
      simp only [map_sub, map_mul, map_pow, hzρ, zero_pow (show 2 * n ≠ 0 by omega), zero_mul, sub_zero]
    refine ⟨s, u, x, y, p, q, d ^ 2 * (4 * w), hs, hr, hx, hy, hXrep, hYrep, hS, ?_, ?_⟩
    · intro i
      rw [hOuterSq, hU₀, hV₀, (hV' i).1, hVec]
      ring
    · exact mul_ne_zero (pow_ne_zero 2 hd) (mul_ne_zero (by norm_num) hw)
  have hOut (i : Fin 3) : c (i.castLE (by decide : 3 ≤ 6)) ^ 2 =
      d ^ 2 * ((ρ (X 0) - ρ (X i.succ)) * (ρ (Y 0) - ρ (Y i.succ))) := by
    have h := hPolSq (i.castLE (by decide : 3 ≤ 6))
    dsimp only at h
    rwa [hCross] at h
  rcases infinity_star_normalized_columns (k := k) (ρ ∘ X) (ρ ∘ Y) c (d ^ 2) (pow_ne_zero 2 hd)
    hXS hYS hLeadI hPolSq hOuter hInner pivot hpivot hVar with ⟨w, hw, h₀, h₁, hV, hInj⟩ |
      ⟨w, hw, h₀, h₁, hV, hInj⟩
  · exact Or.inl (hApply X Y hX hY hI hTriangle hOut w hw h₀ h₁ hV hInj)
  · exact Or.inr (hApply Y X hY hX (by simpa only [mul_comm (Y _)] using hI)
      (fun i => (hTriangle i).trans (triangle_edge_product_swap _ _ i))
      (fun i => by simpa only [mul_comm (ρ (Y 0) - ρ (Y i.succ))] using hOut i) w hw h₀ h₁ hV hInj)

end SaariVerification
