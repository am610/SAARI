import SaariVerification.InfinityAdjacentForceOrders
import SaariVerification.InfinityAdjacentTransverseChart

namespace SaariVerification

open scoped BigOperators

variable {A F : Type*} [CommRing A] [Field F]

private def circularForce (x : Fin 4 → F) (w : Fin 4 → Fin 4 → F) (a : Fin 4) : F :=
  ∑ b, (x b - x a) * w a b ^ 3

private theorem circularForce_scale (f : A →+* F) (x : Fin 4 → A) (c : F)
    (w : Fin 4 → Fin 4 → F) (a : Fin 4) :
    circularForce (fun b => c * f (x b)) w a = c * circularForce (f ∘ x) w a := by
  simp only [circularForce, Finset.mul_sum, Function.comp_apply, ← mul_sub]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem circularForce_regular (f : A →+* F) (x : Fin 4 → A) (w : Fin 4 → Fin 4 → F)
    (a : Fin 4) (hw : ∀ b, w a b ∈ f.range) : circularForce (f ∘ x) w a ∈ f.range := by
  apply f.range.sum_mem
  intro b _
  exact f.range.mul_mem (f.range.sub_mem ⟨x b, rfl⟩ ⟨x a, rfl⟩) (f.range.pow_mem (hw b) 3)

private theorem infinity_adjacent_relative_force_order {k : Type*} [Field k] [CharZero k]
    [IsLocalRing A] [Algebra k A] (f : A →+* F) {z : A} (hz₀ : f z ≠ 0)
    (hz : z ∈ IsLocalRing.maximalIdeal A) (x : Fin 4 → A) (w : Fin 4 → Fin 4 → F)
    (s : ℕ) (hs : 0 < s) (u v : Aˣ)
    (hX : IsUnit (x 1 - x 0)) (hY : x 2 - x 0 ∈ IsLocalRing.maximalIdeal A)
    (h01 : w 0 1 = f z ^ (-(s : ℤ)) * f (u : A))
    (h02 : w 0 2 = f z ^ (-(s : ℤ)) * f (v : A)) (h10 : w 1 0 = w 0 1)
    (h12 : w 1 2 ∈ f.range) (h13 : w 1 3 ∈ f.range) (h03 : w 0 3 ∈ f.range) :
    HasUniformizerOrder f z (circularForce (f ∘ x) w 1 - circularForce (f ∘ x) w 0)
      (-(3 * (s : ℤ))) := by
  let X := f ∘ x
  let R := (X 2 - X 1) * w 1 2 ^ 3 + (X 3 - X 1) * w 1 3 ^ 3 - (X 3 - X 0) * w 0 3 ^ 3
  have hTerm (a b : Fin 4) {v : F} (hv : v ∈ f.range) : (X a - X b) * v ^ 3 ∈ f.range :=
    f.range.mul_mem (f.range.sub_mem ⟨x a, rfl⟩ ⟨x b, rfl⟩) (f.range.pow_mem hv 3)
  have hR : R ∈ f.range := f.range.sub_mem (f.range.add_mem (hTerm 2 1 h12) (hTerm 3 1 h13)) (hTerm 3 0 h03)
  have hForce : circularForce X w 1 - circularForce X w 0 =
      -2 * f (x 1 - x 0) * w 0 1 ^ 3 - f (x 2 - x 0) * w 0 2 ^ 3 + R := by
    simp only [circularForce, Fin.sum_univ_four, h10, R, X, Function.comp_apply, map_sub]
    ring
  rw [hForce, h01, h02]
  exact infinity_adjacent_strong_force_order (k := k) f hz₀ hz s hs _ _ hX hY u v R hR

set_option synthInstance.maxHeartbeats 245000 in
set_option maxHeartbeats 10500000 in
/-- In a four-pole local chart with adjacent zeros, the Newtonian force
orders and the leading circular geometry exclude a transverse derivation. -/
theorem transverse_adjacent_four_poles_false
    {k : Type*} [Field k] [CharZero k] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Algebra A F] [IsFractionRing A F] [Algebra k F] [IsScalarTower k A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (d : Aˣ)
    (n s : ℕ) (hn : 0 < n) (hs : 0 < s) (u v : Aˣ)
    (ω : F) (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → F) :
    let f := algebraMap A F
    let X (a : Fin 4) := f z ^ (-(n : ℤ)) * f (x a)
    let Y (a : Fin 4) := f z ^ (-(n : ℤ)) * f (y a)
    let P (a : F) := D a + ω * a
    let M (a : F) := D a + (-ω) * a
    (∀ a, f z ^ m * D (f a) ∈ f.range) → f z ^ m * D (f z) = f (d : A) →
    IsUnit (x 1 - x 0) → x 2 - x 0 ∈ IsLocalRing.maximalIdeal A → IsUnit (x 3) → IsUnit (y 3) →
    w 0 1 = f z ^ (-(s : ℤ)) * f (u : A) → w 0 2 = f z ^ (-(s : ℤ)) * f (v : A) → w 1 0 = w 0 1 →
    w 1 2 ∈ f.range → w 1 3 ∈ f.range → w 0 3 ∈ f.range → (∀ a, w 3 a ∈ f.range) →
    (∀ a, P (P (X a)) = ∑ b, (X b - X a) * w a b ^ 3) →
    (∀ a, M (M (Y a)) = ∑ b, (Y b - Y a) * w a b ^ 3) → False := by
  intro f X Y P M hReg hTrans hX hSmall hX3 hY3 h01 h02 h10 h12 h13 h03 hW hPlus hMinus
  change (∀ a, P (P (X a)) = circularForce X w a) at hPlus
  change (∀ a, M (M (Y a)) = circularForce Y w a) at hMinus
  let p : ℤ := -(n : ℤ)
  have hp : p < 0 := by dsimp only [p]; omega
  have hF : Function.Injective f := IsFractionRing.injective A F
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hF).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z
  have hPos : HasUniformizerOrder f z (X 1 - X 0) p := by
    refine ⟨hX.unit, ?_⟩
    rw [hX.unit_spec, map_sub]
    exact (mul_sub _ _ _).symm
  have hPlusPos : HasUniformizerOrder f z (X 3) p := ⟨hX3.unit, by rw [hX3.unit_spec]⟩
  have hMinusPos : HasUniformizerOrder f z (Y 3) p := ⟨hY3.unit, by rw [hY3.unit_spec]⟩
  have hDiff (a b : F) : P (a - b) = P a - P b := by
    change D (a - b) + ω * (a - b) = _
    rw [map_sub D]
    dsimp only [P]
    ring
  have hCalc : P (P (X 1 - X 0)) = f z ^ p *
      (circularForce (f ∘ x) w 1 - circularForce (f ∘ x) w 0) := by
    rw [hDiff, hDiff, hPlus, hPlus]
    change circularForce (fun a => f z ^ p * f (x a)) w 1 -
      circularForce (fun a => f z ^ p * f (x a)) w 0 = _
    rw [circularForce_scale, circularForce_scale, mul_sub]
  have hOrder : HasUniformizerOrder f z (P (P (X 1 - X 0))) (p - 3 * (s : ℤ)) := by
    rw [hCalc, show p - 3 * (s : ℤ) = p + -(3 * (s : ℤ)) from sub_eq_add_neg _ _]
    exact (infinity_adjacent_relative_force_order (k := k) f hz₀ hzM x w s hs u v
      hX hSmall h01 h02 h10 h12 h13 h03).scale hz₀ p
  have hWeak (v : Fin 4 → A) : f z ^ (-p) *
      circularForce (fun a => f z ^ p * f (v a)) w 3 ∈ f.range := by
    rw [circularForce_scale, ← mul_assoc, ← zpow_add₀ hz₀, neg_add_cancel, zpow_zero, one_mul]
    exact circularForce_regular f v w 3 hW
  have hP : f z ^ (-p) * P (P (X 3)) ∈ f.range := (hPlus 3).symm ▸ hWeak x
  have hM : f z ^ (-p) * M (M (Y 3)) ∈ f.range := (hMinus 3).symm ▸ hWeak y
  exact infinite_transverse_circular_force_false D hz m d ω (X 1 - X 0) (X 3) (Y 3) p (3 * (s : ℤ)) hp
    (by omega) hReg hTrans hPos hPlusPos hMinusPos hOrder hP hM

end SaariVerification
