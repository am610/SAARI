import SaariVerification.InfinityStarGram
import SaariVerification.ProjectiveInfinitySupport

namespace SaariVerification

noncomputable section

open scoped BigOperators

private theorem map_doubledGram {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (a b c d e g : A) : f (doubledGram a b c d e g) =
      doubledGram (f a) (f b) (f c) (f d) (f e) (f g) := by
  simp only [doubledGram, map_add, map_sub, map_mul, map_pow, map_ofNat]

private theorem doubledGram_scale {F : Type*} [CommRing F] (s a b c d e g : F) :
    doubledGram (a * s) (b * s) (c * s) (d * s) (e * s) (g * s) =
      doubledGram a b c d e g * s ^ 3 := by
  unfold doubledGram
  ring

set_option maxHeartbeats 3400000 in
/-- On the infinite chart, three maximal signed-distance pole edges
form a star by the specialized planar Gram and inertia identities. -/
theorem normalized_infinite_three_poles_are_star {k K L : Type*}
    [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra K L]
    (coords : Option (Fin 6) → K) (hOne : coords none = 1) (I : k)
    (hInertia : (∑ a : Fin 6, coords (some a) ^ 2) = algebraMap k K I)
    (hGram : doubledGram (coords (some 0) ^ 2) (coords (some 1) ^ 2) (coords (some 2) ^ 2)
      (coords (some 3) ^ 2) (coords (some 4) ^ 2) (coords (some 5) ^ 2) = 0)
    {j : Option (Fin 6)} (hj : coords j ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    (hInfinite : normalizedChartResidue coords j p (projectiveChartCoordinate coords j none) = 0) :
    let F := IsLocalRing.ResidueField (Localization.AtPrime p)
    letI : DecidableEq F := Classical.decEq F
    let x (a : Fin 6) := normalizedChartResidue coords j p (projectiveChartCoordinate coords j (some a))
    let S := Finset.univ.filter (fun a : Fin 6 => x a ≠ 0)
    S.card = 3 → ∃ c : Fin 4, ∀ e ∈ S, (fourPairs e).1 = c ∨ (fourPairs e).2 = c := by
  intro F x S hCount
  letI : DecidableEq F := Classical.decEq F
  let R := projectiveChartRing k coords j
  let h := normalizedChartResidue coords j p
  letI : Algebra k F := (h.comp (algebraMap k R)).toAlgebra
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let c (a : Option (Fin 6)) : R := projectiveChartCoordinate coords j a
  let f : R →+* K := R.val.toRingHom
  have hc (a : Option (Fin 6)) : f (c a) = coords a / coords j := rfl
  have hI : (∑ a : Fin 6, c (some a) ^ 2) = algebraMap k R I * c none ^ 2 := by
    apply Subtype.ext
    change f (∑ a : Fin 6, c (some a) ^ 2) = f (algebraMap k R I * c none ^ 2)
    simp only [map_sum, map_pow, map_mul, hc, div_eq_mul_inv, mul_pow, ← Finset.sum_mul,
      hOne, one_mul, hInertia]
    rfl
  have hSum : (∑ a, x a ^ 2) = 0 := by
    have hs := congrArg h hI
    simpa only [map_sum, map_pow, map_mul, hInfinite, show h (c none) = 0 from hInfinite,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using hs
  have hG : doubledGram (c (some 0) ^ 2) (c (some 1) ^ 2) (c (some 2) ^ 2)
      (c (some 3) ^ 2) (c (some 4) ^ 2) (c (some 5) ^ 2) = 0 := by
    apply Subtype.ext
    change f (doubledGram (c (some 0) ^ 2) (c (some 1) ^ 2) (c (some 2) ^ 2)
      (c (some 3) ^ 2) (c (some 4) ^ 2) (c (some 5) ^ 2)) = f 0
    simp only [map_doubledGram, map_pow, hc, div_eq_mul_inv, mul_pow, doubledGram_scale, hGram,
      zero_mul, map_zero]
  have hG₀ : doubledGram (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) (x 3 ^ 2) (x 4 ^ 2) (x 5 ^ 2) = 0 := by
    simpa only [map_doubledGram, map_pow, map_zero] using congrArg h hG
  let M (a b : Fin 4) := ∑ e : Fin 6,
    if fourPairs e = (a, b) ∨ fourPairs e = (b, a) then x e ^ 2 else 0
  have hSym (a b : Fin 4) : M a b = M b a := by simp only [M, or_comm]
  have hEdge (e : Fin 6) : M (fourPairs e).1 (fourPairs e).2 = x e ^ 2 := by
    have hDistinct : ∀ e d : Fin 6, e ≠ d →
        ¬ (fourPairs d = ((fourPairs e).1, (fourPairs e).2) ∨
          fourPairs d = ((fourPairs e).2, (fourPairs e).1)) := by decide
    unfold M
    rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _) (fun d _ hde => if_neg (hDistinct e d hde.symm))]
    exact if_pos (Or.inl rfl)
  have hMSum : (∑ e : Fin 6, M (fourPairs e).1 (fourPairs e).2) = 0 := by
    simpa only [hEdge] using hSum
  have hMGram : doubledGram (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) = 0 := by
    change doubledGram (M (fourPairs 0).1 (fourPairs 0).2) (M (fourPairs 1).1 (fourPairs 1).2)
      (M (fourPairs 2).1 (fourPairs 2).2) (M (fourPairs 3).1 (fourPairs 3).2)
      (M (fourPairs 4).1 (fourPairs 4).2) (M (fourPairs 5).1 (fourPairs 5).2) = 0
    simpa only [hEdge] using hG₀
  have hSupport : Finset.univ.filter (fun e : Fin 6 => M (fourPairs e).1 (fourPairs e).2 ≠ 0) = S := by
    ext e
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hEdge, pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0)]
  exact hSupport ▸ three_edge_support_isStar M hSym hMGram hMSum (hSupport.symm ▸ hCount)

end

end SaariVerification
