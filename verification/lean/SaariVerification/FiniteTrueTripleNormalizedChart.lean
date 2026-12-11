import SaariVerification.FiniteLaurentNewtonianCoefficientMap
import SaariVerification.FiniteTrueTripleStandardization
import SaariVerification.FiniteTrueTripleNormalizedResidues
import Mathlib.FieldTheory.AlgebraicClosure

namespace SaariVerification

open PowerSeries
open scoped LaurentSeries PowerSeries

/-- The remaining true-triple obstruction in its normalized
cube-root time chart. -/
def NormalizedTrueTripleJetObstruction : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (a I J U : K),
    I = 3 / 4 → a ^ 2 = 3 / 2 →
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation K K K)
    ∀ (S : FiniteLaurentNewtonianSystem K K D I J U) (P : FiniteLaurentNewtonianSystem.CenteredTrueTriple S),
      P.m = 1 → constantCoeff K (P.u 0 : K⟦X⟧) = 1 →
      constantCoeff K (P.x 1) - constantCoeff K (P.x 0) = 1 →
      (∀ i, constantCoeff K (P.x i) = constantCoeff K (P.y i)) → False

namespace FiniteLaurentNewtonianSystem

noncomputable section

set_option maxRecDepth 4500 in
set_option maxHeartbeats 11500000 in
/-- Every finite true triple lifts to its algebraic closure and
descends to the normalized cube-root chart. -/
theorem true_triple_false_of_normalized_obstruction (hObstruction : NormalizedTrueTripleJetObstruction)
    {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (hN : 0 < N) (a : K) (ha : a ≠ 0) (I J U : k) (hI : I ≠ 0) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      (∀ i : Fin 3, ρ (S.x i.succ) = ρ (S.x 1)) →
      (∀ i : Fin 3, ρ (S.y i.succ) = ρ (S.y 1)) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) → False := by
  intro t ρ D S hX hY hE
  let M := AlgebraicClosure K
  let f := algebraMap K M
  letI : Algebra k M := (f.comp (algebraMap k K)).toAlgebra
  letI : CharZero M := Algebra.charZero_of_charZero K M
  let φ : K →ₐ[k] M := { toRingHom := f, commutes' := fun _ => rfl }
  obtain ⟨T, hPos, hLen⟩ := exists_coefficient_map φ (N : ℤ) a I J U S
  have hMap (v : K⟦X⟧) : constantCoeff M (PowerSeries.map φ.toRingHom v) = φ (ρ v) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    rfl
  have hx (i : Fin 3) : constantCoeff M (T.x i.succ) = constantCoeff M (T.x 1) := by
    rw [(hPos i.succ).1, (hPos 1).1, hMap, hMap, hX]
  have hy (i : Fin 3) : constantCoeff M (T.y i.succ) = constantCoeff M (T.y 1) := by
    rw [(hPos i.succ).2, (hPos 1).2, hMap, hMap, hY]
  have he (i : Fin 3) : IsUnit (T.length 0 i.succ) := by
    rw [hLen]
    exact (hE i).map (PowerSeries.map φ.toRingHom)
  have ha' : φ a ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr ha
  obtain ⟨P, V, Q, _, hQ, _, _⟩ := exists_compressed_true_triple N hN (φ a) ha' I J U T hx hy he
  obtain ⟨h, a', W, R, hI', ha', hR, hβ, hDiff, hCols⟩ :=
    exists_standardized_true_triple (φ a * (P.m : M)) I J U hI V Q hQ
  exact hObstruction M a' _ _ _ hI' ha' W R hR hβ hDiff hCols

end

end FiniteLaurentNewtonianSystem

end SaariVerification
