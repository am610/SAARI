import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Basic

namespace SaariVerification

open Polynomial

theorem isAlgebraic_in_algebraMap_range {k K : Type*} [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] {x : K} (hx : IsAlgebraic k x) :
    x ∈ (algebraMap k K).range := by
  let E := IntermediateField.adjoin k ({x} : Set K)
  letI : Algebra.IsAlgebraic k E := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have hE : E = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic E
  have h : x ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_singleton x)
  rw [hE] at h
  exact IntermediateField.mem_bot.mp h

theorem eval₂RingHom_injective_of_not_ground {k K : Type*} [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] (x : K) (hx : x ∉ (algebraMap k K).range) :
    Function.Injective (eval₂RingHom (algebraMap k K) x) := by
  have ht : Transcendental k x := fun h => hx (isAlgebraic_in_algebraMap_range h)
  exact transcendental_iff_injective.mp ht

end SaariVerification
