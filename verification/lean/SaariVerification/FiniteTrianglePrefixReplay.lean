import SaariVerification.FiniteTriangleModularPotentialReplay

namespace SaariVerification.TriangleJetSeed

/-- The second plus column uses the first two orders and the two fourth
exterior positions. Keep the second-order reciprocals unevaluated. -/
def ofExteriorWithPrefixReplay {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (x y r e : Fin 3 → R) (a b ℓ aInv bInv dInv : R) : TriangleJetSeed R :=
  let S := exteriorInitialWith C x y r e a b ℓ aInv bInv
  let P := TriangleJetCoefficients.stepWith C S
    (TriangleJetCoefficients.ofReplayTable (TriangleJetCoefficients.calculateWithReplayTable C S 1)) 1
  let W := TriangleJetCoefficients.fourthExteriorPositionWith C S
  let T : TriangleJetCoefficients R :=
    { P with
      wPlus := fun j => if j = 4 then W.1 else P.wPlus j
      wMinus := fun j => if j = 4 then W.2 else P.wMinus j }
  { S with x₂ := S.recoverSecondPlusFromCoefficients C dInv T }

theorem ofExteriorWithPrefixReplay_eq {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (x y r e : Fin 3 → R) (a b ℓ aInv bInv dInv : R) :
    ofExteriorWithPrefixReplay C x y r e a b ℓ aInv bInv dInv =
      ofExteriorWith C x y r e a b ℓ aInv bInv dInv := by
  let S := exteriorInitialWith C x y r e a b ℓ aInv bInv
  let P := TriangleJetCoefficients.stepWith C S
    (TriangleJetCoefficients.ofReplayTable (TriangleJetCoefficients.calculateWithReplayTable C S 1)) 1
  let Q := TriangleJetCoefficients.calculateWith C S 4
  let W := TriangleJetCoefficients.fourthExteriorPositionWith C S
  let T : TriangleJetCoefficients R :=
    { P with
      wPlus := fun j => if j = 4 then W.1 else P.wPlus j
      wMinus := fun j => if j = 4 then W.2 else P.wMinus j }
  have hP : TriangleJetCoefficients.AgreeThrough 2 P (TriangleJetCoefficients.calculateWith C S 2) :=
    TriangleJetCoefficients.stepWith_congr C S (TriangleJetCoefficients.calculateWithReplayTable_agrees C S 1)
  have hQ := TriangleJetCoefficients.calculateWith_agrees_earlier C S (m := 2) (n := 4) (by decide)
  have hPrefix : TriangleJetCoefficients.AgreeThrough 2 T Q := by
    refine ⟨fun i j hj => (hP.x i j hj).trans (hQ.x i j hj).symm,
      fun i j hj => (hP.y i j hj).trans (hQ.y i j hj).symm, ?_, ?_,
      fun i j hj => (hP.r i j hj).trans (hQ.r i j hj).symm,
      fun i j hj => (hP.e i j hj).trans (hQ.e i j hj).symm⟩
    · intro j hj
      change (if j = 4 then W.1 else P.wPlus j) = Q.wPlus j
      rw [if_neg (by omega)]
      exact (hP.wPlus j hj).trans (hQ.wPlus j hj).symm
    · intro j hj
      change (if j = 4 then W.2 else P.wMinus j) = Q.wMinus j
      rw [if_neg (by omega)]
      exact (hP.wMinus j hj).trans (hQ.wMinus j hj).symm
  have hFourth := TriangleJetCoefficients.calculateWith_fourthExteriorPosition C S
  have hPlus : T.wPlus 4 = Q.wPlus 4 := (congrArg Prod.fst hFourth).symm
  have hMinus : T.wMinus 4 = Q.wMinus 4 := (congrArg Prod.snd hFourth).symm
  have he := S.recoverSecondPlusFromCoefficients_eq_of_prefix C dInv hPrefix hPlus hMinus
  have hSeed : ({ S with x₂ := fun _ => 0 } : TriangleJetSeed R) = S := rfl
  change { S with x₂ := S.recoverSecondPlusFromCoefficients C dInv T } =
    { S with x₂ := (S.recoverSecondPlusFromCoefficients C dInv
      (TriangleJetCoefficients.calculateWith C { S with x₂ := fun _ => 0 } 4)) }
  rw [hSeed, he]

end SaariVerification.TriangleJetSeed
