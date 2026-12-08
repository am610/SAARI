import SaariVerification.FiniteTriangleIndependentCheckpointData

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
open TriangleJetSeed TriangleJetCoefficients
noncomputable section

def recoveredFromTable (s t : Fin 7) (table : Array (Row Frac)) : Fin 3 → Frac :=
  let S := seedAt s t
  S.recoverSecondPlusFromCoefficients scalars conic.pairingInv
    (withFourthPositions scalars S (ofReplayTable table))

private theorem fixedRecovery {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (x y r e : Fin 3 → R) (a b ℓ ai bi d : R) :
    let S := ofExteriorWithPrefixReplay C x y r e a b ℓ ai bi d
    S.x₂ = S.recoverSecondPlusWith C d := by
  dsimp only
  rw [ofExteriorWithPrefixReplay_eq]
  rfl

theorem seedAt_x2_of_table (s t : Fin 7) (table : Array (Row Frac))
    (h : AgreeThrough 1 (ofReplayTable table) (calculateWith scalars (seedAt s t) 1))
    (hy : ∀ k, (localTerms scalars (seedAt s t) (ofReplayTable table) 1).y k = (ofReplayTable table).y k 2)
    (hp : (localTerms scalars (seedAt s t) (ofReplayTable table) 1).wPlus = (ofReplayTable table).wPlus 2)
    (hm : (localTerms scalars (seedAt s t) (ofReplayTable table) 1).wMinus = (ofReplayTable table).wMinus 2) :
    (seedAt s t).x₂ = recoveredFromTable s t table := by
  have hs : (seedAt s t).x₂ = (seedAt s t).recoverSecondPlusWith scalars conic.pairingInv :=
    fixedRecovery _ _ _ _ _ _ _ _ _ _ _
  exact hs.trans (recoverSecondPlusWith_of_prefix_terms scalars _ _ _ h hy hp hm)
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
