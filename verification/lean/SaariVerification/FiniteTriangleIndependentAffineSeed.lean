import SaariVerification.FiniteTriangleIndependentCheckpointData
import SaariVerification.TriangleAffineSeedSpecialization

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
noncomputable section
open TriangleJetSeed
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

private def core : TriangleJetSeed A where
  x₀ := column plusEdge
  y₀ := column minusEdge
  r₀ := reciprocals
  x₂ := 0
  e₀ := 0
  wPlus₀ := 0
  wPlus₂ := 0
  wMinus₀ := 0
  wMinus₂ := 0

private def ca := (TriangleJetScalars.ofField ℚ).map scalar
private def coefficientsAt (mu : A) (v : Fin 3 → A) :=
  recoverSecondPlusFromExteriorTerms ca core invPairing mu v

private theorem scalar_map : ca.map liftColumn = scalars := by
  have h : liftColumn.comp scalar = rational := Subsingleton.elim _ _
  have he : (fun r : ℚ => liftColumn (scalar r)) = rational := funext (DFunLike.congr_fun h)
  unfold ca scalars TriangleJetScalars.map
  simp only [Function.comp_def,congrFun he]

def affineBaseline (i : Fin 3) : A := coefficientsAt 0 0 i
def affineMoment (i : Fin 3) : A := coefficientsAt 1 0 i - affineBaseline i
def affineForce (j i : Fin 3) : A :=
  coefficientsAt 0 (fun k => if k=j then 1 else 0) i - affineBaseline i

def affineValue (mu : Frac) (v : Fin 3 → Frac) (i : Fin 3) : Frac :=
  liftColumn (affineBaseline i) + mu * liftColumn (affineMoment i) +
    ∑ j, v j * liftColumn (affineForce j i)

private theorem affineValue_eq (mu : Frac) (v : Fin 3 → Frac) (i : Fin 3) :
    recoverSecondPlusFromExteriorTerms scalars (core.map liftColumn) (liftColumn invPairing) mu v i =
      affineValue mu v i := by
  rw [← scalar_map]
  exact recoverExteriorTerms_affine_map liftColumn ca core invPairing mu v i

def initialAt (s t : Fin 7) : TriangleJetSeed Frac :=
  let h : ℚ := s.val+1
  let hi := rational h⁻¹
  exteriorInitialWith scalars conic.x conic.y conic.innerReciprocal
    (fun i => conic.exteriorFactor i*hi) conic.a ((rational h)^2*conic.bScale)
    (rational (t.val : ℚ)) conic.aInv (hi^2*conic.bScaleInv)

def affineSecondAt (s t : Fin 7) (i : Fin 3) :=
  let S := initialAt s t
  let w := TriangleJetCoefficients.fourthExteriorPositionWith scalars S
  affineValue (S.wPlus₀*w.2 + S.wPlus₂*S.wMinus₂ + w.1*S.wMinus₀)
    (fun j => (4*S.wMinus₀)*S.e₀ j^3) i

theorem seedAt_x2_affine (s t : Fin 7) (i : Fin 3) : (seedAt s t).x₂ i = affineSecondAt s t i := by
  let S := initialAt s t
  let g := liftColumn invPairing
  let w := TriangleJetCoefficients.fourthExteriorPositionWith scalars S
  let mu := S.wPlus₀*w.2 + S.wPlus₂*S.wMinus₂ + w.1*S.wMinus₀
  let f := fun j => (4*S.wMinus₀)*S.e₀ j^3
  calc
    (seedAt s t).x₂ i = S.recoverSecondPlusWith scalars g i :=
      congrArg (fun U : TriangleJetSeed Frac => U.x₂ i)
        (ofExteriorWithPrefixReplay_eq scalars conic.x conic.y conic.innerReciprocal
          (fun k => conic.exteriorFactor k * rational (((s.val : ℚ)+1)⁻¹)) conic.a
          ((rational ((s.val : ℚ)+1))^2*conic.bScale) (rational (t.val : ℚ))
          conic.aInv ((rational (((s.val : ℚ)+1)⁻¹))^2*conic.bScaleInv) conic.pairingInv)
    _ = recoverSecondPlusFromExteriorTerms scalars S g mu f i :=
      congrFun (recoverSecondPlusWith_eq_exteriorTerms scalars S g) i
    _ = recoverSecondPlusFromExteriorTerms scalars (core.map liftColumn) g mu f i :=
      congrFun (recoverExteriorTerms_onlyInner scalars S (core.map liftColumn) rfl rfl rfl g mu f) i
    _ = affineSecondAt s t i := affineValue_eq mu f i

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
