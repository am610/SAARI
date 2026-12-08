import SaariVerification.FiniteTriangleIndependentCheckpointData

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
noncomputable section

def explicitSeedAt (s t : Fin 7) : TriangleJetSeed Frac :=
  let h : ℚ := s.val+1
  let hi := rational h⁻¹
  TriangleJetSeed.ofExteriorWithExplicitPrefix scalars conic.x conic.y conic.innerReciprocal
    (fun i => conic.exteriorFactor i*hi) conic.a ((rational h)^2*conic.bScale) (rational (t.val : ℚ))
    conic.aInv (hi^2*conic.bScaleInv) conic.pairingInv

theorem seedAt_eq_explicit (s t : Fin 7) : seedAt s t = explicitSeedAt s t :=
  (TriangleJetSeed.ofExteriorWithPrefixReplay_eq _ _ _ _ _ _ _ _ _ _ _).trans
    (TriangleJetSeed.ofExteriorWithExplicitPrefix_eq _ _ _ _ _ _ _ _ _ _ _).symm

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
