import SaariVerification.RectangleClearedTable

namespace SaariVerification.RectangleCoefficientState

theorem clearedTableInertia_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (D : R) (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) (n : ℕ) :
    f ((computeClearedTable D x v c n).toState.clearedInertiaCoefficient D n) =
      clearedInertiaCoefficient (f D)
        (computeClearedTable (f D) (fun j i => f (x j i)) (fun j i => f (v j i)) (c.map f) n).toState n := by
  simp only [computeClearedTable_toState, clearedInertiaCoefficient_map, computeCleared_map]

end SaariVerification.RectangleCoefficientState
