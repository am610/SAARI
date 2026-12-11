import SaariVerification.FiniteTriangleIndependentCheckpointData

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
open TriangleJetCoefficients
noncomputable section

private theorem first_same_initials {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (A B : TriangleJetSeed R) (hx : A.x₀ = B.x₀) (hy : A.y₀ = B.y₀)
    (hp : A.wPlus₀ = B.wPlus₀) (hm : A.wMinus₀ = B.wMinus₀)
    (hr : A.r₀ = B.r₀) (he : A.e₀ = B.e₀) :
    calculateWith C A 1 = calculateWith C B 1 := by
  rcases A with ⟨ax,ay,ap,am,ar,ae,ax₂,ap₂,am₂⟩
  rcases B with ⟨bx,by',bp,bm,br,be,bx₂,bp₂,bm₂⟩
  dsimp only at hx hy hp hm hr he
  subst bx; subst by'; subst bp; subst bm; subst br; subst be
  rfl

private theorem first_exterior {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (x y r e : Fin 3 → R) (a b l u ai bi d : R) :
    calculateWith C (TriangleJetSeed.ofExteriorWithPrefixReplay C x y r e a b l ai bi d) 1 =
      calculateWith C (TriangleJetSeed.ofExteriorWithPrefixReplay C x y r e a b u ai bi d) 1 :=
  first_same_initials C (TriangleJetSeed.ofExteriorWithPrefixReplay C x y r e a b l ai bi d)
    (TriangleJetSeed.ofExteriorWithPrefixReplay C x y r e a b u ai bi d) rfl rfl rfl rfl rfl rfl

/-- The first Newtonian step only reads the constant seed coefficients.
The prescribed angular value first enters the second step. -/
theorem first_independent_of_angle (s t u : Fin 7) :
    calculateWith scalars (seedAt s t) 1 = calculateWith scalars (seedAt s u) 1 := by
  unfold seedAt
  exact first_exterior scalars _ _ _ _ _ _ _ _ _ _ _

theorem reuse_first_row (s t u : Fin 7) (T U : Array (Row Frac))
    (hz : (ofReplayTable T).rowAt 0 = (ofSeed (seedAt s t)).rowAt 0)
    (he : (ofReplayTable T).rowAt 1 = (ofReplayTable U).rowAt 1)
    (hu : AgreeThrough 1 (ofReplayTable U) (calculateWith scalars (seedAt s u) 1)) :
    (ofReplayTable T).rowAt 1 = (stepWith scalars (seedAt s t) (ofReplayTable T) 0).rowAt 1 := by
  have h0 : AgreeThrough 0 (ofReplayTable T) (ofSeed (seedAt s t)) := by
    apply (agrees_iff_checked_rows _ _ _).mpr
    intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact hz
  have hn := (agrees_iff_checked_rows _ _ _).mp (stepWith_congr scalars (seedAt s t) h0) 1 le_rfl
  calc
    _ = (ofReplayTable U).rowAt 1 := he
    _ = (calculateWith scalars (seedAt s u) 1).rowAt 1 := (agrees_iff_checked_rows _ _ _).mp hu 1 le_rfl
    _ = (calculateWith scalars (seedAt s t) 1).rowAt 1 := by rw [first_independent_of_angle s u t]
    _ = _ := hn.symm

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
