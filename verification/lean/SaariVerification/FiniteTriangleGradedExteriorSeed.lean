import SaariVerification.FiniteTriangleSecondPlusInitialization

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 9700000 in
/-- The natural scale weights on the exterior data imply the uniform
graded bounds for the fully recovered resonant seed. -/
theorem TriangleJetSeed.ofExteriorWith_bounded {R : Type*} [CommRing R] (G : RingDegreeFiltration R)
    {c d l : ℤ} (hd : 0 ≤ d) (hc : 0 ≤ 2 * c + d) (hc₂ : -c ≤ d) (hc₄ : -3 * c ≤ 2 * d)
    (hl : 0 ≤ l) (hAngular : 2 * l - 2 * c ≤ d)
    (C : TriangleJetScalars R) (hC : TriangleJetCoefficients.BoundedScalars G C)
    (hQuarter : G.bounded C.quarter 0) (hEighth : G.bounded C.threeEighths 0)
    (x y r e : Fin 3 → R) (a b ℓ aInv bInv dInv : R)
    (hx : ∀ i, G.bounded (x i) 0) (hy : ∀ i, G.bounded (y i) 0)
    (hr : ∀ i, G.bounded (r i) 0) (he : ∀ i, G.bounded (e i) (-c))
    (ha : G.bounded a 0) (hb : G.bounded b (2 * c)) (hw : G.bounded ℓ l)
    (haInv : G.bounded aInv 0) (hbInv : G.bounded bInv (-2 * c)) (hInv : G.bounded dInv 0) :
    TriangleJetCoefficients.BoundedSeed G c d (ofExteriorWith C x y r e a b ℓ aInv bInv dInv) := by
  let B := ∑ i, x i * y i
  let S : TriangleJetSeed R :=
    { x₀ := x
      y₀ := y
      wPlus₀ := a * C.quarter
      wMinus₀ := b * C.quarter
      r₀ := r
      e₀ := e
      x₂ := fun _ => 0
      wPlus₂ := ℓ * (C.third * bInv)
      wMinus₂ := (-ℓ - B) * (C.third * aInv) }
  have hB : G.bounded B 0 := G.sum Finset.univ (fun i => x i * y i) 0
    (fun i _ => G.mul_le (hx i) (hy i) (by omega))
  have hW : G.bounded S.wPlus₂ (l - 2 * c) :=
    G.mul_le hw (G.mul_le hC.third hbInv (by omega : 0 + -2 * c ≤ -2 * c)) (by omega)
  have hV : G.bounded S.wMinus₂ l :=
    G.mul_le (G.sub (G.neg hw) (G.mono hl hB)) (G.mul_le (c := 0) hC.third haInv (by omega)) (by omega)
  have hS : TriangleJetCoefficients.BoundedSeed G c d S :=
    ⟨hx, hy, G.mul_le ha hQuarter (by omega), G.mul_le hb hQuarter (by omega), hr, he,
      fun _ => G.zero _, G.mono (by omega) hW, G.mono (by omega) hV⟩
  have hX := recoverSecondPlusWith_bounded G hd hc hc₂ hc₄ C hC hEighth dInv hInv S hS hW hV (by omega)
  exact ⟨hS.x₀, hS.y₀, hS.wPlus₀, hS.wMinus₀, hS.r₀, hS.e₀, hX, hS.wPlus₂, hS.wMinus₂⟩

end SaariVerification
