import SaariVerification.FiniteTrianglePhysicalJetMultipliers
import SaariVerification.FiniteTrianglePrefixReplay

namespace SaariVerification.TriangleExteriorPolynomialData

open TriangleCoefficient

variable {R : Type*} [CommRing R]

/-- Evaluate a cleared Newtonian potential jet from shape-and-slope data
using the finite coefficient table. The same replay accepts both profiles. -/
def physicalReplay (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (h hi w : R) (j : ℕ) : R :=
  let seed := TriangleJetSeed.ofExteriorWithPrefixReplay C P.x P.y P.innerReciprocal
    (fun i => P.exteriorFactor i * hi) P.a (h^2 * P.bScale) w
    P.aInv (hi^2 * P.bScaleInv) P.pairingInv
  h^(j+1) * (TriangleJetCoefficients.ofReplayTable
    (TriangleJetCoefficients.calculateWithReplayTable C seed (j+1))).potentialCoeff j

theorem map_physicalReplay {K : Type*} [Field K] (f : R →+* K) (C : TriangleJetScalars R)
    (P : TriangleExteriorPolynomialData R) (h hi w : R) (q : K) (x y z : Fin 3 → K)
    (hh : f h ≠ 0) (hi' : f hi = (f h)⁻¹)
    (hP : P.mapValues f = conicFieldData x y z q)
    (hC : TriangleJetScalars.AgreeThrough 7 (C.map f) (TriangleJetScalars.ofField K))
    (j : ℕ) (hj : j+1 ≤ 7) :
    f (physicalReplay C P h hi w j) = (f h)^(j+1) *
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x y z q (f h) (f w)) (j+1)).potentialCoeff j := by
  let u := Units.mk0 (f h) hh
  have he := clearedPotential_eval₂_of_conic f u (f w) q C P x y z hP hC j hj
  rw [P.clearedPotential_eval₂ f u (f w) C j] at he
  rw [physicalReplay, map_mul, map_pow, TriangleJetCoefficients.potentialCoeff_replayWith_ring_eq,
    TriangleJetCoefficients.map_potentialCoeff, TriangleJetCoefficients.map_calculateWith,
    TriangleJetSeed.ofExteriorWithPrefixReplay_eq, TriangleJetSeed.map_ofExteriorWith]
  change (f h)^(j+1) * (TriangleJetCoefficients.calculateWith (C.map f)
    (TriangleJetSeed.ofExteriorWith (C.map f) _ _ _ (f ∘ (fun i => P.exteriorFactor i * hi))
    _ (f (h^2 * P.bScale)) _ _ (f (hi^2 * P.bScaleInv)) _) _).potentialCoeff j = _
  have hExt : (f ∘ (fun i => P.exteriorFactor i * hi)) = (fun i => f (P.exteriorFactor i) * (f h)⁻¹) := by
    funext i
    simp only [Function.comp_apply, map_mul, hi']
  rw [hExt, map_mul, map_pow, map_mul, map_pow, hi', inv_pow]
  exact he

end SaariVerification.TriangleExteriorPolynomialData

namespace SaariVerification.PhysicalJetGrid

open TriangleCoefficient

variable {R : Type} [CommRing R]

/-- Arithmetic certificate for one potential order in a ring representing
the shape, the slope and the inverses needed for the conic data. -/
def ReplayCells (m : Bool) (i : Fin 4) (ν : ℚ →+* R) (a q c : R) (P : TriangleExteriorPolynomialData R) : Prop :=
  ∀ s t : Fin 7,
    let h : ℚ := s.val+1
    let w := ν (t.val : ℚ)
    c * P.physicalReplay ((TriangleJetScalars.ofField ℚ).map ν) (ν h) (ν h⁻¹) w (i.val+2) =
      (ν h)^(i.val%2) * archive m i a q (ν h) w

def ReplayCellsOn (region : Fin 7 → Fin 7 → Prop) (m : Bool) (i : Fin 4) (ν : ℚ →+* R) (a q c : R) (P : TriangleExteriorPolynomialData R) : Prop :=
  ∀ s t : Fin 7, region s t →
    let h : ℚ := s.val+1
    let w := ν (t.val : ℚ)
    c * P.physicalReplay ((TriangleJetScalars.ofField ℚ).map ν) (ν h) (ν h⁻¹) w (i.val+2) =
      (ν h)^(i.val%2) * archive m i a q (ν h) w

theorem checks_of_replay_on (region : Fin 7 → Fin 7 → Prop) (m : Bool) (i : Fin 4) (ν : ℚ →+* R) (root slope c : R)
    (P : TriangleExteriorPolynomialData R) (cells : ReplayCellsOn region m i ν root slope c P)
    (specialize : ∀ (K : Type) [Field K] [CharZero K] (a q : K),
      (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0 →
      let p := terminalColumns m a
      ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
      ∃ f : R →+* K, f root = a ∧ f slope = q ∧ P.mapValues f = conicFieldData p.1 p.2.1 p.2.2 q) : ChecksOn region m i := by
  intro K _ _ a q ha p hg
  obtain ⟨f,hroot,hslope,hP⟩ := specialize K a q ha hg
  refine ⟨f c,?_⟩
  intro s t hs h w j
  let z : ℚ := s.val+1
  let C := (TriangleJetScalars.ofField ℚ).map ν
  have hRat : f.comp ν = Rat.castHom K := Subsingleton.elim _ _
  have hc (v : ℚ) : f (ν v) = (Rat.castHom K) v := DFunLike.congr_fun hRat v
  have hz : f (ν z) = h := by simp [hc,h,z]
  have hw : f (ν (t.val : ℚ)) = w := by simp [hc,w]
  have hh : f (ν z) ≠ 0 := by rw [hz]; dsimp [h]; exact_mod_cast Nat.succ_ne_zero s.val
  have hi : f (ν z⁻¹) = (f (ν z))⁻¹ := by rw [hc, hc, map_inv₀]
  have hMap : C.map f = TriangleJetScalars.ofField K := by
    change (TriangleJetScalars.ofField ℚ).map (f.comp ν) = _
    rw [hRat]
    simp only [TriangleJetScalars.map, TriangleJetScalars.ofField, Function.comp_def, map_div₀, map_one,
      map_ofNat, map_mul, map_add, map_sub, map_natCast]
  have hC : TriangleJetScalars.AgreeThrough 7 (C.map f) (TriangleJetScalars.ofField K) := by
    rw [hMap]
    exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  have he := P.map_physicalReplay f C (ν z) (ν z⁻¹) (ν (t.val : ℚ)) q p.1 p.2.1 p.2.2 hh hi hP hC j (by dsimp [j]; omega)
  rw [hz, hw] at he
  have hd := congrArg f (cells s t hs)
  change f (c * P.physicalReplay C (ν z) (ν z⁻¹) (ν (t.val : ℚ)) j) =
      f ((ν z)^(i.val%2) * archive m i root slope (ν z) (ν (t.val : ℚ))) at hd
  simpa only [map_mul, map_pow, he, map_archive, hroot, hslope, hz, hw, archive_eq] using hd

theorem checks_of_replay (m : Bool) (i : Fin 4) (ν : ℚ →+* R) (root slope c : R)
    (P : TriangleExteriorPolynomialData R) (cells : ReplayCells m i ν root slope c P)
    (specialize : ∀ (K : Type) [Field K] [CharZero K] (a q : K),
      (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0 →
      let p := terminalColumns m a
      ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
      ∃ f : R →+* K, f root = a ∧ f slope = q ∧ P.mapValues f = conicFieldData p.1 p.2.1 p.2.2 q) : Checks m i := by
  have onGrid := checks_of_replay_on (fun _ _ => True) m i ν root slope c P (fun s t _ => cells s t) specialize
  intro K _ _ a q ha p hg
  obtain ⟨d,hd⟩ := onGrid K a q ha hg
  exact ⟨d,fun s t => hd s t trivial⟩

end SaariVerification.PhysicalJetGrid
