import Saari.EqualMassDimOne.TriangleGauge3

/-!
# Equal-Mass: gauge-dilated columns and jets of a `TriJet` (`0 sorry`)
-/

open scoped LaurentSeries
set_option linter.unusedSectionVars false

namespace Saari.EqualMass
namespace FiniteInertialLaurentModel

variable {K : Type*} [Field K] [CharZero K]

/-- Reciprocal-jet dilation with an arbitrary scale `s` (no interior hypothesis). -/
theorem rExtJet_dil' (I I' : TriInit K) (q h q' h' : K) (X X' Y Y' : Fin 3 → ℕ → K)
    (Wp Wp' Wm Wm' : ℕ → K) (s b : K) (hs : s ≠ 0) (i : Fin 3)
    (hL : extLead I'.X0 q' h' i = s⁻¹ * extLead I.X0 q h i)
    (hS0 : SExt X Y Wp Wm i 0 ≠ 0)
    (hS : SExt X' Y' Wp' Wm' i = triangleDilation (s^2) b (SExt X Y Wp Wm i)) :
    rExtJet I' q' h' X' Y' Wp' Wm' i = triangleDilation s⁻¹ b (rExtJet I q h X Y Wp Wm i) := by
  funext n
  show triangleReciprocalJet (extLead I'.X0 q' h' i) (SExt X' Y' Wp' Wm' i) n
    = triangleDilation s⁻¹ b
        (triangleReciprocalJet (extLead I.X0 q h i) (SExt X Y Wp Wm i)) n
  rw [hL, hS]
  exact triangleReciprocalJet_dilation hS0 hs (extLead I.X0 q h i) b n

/-- `SInt` at order zero is the leading squared length. -/
lemma TriJet.SInt_zero (T : TriJet K) (e : Fin 3) : SInt T.X T.Y e 0 = T.I.S0 e := by
  unfold SInt
  rw [cauchySeq_zero_eq]
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
    (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl <;>
    simp [edgeHi, edgeLo, TriInit.S0, TriInit.dX, TriInit.dY, T.hX0f, T.hY0f]

/-! ## The gauge columns -/

/-- Interior plus column in the gauge. -/
def TriJet.gX (T : TriJet K) (x z : K) : Fin 3 → ℕ → K :=
  fun i n => triangleDilation x⁻¹ ((z⁻¹)^3) (T.X i) n

/-- Shifted interior minus column in the gauge. -/
def TriJet.gY (T : TriJet K) (x z : K) : Fin 3 → ℕ → K :=
  fun i n => triangleDilation (x * z^2) ((z⁻¹)^3) (T.Y i) n

/-- Exterior plus column in the gauge. -/
def TriJet.gWp (T : TriJet K) (x z : K) : ℕ → K :=
  triangleDilation x⁻¹ ((z⁻¹)^3) T.Wp

/-- Exterior minus column in the gauge. -/
def TriJet.gWm (T : TriJet K) (x z : K) : ℕ → K :=
  triangleDilation (x * z^8) ((z⁻¹)^3) T.Wm

lemma gauge_hb2 (x z : K) (hz : z ≠ 0) : (x * z^8) * ((z⁻¹)^3)^2 = x * z^2 := by
  field_simp

lemma TriJet.gY_eq (T : TriJet K) (x z : K) (hz : z ≠ 0) :
    T.gY x z = fun i n => triangleDilation ((x * z^8) * ((z⁻¹)^3)^2) ((z⁻¹)^3) (T.Y i) n := by
  funext i n
  rw [gauge_hb2 x z hz]
  rfl

lemma TriJet.SInt_gauge (T : TriJet K) (x z : K) (hx : x ≠ 0) (e : Fin 3) :
    SInt (T.gX x z) (T.gY x z) e = triangleDilation (z^2) ((z⁻¹)^3) (SInt T.X T.Y e) := by
  have h := SInt_dil x⁻¹ (x * z^2) ((z⁻¹)^3) T.X T.Y e
  rw [show x⁻¹ * (x * z^2) = z^2 by field_simp] at h
  exact h

lemma TriJet.SExt_gauge (T : TriJet K) (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) (i : Fin 3) :
    SExt (T.gX x z) (T.gY x z) (T.gWp x z) (T.gWm x z) i =
      triangleDilation ((z^4)^2) ((z⁻¹)^3) (SExt T.X T.Y T.Wp T.Wm i) := by
  have hb : ((z⁻¹)^3 : K) ≠ 0 := pow_ne_zero 3 (inv_ne_zero hz)
  have h := SExt_dil x⁻¹ (x * z^8) 0 ((z⁻¹)^3) T.X T.Y T.Wp T.Wm i hb
  rw [show x⁻¹ * (x * z^8) = (z^4)^2 by field_simp] at h
  rw [T.gY_eq x z hz]
  exact h

lemma TriJet.rInt_gauge (T : TriJet K) (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) (e : Fin 3) :
    rIntJet (T.I.gauge x z) (T.gX x z) (T.gY x z) e =
      triangleDilation z⁻¹ ((z⁻¹)^3) (rIntJet T.I T.X T.Y e) :=
  rIntJet_dil T.I (T.I.gauge x z) T.X (T.gX x z) T.Y (T.gY x z) z ((z⁻¹)^3) hz
    (fun e => TriInit.gauge_zOf T.I x z e) e
    (by rw [T.SInt_zero]; exact T.hS0 e) (T.SInt_gauge x z hx e)

lemma TriJet.rExt_gauge (T : TriJet K) (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) (i : Fin 3) :
    rExtJet (T.I.gauge x z) T.q (z^4 * T.h) (T.gX x z) (T.gY x z) (T.gWp x z) (T.gWm x z) i =
      triangleDilation (z^4)⁻¹ ((z⁻¹)^3) (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm i) :=
  rExtJet_dil' T.I (T.I.gauge x z) T.q T.h T.q (z^4 * T.h) T.X (T.gX x z) T.Y (T.gY x z)
    T.Wp (T.gWp x z) T.Wm (T.gWm x z) (z^4) ((z⁻¹)^3) (pow_ne_zero 4 hz) i
    (extLead_gauge T.I.X0 T.q T.h x z hx i) (T.hSext0 i) (T.SExt_gauge x z hx hz i)

end FiniteInertialLaurentModel
end Saari.EqualMass
