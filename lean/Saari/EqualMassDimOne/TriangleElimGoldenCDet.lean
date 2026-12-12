import Saari.EqualMassDimOne.TriangleElimGoldenData
import Saari.EqualMassDimOne.TriangleElimSer
import Saari.EqualMassDimOne.TriangleCoprimeGolden

/-!
# Equal-Mass, dimension one: golden profile, truncated-series reduced determinants

The four reduced weighted Sylvester determinants (pairs `(G_3, G_4)`, `(G_3, G_5)` at the two
roots modulo `89`) certified by the truncated-series engine `Ser.dchkS` instead of the packed
integer determinant (`Prof.modChk`/`detOK`).
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
open RP ElimDet

namespace Prof
variable (Pr : Prof)

/-- **Reduction of the determinant** at the root `t`, from the heavy checks and the
truncated-series determinant check. -/
theorem det_mapS (j t : ℕ) (ht : t < Pr.roots.length) (Nb : ℕ) (hdeg : Pr.degChk j Nb = true)
    (rot : ℕ) (eM : ℕ → ℕ) (w s tG tq it sm : ℕ) (hints : List ℕ)
    (hH3 : Pr.heavy 3 = true) (hHj : Pr.heavy j = true) (cop : List ℤ)
    (hd : Ser.dchkS (Pr.W j) rot eM (Pr.abar 3 t) (Pr.abar j t) (Pr.sbar t) Pr.p w (Nb + 1) s tG tq
      it sm hints cop = true) :
    (Pr.det j).map (eval₂RingHom (Int.castRingHom (ZMod Pr.p))
        ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p)) =
      (listToPolyInt cop).map (Int.castRingHom (ZMod Pr.p)) := by
  simp only [heavy, Bool.and_eq_true] at hH3 hHj
  have hr3 := hH3.2
  have hrj := hHj.2
  refine Ser.dchkS_sound (W := Pr.W j)
    (mapRingHom (eval₂RingHom (Int.castRingHom (ZMod Pr.p)) ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p)))
    (fun k => biP (Pr.Ac 3 k)) (fun k => biP (Pr.Ac j k)) (fun i => biP (Pr.S i))
    (fun k hk => by
      rw [coe_mapRingHom, map_biP_redP,
        of_decide_eq_true (allC_spec (allC_spec hr3 t ht) k (Nat.lt_succ_of_le hk))])
    (fun k hk => by
      rw [coe_mapRingHom, map_biP_redP,
        of_decide_eq_true (allC_spec (allC_spec hrj t ht) k (Nat.lt_succ_of_le hk))])
    (fun i _ => by rw [coe_mapRingHom, map_biP_redP]; rfl) hints cop ?_ hd
  rw [coe_mapRingHom]
  refine lt_of_le_of_lt (degree_map_le.trans degree_le_natDegree) ?_
  have := Pr.natDegree_det_le j Nb hdeg
  exact_mod_cast Nat.lt_succ_of_le this

/-- **Reduction of the scaled determinant** at the root `t`. -/
theorem map_scaled_detS (j t : ℕ) (ht : t < Pr.roots.length) (Nb : ℕ)
    (hdeg : Pr.degChk j Nb = true) (rot : ℕ) (eM : ℕ → ℕ) (w s tG tq it sm : ℕ) (hints : List ℕ)
    (cop : List ℤ) (lam : ℤ) (c : ℤ[X]) (ρ : ZMod Pr.p)
    (hρ : ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p) = ρ)
    (hH3 : Pr.heavy 3 = true) (hHj : Pr.heavy j = true)
    (hd : Ser.dchkS (Pr.W j) rot eM (Pr.abar 3 t) (Pr.abar j t) (Pr.sbar t) Pr.p w (Nb + 1) s tG tq
      it sm hints (cop.map (lam * ·)) = true)
    (hu : c.eval₂ (Int.castRingHom (ZMod Pr.p)) ρ * (lam : ZMod Pr.p) = 1) :
    (C c * Pr.det j).map (eval₂RingHom (Int.castRingHom (ZMod Pr.p)) ρ) =
      (listToPolyInt cop).map (Int.castRingHom (ZMod Pr.p)) := by
  subst hρ
  rw [Polynomial.map_mul, Polynomial.map_C,
    Pr.det_mapS j t ht Nb hdeg rot eM w s tG tq it sm hints hH3 hHj _ hd,
    listToPolyInt_map_mul, Polynomial.map_mul, Polynomial.map_C, ← mul_assoc, ← C_mul,
    coe_eval₂RingHom, eq_intCast, hu, C_1, one_mul]

end Prof

namespace GoldenData

set_option maxRecDepth 1000000

/-- Exponent bounds of the slack tables. -/
def eMS (i : ℕ) : ℕ := ([5,5,33,10,33,32,33,2] : List ℕ).getD i 0

/-- Pivot rows of the elimination, pair `(G_3, G_4)`. -/
def hints4 : List ℕ := [14, 14, 15, 16, 16, 16, 0, 3, 6, 6, 6, 6, 6, 6, 1, 5, 4, 2, 1, 0, 1, 0]

/-- Pivot rows of the elimination, pair `(G_3, G_5)`. -/
def hints5 : List ℕ := [14, 14, 14, 16, 16, 16, 0, 3, 6, 6, 6, 6, 6, 6, 1, 5, 4, 2, 1, 0, 1, 0]

/-- The truncated-series determinant check of the pair `(G_3, G_4)` at the root `t`. -/
def dS4 (t : ℕ) (cop : List ℤ) : Bool :=
  Ser.dchkS (prof.W 4) 8 eMS (prof.abar 3 t) (prof.abar 4 t) (prof.sbar t) prof.p 64 (2304 + 1) 40
    17 24 12 127 hints4 cop

/-- The truncated-series determinant check of the pair `(G_3, G_5)` at the root `t`. -/
def dS5 (t : ℕ) (cop : List ℤ) : Bool :=
  Ser.dchkS (prof.W 5) 8 eMS (prof.abar 3 t) (prof.abar 5 t) (prof.sbar t) prof.p 64 (2480 + 1) 40
    17 24 12 127 hints5 cop

theorem dS4_0 : dS4 0 ((goldenCopF 0).map (63 * ·)) = true := by decide +kernel
theorem dS4_1 : dS4 1 ((goldenCopF 1).map (63 * ·)) = true := by decide +kernel
theorem dS5_0 : dS5 0 ((goldenCopG 0).map (38 * ·)) = true := by decide +kernel
theorem dS5_1 : dS5 1 ((goldenCopG 1).map (38 * ·)) = true := by decide +kernel

end GoldenData
end Elim
end Saari.EqualMass
