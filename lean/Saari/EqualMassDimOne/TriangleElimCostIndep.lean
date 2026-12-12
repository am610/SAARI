import Saari.EqualMassDimOne.TriangleElimIndepLink
import Saari.EqualMassDimOne.TriangleElimSer

/-!
# Equal-Mass, dimension one: the independent elimination link from truncated-series
determinant checks

Same statement as `indepElimLink_of_checks`, with the 24 reduced determinants certified by the
truncated-series engine `Ser.dchkS` (residues modulo `389` in 64-bit slots, modulo `u^(deg+1)`)
instead of the integer Bareiss engine `DetI.dchk`.
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
open RP ElimDet Cert

namespace Prof
variable (Pr : Prof) (X : IX)

/-- **Reduction of the determinant** at the root `t`, from the heavy checks and the
truncated-series determinant check. -/
theorem detI_mapS (j t : ℕ) (ht : t < Pr.roots.length) (Nb : ℕ) (hdeg : Pr.degChk j Nb = true)
    (rot : ℕ) (eM : ℕ → ℕ) (w s tG tq it sm : ℕ) (hints : List ℕ)
    (hH3 : Pr.heavyI X 3 = true) (hHj : Pr.heavyI X j = true) (cop : List ℤ)
    (hd : Ser.dchkS (Pr.W j) rot eM (Pr.abar 3 t) (Pr.abar j t) (Pr.sbar t) Pr.p w (Nb + 1) s tG tq
      it sm hints cop = true) :
    (Pr.detI X j).map (eval₂RingHom (Int.castRingHom (ZMod Pr.p))
        ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p)) =
      (listToPolyInt cop).map (Int.castRingHom (ZMod Pr.p)) := by
  refine Ser.dchkS_sound (W := Pr.W j)
    (mapRingHom (eval₂RingHom (Int.castRingHom (ZMod Pr.p)) ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p)))
    (fun k => biP (Pr.AcI X 3 k)) (fun k => biP (Pr.AcI X j k)) (fun i => biP (Pr.S i))
    (fun k hk => by rw [coe_mapRingHom]; exact Pr.redI X hH3 hk ht)
    (fun k hk => by rw [coe_mapRingHom]; exact Pr.redI X hHj hk ht)
    (fun i _ => by rw [coe_mapRingHom, map_biP_redP]; rfl) hints cop ?_ hd
  rw [coe_mapRingHom]
  refine lt_of_le_of_lt (degree_map_le.trans degree_le_natDegree) ?_
  have := Pr.natDegree_detI_le X j Nb hdeg
  exact_mod_cast Nat.lt_succ_of_le this

/-- **Reduction of the scaled determinant** at the root `t`. -/
theorem map_scaled_detIS (j t : ℕ) (ht : t < Pr.roots.length) (Nb : ℕ)
    (hdeg : Pr.degChk j Nb = true) (rot : ℕ) (eM : ℕ → ℕ) (w s tG tq it sm : ℕ) (hints : List ℕ)
    (cop : List ℤ) (lam : ℤ) (c : ℤ[X]) (ρ : ZMod Pr.p)
    (hρ : ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p) = ρ)
    (hH3 : Pr.heavyI X 3 = true) (hHj : Pr.heavyI X j = true)
    (hd : Ser.dchkS (Pr.W j) rot eM (Pr.abar 3 t) (Pr.abar j t) (Pr.sbar t) Pr.p w (Nb + 1) s tG tq
      it sm hints (cop.map (lam * ·)) = true)
    (hu : c.eval₂ (Int.castRingHom (ZMod Pr.p)) ρ * (lam : ZMod Pr.p) = 1) :
    (C c * Pr.detI X j).map (eval₂RingHom (Int.castRingHom (ZMod Pr.p)) ρ) =
      (listToPolyInt cop).map (Int.castRingHom (ZMod Pr.p)) := by
  subst hρ
  rw [Polynomial.map_mul, Polynomial.map_C,
    Pr.detI_mapS X j t ht Nb hdeg rot eM w s tG tq it sm hints hH3 hHj _ hd,
    listToPolyInt_map_mul, Polynomial.map_mul, Polynomial.map_C, ← mul_assoc, ← C_mul,
    coe_eval₂RingHom, eq_intCast, hu, C_1, one_mul]

end Prof

namespace IndepData

/-- Exponent bounds of the slack tables. -/
def eMS (i : ℕ) : ℕ := ([5,5,10,33,33,33,2] : List ℕ).getD i 0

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
  Ser.dchkS (prof.W 5) 8 eMS (prof.abar 3 t) (prof.abar 5 t) (prof.sbar t) prof.p 64 (2496 + 1) 40
    17 24 12 127 hints5 cop

end IndepData

open DetI IndepData FiniteInertialLaurentModel

section Link
variable {K : Type*} [Field K] [CharZero K]

lemma indep_roots_length : prof.roots.length = 12 := rfl

/-- **The independent elimination link** from the march link and the kernel checks
(truncated-series determinants). -/
theorem indepElimLink_of_checksS (h3 : prof.heavyI ix 3 = true) (h4 : prof.heavyI ix 4 = true)
    (h5 : prof.heavyI ix 5 = true)
    (hd4 : ∀ t : Fin 12, dS4 t ((indepCopF t).map (173 * ·)) = true)
    (hd5 : ∀ t : Fin 12, dS5 t ((indepCopG t).map (382 * ·)) = true)
    (H : IndepFVanish K) : FiniteInertialLaurentModel.IndepElimLink K := by
  intro T a ha hI
  have hx : a ^ prof.P.length + lev a (prof.P.map (Int.cast : ℤ → K)) = 0 := by
    show a ^ 12 + lev a ([1, 6, 13, 10, -5, -14, -13, -14, -5, 10, 13, 6].map (Int.cast : ℤ → K)) = 0
    simp only [lev, List.map_cons, List.map_nil]
    push_cast
    linear_combination ha
  have hs := indep_boundary T a ha hI
  have hF := H T a ha hI
  have hS := wOK_all
  simp only [Bool.and_eq_true] at hS
  obtain ⟨⟨⟨hS2, hS3⟩, hS4⟩, hS5⟩ := hS
  have hW := wok
  rw [Bool.and_eq_true] at hW
  refine ⟨C (C 9) * prof.detI ix 4, C (C 111) * prof.detI ix 5, 9 * T.q,
    prof.natDegree_scaled_detI_le ix 4 2304 _ deg4, prof.natDegree_scaled_detI_le ix 5 2496 _ deg5,
    ?_, ?_, ?_, ?_⟩
  · intro i
    exact prof.map_scaled_detIS ix 4 i.1 (by rw [indep_roots_length]; exact i.2) 2304 deg4 8 eMS
      64 40 17 24 12 127 hints4 (indepCopF i) 173 (C 9) (independentTriangleRoots i) (indep_root i)
      h3 h4 (hd4 i) (indep_unit _ _ _ (by decide))
  · intro i
    exact prof.map_scaled_detIS ix 5 i.1 (by rw [indep_roots_length]; exact i.2) 2496 deg5 8 eMS
      64 40 17 24 12 127 hints5 (indepCopG i) 382 (C 111) (independentTriangleRoots i)
      (indep_root i) h3 h5 (hd5 i) (indep_unit _ _ _ (by decide))
  · exact prof.eval₂_scaled_detI ix 4 _ a (9 * T.q)
      (prof.detI_eval_eq_zero ix a (9 * T.q) T.h T.w hx 4 (by norm_num) (Or.inl (by decide)) hS2 hS3
        hS4 h3 h4 hW.1 (hF 2 le_rfl (by norm_num)) (hF 3 (by norm_num) (by norm_num))
        (hF 4 (by norm_num) (by norm_num)) hs)
  · exact prof.eval₂_scaled_detI ix 5 _ a (9 * T.q)
      (prof.detI_eval_eq_zero ix a (9 * T.q) T.h T.w hx 5 (by norm_num) (Or.inl (by decide)) hS2 hS3
        hS5 h3 h5 hW.2 (hF 2 le_rfl (by norm_num)) (hF 3 (by norm_num) (by norm_num))
        (hF 5 (by norm_num) le_rfl) hs)

end Link

end Elim
end Saari.EqualMass
