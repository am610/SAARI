/-
Dimension three, fast certificate: `det M430 ≠ 0` from the packed elimination certificate
(replacement of the sparse `L · U` certificate; same statement as `m430MatC_det_ne_zero`).
-/
import Saari.EqualMassDimThree.FastSound
import Saari.EqualMassDimThree.FastCert
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace Saari.EqualMass
namespace Fast
open Finset

/-- The integer matrix `M430` (definitionally `M430MatZ`). -/
def M430Z : Matrix (Fin 430) (Fin 430) ℤ := Matrix.of fun r c => m430Entry r.1 c.1

set_option maxRecDepth 20000 in
theorem m430_mod11_det_ne_zero : (M430Z.map (Int.castRingHom (ZMod 11))).det ≠ 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hv0
  have hu := elimChk_sound (p := 11) (w := 23) (n := 430) (K := 430) (tE := 4) (tL := 4)
    (tQ := 19) (Mb := 4356000) (orcMk 11 23 430 430 26) (bigM 23) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) mFn
    (fun j hj c _ => mFn_le hj c) (bigM_eq (by norm_num)) cert430
    (fun j => if h : j < 430 then v ⟨j, h⟩ else 0)
    (by
      intro c hc
      have h1 : ∑ i : Fin 430, v i * ((m430Entry i.1 c : ℤ) : ZMod 11) = 0 := by
        have h := congrFun hv ⟨c, hc⟩
        simpa [Matrix.vecMul, dotProduct, M430Z, Matrix.map_apply] using h
      rw [← Fin.sum_univ_eq_sum_range
        (fun j => (if h : j < 430 then v ⟨j, h⟩ else 0) * ((mFn j c : ℕ) : ZMod 11)) 430]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
      show (if h : i.1 < 430 then v ⟨i.1, h⟩ else 0) * ((mFn i.1 c : ℕ) : ZMod 11) = _
      rw [dite_eq_left_of_eq_true (eq_true i.2), mFn_cast i.2 hc])
  funext i
  have := hu i.1 i.2
  rw [dite_eq_left i.2] at this
  exact this

/-- Same statement as `m430MatC_det_ne_zero`, without the `L · U` data. -/
theorem m430C_det_ne_zero : (M430Z.map (Int.castRingHom ℂ)).det ≠ 0 := by
  have hZ : M430Z.det ≠ 0 := by
    intro hZ0
    have hmap : (Int.castRingHom (ZMod 11)) M430Z.det =
        (M430Z.map (Int.castRingHom (ZMod 11))).det :=
      RingHom.map_det (Int.castRingHom (ZMod 11)) M430Z
    rw [hZ0, map_zero] at hmap
    exact m430_mod11_det_ne_zero hmap.symm
  have hmapC : (Int.castRingHom ℂ) M430Z.det = (M430Z.map (Int.castRingHom ℂ)).det :=
    RingHom.map_det (Int.castRingHom ℂ) M430Z
  rw [← hmapC]
  exact Int.cast_ne_zero.mpr hZ

end Fast
end Saari.EqualMass
