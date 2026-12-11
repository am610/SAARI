import Saari.EqualMassDimOne.InfinityStar

/-!
# Equal-Mass (`d = 1`): Section 8.3 Part 3 — Global Partial-Potential Constancy, Conic Elimination, & Forced Triple-Zero Finite Place (`0 sorry`)

Section 1 of Part 3 of Section 8.3 (`saari_equal_mass.tex:5334–5395`), `0 sorry` and `0` custom
axioms: the denominator-free degree-9 conic elimination identity. The two global statements on a
one-dimensional differential phase curve (existence of a finite-shape place with at least three
vanishing signed distances, and its packaging as a `FiniteInertialLaurentModel ℂ`) use the curve
model of the trajectory interface and are not part of this algebraic module.
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

/-! ## 1. Denominator-Free Degree-9 Conic Elimination Identity (`0 sorry`) -/

/-- Any root of a nonzero `Polynomial ℂ` in a `ℂ`-algebra field `F` lies in `ℂ` (`0 sorry`). -/
private lemma exists_complex_eq_of_aeval_zero {F : Type*} [Field F] [Algebra ℂ F]
    {f : F} {p : Polynomial ℂ} (hp_ne : p ≠ 0) (hp0 : Polynomial.aeval f p = 0) :
    ∃ c : ℂ, f = algebraMap ℂ F c := by
  suffices ∀ n : ℕ, ∀ q : Polynomial ℂ, q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval f q = 0 →
      ∃ c : ℂ, f = algebraMap ℂ F c from this p.natDegree p le_rfl hp_ne hp0
  intro n
  induction n with
  | zero =>
    intro q hdeg hq_ne hq0
    have h0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq_ne hq0
    rw [Polynomial.aeval_C] at hq0
    have hc_ne : q.coeff 0 ≠ 0 := fun hc => hq_ne (by rw [hc, map_zero])
    exact absurd hq0 ((map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hc_ne)
  | succ n ih =>
    intro q hdeg hq_ne hq0
    by_cases h0 : q.natDegree = 0
    · exact ih q (h0.le.trans (Nat.zero_le n)) hq_ne hq0
    · have hdeg_ne : q.degree ≠ 0 := fun hd =>
        h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
      rcases Polynomial.dvd_iff_isRoot.mpr hr with ⟨q', hq_fac⟩
      have hlin_ne : (Polynomial.X - Polynomial.C r) ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hq'_ne : q' ≠ 0 := fun h => hq_ne (by rw [hq_fac, h, mul_zero])
      have hq'_deg : q'.natDegree ≤ n := by
        have hsum := Polynomial.natDegree_mul hlin_ne hq'_ne
        rw [← hq_fac, Polynomial.natDegree_X_sub_C] at hsum
        omega
      rw [hq_fac, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hq0
      rcases mul_eq_zero.mp hq0 with hf_eq | hq'0
      · exact ⟨r, sub_eq_zero.mp hf_eq⟩
      · exact ih q' hq'_deg hq'_ne hq'0

/-- Explicit coefficients `c₀(S, Q) .. c₉(S, Q)` (`c₉ = -6144 * S`) of the degree-`9` conic
elimination polynomial `64 * (4 * ∏ z_j³(z_j - 4) - P₁₆²)` on `z₁ + z₂ + z₃ = S`,
`z₁² + z₂² + z₃² = Q` (`saari_equal_mass.tex:5378–5394`). -/
def infinityConicCoeff {R : Type*} [CommRing R] (S Q : R) : Fin 10 → R
  | 0 =>
    -4096 * Q ^ 2 * S ^ 4 + 16384 * Q ^ 2 * S ^ 3 - 16384 * Q ^ 2 * S ^ 2 +
      4096 * Q * S ^ 6 - 16384 * Q * S ^ 5 + 16384 * Q * S ^ 4 -
      1024 * S ^ 8 + 4096 * S ^ 7 - 4096 * S ^ 6
  | 1 =>
    1024 * Q ^ 3 * S ^ 2 - 2048 * Q ^ 3 * S - 2560 * Q ^ 2 * S ^ 4 +
      25600 * Q ^ 2 * S ^ 3 - 73728 * Q ^ 2 * S ^ 2 + 65536 * Q ^ 2 * S +
      2048 * Q * S ^ 6 - 34816 * Q * S ^ 5 + 110592 * Q * S ^ 4 - 98304 * Q * S ^ 3 -
      512 * S ^ 8 + 11264 * S ^ 7 - 36864 * S ^ 6 + 32768 * S ^ 5
  | 2 =>
    -64 * Q ^ 4 - 256 * Q ^ 3 * S ^ 2 - 1536 * Q ^ 3 * S + 4096 * Q ^ 3 +
      896 * Q ^ 2 * S ^ 4 + 7168 * Q ^ 2 * S ^ 3 - 41984 * Q ^ 2 * S ^ 2 +
      81920 * Q ^ 2 * S - 65536 * Q ^ 2 - 768 * Q * S ^ 6 - 8704 * Q * S ^ 5 +
      110592 * Q * S ^ 4 - 311296 * Q * S ^ 3 + 262144 * Q * S ^ 2 +
      192 * S ^ 8 + 3072 * S ^ 7 - 52224 * S ^ 6 + 155648 * S ^ 5 - 131072 * S ^ 4
  | 3 =>
    512 * Q ^ 3 * S - 3584 * Q ^ 2 * S ^ 3 - 8192 * Q ^ 2 * S ^ 2 + 20480 * Q ^ 2 * S +
      4608 * Q * S ^ 5 + 17408 * Q * S ^ 4 - 182272 * Q * S ^ 3 + 475136 * Q * S ^ 2 -
      393216 * Q * S - 1536 * S ^ 7 - 9216 * S ^ 6 + 141312 * S ^ 5 -
      401408 * S ^ 4 + 327680 * S ^ 3
  | 4 =>
    256 * Q ^ 3 + 5632 * Q ^ 2 * S ^ 2 + 6144 * Q ^ 2 * S - 16384 * Q ^ 2 -
      13056 * Q * S ^ 4 - 20480 * Q * S ^ 3 + 151552 * Q * S ^ 2 - 327680 * Q * S +
      262144 * Q + 6144 * S ^ 6 + 16384 * S ^ 5 - 237568 * S ^ 4 +
      655360 * S ^ 3 - 524288 * S ^ 2
  | 5 =>
    -4096 * Q ^ 2 * S + 21504 * Q * S ^ 3 + 12288 * Q * S ^ 2 - 32768 * Q * S -
      15360 * S ^ 5 - 16384 * S ^ 4 + 237568 * S ^ 3 - 655360 * S ^ 2 + 524288 * S
  | 6 =>
    -256 * Q ^ 2 - 19968 * Q * S ^ 2 - 6144 * Q * S + 16384 * Q +
      25344 * S ^ 4 + 8192 * S ^ 3 - 118784 * S ^ 2 + 327680 * S - 262144
  | 7 => 9216 * Q * S - 27648 * S ^ 3
  | 8 => 18432 * S ^ 2
  | 9 => -6144 * S

set_option maxHeartbeats 400000 in
/-- **Denominator-Free Degree-9 Conic Elimination (`saari_equal_mass.tex:5349–5395`, `0 sorry`):**
Over any commutative ring `R`, if `u_j + v_j = z_j`, `u_j * v_j = z_j` (`j = 1, 2, 3`),
`z₁ + z₂ + z₃ = S`, `z₁² + z₂² + z₃² = Q`, and the cleared planar Gram determinant vanishes on
`(u₁², u₂², u₃², v₃², v₂², v₁²)`, then `∑_{k : Fin 10} infinityConicCoeff S Q k * z₁ ^ k = 0`. -/
lemma infinity_conic_degree9_elimination {R : Type*} [CommRing R]
    {u1 v1 u2 v2 u3 v3 z1 z2 z3 S Q : R}
    (hz1 : u1 + v1 = z1) (hz2 : u2 + v2 = z2) (hz3 : u3 + v3 = z3)
    (hp1 : u1 * v1 = z1) (hp2 : u2 * v2 = z2) (hp3 : u3 * v3 = z3)
    (hS : z1 + z2 + z3 = S) (hQ : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = Q)
    (hgram :
      let r1sq := u1 ^ 2
      let b1sq := v1 ^ 2
      let r2sq := u2 ^ 2
      let b2sq := v2 ^ 2
      let r3sq := u3 ^ 2
      let b3sq := v3 ^ 2
      let G01 := r1sq + r2sq - b3sq
      let G02 := r1sq + r3sq - b2sq
      let G12 := r2sq + r3sq - b1sq
      r1sq * (4 * r2sq * r3sq - G12 * G12) -
        r3sq * G01 * G01 - r2sq * G02 * G02 + G01 * G02 * G12 = 0) :
    (∑ k : Fin 10, infinityConicCoeff S Q k * z1 ^ (k : ℕ)) = 0 := by
  let s1 : R := z1 ^ 2 - 2 * z1
  let s2 : R := z2 ^ 2 - 2 * z2
  let s3 : R := z3 ^ 2 - 2 * z3
  let E1 : R := z1 ^ 3 * (z1 - 4)
  let E2 : R := z2 ^ 3 * (z2 - 4)
  let E3 : R := z3 ^ 3 * (z3 - 4)
  let P16 : R :=
    E1 * (s1 - s2 - s3) + E2 * (s2 - s1 - s3) + E3 * (s3 - s1 - s2) -
      s1 ^ 3 - s2 ^ 3 - s3 ^ 3 +
      s1 ^ 2 * (s2 + s3) + s2 ^ 2 * (s1 + s3) + s3 ^ 2 * (s1 + s2) -
      2 * s1 * s2 * s3
  have hs1_eq : u1 ^ 2 + v1 ^ 2 = s1 := by
    dsimp [s1]; linear_combination (u1 + v1 + z1) * hz1 - 2 * hp1
  have hs2_eq : u2 ^ 2 + v2 ^ 2 = s2 := by
    dsimp [s2]; linear_combination (u2 + v2 + z2) * hz2 - 2 * hp2
  have hs3_eq : u3 ^ 2 + v3 ^ 2 = s3 := by
    dsimp [s3]; linear_combination (u3 + v3 + z3) * hz3 - 2 * hp3
  have hE1_eq : (u1 ^ 2 - v1 ^ 2) ^ 2 = E1 := by
    calc (u1 ^ 2 - v1 ^ 2) ^ 2
        = (u1 + v1) ^ 2 * ((u1 + v1) ^ 2 - 4 * (u1 * v1)) := by ring
      _ = E1 := by dsimp [E1]; rw [hz1, hp1]; ring
  have hE2_eq : (u2 ^ 2 - v2 ^ 2) ^ 2 = E2 := by
    calc (u2 ^ 2 - v2 ^ 2) ^ 2
        = (u2 + v2) ^ 2 * ((u2 + v2) ^ 2 - 4 * (u2 * v2)) := by ring
      _ = E2 := by dsimp [E2]; rw [hz2, hp2]; ring
  have hE3_eq : (u3 ^ 2 - v3 ^ 2) ^ 2 = E3 := by
    calc (u3 ^ 2 - v3 ^ 2) ^ 2
        = (u3 + v3) ^ 2 * ((u3 + v3) ^ 2 - 4 * (u3 * v3)) := by ring
      _ = E3 := by dsimp [E3]; rw [hz3, hp3]; ring
  -- Step 1: Cleared odd-even Gram decomposition `P16 + 2 * ∏ (u_j^2 - v_j^2) = 0`:
  have hP16_odd : P16 + 2 * ((u1 ^ 2 - v1 ^ 2) * (u2 ^ 2 - v2 ^ 2) * (u3 ^ 2 - v3 ^ 2)) = 0 := by
    have h1 :
        (((u1 ^ 2 - v1 ^ 2) ^ 2) * ((u1 ^ 2 + v1 ^ 2) - (u2 ^ 2 + v2 ^ 2) - (u3 ^ 2 + v3 ^ 2)) +
          ((u2 ^ 2 - v2 ^ 2) ^ 2) * ((u2 ^ 2 + v2 ^ 2) - (u1 ^ 2 + v1 ^ 2) - (u3 ^ 2 + v3 ^ 2)) +
          ((u3 ^ 2 - v3 ^ 2) ^ 2) * ((u3 ^ 2 + v3 ^ 2) - (u1 ^ 2 + v1 ^ 2) - (u2 ^ 2 + v2 ^ 2)) -
          (u1 ^ 2 + v1 ^ 2) ^ 3 - (u2 ^ 2 + v2 ^ 2) ^ 3 - (u3 ^ 2 + v3 ^ 2) ^ 3 +
          (u1 ^ 2 + v1 ^ 2) ^ 2 * ((u2 ^ 2 + v2 ^ 2) + (u3 ^ 2 + v3 ^ 2)) +
          (u2 ^ 2 + v2 ^ 2) ^ 2 * ((u1 ^ 2 + v1 ^ 2) + (u3 ^ 2 + v3 ^ 2)) +
          (u3 ^ 2 + v3 ^ 2) ^ 2 * ((u1 ^ 2 + v1 ^ 2) + (u2 ^ 2 + v2 ^ 2)) -
          2 * (u1 ^ 2 + v1 ^ 2) * (u2 ^ 2 + v2 ^ 2) * (u3 ^ 2 + v3 ^ 2)) +
        2 * ((u1 ^ 2 - v1 ^ 2) * (u2 ^ 2 - v2 ^ 2) * (u3 ^ 2 - v3 ^ 2)) = 0 := by
      dsimp only at hgram
      linear_combination 4 * hgram
    dsimp [P16]
    rw [← hs1_eq, ← hs2_eq, ← hs3_eq, ← hE1_eq, ← hE2_eq, ← hE3_eq]
    exact h1
  have hsq_rel : 4 * (E1 * E2 * E3) - P16 ^ 2 = 0 := by
    rw [← hE1_eq, ← hE2_eq, ← hE3_eq]
    linear_combination
      (2 * ((u1 ^ 2 - v1 ^ 2) * (u2 ^ 2 - v2 ^ 2) * (u3 ^ 2 - v3 ^ 2)) - P16) * hP16_odd
  -- Step 2: Symmetrize in `e1 = z2 + z3` and `t2 = 2 * z2 * z3` (`0` fractions):
  let e1 : R := z2 + z3
  let t2 : R := 2 * (z2 * z3)
  have he1_eq : e1 = S - z1 := by dsimp [e1]; linear_combination hS
  have ht2_eq : t2 = 2 * z1 ^ 2 - 2 * S * z1 + S ^ 2 - Q := by
    dsimp [t2]
    linear_combination (z2 + z3 + S - z1) * hS - hQ
  have h16_LHS : 16 * (E1 * E2 * E3) =
      z1 ^ 3 * (z1 - 4) * t2 ^ 3 * (t2 - 8 * e1 + 32) := by
    dsimp [E1, E2, E3, e1, t2]; ring
  have h4_P16 : 4 * P16 =
      -16 * e1 ^ 4 + 32 * e1 ^ 3 + 32 * e1 ^ 2 * t2 + e1 ^ 2 * (32 * z1 ^ 2 - 32 * z1) +
        e1 * t2 * (8 * z1 ^ 2 - 16 * z1 - 64) - 32 * e1 * z1 ^ 2 +
        t2 ^ 2 * (-2 * z1 ^ 2 + 4 * z1) + t2 * (-48 * z1 ^ 2 + 64 * z1) -
        16 * z1 ^ 4 + 32 * z1 ^ 3 := by
    dsimp [P16, s1, s2, s3, E1, E2, E3, e1, t2]; ring
  have h64_zero :
      16 * (z1 ^ 3 * (z1 - 4) * t2 ^ 3 * (t2 - 8 * e1 + 32)) - 4 * (4 * P16) ^ 2 = 0 := by
    rw [← h16_LHS]
    linear_combination 64 * hsq_rel
  rw [h4_P16, he1_eq, ht2_eq] at h64_zero
  -- Step 3: Expand `∑_{k=0}^9 infinityConicCoeff S Q k * z1 ^ k` and match `h64_zero` by `ring`:
  have hexp : (∑ k : Fin 10, infinityConicCoeff S Q k * z1 ^ (k : ℕ)) =
      infinityConicCoeff S Q 0 * z1 ^ 0 +
      infinityConicCoeff S Q 1 * z1 ^ 1 +
      infinityConicCoeff S Q 2 * z1 ^ 2 +
      infinityConicCoeff S Q 3 * z1 ^ 3 +
      infinityConicCoeff S Q 4 * z1 ^ 4 +
      infinityConicCoeff S Q 5 * z1 ^ 5 +
      infinityConicCoeff S Q 6 * z1 ^ 6 +
      infinityConicCoeff S Q 7 * z1 ^ 7 +
      infinityConicCoeff S Q 8 * z1 ^ 8 +
      infinityConicCoeff S Q 9 * z1 ^ 9 := by
    rw [show (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    change infinityConicCoeff S Q 0 * z1 ^ 0 +
      (infinityConicCoeff S Q 1 * z1 ^ 1 +
      (infinityConicCoeff S Q 2 * z1 ^ 2 +
      (infinityConicCoeff S Q 3 * z1 ^ 3 +
      (infinityConicCoeff S Q 4 * z1 ^ 4 +
      (infinityConicCoeff S Q 5 * z1 ^ 5 +
      (infinityConicCoeff S Q 6 * z1 ^ 6 +
      (infinityConicCoeff S Q 7 * z1 ^ 7 +
      (infinityConicCoeff S Q 8 * z1 ^ 8 +
       infinityConicCoeff S Q 9 * z1 ^ 9)))))))) = _
    ring
  rw [hexp]
  dsimp only [infinityConicCoeff]
  linear_combination h64_zero

end Saari.EqualMass
