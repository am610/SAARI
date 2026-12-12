import Saari.EqualMassDimTwo.TangentSeriesInfinite

/-!
# Equal-Mass (`no_dim_two`): pole-order inertial model and the star bridge (`0 sorry`)

* `TangentPoleModel P m`: the inertial circular Newton system of `TangentInertialModel` WITHOUT the
  regularity of the positions (shape infinity), with the angular-momentum integral.
* `TangentPoleModel.kinetic`: the Lagrange-Jacobi / virial identity `∑ Dp_i Dq_i = z^{2m} U`
  (constant inertia), derived from Newton's equations.
* `star_transfer`: Newton's equations of a scaled column in power-series form when the triangle
  edges `{0,1},{0,2},{1,2}` vanish to order `s` and the star edges `{i,3}` have pole order `n`.
* `TangentPoleModel.exists_starCore`: from the divided decomposition of Section 4.9 (`sec:d2-tangent-star`)
  `z^{2n} p_i = z^{2n} c⁺ + PP_i`, `q_i = c⁻ + z^{2s+2n} MM_i`, `z^s rr_e = ss`, `rr_{i3} = z^n xx_i`,
  the `StarCore P a b` (`a + 2m = b + 3s`), with exterior errors `O(z^{b+3s+3n})`, `O(z^{b+s+n})`;
  and at the critical order (`a = b = 0`) the leading kinetic identity `hkin` of
  `StarCore.ratio_const_of_crit` (Section `sec:d2-tangent-star`), from the kinetic, inertia and angular integrals.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset

section Alg

/-- the algebra of the critical kinetic comparison (TeX Section `sec:d2-tangent-star`). -/
theorem star_kin_alg {R : Type*} [CommRing R] [IsDomain R] {x : R} (hx : x ≠ 0) {c4 : R}
    (hc4 : c4 * 4 = 1) {s' j : ℕ} {cP cM dc dm SPM Kc S1 S2 Lm U : R}
    (K' : 12 * dc * dm + x ^ (2 * (s' + 1)) * Kc = x ^ (2 * (s' + 2 + j)) * U)
    (I1 : 12 * cP * cM + x ^ (2 * (s' + 1)) * SPM = 1)
    (B1 : 24 * cP * dm = x ^ (s' + 2) * (x ^ j * Lm - 2 * x ^ s' * S1))
    (B2 : 24 * dc * cM = x ^ (s' + 2) * (-(x ^ j * Lm) - 2 * x ^ s' * S2)) :
    ∃ V : R, Kc = x * V := by
  set G1 := x ^ j * Lm - 2 * x ^ s' * S1 with hG1
  set G2 := -(x ^ j * Lm) - 2 * x ^ s' * S2 with hG2
  have H : x ^ (2 * (s' + 1)) * (4 * Kc) = x ^ (2 * (s' + 1)) *
      (x * (4 * x ^ (2 * s' + 1) * SPM * Kc + 48 * cP * cM * x ^ (1 + 2 * j) * U - x * G1 * G2)) := by
    linear_combination 48 * cP * cM * K' - (B1 * (24 * dc * cM) + x ^ (s' + 2) * G1 * B2) -
      4 * x ^ (2 * (s' + 1)) * Kc * I1
  have H' := mul_left_cancel₀ (pow_ne_zero _ hx) H
  exact ⟨c4 * (4 * x ^ (2 * s' + 1) * SPM * Kc + 48 * cP * cM * x ^ (1 + 2 * j) * U - x * G1 * G2),
    by linear_combination c4 * H' - Kc * hc4⟩

end Alg

section

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F
local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

omit [CharZero C] [Algebra C F] in
theorem single_natCast_eq (k : ℕ) :
    (HahnSeries.single (k : ℤ) (1 : F) : LaurentSeries F) = ofPS (z ^ k) :=
  (HahnSeries.ofPowerSeries_X_pow k).symm

/-- **Inertial tangential model without regularity** (shape infinity): the inertial circular
components `p, q` of the four bodies as Laurent series over the flow-box coefficient field, the
reciprocal distances `rr`, Newton's equations for `X = z^{-m} D`, and the angular momentum. -/
structure TangentPoleModel (P : FlowCoeff C F) (m : ℤ) where
  p : Fin 4 → LaurentSeries F
  q : Fin 4 → LaurentSeries F
  rr : Fin 6 → LaurentSeries F
  U : C
  Lam : C
  hp_sum : ∑ i, p i = 0
  hq_sum : ∑ i, q i = 0
  hinertia : ∑ i, p i * q i = 1
  hZr : ∀ e : Fin 6, rr e ^ 2 * ((p (sqDistPair e).2 - p (sqDistPair e).1) *
    (q (sqDistPair e).2 - q (sqDistPair e).1)) = 1
  hU : ∑ e, rr e = HahnSeries.C (algebraMap C F U)
  hNp : ∀ i, serD P.d (serD P.d (p i)) = HahnSeries.single (2 * m) (1 : F) *
    ∑ j ∈ univ.erase i, rr (edgeOfPair i j) ^ 3 * (p j - p i)
  hNq : ∀ i, serD P.d (serD P.d (q i)) = HahnSeries.single (2 * m) (1 : F) *
    ∑ j ∈ univ.erase i, rr (edgeOfPair i j) ^ 3 * (q j - q i)
  /-- angular momentum `∑ (p_i ẋq_i - q_i ẋp_i) = Λ` in physical time (`ẋ = z^{-m} D`). -/
  hL : ∑ i, (p i * serD P.d (q i) - q i * serD P.d (p i)) =
    HahnSeries.single m (algebraMap C F Lam)

/-- A regular inertial model with its angular-momentum integral is a pole model. -/
def TangentInertialModel.toPole {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)
    (Lam : C) (hL : ∑ i, (T.p i * serD P.d (T.q i) - T.q i * serD P.d (T.p i)) =
      HahnSeries.single m (algebraMap C F Lam)) : TangentPoleModel P m :=
  { p := T.p, q := T.q, rr := T.rr, U := T.U, Lam := Lam, hp_sum := T.hp_sum, hq_sum := T.hq_sum,
    hinertia := T.hinertia, hZr := T.hZr, hU := T.hU, hNp := T.hNp, hNq := T.hNq, hL := hL }

omit [CharZero C] in
theorem two_ne_zero_laurent (h2 : (2 : F) ≠ 0) : (2 : LaurentSeries F) ≠ 0 := by
  rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := F)) 2]
  exact (_root_.map_ne_zero_iff _ HahnSeries.C_injective).mpr h2

namespace TangentPoleModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentPoleModel P m)

/-- **Lagrange-Jacobi / virial identity at constant inertia**: the doubled kinetic product equals
the potential, `∑ Dp_i Dq_i = z^{2m} U`. -/
theorem kinetic : ∑ i, serD P.d (T.p i) * serD P.d (T.q i) =
    HahnSeries.single (2 * m) (1 : F) * HahnSeries.C (algebraMap C F T.U) := by
  have h1 := congrArg (fun x => serD P.d (serD P.d x)) T.hinertia
  simp only [Fin.sum_univ_four, map_add, Derivation.leibniz, smul_eq_mul,
    Derivation.map_one_eq_zero, map_zero] at h1
  obtain ⟨P0, P1, P2, P3⟩ := force_sum T.rr T.p
  obtain ⟨Q0, Q1, Q2, Q3⟩ := force_sum T.rr T.q
  rw [T.hNp 0, T.hNp 1, T.hNp 2, T.hNp 3, T.hNq 0, T.hNq 1, T.hNq 2, T.hNq 3,
    P0, P1, P2, P3, Q0, Q1, Q2, Q3] at h1
  have e0 : T.rr 0 ^ 2 * ((T.p 1 - T.p 0) * (T.q 1 - T.q 0)) = 1 := T.hZr 0
  have e1 : T.rr 1 ^ 2 * ((T.p 2 - T.p 0) * (T.q 2 - T.q 0)) = 1 := T.hZr 1
  have e2 : T.rr 2 ^ 2 * ((T.p 3 - T.p 0) * (T.q 3 - T.q 0)) = 1 := T.hZr 2
  have e3 : T.rr 3 ^ 2 * ((T.p 2 - T.p 1) * (T.q 2 - T.q 1)) = 1 := T.hZr 3
  have e4 : T.rr 4 ^ 2 * ((T.p 3 - T.p 1) * (T.q 3 - T.q 1)) = 1 := T.hZr 4
  have e5 : T.rr 5 ^ 2 * ((T.p 3 - T.p 2) * (T.q 3 - T.q 2)) = 1 := T.hZr 5
  have hU := T.hU
  rw [Fin.sum_univ_six] at hU
  rw [Fin.sum_univ_four]
  have h2 : (2 : LaurentSeries F) ≠ 0 := two_ne_zero_laurent (ofNat_ne_zero_F (C := C) 2)
  apply mul_left_cancel₀ h2
  linear_combination h1 + 2 * HahnSeries.single (2 * m) (1 : F) *
    (T.rr 0 * e0 + T.rr 1 * e1 + T.rr 2 * e2 + T.rr 3 * e3 + T.rr 4 * e4 + T.rr 5 * e5) +
    2 * HahnSeries.single (2 * m) (1 : F) * hU

end TangentPoleModel

/-! ## Newton's equations at a star, in divided form -/

omit [CharZero C] in
/-- Newton's equations for a regular column `f = ofPS ff` when the triangle edges `0,1,3` have
`z^s rr = ss` and the star edges `2,4,5` have `rr = z^n xx`: with `a + 2m = b + 3s`,
`z^a D² ff_i = z^b (internal force + z^{3s} (crossing force))` for the triangle bodies. -/
theorem star_transfer (d : Derivation C F F) (m : ℤ) {s n a b : ℕ}
    (hab : (a : ℤ) + 2 * m = b + 3 * s) (rr : Fin 6 → LaurentSeries F)
    (ss xx : Fin 3 → PowerSeries F)
    (hr0 : HahnSeries.single (s : ℤ) (1 : F) * rr 0 = ofPS (ss 0))
    (hr1 : HahnSeries.single (s : ℤ) (1 : F) * rr 1 = ofPS (ss 1))
    (hr3 : HahnSeries.single (s : ℤ) (1 : F) * rr 3 = ofPS (ss 2))
    (hx2 : rr 2 = ofPS (z ^ n * xx 0)) (hx4 : rr 4 = ofPS (z ^ n * xx 1))
    (hx5 : rr 5 = ofPS (z ^ n * xx 2))
    (f : Fin 4 → LaurentSeries F) (f0 f1 f2 f3 : PowerSeries F)
    (hf0 : f 0 = ofPS f0) (hf1 : f 1 = ofPS f1) (hf2 : f 2 = ofPS f2) (hf3 : f 3 = ofPS f3)
    (hN : ∀ i, serD d (serD d (f i)) = HahnSeries.single (2 * m) (1 : F) *
      ∑ j ∈ univ.erase i, rr (edgeOfPair i j) ^ 3 * (f j - f i)) :
    z ^ a * psD d (psD d f0) = z ^ b * (ss 0 ^ 3 * (f1 - f0) + ss 1 ^ 3 * (f2 - f0) +
      z ^ (3 * s) * ((z ^ n * xx 0) ^ 3 * (f3 - f0))) ∧
    z ^ a * psD d (psD d f1) = z ^ b * (ss 0 ^ 3 * (f0 - f1) + ss 2 ^ 3 * (f2 - f1) +
      z ^ (3 * s) * ((z ^ n * xx 1) ^ 3 * (f3 - f1))) ∧
    z ^ a * psD d (psD d f2) = z ^ b * (ss 1 ^ 3 * (f0 - f2) + ss 2 ^ 3 * (f1 - f2) +
      z ^ (3 * s) * ((z ^ n * xx 2) ^ 3 * (f3 - f2))) := by
  have hk : (HahnSeries.single (a : ℤ) (1 : F) : LaurentSeries F) * HahnSeries.single (2 * m) 1 =
      HahnSeries.single (b : ℤ) 1 * (HahnSeries.single (s : ℤ) (1 : F)) ^ 3 := by
    rw [pow_three']
    simp only [HahnSeries.single_mul_single, mul_one]
    refine congrArg (fun k : ℤ => (HahnSeries.single k (1 : F) : LaurentSeries F)) ?_
    linarith
  have hXa : ofPS (z ^ a) = HahnSeries.single (a : ℤ) (1 : F) := (single_natCast_eq a).symm
  have hXb : ofPS (z ^ b) = HahnSeries.single (b : ℤ) (1 : F) := (single_natCast_eq b).symm
  have hX3 : ofPS (z ^ (3 * s)) = (HahnSeries.single (s : ℤ) (1 : F)) ^ 3 := by
    rw [single_natCast_eq, ← map_pow, ← pow_mul, mul_comm]
  obtain ⟨F0, F1, F2, -⟩ := force_sum rr f
  have L0 : ofPS (z ^ a) * ofPS (psD d (psD d f0)) = ofPS (z ^ b) *
      (ofPS (ss 0) ^ 3 * (ofPS f1 - ofPS f0) + ofPS (ss 1) ^ 3 * (ofPS f2 - ofPS f0) +
        ofPS (z ^ (3 * s)) * (ofPS (z ^ n * xx 0) ^ 3 * (ofPS f3 - ofPS f0))) := by
    rw [← serD2_ofPS, ← hf0, ← hf1, ← hf2, ← hf3, hN 0, F0, ← hr0, ← hr1, ← hx2, hXa, hXb, hX3]
    linear_combination (rr 0 ^ 3 * (f 1 - f 0) + rr 1 ^ 3 * (f 2 - f 0) +
      rr 2 ^ 3 * (f 3 - f 0)) * hk
  have L1 : ofPS (z ^ a) * ofPS (psD d (psD d f1)) = ofPS (z ^ b) *
      (ofPS (ss 0) ^ 3 * (ofPS f0 - ofPS f1) + ofPS (ss 2) ^ 3 * (ofPS f2 - ofPS f1) +
        ofPS (z ^ (3 * s)) * (ofPS (z ^ n * xx 1) ^ 3 * (ofPS f3 - ofPS f1))) := by
    rw [← serD2_ofPS, ← hf0, ← hf1, ← hf2, ← hf3, hN 1, F1, ← hr0, ← hr3, ← hx4, hXa, hXb, hX3]
    linear_combination (rr 0 ^ 3 * (f 0 - f 1) + rr 3 ^ 3 * (f 2 - f 1) +
      rr 4 ^ 3 * (f 3 - f 1)) * hk
  have L2 : ofPS (z ^ a) * ofPS (psD d (psD d f2)) = ofPS (z ^ b) *
      (ofPS (ss 1) ^ 3 * (ofPS f0 - ofPS f2) + ofPS (ss 2) ^ 3 * (ofPS f1 - ofPS f2) +
        ofPS (z ^ (3 * s)) * (ofPS (z ^ n * xx 2) ^ 3 * (ofPS f3 - ofPS f2))) := by
    rw [← serD2_ofPS, ← hf0, ← hf1, ← hf2, ← hf3, hN 2, F2, ← hr1, ← hr3, ← hx5, hXa, hXb, hX3]
    linear_combination (rr 1 ^ 3 * (f 0 - f 2) + rr 3 ^ 3 * (f 1 - f 2) +
      rr 5 ^ 3 * (f 3 - f 2)) * hk
  refine ⟨?_, ?_, ?_⟩
  · apply ofPS_injective (F := F)
    simpa only [map_mul, map_add, map_sub, map_pow] using L0
  · apply ofPS_injective (F := F)
    simpa only [map_mul, map_add, map_sub, map_pow] using L1
  · apply ofPS_injective (F := F)
    simpa only [map_mul, map_add, map_sub, map_pow] using L2

omit [CharZero C] [Algebra C F] in
/-- Centring of three divided Newton equations: subtracting the mean removes the common
acceleration `c` and leaves an error divisible by `z^{b+1}`. -/
theorem centre3 {a b k : ℕ} {D0 D1 D2 c G0 G1 G2 q0 q1 q2 w : PowerSeries F} (h3 : (3 : F) ≠ 0)
    (hw : w ≠ 0) (hd : D0 + D1 + D2 = 0) (hG : G0 + G1 + G2 = 0)
    (E0 : z ^ a * (c + w * D0) = z ^ b * (w * G0 + w * z ^ (k + 1) * q0))
    (E1 : z ^ a * (c + w * D1) = z ^ b * (w * G1 + w * z ^ (k + 1) * q1))
    (E2 : z ^ a * (c + w * D2) = z ^ b * (w * G2 + w * z ^ (k + 1) * q2)) :
    ∃ E : PowerSeries F, z ^ a * D0 = z ^ b * G0 + z ^ (b + 1) * E := by
  have c3 : PowerSeries.C (3⁻¹ : F) * 3 = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := F)) 3, ← map_mul, inv_mul_cancel₀ h3, map_one]
  have H : w * (3 * (z ^ a * D0)) =
      w * (3 * (z ^ b * G0) + z ^ b * z ^ (k + 1) * (2 * q0 - q1 - q2)) := by
    linear_combination 2 * E0 - E1 - E2 + z ^ a * w * hd - z ^ b * w * hG
  have H3 := mul_left_cancel₀ hw H
  exact ⟨PowerSeries.C (3⁻¹ : F) * (z ^ k * (2 * q0 - q1 - q2)),
    by linear_combination PowerSeries.C (3⁻¹ : F) * H3 - (z ^ a * D0 - z ^ b * G0) * c3⟩

omit [CharZero C] in
/-- The three centred equations of a column, in the `StarNewton` shape. -/
theorem star_centre (d : Derivation C F F) {a b k : ℕ} {D0 D1 D2 c q0 q1 q2 w : PowerSeries F}
    {ss W : Fin 3 → PowerSeries F} (h3 : (3 : F) ≠ 0) (hw : w ≠ 0)
    (hD0 : D0 = psD d (psD d (W 0))) (hD1 : D1 = psD d (psD d (W 1)))
    (hD2 : D2 = psD d (psD d (W 2))) (hd : D0 + D1 + D2 = 0)
    (E0 : z ^ a * (c + w * D0) = z ^ b * (w * (ss 0 ^ 3 * (W 1 - W 0) + ss 1 ^ 3 * (W 2 - W 0)) +
      w * z ^ (k + 1) * q0))
    (E1 : z ^ a * (c + w * D1) = z ^ b * (w * (ss 0 ^ 3 * (W 0 - W 1) + ss 2 ^ 3 * (W 2 - W 1)) +
      w * z ^ (k + 1) * q1))
    (E2 : z ^ a * (c + w * D2) = z ^ b * (w * (ss 1 ^ 3 * (W 0 - W 2) + ss 2 ^ 3 * (W 1 - W 2)) +
      w * z ^ (k + 1) * q2)) : StarNewton d a b ss W := by
  subst hD0 hD1 hD2
  exact ⟨centre3 h3 hw hd (by ring) E0 E1 E2,
    centre3 h3 hw (by linear_combination hd) (by ring) E1 E0 E2,
    centre3 h3 hw (by linear_combination hd) (by ring) E2 E0 E1⟩

omit [CharZero C] [Algebra C F] in
private lemma star_edge {S N2 r p0 p1 q0 q1 : LaurentSeries F} {w sse a0 a1 b0 b1 : PowerSeries F}
    (hw : ofPS w = S ^ 2 * N2) (hr : S * r = ofPS sse) (hp0 : N2 * p0 = ofPS a0)
    (hp1 : N2 * p1 = ofPS a1) (hq0 : q0 = ofPS b0) (hq1 : q1 = ofPS b1)
    (hZ : r ^ 2 * ((p1 - p0) * (q1 - q0)) = 1) : sse ^ 2 * ((a1 - a0) * (b1 - b0)) = w := by
  apply ofPS_injective (F := F)
  rw [map_mul, map_pow, map_mul, map_sub, map_sub, ← hr, ← hp0, ← hp1, ← hq0, ← hq1, hw]
  linear_combination (S ^ 2 * N2) * hZ

omit [CharZero C] [Algebra C F] in
private lemma sum4_transfer {x0 x1 x2 x3 y0 y1 y2 y3 : LaurentSeries F}
    {a0 a1 a2 a3 b0 b1 b2 b3 c : PowerSeries F}
    (hx0 : x0 = ofPS a0) (hx1 : x1 = ofPS a1) (hx2 : x2 = ofPS a2) (hx3 : x3 = ofPS a3)
    (hy0 : y0 = ofPS b0) (hy1 : y1 = ofPS b1) (hy2 : y2 = ofPS b2) (hy3 : y3 = ofPS b3)
    (h : x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 = ofPS c) :
    a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 = c := by
  apply ofPS_injective (F := F)
  simp only [map_add, map_mul]
  rw [← hx0, ← hx1, ← hx2, ← hx3, ← hy0, ← hy1, ← hy2, ← hy3]
  exact h

omit [CharZero C] [Algebra C F] in
private lemma sum4_sub_transfer {x0 x1 x2 x3 y0 y1 y2 y3 u0 u1 u2 u3 v0 v1 v2 v3 : LaurentSeries F}
    {a0 a1 a2 a3 b0 b1 b2 b3 e0 e1 e2 e3 g0 g1 g2 g3 c : PowerSeries F}
    (hx0 : x0 = ofPS a0) (hx1 : x1 = ofPS a1) (hx2 : x2 = ofPS a2) (hx3 : x3 = ofPS a3)
    (hy0 : y0 = ofPS b0) (hy1 : y1 = ofPS b1) (hy2 : y2 = ofPS b2) (hy3 : y3 = ofPS b3)
    (hu0 : u0 = ofPS e0) (hu1 : u1 = ofPS e1) (hu2 : u2 = ofPS e2) (hu3 : u3 = ofPS e3)
    (hv0 : v0 = ofPS g0) (hv1 : v1 = ofPS g1) (hv2 : v2 = ofPS g2) (hv3 : v3 = ofPS g3)
    (h : (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) - (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) =
      ofPS c) :
    (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) - (e0 * g0 + e1 * g1 + e2 * g2 + e3 * g3) = c := by
  apply ofPS_injective (F := F)
  simp only [map_sub, map_add, map_mul]
  rw [← hx0, ← hx1, ← hx2, ← hx3, ← hy0, ← hy1, ← hy2, ← hy3,
    ← hu0, ← hu1, ← hu2, ← hu3, ← hv0, ← hv1, ← hv2, ← hv3]
  exact h

namespace TangentPoleModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentPoleModel P m)

/-- **The divided internal triangle at a star of poles** (Section 4.9, `sec:d2-tangent-star`).
Star centre = body `3`. Inputs: the divided decomposition of the inertial columns
(`cP, cM` the triangle centre, `PP, MM` the divided centred columns), the divided reciprocal
lengths of the triangle edges and the star edges. Output: the `StarCore P a b` for
`a + 2m = b + 3s`, and, at the critical order, the leading kinetic identity. -/
theorem exists_starCore {n s a b : ℕ} (hs : 0 < s) (hab : (a : ℤ) + 2 * m = b + 3 * s)
    (cP cM : PowerSeries F) (PP MM ss xx : Fin 3 → PowerSeries F)
    (hPs : PP 0 + PP 1 + PP 2 = 0) (hMs : MM 0 + MM 1 + MM 2 = 0)
    (hp0 : HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : F) * T.p 0 = ofPS (z ^ (2 * n) * cP + PP 0))
    (hp1 : HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : F) * T.p 1 = ofPS (z ^ (2 * n) * cP + PP 1))
    (hp2 : HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : F) * T.p 2 = ofPS (z ^ (2 * n) * cP + PP 2))
    (hq0 : T.q 0 = ofPS (cM + z ^ (2 * s + 2 * n) * MM 0))
    (hq1 : T.q 1 = ofPS (cM + z ^ (2 * s + 2 * n) * MM 1))
    (hq2 : T.q 2 = ofPS (cM + z ^ (2 * s + 2 * n) * MM 2))
    (hr0 : HahnSeries.single (s : ℤ) (1 : F) * T.rr 0 = ofPS (ss 0))
    (hr1 : HahnSeries.single (s : ℤ) (1 : F) * T.rr 1 = ofPS (ss 1))
    (hr3 : HahnSeries.single (s : ℤ) (1 : F) * T.rr 3 = ofPS (ss 2))
    (hx2 : T.rr 2 = ofPS (z ^ n * xx 0)) (hx4 : T.rr 4 = ofPS (z ^ n * xx 1))
    (hx5 : T.rr 5 = ofPS (z ^ n * xx 2)) :
    ∃ K : StarCore P a b, K.PP = PP ∧ K.MM = MM ∧ K.s = ss ∧
      (a = 0 → b = 0 → ∃ V : PowerSeries F, psD P.d (PP 0) * psD P.d (MM 0) +
        psD P.d (PP 1) * psD P.d (MM 1) + psD P.d (PP 2) * psD P.d (MM 2) = z * V) := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have h3 : (3 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 3
  have h4 : (4 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 4
  set N2 : LaurentSeries F := HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : F) with hN2
  set S : LaurentSeries F := HahnSeries.single ((s' + 1 : ℕ) : ℤ) (1 : F) with hS
  set w : PowerSeries F := z ^ (2 * (s' + 1) + 2 * n) with hwdef
  have hw0 : w ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hw2 : (z ^ (2 * n) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hN2' : N2 = ofPS (z ^ (2 * n)) := single_natCast_eq (2 * n)
  have hS' : S = ofPS (z ^ (s' + 1)) := single_natCast_eq (s' + 1)
  -- body 3
  have sp := T.hp_sum
  have sq := T.hq_sum
  rw [Fin.sum_univ_four] at sp sq
  have hp3 : N2 * T.p 3 = ofPS (-((z ^ (2 * n) * cP + PP 0) + (z ^ (2 * n) * cP + PP 1) +
      (z ^ (2 * n) * cP + PP 2))) := by
    rw [map_neg, map_add, map_add, ← hp0, ← hp1, ← hp2]; linear_combination N2 * sp
  have hq3 : T.q 3 = ofPS (-((cM + w * MM 0) + (cM + w * MM 1) + (cM + w * MM 2))) := by
    rw [map_neg, map_add, map_add, ← hq0, ← hq1, ← hq2]; linear_combination sq
  -- squares
  have hwS : ofPS w = S ^ 2 * N2 := by
    rw [hS', hN2', ← map_pow, ← map_mul]; congr 1; rw [hwdef]; ring
  have sq0 := star_edge hwS hr0 hp0 hp1 hq0 hq1 (T.hZr 0)
  have sq1 := star_edge hwS hr1 hp0 hp2 hq0 hq2 (T.hZr 1)
  have sq2 := star_edge hwS hr3 hp1 hp2 hq1 hq2 (T.hZr 3)
  have hs0 : ss 0 ^ 2 * ((PP 0 - PP 1) * (MM 0 - MM 1)) = 1 :=
    mul_left_cancel₀ hw0 (by linear_combination sq0)
  have hs1 : ss 1 ^ 2 * ((PP 0 - PP 2) * (MM 0 - MM 2)) = 1 :=
    mul_left_cancel₀ hw0 (by linear_combination sq1)
  have hs2 : ss 2 ^ 2 * ((PP 1 - PP 2) * (MM 1 - MM 2)) = 1 :=
    mul_left_cancel₀ hw0 (by linear_combination sq2)
  -- potential
  have hpot : ∃ V : PowerSeries F, ss 0 + ss 1 + ss 2 = z * V := by
    have hU := T.hU
    rw [Fin.sum_univ_six] at hU
    refine ⟨z ^ s' * (PowerSeries.C (algebraMap C F T.U) - z ^ n * (xx 0 + xx 1 + xx 2)), ?_⟩
    apply ofPS_injective (F := F)
    have e : ofPS (z * (z ^ s' * (PowerSeries.C (algebraMap C F T.U) -
        z ^ n * (xx 0 + xx 1 + xx 2)))) =
        S * (HahnSeries.C (algebraMap C F T.U) -
          (ofPS (z ^ n * xx 0) + ofPS (z ^ n * xx 1) + ofPS (z ^ n * xx 2))) := by
      rw [hS', ← HahnSeries.ofPowerSeries_C, ← map_add, ← map_add, ← map_sub, ← map_mul]
      congr 1; ring
    rw [e, map_add, map_add, ← hr0, ← hr1, ← hr3, ← hx2, ← hx4, ← hx5]
    linear_combination S * hU
  -- Newton, plus column
  have hNf : ∀ i, serD P.d (serD P.d ((fun i => N2 * T.p i) i)) = HahnSeries.single (2 * m) (1 : F) *
      ∑ j ∈ univ.erase i, T.rr (edgeOfPair i j) ^ 3 *
        ((fun i => N2 * T.p i) j - (fun i => N2 * T.p i) i) := by
    intro i
    simp only [hN2, serD_single_mul]
    rw [T.hNp i]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨EP0, EP1, EP2⟩ := star_transfer P.d m hab T.rr ss xx hr0 hr1 hr3 hx2 hx4 hx5
    (fun i => N2 * T.p i) _ _ _ _ hp0 hp1 hp2 hp3 hNf
  obtain ⟨EM0, EM1, EM2⟩ := star_transfer P.d m hab T.rr ss xx hr0 hr1 hr3 hx2 hx4 hx5
    T.q _ _ _ _ hq0 hq1 hq2 hq3 T.hNq
  have D2f : ∀ W : PowerSeries F, psD P.d (psD P.d (z ^ (2 * n) * cP + W)) =
      z ^ (2 * n) * psD P.d (psD P.d cP) + psD P.d (psD P.d W) := fun W => by
    simp only [map_add, psD_X_pow_mul]
  have D2g : ∀ W : PowerSeries F, psD P.d (psD P.d (cM + w * W)) =
      psD P.d (psD P.d cM) + w * psD P.d (psD P.d W) := fun W => by
    simp only [map_add, hwdef, psD_X_pow_mul]
  rw [D2f] at EP0 EP1 EP2
  rw [D2g] at EM0 EM1 EM2
  have hdP : psD P.d (psD P.d (PP 0)) + psD P.d (psD P.d (PP 1)) + psD P.d (psD P.d (PP 2)) = 0 := by
    rw [← map_add, ← map_add, ← map_add, ← map_add, hPs, map_zero, map_zero]
  have hdM : psD P.d (psD P.d (MM 0)) + psD P.d (psD P.d (MM 1)) + psD P.d (psD P.d (MM 2)) = 0 := by
    rw [← map_add, ← map_add, ← map_add, ← map_add, hMs, map_zero, map_zero]
  have one0 : (1 : PowerSeries F) ≠ 0 := one_ne_zero
  have NP : StarNewton P.d a b ss PP :=
    star_centre P.d (k := 3 * s' + 2 + 3 * n) (c := z ^ (2 * n) * psD P.d (psD P.d cP)) (w := 1)
      (q0 := xx 0 ^ 3 * (-((z ^ (2 * n) * cP + PP 0) + (z ^ (2 * n) * cP + PP 1) +
        (z ^ (2 * n) * cP + PP 2)) - (z ^ (2 * n) * cP + PP 0)))
      (q1 := xx 1 ^ 3 * (-((z ^ (2 * n) * cP + PP 0) + (z ^ (2 * n) * cP + PP 1) +
        (z ^ (2 * n) * cP + PP 2)) - (z ^ (2 * n) * cP + PP 1)))
      (q2 := xx 2 ^ 3 * (-((z ^ (2 * n) * cP + PP 0) + (z ^ (2 * n) * cP + PP 1) +
        (z ^ (2 * n) * cP + PP 2)) - (z ^ (2 * n) * cP + PP 2)))
      h3 one0 rfl rfl rfl hdP
      (by linear_combination EP0) (by linear_combination EP1) (by linear_combination EP2)
  have NM : StarNewton P.d a b ss MM :=
    star_centre P.d (k := s' + n) (c := psD P.d (psD P.d cM)) (w := w)
      (q0 := xx 0 ^ 3 * (-((cM + w * MM 0) + (cM + w * MM 1) + (cM + w * MM 2)) -
        (cM + w * MM 0)))
      (q1 := xx 1 ^ 3 * (-((cM + w * MM 0) + (cM + w * MM 1) + (cM + w * MM 2)) -
        (cM + w * MM 1)))
      (q2 := xx 2 ^ 3 * (-((cM + w * MM 0) + (cM + w * MM 1) + (cM + w * MM 2)) -
        (cM + w * MM 2)))
      h3 hw0 rfl rfl rfl hdM
      (by rw [hwdef] at EM0 ⊢; linear_combination EM0)
      (by rw [hwdef] at EM1 ⊢; linear_combination EM1)
      (by rw [hwdef] at EM2 ⊢; linear_combination EM2)
  refine ⟨⟨PP, MM, ss, hPs, hMs, hs0, hs1, hs2, hpot, NP, NM⟩, rfl, rfl, rfl, ?_⟩
  -- the critical kinetic identity
  rintro rfl rfl
  have hm : 2 * m = 3 * ((s' + 1 : ℕ) : ℤ) := by push_cast at hab ⊢; linarith
  obtain ⟨mN, rfl⟩ : ∃ mN : ℕ, m = (mN : ℤ) := ⟨m.toNat, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, mN = s' + 2 + j := ⟨mN - (s' + 2), by omega⟩
  subst hj
  -- derivatives of the scaled columns
  have Df : ∀ i, serD P.d (N2 * T.p i) = N2 * serD P.d (T.p i) := fun i => by
    rw [hN2, serD_single_mul]
  have df0 : N2 * serD P.d (T.p 0) = ofPS (psD P.d (z ^ (2 * n) * cP + PP 0)) := by
    rw [← Df, hp0, serD_ofPowerSeries]
  have df1 : N2 * serD P.d (T.p 1) = ofPS (psD P.d (z ^ (2 * n) * cP + PP 1)) := by
    rw [← Df, hp1, serD_ofPowerSeries]
  have df2 : N2 * serD P.d (T.p 2) = ofPS (psD P.d (z ^ (2 * n) * cP + PP 2)) := by
    rw [← Df, hp2, serD_ofPowerSeries]
  have df3 : N2 * serD P.d (T.p 3) = ofPS (psD P.d (-((z ^ (2 * n) * cP + PP 0) +
      (z ^ (2 * n) * cP + PP 1) + (z ^ (2 * n) * cP + PP 2)))) := by
    rw [← Df, hp3, serD_ofPowerSeries]
  have dg0 : serD P.d (T.q 0) = ofPS (psD P.d (cM + w * MM 0)) := by rw [hq0, serD_ofPowerSeries]
  have dg1 : serD P.d (T.q 1) = ofPS (psD P.d (cM + w * MM 1)) := by rw [hq1, serD_ofPowerSeries]
  have dg2 : serD P.d (T.q 2) = ofPS (psD P.d (cM + w * MM 2)) := by rw [hq2, serD_ofPowerSeries]
  have dg3 : serD P.d (T.q 3) = ofPS (psD P.d (-((cM + w * MM 0) + (cM + w * MM 1) +
      (cM + w * MM 2)))) := by rw [hq3, serD_ofPowerSeries]
  have hI := T.hinertia
  have hK := T.kinetic
  have hL := T.hL
  rw [Fin.sum_univ_four] at hI hK hL
  have hZ2m : (HahnSeries.single (2 * ((s' + 2 + j : ℕ) : ℤ)) (1 : F) : LaurentSeries F) =
      ofPS (z ^ (2 * (s' + 2 + j))) := by
    rw [← single_natCast_eq]; congr 1


  have hLam : (HahnSeries.single ((s' + 2 + j : ℕ) : ℤ) (algebraMap C F T.Lam) : LaurentSeries F) =
      ofPS (z ^ (s' + 2 + j) * PowerSeries.C (algebraMap C F T.Lam)) := by
    rw [map_mul, ← single_natCast_eq, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
      HahnSeries.single_mul_single, add_zero, one_mul]
  -- raw power-series identities
  have Iraw := sum4_transfer hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3
    (c := z ^ (2 * n)) (by rw [← hN2']; linear_combination N2 * hI)
  have Kraw := sum4_transfer df0 df1 df2 df3 dg0 dg1 dg2 dg3
    (c := z ^ (2 * n) * (z ^ (2 * (s' + 2 + j)) * PowerSeries.C (algebraMap C F T.U)))
    (by rw [map_mul, map_mul, ← hN2', ← hZ2m, HahnSeries.ofPowerSeries_C]
        linear_combination N2 * hK)
  have Araw := sum4_sub_transfer hp0 hp1 hp2 hp3 dg0 dg1 dg2 dg3 hq0 hq1 hq2 hq3 df0 df1 df2 df3
    (c := z ^ (2 * n) * (z ^ (s' + 2 + j) * PowerSeries.C (algebraMap C F T.Lam)))
    (by rw [map_mul, ← hN2', ← hLam]; linear_combination N2 * hL)
  have I2raw := congrArg (psD P.d) Iraw
  have hdP1 : psD P.d (PP 0) + psD P.d (PP 1) + psD P.d (PP 2) = 0 := by
    rw [← map_add, ← map_add, hPs, map_zero]
  have hdM1 : psD P.d (MM 0) + psD P.d (MM 1) + psD P.d (MM 2) = 0 := by
    rw [← map_add, ← map_add, hMs, map_zero]
  rw [hwdef] at Iraw Kraw Araw I2raw
  simp only [map_add, map_neg, Derivation.leibniz, smul_eq_mul, psD_X_pow, mul_zero,
    add_zero] at Kraw Araw I2raw
  have c4 : PowerSeries.C (4⁻¹ : F) * 4 = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := F)) 4, ← map_mul, inv_mul_cancel₀ h4, map_one]
  have K' : 12 * psD P.d cP * psD P.d cM + z ^ (2 * (s' + 1)) *
      (psD P.d (PP 0) * psD P.d (MM 0) + psD P.d (PP 1) * psD P.d (MM 1) +
        psD P.d (PP 2) * psD P.d (MM 2)) =
      z ^ (2 * (s' + 2 + j)) * PowerSeries.C (algebraMap C F T.U) :=
    mul_left_cancel₀ hw2 (by
      linear_combination Kraw -
        (4 * z ^ (2 * n) * z ^ (2 * (s' + 1) + 2 * n) * psD P.d cP +
          z ^ (2 * (s' + 1) + 2 * n) * (psD P.d (PP 0) + psD P.d (PP 1) + psD P.d (PP 2))) * hdM1 -
        4 * psD P.d cM * hdP1)
  have I1 : 12 * cP * cM + z ^ (2 * (s' + 1)) * (PP 0 * MM 0 + PP 1 * MM 1 + PP 2 * MM 2) = 1 :=
    mul_left_cancel₀ hw2 (by
      linear_combination Iraw -
        (4 * z ^ (2 * n) * z ^ (2 * (s' + 1) + 2 * n) * cP +
          z ^ (2 * (s' + 1) + 2 * n) * (PP 0 + PP 1 + PP 2)) * hMs - 4 * cM * hPs)
  have B1 : 24 * cP * psD P.d cM = z ^ (s' + 2) *
      (z ^ j * PowerSeries.C (algebraMap C F T.Lam) - 2 * z ^ s' *
        (PP 0 * psD P.d (MM 0) + PP 1 * psD P.d (MM 1) + PP 2 * psD P.d (MM 2))) :=
    mul_left_cancel₀ hw2 (by
      linear_combination (Araw + I2raw) -
        (8 * z ^ (2 * n) * z ^ (2 * (s' + 1) + 2 * n) * cP +
          2 * z ^ (2 * (s' + 1) + 2 * n) * (PP 0 + PP 1 + PP 2)) * hdM1 -
        8 * psD P.d cM * hPs)
  have B2 : 24 * psD P.d cP * cM = z ^ (s' + 2) *
      (-(z ^ j * PowerSeries.C (algebraMap C F T.Lam)) - 2 * z ^ s' *
        (psD P.d (PP 0) * MM 0 + psD P.d (PP 1) * MM 1 + psD P.d (PP 2) * MM 2)) :=
    mul_left_cancel₀ hw2 (by
      linear_combination (I2raw - Araw) -
        (8 * z ^ (2 * n) * z ^ (2 * (s' + 1) + 2 * n) * psD P.d cP +
          2 * z ^ (2 * (s' + 1) + 2 * n) *
            (psD P.d (PP 0) + psD P.d (PP 1) + psD P.d (PP 2))) * hMs -
        8 * cM * hdP1)
  exact star_kin_alg PowerSeries.X_ne_zero c4 K' I1 B1 B2

omit [CharZero C] [Algebra C F] in
private lemma star_cross_edge {N2 r p0 p3 q0 q3 : LaurentSeries F} {a0 a3 b0 b3 x : PowerSeries F}
    {n : ℕ} (hN2 : N2 = ofPS (z ^ (2 * n))) (hr : r = ofPS (z ^ n * x))
    (hp0 : N2 * p0 = ofPS a0) (hp3 : N2 * p3 = ofPS a3) (hq0 : q0 = ofPS b0) (hq3 : q3 = ofPS b3)
    (hZ : r ^ 2 * ((p3 - p0) * (q3 - q0)) = 1) : x ^ 2 * ((a3 - a0) * (b3 - b0)) = 1 := by
  have hz : (z ^ (2 * n) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  apply mul_left_cancel₀ hz
  apply ofPS_injective (F := F)
  simp only [map_mul, map_pow, map_sub, map_one]
  rw [← hp0, ← hp3, ← hq0, ← hq3]
  rw [hr, map_mul, map_pow] at hZ
  rw [hN2, map_pow]
  linear_combination ofPS z ^ (2 * n) * hZ

omit [CharZero C] in
/-- **Leading star squares** (Section 4.9, `sec:d2-tangent-star`): in the divided decomposition the
leading coefficient `ρ_i = (ev (xx i))⁻¹` of the star length `r_{i3}` satisfies
`ρ_i² = 4 c⁻(0) · P_i(0)`: the leading star squares are proportional to the centred plus column. -/
theorem star_square_lead {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (cP cM : PowerSeries F) (PP MM xx : Fin 3 → PowerSeries F)
    (hPs : PP 0 + PP 1 + PP 2 = 0)
    (hp0 : HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : F) * T.p 0 = ofPS (z ^ (2 * n) * cP + PP 0))
    (hp1 : HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : F) * T.p 1 = ofPS (z ^ (2 * n) * cP + PP 1))
    (hp2 : HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : F) * T.p 2 = ofPS (z ^ (2 * n) * cP + PP 2))
    (hq0 : T.q 0 = ofPS (cM + z ^ (2 * s + 2 * n) * MM 0))
    (hq1 : T.q 1 = ofPS (cM + z ^ (2 * s + 2 * n) * MM 1))
    (hq2 : T.q 2 = ofPS (cM + z ^ (2 * s + 2 * n) * MM 2))
    (hx2 : T.rr 2 = ofPS (z ^ n * xx 0)) (hx4 : T.rr 4 = ofPS (z ^ n * xx 1))
    (hx5 : T.rr 5 = ofPS (z ^ n * xx 2)) :
    ∀ i : Fin 3, ev (xx i) ^ 2 * (4 * ev cM * ev (PP i)) = 1 := by
  set N2 : LaurentSeries F := HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : F) with hN2
  have hN2' : N2 = ofPS (z ^ (2 * n)) := single_natCast_eq (2 * n)
  have sp := T.hp_sum
  have sq := T.hq_sum
  rw [Fin.sum_univ_four] at sp sq
  have hp3 : N2 * T.p 3 = ofPS (-((z ^ (2 * n) * cP + PP 0) + (z ^ (2 * n) * cP + PP 1) +
      (z ^ (2 * n) * cP + PP 2))) := by
    rw [map_neg, map_add, map_add, ← hp0, ← hp1, ← hp2]; linear_combination N2 * sp
  have hq3 : T.q 3 = ofPS (-((cM + z ^ (2 * s + 2 * n) * MM 0) + (cM + z ^ (2 * s + 2 * n) * MM 1) +
      (cM + z ^ (2 * s + 2 * n) * MM 2))) := by
    rw [map_neg, map_add, map_add, ← hq0, ← hq1, ← hq2]; linear_combination sq
  have e0 := congrArg ev (star_cross_edge hN2' hx2 hp0 hp3 hq0 hq3 (T.hZr 2))
  have e1 := congrArg ev (star_cross_edge hN2' hx4 hp1 hp3 hq1 hq3 (T.hZr 4))
  have e2 := congrArg ev (star_cross_edge hN2' hx5 hp2 hp3 hq2 hq3 (T.hZr 5))
  have hS := congrArg ev hPs
  have z1 : (0 : F) ^ (2 * n) = 0 := zero_pow (by omega)
  have z2 : (0 : F) ^ (2 * s + 2 * n) = 0 := zero_pow (by omega)
  simp only [map_mul, map_pow, map_sub, map_neg, map_add, map_one, map_zero,
    PowerSeries.constantCoeff_X, z1, z2, zero_mul, zero_add, add_zero] at e0 e1 e2 hS
  intro i
  fin_cases i
  · change ev (xx 0) ^ 2 * (4 * ev cM * ev (PP 0)) = 1
    linear_combination e0 - ev (xx 0) ^ 2 * (4 * ev cM) * hS
  · change ev (xx 1) ^ 2 * (4 * ev cM * ev (PP 1)) = 1
    linear_combination e1 - ev (xx 1) ^ 2 * (4 * ev cM) * hS
  · change ev (xx 2) ^ 2 * (4 * ev cM * ev (PP 2)) = 1
    linear_combination e2 - ev (xx 2) ^ 2 * (4 * ev cM) * hS

end TangentPoleModel

/-- If the leading centred plus differences have a constant ratio, then all ratios of quantities
whose squares are inversely proportional to the centred plus column are constant. -/
theorem StarCore.lengths_const {P : FlowCoeff C F} {a b : ℕ} (K : StarCore P a b)
    (h : P.d ((K.Pc 0 - K.Pc 2) / (K.Pc 0 - K.Pc 1)) = 0) {x : Fin 3 → F} {κ : F}
    (hx : ∀ i, x i ^ 2 * (κ * K.Pc i) = 1) (i j : Fin 3) : P.d (x i / x j) = 0 := by
  obtain ⟨u, c, hu, hc⟩ := K.centered_const h
  have h2 : (2 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 2
  have hi := hx i
  have hj := hx j
  rw [hc] at hi hj
  have hxi : x i ≠ 0 := by rintro h0; rw [h0] at hi; simp at hi
  have hxj : x j ≠ 0 := by rintro h0; rw [h0] at hj; simp at hj
  have hκ : κ ≠ 0 := by rintro h0; rw [h0] at hi; simp at hi
  have hci : algebraMap C F (c i) ≠ 0 := by rintro h0; rw [h0] at hi; simp at hi
  have hsq : (x i / x j) ^ 2 = algebraMap C F (c j / c i) := by
    rw [map_div₀, div_pow, div_eq_div_iff (pow_ne_zero 2 hxj) hci]
    have e : κ * u * (x i ^ 2 * algebraMap C F (c i)) = κ * u * (algebraMap C F (c j) * x j ^ 2) := by
      linear_combination hi - hj
    exact mul_left_cancel₀ (mul_ne_zero hκ hu) e
  have e := congrArg P.d hsq
  rw [P.d.map_algebraMap, pow_two, P.d.leibniz, smul_eq_mul] at e
  have e' : 2 * (x i / x j) * P.d (x i / x j) = 0 := by linear_combination e
  exact (mul_eq_zero.mp e').resolve_left (mul_ne_zero h2 (div_ne_zero hxi hxj))

/-- **The star of three maximal poles at the level of the divided decomposition** (Sections
4.9-4.10): for every relative order (`a = 0` or `b = 0`, `a + 2m = b + 3s`), the leading
coefficients `(ev (xx i))⁻¹` of the three star lengths have constant ratios, i.e. the projective
distance image is NOT a curve. Inputs: the divided decomposition (see `exists_starCore`) and the
named `CriticalStarExclusion P` (Section 4.10; only used when `a = b = 0`). -/
theorem TangentPoleModel.star_lengths_const {P : FlowCoeff C F} {m : ℤ} (T : TangentPoleModel P m)
    {n s a b : ℕ} (hn : 0 < n) (hs : 0 < s) (hab : (a : ℤ) + 2 * m = b + 3 * s)
    (hzero : a = 0 ∨ b = 0) (hE : CriticalStarExclusion P)
    (cP cM : PowerSeries F) (PP MM ss xx : Fin 3 → PowerSeries F)
    (hPs : PP 0 + PP 1 + PP 2 = 0) (hMs : MM 0 + MM 1 + MM 2 = 0)
    (hp0 : HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : F) * T.p 0 = ofPS (z ^ (2 * n) * cP + PP 0))
    (hp1 : HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : F) * T.p 1 = ofPS (z ^ (2 * n) * cP + PP 1))
    (hp2 : HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : F) * T.p 2 = ofPS (z ^ (2 * n) * cP + PP 2))
    (hq0 : T.q 0 = ofPS (cM + z ^ (2 * s + 2 * n) * MM 0))
    (hq1 : T.q 1 = ofPS (cM + z ^ (2 * s + 2 * n) * MM 1))
    (hq2 : T.q 2 = ofPS (cM + z ^ (2 * s + 2 * n) * MM 2))
    (hr0 : HahnSeries.single (s : ℤ) (1 : F) * T.rr 0 = ofPS (ss 0))
    (hr1 : HahnSeries.single (s : ℤ) (1 : F) * T.rr 1 = ofPS (ss 1))
    (hr3 : HahnSeries.single (s : ℤ) (1 : F) * T.rr 3 = ofPS (ss 2))
    (hx2 : T.rr 2 = ofPS (z ^ n * xx 0)) (hx4 : T.rr 4 = ofPS (z ^ n * xx 1))
    (hx5 : T.rr 5 = ofPS (z ^ n * xx 2)) (i j : Fin 3) :
    P.d (ev (xx i) / ev (xx j)) = 0 := by
  have hsq := T.star_square_lead hn hs cP cM PP MM xx hPs hp0 hp1 hp2 hq0 hq1 hq2 hx2 hx4 hx5
  obtain ⟨K, rfl, rfl, rfl, hkin⟩ := T.exists_starCore hs hab cP cM PP MM ss xx hPs hMs
    hp0 hp1 hp2 hq0 hq1 hq2 hr0 hr1 hr3 hx2 hx4 hx5
  have hratio : P.d ((K.Pc 0 - K.Pc 2) / (K.Pc 0 - K.Pc 1)) = 0 := by
    rcases hzero with rfl | rfl
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact K.ratio_const_of_crit hE (hkin rfl rfl)
      · exact K.ratio_const_of_pos hb
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact K.ratio_const_of_crit hE (hkin rfl rfl)
      · exact (K.false_of_neg ha).elim
  exact K.lengths_const hratio (x := fun i => ev (xx i)) (κ := 4 * ev cM) hsq i j

end

end DimTwoTangent
end Saari.EqualMass
