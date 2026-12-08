import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic
import SaariVerification.Gram

/-!
The conic obstruction in the one-dimensional equal-mass argument.
We use a line through a simple zero to parametrize the conic explicitly.
The numerator of the discriminant product then has odd multiplicity at zero.
-/
namespace SaariVerification

noncomputable section
open Polynomial

private theorem conic_bounds {a b c S Q : ℝ}
    (ha : 4 < a) (hb : 4 < b) (hc : 4 < c) (hs : a + b + c = S)
    (hq : a ^ 2 + b ^ 2 + c ^ 2 = Q) : 12 < S ∧ Q < (S - 8) ^ 2 + 32 := by
  constructor
  · linarith
  · have hab := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
    have hac := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hc)
    have hbc := mul_pos (sub_pos.mpr hb) (sub_pos.mpr hc)
    rw [← hs, ← hq]
    nlinarith only [hab, hac, hbc]

private theorem no_two_levels {S Q c d : ℝ} {e : ℂ}
    (hs : 12 < S) (hq : Q < (S - 8) ^ 2 + 32)
    (hc : c = 0 ∨ c = 4) (hd : d = 0 ∨ d = 4)
    (hsum : (c : ℂ) + d + e = S) (hsq : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 + e ^ 2 = Q) : False := by
  have he : e = ((S - c - d : ℝ) : ℂ) := by
    push_cast
    linear_combination hsum
  rw [he, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_add, ← Complex.ofReal_add] at hsq
  have hreal := Complex.ofReal_injective hsq
  have hs₈ : 0 < S - 8 := by linarith
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> nlinarith only [hreal, hs₈, hq]

private def levelDisc (S Q c : ℝ) : ℝ := 2 * (Q - c ^ 2) - (S - c) ^ 2

private theorem simple_level {S Q : ℝ} (hS : 12 < S) :
    ∃ c : ℝ, (c = 0 ∨ c = 4) ∧ levelDisc S Q c ≠ 0 := by
  by_cases h₀ : levelDisc S Q 0 = 0
  · refine ⟨4, Or.inr rfl, ?_⟩
    intro h₄
    unfold levelDisc at h₀ h₄
    nlinarith only [h₀, h₄, hS]
  · exact ⟨0, Or.inl rfl, h₀⟩

/-- A level x = 0 or x = 4 meets the conic at a point where y ≠ z and where
    both other factors of the discriminant product are nonzero. -/
private theorem simple_point {S Q : ℝ} (hS : 12 < S) (hQ : Q < (S - 8) ^ 2 + 32) :
    ∃ (c : ℝ) (y z : ℂ), (c = 0 ∨ c = 4) ∧
      (c : ℂ) + y + z = S ∧ (c : ℂ) ^ 2 + y ^ 2 + z ^ 2 = Q ∧ y ≠ z ∧
      y ≠ 0 ∧ y ≠ 4 ∧ z ≠ 0 ∧ z ≠ 4 := by
  obtain ⟨c, hc, hd⟩ := simple_level (Q := Q) hS
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (↑(levelDisc S Q c) : ℂ) (by decide : 0 < 2)
  have hw₀ : w ≠ 0 := by
    intro h
    apply hd
    apply Complex.ofReal_injective
    simpa [h] using hw.symm
  let y : ℂ := (↑S - ↑c + w) / 2
  let z : ℂ := (↑S - ↑c - w) / 2
  have hsum : (c : ℂ) + y + z = S := by dsimp [y, z]; ring
  have hsquares : (c : ℂ) ^ 2 + y ^ 2 + z ^ 2 = Q := by
    unfold levelDisc at hw
    push_cast at hw
    dsimp [y, z]
    linear_combination hw / 2
  have hdiff : y ≠ z := by
    intro h
    apply hw₀
    dsimp [y, z] at h
    linear_combination h
  have hy (d : ℝ) (hd : d = 0 ∨ d = 4) : y ≠ (d : ℂ) := by
    intro h
    exact no_two_levels hS hQ hc hd (by simpa [h] using hsum) (by simpa [h] using hsquares)
  have hz (d : ℝ) (hd : d = 0 ∨ d = 4) : z ≠ (d : ℂ) := by
    intro h
    apply no_two_levels hS hQ (e := y) hc hd
    · rw [h] at hsum
      linear_combination hsum
    · rw [h] at hsquares
      linear_combination hsquares
  exact ⟨c, y, z, hc, hsum, hsquares, hdiff, by simpa using hy 0 (Or.inl rfl),
    by simpa using hy 4 (Or.inr rfl), by simpa using hz 0 (Or.inl rfl),
    by simpa using hz 4 (Or.inr rfl)⟩

private abbrev toRat : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)

private theorem toRat_injective : Function.Injective toRat :=
  IsFractionRing.injective ℂ[X] (RatFunc ℂ)

/-- A rational function with odd multiplicity at a finite root is not a square.
    The displayed denominator contributes an even multiplicity. -/
theorem simple_root_nonsquare {F : Type*} [Field F] (c : F) (p d : F[X])
    (hp : p.eval c ≠ 0) (hd : d ≠ 0) :
    ¬ IsSquare (algebraMap F[X] (RatFunc F) ((X - C c) * p) /
      algebraMap F[X] (RatFunc F) d ^ 6) := by
  let toRat := algebraMap F[X] (RatFunc F)
  have toRat_injective : Function.Injective toRat := IsFractionRing.injective F[X] (RatFunc F)
  rintro ⟨f, hf⟩
  change toRat ((X - C c) * p) / toRat d ^ 6 = f * f at hf
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := F[X]) f
  change toRat a / toRat b = f at hab
  have hb₀ : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hp₀ : p ≠ 0 := by intro h; simp [h] at hp
  have hd' : toRat d ≠ 0 := (map_ne_zero_iff toRat toRat_injective).mpr hd
  have hb' : toRat b ≠ 0 := (map_ne_zero_iff toRat toRat_injective).mpr hb₀
  have heq : ((X - C c) * p) * b ^ 2 = a ^ 2 * d ^ 6 := by
    rw [← hab] at hf
    apply toRat_injective
    simp only [map_mul, map_pow]
    field_simp only [map_mul, hb', hd', pow_ne_zero, Ne, not_false_eq_true, mul_ne_zero] at hf
    linear_combination hf
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at heq
    exact (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero c) hp₀) (pow_ne_zero _ hb₀)) heq
  have horder := congrArg (rootMultiplicity c) heq
  have hmX : (X - C c).rootMultiplicity c = 1 := rootMultiplicity_X_sub_C_self
  have hmp : p.rootMultiplicity c = 0 := rootMultiplicity_eq_zero hp
  have hm_pow (v : F[X]) (hv : v ≠ 0) (n : ℕ) :
      (v ^ n).rootMultiplicity c = n * v.rootMultiplicity c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hv) hv), ih, Nat.succ_mul]
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero c) hp₀) (pow_ne_zero _ hb₀)),
    rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero c) hp₀), hmX, hmp,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ ha₀) (pow_ne_zero _ hd)),
    hm_pow _ hb₀, hm_pow _ ha₀, hm_pow _ hd] at horder
  omega

/-- A rational function with odd multiplicity at zero is not a square. -/
theorem simple_zero_nonsquare {F : Type*} [Field F] (p d : F[X])
    (hp : p.eval 0 ≠ 0) (hd : d ≠ 0) :
    ¬ IsSquare (algebraMap F[X] (RatFunc F) (X * p) /
      algebraMap F[X] (RatFunc F) d ^ 6) := by
  simpa only [C_0, sub_zero] using simple_root_nonsquare 0 p d hp hd

/-- The two normalized affine factors and their product represent
    distinct nontrivial square classes in the rational function field. -/
theorem normalized_adjacent_rational_nonsquares {F : Type*} [Field F] :
    let m := algebraMap F[X] (RatFunc F)
    ¬IsSquare (m X) ∧ ¬IsSquare (m (X - C 1)) ∧ ¬IsSquare (m X * m (X - C 1)) := by
  intro m
  refine ⟨?_, ?_, ?_⟩
  · simpa only [eval_one, mul_one, map_one, one_pow, div_one] using
      simple_zero_nonsquare (1 : F[X]) 1 (by simp) one_ne_zero
  · simpa only [eval_one, mul_one, map_one, one_pow, div_one] using
      simple_root_nonsquare (1 : F) 1 1 (by simp) one_ne_zero
  · rw [← map_mul]
    have h := simple_zero_nonsquare (X - C (1 : F)) 1 (by simp) one_ne_zero
    change ¬IsSquare (m (X * (X - C 1)) / m 1 ^ 6) at h
    rwa [show m (1 : F[X]) = 1 from map_one m, one_pow, div_one] at h

/-- The two normalized affine factors have independent square
    classes after multiplication by arbitrary nonzero constants. -/
theorem scaled_adjacent_rational_nonsquares {F : Type*} [Field F] (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    let m := algebraMap F[X] (RatFunc F)
    ¬IsSquare (m (C a * X)) ∧ ¬IsSquare (m (C b * (X - C 1))) ∧
      ¬IsSquare (m (C a * X) * m (C b * (X - C 1))) := by
  intro m
  have hOne : m (1 : F[X]) = 1 := map_one m
  refine ⟨?_, ?_, ?_⟩
  · have h := simple_zero_nonsquare (C a) 1 (by simpa only [eval_C] using ha) one_ne_zero
    change ¬IsSquare (m (X * C a) / m (1 : F[X]) ^ 6) at h
    simpa only [hOne, one_pow, div_one, mul_comm X (C a)] using h
  · have h := simple_root_nonsquare (1 : F) (C b) 1
      (by simpa only [eval_C] using hb) one_ne_zero
    change ¬IsSquare (m ((X - C 1) * C b) / m (1 : F[X]) ^ 6) at h
    simpa only [hOne, one_pow, div_one, mul_comm (X - C 1) (C b)] using h
  · have hEval : (C (a * b) * (X - C 1)).eval 0 ≠ 0 := by
      simpa using mul_ne_zero ha hb
    have h := simple_zero_nonsquare _ 1 hEval one_ne_zero
    change ¬IsSquare (m (X * (C (a * b) * (X - C 1))) / m (1 : F[X]) ^ 6) at h
    have hFactor : X * (C (a * b) * (X - C 1)) = (C a * X) * (C b * (X - C 1)) := by
      rw [map_mul]
      ring
    rwa [hOne, one_pow, div_one, hFactor, map_mul m] at h

/-- A rational parametrization of the normalized pair-sum conic for which
    the discriminant product is not a square. The data are a physical
    point strictly above 4 in each pair sum and strict nondegeneracy. -/
theorem conic_discriminant_nonsquare_with_base {a b c S Q : ℝ}
    (ha : 4 < a) (hb : 4 < b) (hc : 4 < c) (hs : a + b + c = S)
    (hq : a ^ 2 + b ^ 2 + c ^ 2 = Q) (hnd : S ^ 2 < 3 * Q) :
    ∃ x y z : RatFunc ℂ,
      x + y + z = RatFunc.C (S : ℂ) ∧
      x ^ 2 + y ^ 2 + z ^ 2 = RatFunc.C (Q : ℂ) ∧
      (∃ (s v w u : ℂ), s + v + w = (S : ℂ) ∧ s ^ 2 + v ^ 2 + w ^ 2 = (Q : ℂ) ∧ x ≠ RatFunc.C s ∧
        (y - RatFunc.C v) / (x - RatFunc.C s) - RatFunc.C u = RatFunc.X) ∧
      ¬ IsSquare (x * (x - 4) * (y * (y - 4)) * (z * (z - 4))) := by
  obtain ⟨hS, hQ⟩ := conic_bounds ha hb hc hs hq
  obtain ⟨s, v, w, hslevel, hsum, hsquare, hvw, hv₀, hv₄, hw₀, hw₄⟩ :=
    simple_point hS hQ
  let u₀ : ℂ := (w - s) / (v - w)
  have hbase : (v - w) * u₀ = w - s := by
    dsimp [u₀]
    field_simp [sub_ne_zero.mpr hvw]
  let U : ℂ[X] := C u₀ + X
  let D : ℂ[X] := 1 + U ^ 2 + (1 + U) ^ 2
  let E : ℂ[X] := C (2 * (v - w)) * X
  have hD₀ : D.eval 0 ≠ 0 := by
    have hDidentity : D.eval 0 * (v - w) ^ 2 = (3 * (Q : ℂ) - (S : ℂ) ^ 2) := by
      simp [D, U]
      linear_combination (2 * (v - w) * u₀ + 2 * (v - w) + 2 * (w - s)) * hbase +
        3 * hsquare - ((s : ℂ) + v + w + S) * hsum
    intro hd
    rw [hd, zero_mul] at hDidentity
    have hn : (3 * Q - S ^ 2 : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hnd)
    apply hn
    apply Complex.ofReal_injective
    push_cast
    exact hDidentity.symm
  have hD : D ≠ 0 := by intro h; simp [h] at hD₀
  have hDr : toRat D ≠ 0 := (map_ne_zero_iff toRat toRat_injective).mpr hD
  let Nx := C (s : ℂ) * D - E
  let Ny := C v * D - E * U
  let Nz := C w * D + E * (1 + U)
  let x := toRat Nx / toRat D
  let y := toRat Ny / toRat D
  let z := toRat Nz / toRat D
  have castC (k : ℂ) : toRat (C k) = RatFunc.C k :=
    IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ) k |>.symm
  have hNsum : Nx + Ny + Nz = C (S : ℂ) * D := by
    have hh := congrArg (C : ℂ →+* ℂ[X]) hsum
    simp only [map_add] at hh
    dsimp [Nx, Ny, Nz]
    linear_combination D * hh
  have hdot : 2 * (C (s : ℂ) + C v * U - C w * (1 + U)) = E := by
    have hh := congrArg (C : ℂ →+* ℂ[X]) hbase
    simp only [map_sub, map_mul] at hh
    dsimp [U, E]
    simp only [map_mul, map_sub, map_ofNat]
    linear_combination 2 * hh
  have hNsquare : Nx ^ 2 + Ny ^ 2 + Nz ^ 2 = C (Q : ℂ) * D ^ 2 := by
    have hh := congrArg (C : ℂ →+* ℂ[X]) hsquare
    simp only [map_add, map_pow] at hh
    calc
      Nx ^ 2 + Ny ^ 2 + Nz ^ 2 =
          (C (s : ℂ) ^ 2 + C v ^ 2 + C w ^ 2) * D ^ 2 := by
        dsimp only [Nx, Ny, Nz]
        linear_combination -(D * E) * hdot
      _ = _ := by rw [hh]
  refine ⟨x, y, z, ?_, ?_, ?_, ?_⟩
  · dsimp [x, y, z]
    rw [← add_div, ← add_div, ← map_add, ← map_add, hNsum, map_mul, mul_div_cancel_right₀ _ hDr, castC]
  · dsimp [x, y, z]
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← map_pow, ← map_pow, ← map_pow,
      ← map_add, ← map_add, hNsquare, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hDr),
      castC]
  · have hx : x - RatFunc.C (s : ℂ) = -(toRat E) / toRat D := by
      dsimp only [x, Nx]
      rw [map_sub, map_mul, castC, sub_div, mul_div_cancel_right₀ _ hDr]
      ring
    have hy : y - RatFunc.C v = -(toRat E) / toRat D * toRat U := by
      dsimp only [y, Ny]
      rw [map_sub, map_mul, map_mul, castC, sub_div, mul_div_cancel_right₀ _ hDr]
      ring
    have hE : E ≠ 0 := mul_ne_zero
      (C_ne_zero.mpr (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hvw))) X_ne_zero
    have hxn : x - RatFunc.C (s : ℂ) ≠ 0 := by
      rw [hx]
      exact div_ne_zero (neg_ne_zero.mpr ((map_ne_zero_iff toRat toRat_injective).mpr hE)) hDr
    refine ⟨s, v, w, u₀, hsum, hsquare, sub_ne_zero.mp hxn, ?_⟩
    rw [hy, ← hx, mul_comm, mul_div_cancel_right₀ _ hxn]
    simp [U, castC]
  · have hxfactor : ∃ P : ℂ[X], P.eval 0 ≠ 0 ∧ Nx * (Nx - 4 * D) = X * P := by
      have hcoef : 2 * (v - w) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hvw)
      rcases hslevel with hs₀ | hs₄
      · refine ⟨-(C (2 * (v - w))) * (Nx - 4 * D), ?_, ?_⟩
        · simp [Nx, E, hs₀, hcoef, hD₀]
        · simp [Nx, E, hs₀]
          ring
      · refine ⟨-(C (2 * (v - w))) * Nx, ?_, ?_⟩
        · simp [Nx, E, hs₄, hcoef, hD₀]
        · have hcs : C (s : ℂ) = (4 : ℂ[X]) := by
            rw [hs₄, Complex.ofReal_ofNat, map_ofNat]
          simp only [Nx, E, hcs]
          ring
    obtain ⟨P, hP, hNx⟩ := hxfactor
    let H := P * (Ny * (Ny - 4 * D)) * (Nz * (Nz - 4 * D))
    have hH : H.eval 0 ≠ 0 := by
      have hy : v * D.eval 0 - 4 * D.eval 0 ≠ 0 := by
        convert mul_ne_zero (sub_ne_zero.mpr hv₄) hD₀ using 1
        ring
      have hz : w * D.eval 0 - 4 * D.eval 0 ≠ 0 := by
        convert mul_ne_zero (sub_ne_zero.mpr hw₄) hD₀ using 1
        ring
      simp [H, Ny, Nz, E, hP, hv₀, hw₀, hD₀, hy, hz]
    have numerator (N : ℂ[X]) :
        (toRat N / toRat D) * (toRat N / toRat D - 4) =
          toRat (N * (N - 4 * D)) / toRat D ^ 2 := by
      simp only [map_mul, map_sub, map_ofNat]
      field_simp [hDr]
      ring
    dsimp [x, y, z]
    rw [numerator, numerator, numerator, ← mul_div_mul_comm, ← mul_div_mul_comm,
      ← map_mul, ← map_mul, hNx]
    have hprod : X * P * (Ny * (Ny - 4 * D)) * (Nz * (Nz - 4 * D)) = X * H := by
      dsimp [H]
      ring
    rw [hprod]
    convert simple_zero_nonsquare H D hH hD using 2
    ring

/-- The rational pair-sum conic has a nonsquare discriminant product. -/
theorem conic_discriminant_nonsquare {a b c S Q : ℝ}
    (ha : 4 < a) (hb : 4 < b) (hc : 4 < c) (hs : a + b + c = S)
    (hq : a ^ 2 + b ^ 2 + c ^ 2 = Q) (hnd : S ^ 2 < 3 * Q) :
    ∃ x y z : RatFunc ℂ,
      x + y + z = RatFunc.C (S : ℂ) ∧
      x ^ 2 + y ^ 2 + z ^ 2 = RatFunc.C (Q : ℂ) ∧
      (∃ (s v u : ℂ), x ≠ RatFunc.C s ∧
        (y - RatFunc.C v) / (x - RatFunc.C s) - RatFunc.C u = RatFunc.X) ∧
      ¬ IsSquare (x * (x - 4) * (y * (y - 4)) * (z * (z - 4))) := by
  obtain ⟨x, y, z, hS, hQ, ⟨s, v, _, u, _, _, hx, ht⟩, hDisc⟩ :=
    conic_discriminant_nonsquare_with_base ha hb hc hs hq hnd
  exact ⟨x, y, z, hS, hQ, ⟨s, v, u, hx, ht⟩, hDisc⟩

/-- A field extension containing the signed lengths still cannot satisfy
    the planar Gram equation when the normalized pair sums have the conic
    discriminant obstruction. -/
theorem normalized_pair_gram_obstruction {F K : Type*} [Field F] [Field K] [CharZero K]
    (f : F →+* K) (x y z : F) (r₁ r₂ r₃ b₁ b₂ b₃ : K)
    (hdisc : ¬ IsSquare (x * (x - 4) * (y * (y - 4)) * (z * (z - 4))))
    (hx : r₁ + b₁ = f x) (hy : r₂ + b₂ = f y) (hz : r₃ + b₃ = f z)
    (h₁ : r₁ * b₁ = r₁ + b₁) (h₂ : r₂ * b₂ = r₂ + b₂) (h₃ : r₃ * b₃ = r₃ + b₃) :
    doubledGram (r₁ ^ 2) (r₂ ^ 2) (r₃ ^ 2) (b₃ ^ 2) (b₂ ^ 2) (b₁ ^ 2) ≠ 0 := by
  intro hg
  have hxyz : x * y * z ≠ 0 := by
    intro he
    apply hdisc
    refine ⟨0, ?_⟩
    calc
      x * (x - 4) * (y * (y - 4)) * (z * (z - 4)) =
          (x * y * z) * ((x - 4) * (y - 4) * (z - 4)) := by ring
      _ = 0 * 0 := by rw [he, zero_mul, zero_mul]
  apply hdisc
  simpa using gram_square_in_base f x y z 1 1 1 r₁ r₂ r₃ b₁ b₂ b₃ hx hy hz hxyz
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃) hg

end
end SaariVerification
