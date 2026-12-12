import Saari.EqualMassDimTwo.TangentSeriesPoleOrders

/-!
# Equal-Mass (`no_dim_two`): four maximal poles with adjacent zeros, order
analysis (TeX Section 4.8, `sec:d2-tangent-four-adjacent`) (`0 sorry`)

Pure Laurent-series statements (any coefficient field), bodies `0,1,2,3`, zero edges `{0,1}`,
`{0,2}`, the other four edges with poles of order `n`, frame normalised on the polar edge `{1,2}`.

* `fourAdj_frame`: common zero order `s`, opposite nontrue zeros, orders `2s + n` of the small
  components, holomorphic rescaled coordinates, nonzero leading position of body `3`;
* `rot_regular`: the Newton-equation argument of Section `sec:d2-tangent-four-adjacent`: the scaled rotation rate of the
  frame is regular and `3s ≤ 2m`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent
namespace Ord

open Finset

section FourAdj

variable {F : Type*} [Field F]

theorem Ge.succ_of_not_ex {x : LaurentSeries F} {k : ℤ} (h : Ge x k) (h' : ¬Ex x k) :
    Ge x (k + 1) := by
  by_cases h0 : x = 0
  · rw [h0]; exact Ge.zero _
  · obtain ⟨j, hj⟩ := ex_of_ne_zero h0
    have h1 := hj.le_of_ge h
    have h2 : j ≠ k := fun e => h' (e ▸ hj)
    exact hj.ge.mono (by omega)

theorem ex_of_mul_ge {x y : LaurentSeries F} {a b : ℤ} (hx : Ge x a) (hy : Ge y b)
    (h : Ex (x * y) (a + b)) : Ex x a ∧ Ex y b := by
  obtain ⟨i, hi⟩ := ex_of_ne_zero (left_ne_zero_of_mul h.ne_zero)
  obtain ⟨j, hj⟩ := ex_of_ne_zero (right_ne_zero_of_mul h.ne_zero)
  have h1 := hi.le_of_ge hx
  have h2 := hj.le_of_ge hy
  have h3 := (hi.mul hj).unique h
  exact ⟨hi.cast (by omega), hj.cast (by omega)⟩

/-- ultrametric triangle: the minimum of the three orders is attained twice. -/
theorem tri {x y w : LaurentSeries F} {kx ky kw : ℤ} (hx : Ex x kx) (hy : Ex y ky)
    (hw : Ex w kw) (e : w = x - y) :
    (kx ≤ kw ∨ ky ≤ kw) ∧ (kw ≤ kx ∨ ky ≤ kx) ∧ (kx ≤ ky ∨ kw ≤ ky) :=
  ⟨ultra hx hy.neg hw (by rw [e]; ring), ultra hw hy hx (by rw [e]; ring),
    ultra hx hw.neg hy (by rw [e]; ring)⟩

theorem Ex.pow {x : LaurentSeries F} {k : ℤ} (h : Ex x k) (j : ℕ) : Ex (x ^ j) (j * k) := by
  induction j with
  | zero => simpa using (Ex.one (F := F))
  | succ j ih =>
    rw [pow_succ]
    exact (ih.mul h).cast (by push_cast; ring)

theorem Ge.pow {x : LaurentSeries F} {k : ℤ} (h : Ge x k) (j : ℕ) : Ge (x ^ j) (j * k) := by
  induction j with
  | zero => simpa using (Ex.one (F := F)).ge
  | succ j ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (by push_cast; linarith)

theorem ex_of_sq_mul {r X : LaurentSeries F} {k : ℤ} (hr : Ex r k) (h : r ^ 2 * X = 1) :
    Ex X (-(2 * k)) := by
  have hX : X ≠ 0 := by rintro rfl; simp at h
  obtain ⟨t, ht⟩ := ex_of_ne_zero hX
  have h1 := hr.pow_two.mul ht
  rw [h] at h1
  have := Ex.one.unique h1
  exact ht.cast (by omega)

theorem tri_lt {kx ky kw : ℤ}
    (h : (kx ≤ kw ∨ ky ≤ kw) ∧ (kw ≤ kx ∨ ky ≤ kx) ∧ (kx ≤ ky ∨ kw ≤ ky)) (hlt : kx < ky) :
    kw = kx := by omega

theorem int_stage1 {a0 b0 a1 b1 n s : ℤ} (hn : 0 < n) (hs : 0 < s)
    (c0 : a0 + b0 = -(2 * -s)) (c1 : a1 + b1 = -(2 * -s))
    (tA : (a1 ≤ -n ∨ a0 ≤ -n) ∧ (-n ≤ a1 ∨ a0 ≤ a1) ∧ (a1 ≤ a0 ∨ -n ≤ a0))
    (tB : (b1 ≤ -n ∨ b0 ≤ -n) ∧ (-n ≤ b1 ∨ b0 ≤ b1) ∧ (b1 ≤ b0 ∨ -n ≤ b0)) :
    (a0 = -n ∧ b0 = 2 * s + n ∧ a1 = 2 * s + n ∧ b1 = -n) ∨
      (a0 = 2 * s + n ∧ b0 = -n ∧ a1 = -n ∧ b1 = 2 * s + n) := by
  omega

theorem int_stage2 {a2 b2 a4 b4 a5 b5 a0 a1 b0 b1 n : ℤ} (_hn : 0 < n)
    (c2 : a2 + b2 = -(2 * n)) (c4 : a4 + b4 = -(2 * n)) (c5 : a5 + b5 = -(2 * n))
    (ga0 : -n ≤ a0) (ga1 : -n ≤ a1) (hb : b0 = -n ∨ b1 = -n)
    (tA4 : (a2 ≤ a4 ∨ a0 ≤ a4) ∧ (a4 ≤ a2 ∨ a0 ≤ a2) ∧ (a2 ≤ a0 ∨ a4 ≤ a0))
    (tA5 : (a2 ≤ a5 ∨ a1 ≤ a5) ∧ (a5 ≤ a2 ∨ a1 ≤ a2) ∧ (a2 ≤ a1 ∨ a5 ≤ a1))
    (tB4 : (b2 ≤ b4 ∨ b0 ≤ b4) ∧ (b4 ≤ b2 ∨ b0 ≤ b2) ∧ (b2 ≤ b0 ∨ b4 ≤ b0))
    (tB5 : (b2 ≤ b5 ∨ b1 ≤ b5) ∧ (b5 ≤ b2 ∨ b1 ≤ b2) ∧ (b2 ≤ b1 ∨ b5 ≤ b1)) :
    -n ≤ a2 := by
  by_contra hlt
  have q4 : a4 = a2 := tri_lt tA4 (by clear tA4 tA5 tB4 tB5 hb; omega)
  have q5 : a5 = a2 := tri_lt tA5 (by clear tA4 tA5 tB4 tB5 hb; omega)
  obtain ⟨-, -, h4⟩ := tB4
  obtain ⟨-, -, h5⟩ := tB5
  clear tA4 tA5
  omega

/-- **Opposite nontrue zeros** at the edges `{0,1}`, `{0,2}`: the edge `{0,1}` is large in the
column `A`, the edge `{0,2}` in the column `B`; both columns have poles of order at most `n`; body
`3` has a nonzero leading position. -/
def FourAdjType (A B : Fin 4 → LaurentSeries F) (s n : ℕ) : Prop :=
  Ex (A 1 - A 0) (-(n : ℤ)) ∧ Ex (B 1 - B 0) (2 * (s : ℤ) + n) ∧
    Ex (A 2 - A 0) (2 * (s : ℤ) + n) ∧ Ex (B 2 - B 0) (-(n : ℤ)) ∧
    (∀ i, Ge (A i) (-(n : ℤ))) ∧ (∀ i, Ge (B i) (-(n : ℤ))) ∧
    (Ex (A 3) (-(n : ℤ)) ∨ Ex (B 3) (-(n : ℤ)))

variable [CharZero F]

set_option maxHeartbeats 1600000 in
/-- **Frame of a maximal pole edge** (TeX Section `sec:d2-tangent-four-adjacent`). -/
theorem fourAdj_frame {A B : Fin 4 → LaurentSeries F} {ρ : Fin 6 → LaurentSeries F} {n : ℕ}
    {s0 s1 : ℤ} (hn : 0 < n)
    (hA : ∑ i, A i = 0) (hB : ∑ i, B i = 0) (hI : ∑ i, A i * B i = 1)
    (hZ : ∀ e, ρ e ^ 2 * ((A (sqDistPair e).2 - A (sqDistPair e).1) *
      (B (sqDistPair e).2 - B (sqDistPair e).1)) = 1)
    (hU : Ge (∑ e, ρ e) 0)
    (h0 : Ex (ρ 0) (-s0)) (hs0 : 0 < s0) (h1 : Ex (ρ 1) (-s1)) (hs1 : 0 < s1)
    (h2 : Ex (ρ 2) n) (h3 : Ex (ρ 3) n) (h4 : Ex (ρ 4) n) (h5 : Ex (ρ 5) n)
    (fA : Ex (A 2 - A 1) (-(n : ℤ))) (fB : Ex (B 2 - B 1) (-(n : ℤ))) :
    ∃ s : ℕ, 0 < s ∧ Ex (ρ 0) (-(s : ℤ)) ∧ Ex (ρ 1) (-(s : ℤ)) ∧
      (FourAdjType A B s n ∨ FourAdjType B A s n) := by
  have e0 : ρ 0 ^ 2 * ((A 1 - A 0) * (B 1 - B 0)) = 1 := hZ 0
  have e1 : ρ 1 ^ 2 * ((A 2 - A 0) * (B 2 - B 0)) = 1 := hZ 1
  have e2 : ρ 2 ^ 2 * ((A 3 - A 0) * (B 3 - B 0)) = 1 := hZ 2
  have e4 : ρ 4 ^ 2 * ((A 3 - A 1) * (B 3 - B 1)) = 1 := hZ 4
  have e5 : ρ 5 ^ 2 * ((A 3 - A 2) * (B 3 - B 2)) = 1 := hZ 5
  rw [Fin.sum_univ_six] at hU
  rw [Fin.sum_univ_four] at hA hB hI
  -- common zero order
  have hrest : Ge (ρ 2 + ρ 3 + ρ 4 + ρ 5) 0 :=
    (((h2.ge.add h3.ge).add h4.ge).add h5.ge).mono (by omega)
  have hs01 : s0 = s1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := (h1.add_of_gt ((h0.ge.mono (by omega : -s1 + 1 ≤ -s0)).add
        (hrest.mono (by omega)))).le_of_ge
        (by
          have e : ρ 1 + (ρ 0 + (ρ 2 + ρ 3 + ρ 4 + ρ 5)) = ρ 0 + ρ 1 + ρ 2 + ρ 3 + ρ 4 + ρ 5 := by
            ring
          rw [e]; exact hU)
      omega
    · have h := (h0.add_of_gt ((h1.ge.mono (by omega : -s0 + 1 ≤ -s1)).add
        (hrest.mono (by omega)))).le_of_ge
        (by
          have e : ρ 0 + (ρ 1 + (ρ 2 + ρ 3 + ρ 4 + ρ 5)) = ρ 0 + ρ 1 + ρ 2 + ρ 3 + ρ 4 + ρ 5 := by
            ring
          rw [e]; exact hU)
      omega
  subst hs01
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = s0 := ⟨s0.toNat, Int.toNat_of_nonneg hs0.le⟩
  subst hs
  refine ⟨s, by omega, h0, h1, ?_⟩
  -- orders of the products
  have P0 := ex_of_sq_mul h0 e0
  have P1 := ex_of_sq_mul h1 e1
  have P2 := ex_of_sq_mul h2 e2
  have P4 := ex_of_sq_mul h4 e4
  have P5 := ex_of_sq_mul h5 e5
  obtain ⟨a0, ha0⟩ := ex_of_ne_zero (left_ne_zero_of_mul P0.ne_zero)
  obtain ⟨b0, hb0⟩ := ex_of_ne_zero (right_ne_zero_of_mul P0.ne_zero)
  obtain ⟨a1, ha1⟩ := ex_of_ne_zero (left_ne_zero_of_mul P1.ne_zero)
  obtain ⟨b1, hb1⟩ := ex_of_ne_zero (right_ne_zero_of_mul P1.ne_zero)
  obtain ⟨a2, ha2⟩ := ex_of_ne_zero (left_ne_zero_of_mul P2.ne_zero)
  obtain ⟨b2, hb2⟩ := ex_of_ne_zero (right_ne_zero_of_mul P2.ne_zero)
  obtain ⟨a4, ha4⟩ := ex_of_ne_zero (left_ne_zero_of_mul P4.ne_zero)
  obtain ⟨b4, hb4⟩ := ex_of_ne_zero (right_ne_zero_of_mul P4.ne_zero)
  obtain ⟨a5, ha5⟩ := ex_of_ne_zero (left_ne_zero_of_mul P5.ne_zero)
  obtain ⟨b5, hb5⟩ := ex_of_ne_zero (right_ne_zero_of_mul P5.ne_zero)
  have c0 := (ha0.mul hb0).unique P0
  have c1 := (ha1.mul hb1).unique P1
  have c2 := (ha2.mul hb2).unique P2
  have c4 := (ha4.mul hb4).unique P4
  have c5 := (ha5.mul hb5).unique P5
  have tA := tri ha1 ha0 fA (by ring)
  have tB := tri hb1 hb0 fB (by ring)
  have stage1 := int_stage1 (Nat.cast_pos.mpr hn) hs0 c0 c1 tA tB
  have ga0 : -(n : ℤ) ≤ a0 := by clear tA tB; omega
  have ga1 : -(n : ℤ) ≤ a1 := by clear tA tB; omega
  have gb0 : -(n : ℤ) ≤ b0 := by clear tA tB; omega
  have gb1 : -(n : ℤ) ≤ b1 := by clear tA tB; omega
  have hbn : b0 = -(n : ℤ) ∨ b1 = -(n : ℤ) := by clear tA tB; omega
  have han : a0 = -(n : ℤ) ∨ a1 = -(n : ℤ) := by clear tA tB; omega
  have ga2 : -(n : ℤ) ≤ a2 := int_stage2 (Nat.cast_pos.mpr hn) c2 c4 c5 ga0 ga1 hbn
    (tri ha2 ha0 ha4 (by ring)) (tri ha2 ha1 ha5 (by ring)) (tri hb2 hb0 hb4 (by ring))
    (tri hb2 hb1 hb5 (by ring))
  have gb2 : -(n : ℤ) ≤ b2 := int_stage2 (Nat.cast_pos.mpr hn) (by omega) (by omega) (by omega)
    gb0 gb1 han
    (tri hb2 hb0 hb4 (by ring)) (tri hb2 hb1 hb5 (by ring)) (tri ha2 ha0 ha4 (by ring))
    (tri ha2 ha1 ha5 (by ring))
  clear tA tB
  have h4' : (4 : LaurentSeries F) ≠ 0 := (Ex.ofNat (F := F) 4).ne_zero
  have i4 : Ge ((4 : LaurentSeries F))⁻¹ 0 := (Ex.ofNat (F := F) 4).inv.ge.mono (by omega)
  have allGe : ∀ (X : Fin 4 → LaurentSeries F), X 0 + X 1 + X 2 + X 3 = 0 →
      Ge (X 1 - X 0) (-(n : ℤ)) → Ge (X 2 - X 0) (-(n : ℤ)) → Ge (X 3 - X 0) (-(n : ℤ)) →
      ∀ i, Ge (X i) (-(n : ℤ)) := by
    intro X hX g1 g2 g3
    have hX0 : X 0 = -((X 1 - X 0) + (X 2 - X 0) + (X 3 - X 0)) * (4 : LaurentSeries F)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ h4']
      linear_combination hX
    have g0 : Ge (X 0) (-(n : ℤ)) := by
      rw [hX0]
      exact ((((g1.add g2).add g3).neg).mul i4).mono (by omega)
    intro i
    fin_cases i
    · exact g0
    · have e : X 1 = X 0 + (X 1 - X 0) := by ring
      change Ge (X 1) _
      rw [e]; exact g0.add g1
    · have e : X 2 = X 0 + (X 2 - X 0) := by ring
      change Ge (X 2) _
      rw [e]; exact g0.add g2
    · have e : X 3 = X 0 + (X 3 - X 0) := by ring
      change Ge (X 3) _
      rw [e]; exact g0.add g3
  have gA := allGe A hA (ha0.ge.mono ga0) (ha1.ge.mono ga1) (ha2.ge.mono ga2)
  have gB := allGe B hB (hb0.ge.mono gb0) (hb1.ge.mono gb1) (hb2.ge.mono gb2)
  -- body 3
  have h3' : Ex (A 3) (-(n : ℤ)) ∨ Ex (B 3) (-(n : ℤ)) := by
    by_contra hno
    push Not at hno
    have g3A := (gA 3).succ_of_not_ex hno.1
    have g3B := (gB 3).succ_of_not_ex hno.2
    have hid : (A 2 - A 1) * (B 2 - B 1) + ((A 1 - A 0) * (B 1 - B 0) +
        (A 2 - A 0) * (B 2 - B 0)) = 3 - 4 * (A 3 * B 3) := by
      linear_combination 3 * hI - (B 0 + B 1 + B 2) * hA + A 3 * hB
    have hl : Ex ((A 2 - A 1) * (B 2 - B 1) + ((A 1 - A 0) * (B 1 - B 0) +
        (A 2 - A 0) * (B 2 - B 0))) (-(n : ℤ) + -(n : ℤ)) :=
      (fA.mul fB).add_of_gt ((P0.ge.mono (by omega)).add (P1.ge.mono (by omega)))
    have hr : Ge (3 - 4 * (A 3 * B 3)) (-(n : ℤ) + -(n : ℤ) + 1) :=
      ((Ex.ofNat (F := F) 3).ge.mono (by omega)).sub
        (((Ex.ofNat (F := F) 4).ge.mul (g3A.mul g3B)).mono (by omega))
    rw [hid] at hl
    have := hl.le_of_ge hr
    omega
  rcases stage1 with ⟨q0, q1, q2, q3⟩ | ⟨q0, q1, q2, q3⟩
  · exact Or.inl ⟨ha0.cast q0, hb0.cast q1, ha1.cast q2, hb1.cast q3, gA, gB, h3'⟩
  · exact Or.inr ⟨hb0.cast q1, ha0.cast q0, hb1.cast q3, ha1.cast q2, gB, gA, h3'.symm⟩

end FourAdj

section Rot

variable {F : Type*} [Field F] [CharZero F] {C : Type*} [Field C] [Algebra C F]

set_option maxHeartbeats 1600000 in
/-- **Regularity of the rotation rate** (TeX Section `sec:d2-tangent-four-adjacent`). `w` is the scaled rotation rate of
a frame with columns `A, B` (`w = 0` for inertial coordinates). -/
theorem rot_regular (d : Derivation C F F) {A B : Fin 4 → LaurentSeries F}
    {ρ : Fin 6 → LaurentSeries F} {w : LaurentSeries F} {m : ℤ} {s n : ℕ} (hs : 0 < s)
    (hn : 0 < n)
    (h0 : Ex (ρ 0) (-(s : ℤ))) (h1 : Ex (ρ 1) (-(s : ℤ)))
    (h2 : Ex (ρ 2) n) (h3 : Ex (ρ 3) n) (h4 : Ex (ρ 4) n) (h5 : Ex (ρ 5) n)
    (hT : FourAdjType A B s n)
    (NA : ∀ i, serD d (serD d (A i)) + 2 * w * serD d (A i) + (serD d w + w ^ 2) * A i =
      HahnSeries.single (2 * m) (1 : F) *
        ∑ j ∈ univ.erase i, ρ (edgeOfPair i j) ^ 3 * (A j - A i))
    (NB : ∀ i, serD d (serD d (B i)) - 2 * w * serD d (B i) + (-serD d w + w ^ 2) * B i =
      HahnSeries.single (2 * m) (1 : F) *
        ∑ j ∈ univ.erase i, ρ (edgeOfPair i j) ^ 3 * (B j - B i)) :
    Ge w 0 ∧ 3 * (s : ℤ) ≤ 2 * m := by
  obtain ⟨x0, y0, x1, y1, gA, gB, h3b⟩ := hT
  obtain ⟨FA0, FA1, -, FA3⟩ := force_sum ρ A
  obtain ⟨-, -, -, FB3⟩ := force_sum ρ B
  have E2 := Ex.ofNat (F := F) 2
  -- the equation of the large component of the edge `{0,1}`
  have E01 : serD d (serD d (A 1 - A 0)) + 2 * w * serD d (A 1 - A 0) +
      (serD d w + w ^ 2) * (A 1 - A 0) = HahnSeries.single (2 * m) (1 : F) *
        (-2 * ρ 0 ^ 3 * (A 1 - A 0) + (-(ρ 1 ^ 3 * (A 2 - A 0)) + ρ 3 ^ 3 * (A 2 - A 1) +
          ρ 4 ^ 3 * (A 3 - A 1) - ρ 2 ^ 3 * (A 3 - A 0))) := by
    have a1 := NA 1
    have a0 := NA 0
    rw [FA1] at a1
    rw [FA0] at a0
    simp only [map_sub]
    linear_combination a1 - a0
  have hsub : ∀ i j, Ge (A i - A j) (-(n : ℤ)) := fun i j => (gA i).sub (gA j)
  have hsubB : ∀ i j, Ge (B i - B j) (-(n : ℤ)) := fun i j => (gB i).sub (gB j)
  have R01 : Ex (HahnSeries.single (2 * m) (1 : F) *
      (-2 * ρ 0 ^ 3 * (A 1 - A 0) + (-(ρ 1 ^ 3 * (A 2 - A 0)) + ρ 3 ^ 3 * (A 2 - A 1) +
        ρ 4 ^ 3 * (A 3 - A 1) - ρ 2 ^ 3 * (A 3 - A 0)))) (2 * m - 3 * s - n) := by
    have t1 : Ex (-2 * ρ 0 ^ 3 * (A 1 - A 0)) (-(3 * (s : ℤ)) - n) :=
      ((E2.neg.mul (h0.pow 3)).mul x0).cast (by push_cast; ring)
    have t2 : Ge (ρ 1 ^ 3 * (A 2 - A 0)) (-(3 * (s : ℤ)) - n + 1) :=
      ((h1.pow 3).mul x1).ge.mono (by push_cast; omega)
    have t3 : Ge (ρ 3 ^ 3 * (A 2 - A 1)) (-(3 * (s : ℤ)) - n + 1) :=
      ((h3.pow 3).ge.mul (hsub 2 1)).mono (by push_cast; omega)
    have t4 : Ge (ρ 4 ^ 3 * (A 3 - A 1)) (-(3 * (s : ℤ)) - n + 1) :=
      ((h4.pow 3).ge.mul (hsub 3 1)).mono (by push_cast; omega)
    have t5 : Ge (ρ 2 ^ 3 * (A 3 - A 0)) (-(3 * (s : ℤ)) - n + 1) :=
      ((h2.pow 3).ge.mul (hsub 3 0)).mono (by push_cast; omega)
    exact ((Ex.single (2 * m)).mul (t1.add_of_gt (((t2.neg.add t3).add t4).sub t5))).cast
      (by ring)
  by_cases hw : Ge w 0
  · refine ⟨hw, ?_⟩
    have hL : Ge (serD d (serD d (A 1 - A 0)) + 2 * w * serD d (A 1 - A 0) +
        (serD d w + w ^ 2) * (A 1 - A 0)) (-(n : ℤ)) :=
      (((x0.ge.serD d).serD d).add (((E2.ge.mul hw).mul (x0.ge.serD d)).mono (by omega))).add
        ((((hw.serD d).add ((hw.pow 2).mono (by norm_num))).mul x0.ge).mono (by omega))
    rw [E01] at hL
    have := R01.le_of_ge hL
    omega
  · exfalso
    have hw0 : w ≠ 0 := fun h => hw (h ▸ Ge.zero 0)
    obtain ⟨k, hk⟩ := ex_of_ne_zero hw0
    have hk0 : k < 0 := by
      by_contra h
      exact hw (hk.ge.mono (by omega))
    have hw2 : Ex (w ^ 2) (2 * k) := hk.pow_two
    -- leading term of the left-hand sides
    have hLp : ∀ x : LaurentSeries F, Ex x (-(n : ℤ)) →
        Ex (serD d (serD d x) + 2 * w * serD d x + (serD d w + w ^ 2) * x) (2 * k - n) := by
      intro x hx
      have t1 : Ex (w ^ 2 * x) (2 * k - n) := (hw2.mul hx).cast (by ring)
      have t2 : Ge (serD d (serD d x)) (2 * k - n + 1) :=
        ((hx.ge.serD d).serD d).mono (by omega)
      have t3 : Ge (2 * w * serD d x) (2 * k - n + 1) :=
        ((E2.ge.mul hk.ge).mul (hx.ge.serD d)).mono (by omega)
      have t4 : Ge (serD d w * x) (2 * k - n + 1) :=
        ((hk.ge.serD d).mul hx.ge).mono (by omega)
      have e : serD d (serD d x) + 2 * w * serD d x + (serD d w + w ^ 2) * x =
          w ^ 2 * x + (serD d (serD d x) + 2 * w * serD d x + serD d w * x) := by ring
      rw [e]
      exact t1.add_of_gt ((t2.add t3).add t4)
    have hLm : ∀ x : LaurentSeries F, Ex x (-(n : ℤ)) →
        Ex (serD d (serD d x) - 2 * w * serD d x + (-serD d w + w ^ 2) * x) (2 * k - n) := by
      intro x hx
      have t1 : Ex (w ^ 2 * x) (2 * k - n) := (hw2.mul hx).cast (by ring)
      have t2 : Ge (serD d (serD d x)) (2 * k - n + 1) :=
        ((hx.ge.serD d).serD d).mono (by omega)
      have t3 : Ge (2 * w * serD d x) (2 * k - n + 1) :=
        ((E2.ge.mul hk.ge).mul (hx.ge.serD d)).mono (by omega)
      have t4 : Ge (serD d w * x) (2 * k - n + 1) :=
        ((hk.ge.serD d).mul hx.ge).mono (by omega)
      have e : serD d (serD d x) - 2 * w * serD d x + (-serD d w + w ^ 2) * x =
          w ^ 2 * x + (serD d (serD d x) - 2 * w * serD d x - serD d w * x) := by ring
      rw [e]
      exact t1.add_of_gt ((t2.sub t3).sub t4)
    have q1 := hLp _ x0
    rw [E01] at q1
    have hq := q1.unique R01
    rcases h3b with a3 | b3
    · have q3 := hLp _ a3
      rw [NA 3, FA3] at q3
      have hr : Ge (HahnSeries.single (2 * m) (1 : F) * (ρ 5 ^ 3 * (A 2 - A 3) +
          ρ 2 ^ 3 * (A 0 - A 3) + ρ 4 ^ 3 * (A 1 - A 3))) (2 * m + 2 * n) :=
        ((Ex.single (2 * m)).ge.mul ((((h5.pow 3).ge.mul (hsub 2 3)).add
          ((h2.pow 3).ge.mul (hsub 0 3))).add ((h4.pow 3).ge.mul (hsub 1 3)))).mono
          (by push_cast; omega)
      have := q3.le_of_ge hr
      omega
    · have q3 := hLm _ b3
      rw [NB 3, FB3] at q3
      have hr : Ge (HahnSeries.single (2 * m) (1 : F) * (ρ 5 ^ 3 * (B 2 - B 3) +
          ρ 2 ^ 3 * (B 0 - B 3) + ρ 4 ^ 3 * (B 1 - B 3))) (2 * m + 2 * n) :=
        ((Ex.single (2 * m)).ge.mul ((((h5.pow 3).ge.mul (hsubB 2 3)).add
          ((h2.pow 3).ge.mul (hsubB 0 3))).add ((h4.pow 3).ge.mul (hsubB 1 3)))).mono
          (by push_cast; omega)
      have := q3.le_of_ge hr
      omega

end Rot

end Ord
end DimTwoTangent
end Saari.EqualMass
