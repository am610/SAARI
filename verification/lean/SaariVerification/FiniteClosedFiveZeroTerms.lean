import SaariVerification.FiniteClosedFiveZeroForces
import SaariVerification.FiniteClosedPathOrders
import SaariVerification.MonomialTimeResonantTerm

namespace SaariVerification

noncomputable section

open scoped LaurentSeries BigOperators

/-- A finite five-zero chart in the orientation where the maximum
nontrue length is the edge from the first true body to the third body. -/
structure ClosedFiveZeroTerms (k K : Type*) [Field k] [Field K] [Algebra k K] where
  N : ℤ
  timeFactor : K
  time_positive : 0 < N
  time_nonzero : timeFactor ≠ 0
  a : ℤ
  b : ℤ
  s : ℤ
  m : ℤ
  n : ℤ
  d : ℤ
  e : ℤ
  a_positive : 0 < a
  b_positive : 0 < b
  s_positive : 0 < s
  m_positive : 0 < m
  n_positive : 0 < n
  d_positive : 0 < d
  e_positive : 0 < e
  n_le_m : n ≤ m
  d_le_m : d ≤ m
  e_le_m : e ≤ m
  true_orders : a + b = 2 * s
  X : Fin 3 → K⸨X⸩
  Y : Fin 3 → K⸨X⸩
  EX : Fin 3 → K⸨X⸩
  EY : Fin 3 → K⸨X⸩
  r : Fin 5 → K⸨X⸩
  x : Fin 3 → K
  y : Fin 3 → K
  xu : K
  yu : K
  β : Fin 5 → K
  x_nonzero : ∀ i, x i ≠ 0
  y_nonzero : ∀ i, y i ≠ 0
  xu_nonzero : xu ≠ 0
  yu_nonzero : yu ≠ 0
  β_nonzero : ∀ i, β i ≠ 0
  X₀ : LaurentTermAt (X 0) a (x 0)
  X₁ : LaurentTermAt (X 1) 0 (x 1)
  X₂ : LaurentTermAt (X 2) (2 * d) (x 2)
  Xdiff : LaurentTermAt (X 2 - X 0) (2 * e) xu
  Y₀ : LaurentTermAt (Y 0) b (y 0)
  Y₁ : LaurentTermAt (Y 1) (2 * m) (y 1)
  Y₂ : LaurentTermAt (Y 2) 0 (y 2)
  Ydiff : LaurentTermAt (Y 1 - Y 0) (2 * n) yu
  length_term : ∀ i, LaurentTermAt (r i) (![s, m, n, d, e] i) (β i)
  regular_EX : ∀ i, LaurentTermAt (EX i) 0 ((EX i).coeff 0)
  regular_EY : ∀ i, LaurentTermAt (EY i) 0 ((EY i).coeff 0)
  true_square : X 0 * Y 0 = r 0 ^ 2
  matched_square : X 1 * Y 1 = r 1 ^ 2
  potential : let U := ∑ i, (r i)⁻¹; LaurentTermAt U 0 (U.coeff 0)
  force_plus :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C timeFactor) (0 : Derivation k K K)
    ∀ i, D (D (X i)) = fiveZeroRelativeForce X (fun i => (r i)⁻¹ ^ 3) i + EX i
  force_minus :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C timeFactor) (0 : Derivation k K K)
    ∀ i, D (D (Y i)) = fiveZeroRelativeForce Y (fun i => (r i)⁻¹ ^ 3) i + EY i

namespace ClosedFiveZeroTerms

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

abbrev weight (S : ClosedFiveZeroTerms k K) (i : Fin 5) : K⸨X⸩ := (S.r i)⁻¹ ^ 3

abbrev weightCoeff (S : ClosedFiveZeroTerms k K) (i : Fin 5) : K := (S.β i)⁻¹ ^ 3

abbrev derivative (S : ClosedFiveZeroTerms k K) :
    @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule :=
  scaledLaurentEuler ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ (-S.N) * HahnSeries.C S.timeFactor)
    (0 : Derivation k K K)

abbrev accelCoeff (S : ClosedFiveZeroTerms k K) (l : ℤ) : K :=
  S.timeFactor ^ 2 * (l : K) * ((l : K) - (S.N : K))

theorem weight_term (S : ClosedFiveZeroTerms k K) (i : Fin 5) :
    LaurentTermAt (S.weight i) (-3 * ![S.s, S.m, S.n, S.d, S.e] i) (S.weightCoeff i) := by
  simpa only [mul_neg, neg_mul] using ((S.length_term i).inv (S.β_nonzero i)).cube

theorem weight_coeff_nonzero (S : ClosedFiveZeroTerms k K) (i : Fin 5) : S.weightCoeff i ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero (S.β_nonzero i))

theorem accel_term (S : ClosedFiveZeroTerms k K) {P : K⸨X⸩} {l : ℤ} {v : K} (h : LaurentTermAt P l v) :
    LaurentTermAt (S.derivative (S.derivative P)) (l - 2 * S.N) (S.accelCoeff l * v) :=
  h.monomial_time_acceleration (k := k) S.N S.timeFactor

theorem accel_coeff_nonzero [CharZero K] (S : ClosedFiveZeroTerms k K) {l : ℤ}
    (h₀ : l ≠ 0) (hN : l ≠ S.N) : S.accelCoeff l ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero 2 S.time_nonzero) (Int.cast_ne_zero.mpr h₀))
    (sub_ne_zero.mpr (Int.cast_injective.ne hN))

theorem Vdiff_plus (S : ClosedFiveZeroTerms k K) : LaurentTermAt (S.X 1 - S.X 0) 0 (S.x 1) := by
  simpa only [sub_zero] using S.X₁.sub (S.X₀.earlier S.a_positive)

theorem Wdiff_minus (S : ClosedFiveZeroTerms k K) : LaurentTermAt (S.Y 2 - S.Y 0) 0 (S.y 2) := by
  simpa only [sub_zero] using S.Y₂.sub (S.Y₀.earlier S.b_positive)

set_option maxHeartbeats 7300000 in
/-- Regularity cancels the largest signed reciprocal pole, so at
least two lengths realize the largest order. -/
theorem largest_order_not_unique (S : ClosedFiveZeroTerms k K) (i : Fin 5)
    (h : ∀ j, j ≠ i → (![S.s, S.m, S.n, S.d, S.e] : Fin 5 → ℤ) j < (![S.s, S.m, S.n, S.d, S.e] : Fin 5 → ℤ) i) : False := by
  classical
  let n : Fin 5 → ℤ := ![S.s, S.m, S.n, S.d, S.e]
  have hn (j : Fin 5) : 0 < n j := by
    fin_cases j
    · exact S.s_positive
    · exact S.m_positive
    · exact S.n_positive
    · exact S.d_positive
    · exact S.e_positive
  let b (j : Fin 5) := if j = i then (S.β i)⁻¹ else 0
  have hr (j : Fin 5) : LaurentTermAt (S.r j)⁻¹ (-n i) (b j) := by
    by_cases he : j = i
    · subst j
      simpa only [b, if_pos rfl] using (S.length_term i).inv (S.β_nonzero i)
    · simpa only [b, if_neg he] using ((S.length_term j).inv (S.β_nonzero j)).earlier
        (neg_lt_neg (h j he))
  have hSum := LaurentTermAt.finset_sum Finset.univ (fun j _ => hr j)
  have he : (∑ j, b j) = (S.β i)⁻¹ := by simp [b]
  rw [he] at hSum
  exact inv_ne_zero (S.β_nonzero i) (hSum.coeff.symm.trans (S.potential.earlier (neg_lt_zero.mpr (hn i))).coeff)

theorem n_order (S : ClosedFiveZeroTerms k K) (hm : S.s ≤ S.m) : 2 * S.n = S.b := by
  have he : S.b < 2 * S.m := by have := S.true_orders; have := S.a_positive; omega
  have h := (S.Y₁.earlier he).sub S.Y₀
  rw [zero_sub] at h
  exact (S.Ydiff.compare h S.yu_nonzero (neg_ne_zero.mpr (S.y_nonzero 0))).1

theorem d_order (S : ClosedFiveZeroTerms k K) (he : S.a < 2 * S.e) : 2 * S.d = S.a := by
  have h := S.Xdiff.earlier he
  have hl := h.add S.X₀
  rw [sub_add_cancel, zero_add] at hl
  exact (S.X₂.compare hl (S.x_nonzero 2) (S.x_nonzero 0)).1

theorem e_order (S : ClosedFiveZeroTerms k K) (hd : S.a < 2 * S.d) : 2 * S.e = S.a := by
  have h := (S.X₂.earlier hd).sub S.X₀
  rw [zero_sub] at h
  exact (S.Xdiff.compare h S.xu_nonzero (neg_ne_zero.mpr (S.x_nonzero 0))).1

end ClosedFiveZeroTerms

end

end SaariVerification
