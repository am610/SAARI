import SaariVerification.InfinityTwoPoleCurve
import SaariVerification.TransverseTaylorLaurent
import SaariVerification.LaurentPowerSeriesLeading

namespace SaariVerification

open scoped BigOperators LaurentSeries PowerSeries

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 11000000 in
/-- The Taylor chart of a transverse valuation place transports the
circular Newton equations, the scaled coordinate residues, and length zeros. -/
theorem exists_transverse_infinity_circular_chart_with_embedding
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Algebra k F] [IsScalarTower k A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (u : Aˣ)
    (n : ℕ) (ω : F) (x y : Fin 4 → A) (r : Fin 6 → A)
    (w : Fin 4 → Fin 4 → F) (I J U : k) :
    let f := algebraMap A F
    let ρ := IsLocalRing.residue A
    let X (i : Fin 4) := f z ^ (-(n : ℤ)) * f (x i)
    let Y (i : Fin 4) := f z ^ (-(n : ℤ)) * f (y i)
    let W (e : Fin 6) := w (fourPairs e).1 (fourPairs e).2
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    (∀ t, f z ^ m * D (f t) ∈ f.range) → f z ^ m * D (f z) = f (u : A) →
    (∀ i j, w i j = w j i) → (∀ i, w i i = 0) → (∀ i j, i ≠ j → w i j ≠ 0) →
    (∀ i j, i ≠ j → (X i - X j) * (Y i - Y j) = (w i j)⁻¹ ^ 2) →
    (∀ e, (W e)⁻¹ = f z ^ (-(n : ℤ)) * f (r e)) →
    (∀ i, P (P (X i)) = ∑ j, (X j - X i) * w i j ^ 3) →
    (∀ i, M (M (Y i)) = ∑ j, (Y j - Y i) * w i j ^ 3) →
    (∑ i, X i) = 0 → (∑ i, Y i) = 0 →
    (∑ i, X i * Y i) = algebraMap k F I →
    (∑ i, (X i * M (Y i) - P (X i) * Y i)) = algebraMap k F J →
    (∑ e, W e) = algebraMap k F U →
    let K := IsLocalRing.ResidueField A
    ∃ (j : ℤ) (c : K⸨X⸩)
      (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K))
        (algebraMap k K I) (algebraMap k K J) (algebraMap k K U)),
      (∀ l < j, c.coeff l = 0) ∧ c.coeff j ≠ 0 ∧
      (∀ i, LaurentTermAt (S.x i) (-(n : ℤ)) (ρ (x i))) ∧
      (∀ i, LaurentTermAt (S.y i) (-(n : ℤ)) (ρ (y i))) ∧
      (∀ e, LaurentTermAt (S.edge e) (-(n : ℤ)) (ρ (r e))) ∧
      (∀ e v, f v = (W e)⁻¹ → ρ v = 0 → ((S.edge e)⁻¹).order < 0) ∧
      ∃ g : F →ₐ[k] K⸨X⸩,
        (∀ e, S.edge e = g ((W e)⁻¹)) ∧
        ∀ v : F, (∀ l < 0, (g v).coeff l = 0) ↔ v ∈ f.range := by
  intro f ρ X Y W P M hReg hTrans hSym hDiag hNZ hSq hR hPX hMY hCX hCY hMoment hJ hU
  let K := IsLocalRing.ResidueField A
  letI : Algebra k K := inferInstanceAs (Algebra k (IsLocalRing.ResidueField A))
  letI : CharZero K := Algebra.charZero_of_charZero k K
  let t : K⸨X⸩ := HahnSeries.single 1 1
  obtain ⟨R, g, hRz, hResidue, hMap, hD⟩ := exists_transverse_taylor_laurent_chart D hz m hReg u hTrans
  have hgz : g (f z) = t := by rw [hMap, hRz, PowerSeries.coe_X]
  let j := -(m + 1)
  let c : K⸨X⸩ := t ^ j * (R (u : A) : K⸨X⸩)
  let E := scaledLaurentEuler c (0 : Derivation k K K)
  have hP (v : F) : g (P v) = E (g v) + g ω * g v := by
    change g (D v + ω * v) = _
    rw [map_add, map_mul, hD]
    rfl
  have hM (v : F) : g (M v) = E (g v) + (-g ω) * g v := by
    change g (D v + (-ω) * v) = _
    rw [map_add, map_mul, map_neg, hD]
    rfl
  have hScalar (v : k) : g (algebraMap k F v) = HahnSeries.single 0 (algebraMap k K v) := by
    rw [g.commutes]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
    rfl
  have hExpansion (q : ℤ) (v : A) : LaurentTermAt (g (f z ^ q * f v)) q (ρ v) := by
    rw [map_mul, map_zpow₀, hgz, hMap]
    obtain ⟨hLower, hCoeff⟩ := laurent_zpow_mul_powerSeries_coeff q (R v)
    exact (hCoeff.trans (hResidue v)) ▸ LaurentTermAt.of_coeffs hLower
  obtain ⟨hc, hc'⟩ := laurent_zpow_mul_powerSeries_coeff j (R (u : A))
  have hc₀ : c.coeff j ≠ 0 := by
    change (t ^ j * (R (u : A) : K⸨X⸩)).coeff j ≠ 0
    rw [hc', hResidue]
    exact (u.map ρ.toMonoidHom).ne_zero
  let S : LaurentCircularNewtonianSystem K E (algebraMap k K I) (algebraMap k K J) (algebraMap k K U) :=
    { x := fun a => g (X a)
      y := fun a => g (Y a)
      w := fun a b => g (w a b)
      angularRate := g ω
      symmetric := fun a b => congrArg g (hSym a b)
      diagonal := fun a => by rw [hDiag, map_zero]
      reciprocal_nonzero := fun a b hab => (map_ne_zero_iff g g.injective).mpr (hNZ a b hab)
      square := fun a b hab => by
        simpa only [map_mul, map_sub, map_inv₀, map_pow] using congrArg g (hSq a b hab)
      acceleration_x := fun a => by
        simpa only [hP, map_sum, map_mul, map_sub, map_pow] using congrArg g (hPX a)
      acceleration_y := fun a => by
        simpa only [hM, map_sum, map_mul, map_sub, map_pow] using congrArg g (hMY a)
      centered_x := by simpa only [map_sum, map_zero] using congrArg g hCX
      centered_y := by simpa only [map_sum, map_zero] using congrArg g hCY
      moment := by simpa only [map_sum, map_mul, hScalar] using congrArg g hMoment
      angular := by simpa only [map_sum, map_mul, map_sub, hP, hM, hScalar] using congrArg g hJ
      potential := by simpa only [map_sum, W, hScalar] using congrArg g hU }
  have hSR (e : Fin 6) : S.edge e = g ((W e)⁻¹) := by
    unfold LaurentCircularNewtonianSystem.edge
    exact (map_inv₀ g _).symm
  have hWLen (e : Fin 6) : LaurentTermAt (S.edge e) (-(n : ℤ)) (ρ (r e)) := by
    rw [hSR, hR]
    exact hExpansion _ _
  refine ⟨j, c, S, hc, hc₀, fun i => hExpansion _ _, fun i => hExpansion _ _, hWLen, ?_, ?_⟩
  · intro e v hv hv₀
    have hDistinct : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
    have hvNZ : v ≠ 0 := by
      intro he
      rw [he, map_zero] at hv
      exact (inv_ne_zero (hNZ _ _ (hDistinct e))) hv.symm
    obtain ⟨s, d, hFactor⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hvNZ hz
    have hs : 0 < s := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [hFactor, he, pow_zero, mul_one] at hv₀
      exact (d.map ρ.toMonoidHom).ne_zero hv₀
    have he : S.edge e = g (f z ^ (s : ℤ) * f (d : A)) := by
      rw [hSR, ← hv, hFactor, zpow_natCast, map_mul f, map_pow f, mul_comm]
    have hTerm : LaurentTermAt (S.edge e) (s : ℤ) (ρ (d : A)) := he ▸ hExpansion s (d : A)
    have hNZ := (d.map ρ.toMonoidHom).ne_zero
    rw [(hTerm.inv hNZ).order_eq (inv_ne_zero hNZ)]
    exact neg_neg_of_pos (by exact_mod_cast hs)
  · refine ⟨g, hSR, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
    · by_contra h
      have hInteger : ¬ IsLocalization.IsInteger A v := h
      obtain ⟨b, hb⟩ := (ValuationRing.isInteger_or_isInteger A v).resolve_left hInteger
      have hb' : f b = v⁻¹ := hb
      have hv₀ : v ≠ 0 := by
        intro hvz
        exact h ⟨0, by rw [map_zero, hvz]⟩
      have hb₀ : b ≠ 0 := by
        intro hbz
        rw [hbz, map_zero] at hb'
        exact inv_ne_zero hv₀ hb'.symm
      obtain ⟨s, d, hFactor⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb₀ hz
      have hs : 0 < s := by
        apply Nat.pos_of_ne_zero
        intro hs
        have hUnit : v⁻¹ = f (d : A) := by simpa only [hFactor, hs, pow_zero, mul_one] using hb'.symm
        apply h
        refine ⟨↑d⁻¹, ?_⟩
        rw [map_units_inv f d, ← hUnit, inv_inv]
      have he : g v⁻¹ = g (f z ^ (s : ℤ) * f (d : A)) := by
        rw [← hb', hFactor, zpow_natCast, map_mul f, map_pow f, mul_comm]
      have hTerm : LaurentTermAt (g v⁻¹) (s : ℤ) (ρ (d : A)) := he ▸ hExpansion s (d : A)
      have hd := (d.map ρ.toMonoidHom).ne_zero
      have hInv := hTerm.inv hd
      rw [← map_inv₀, inv_inv] at hInv
      exact inv_ne_zero hd (hInv.coeff.symm.trans (hv _ (neg_neg_of_pos (by exact_mod_cast hs))))
    · obtain ⟨a, rfl⟩ := hv
      intro l hl
      rw [hMap, PowerSeries.coeff_coe, if_pos hl]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 11000000 in
/-- The Taylor chart of a transverse valuation place transports the
circular Newton equations, the scaled coordinate residues, and length zeros. -/
theorem exists_transverse_infinity_circular_chart
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Algebra k F] [IsScalarTower k A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (u : Aˣ)
    (n : ℕ) (ω : F) (x y : Fin 4 → A) (r : Fin 6 → A)
    (w : Fin 4 → Fin 4 → F) (I J U : k) :
    let f := algebraMap A F
    let ρ := IsLocalRing.residue A
    let X (i : Fin 4) := f z ^ (-(n : ℤ)) * f (x i)
    let Y (i : Fin 4) := f z ^ (-(n : ℤ)) * f (y i)
    let W (e : Fin 6) := w (fourPairs e).1 (fourPairs e).2
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    (∀ t, f z ^ m * D (f t) ∈ f.range) → f z ^ m * D (f z) = f (u : A) →
    (∀ i j, w i j = w j i) → (∀ i, w i i = 0) → (∀ i j, i ≠ j → w i j ≠ 0) →
    (∀ i j, i ≠ j → (X i - X j) * (Y i - Y j) = (w i j)⁻¹ ^ 2) →
    (∀ e, (W e)⁻¹ = f z ^ (-(n : ℤ)) * f (r e)) →
    (∀ i, P (P (X i)) = ∑ j, (X j - X i) * w i j ^ 3) →
    (∀ i, M (M (Y i)) = ∑ j, (Y j - Y i) * w i j ^ 3) →
    (∑ i, X i) = 0 → (∑ i, Y i) = 0 →
    (∑ i, X i * Y i) = algebraMap k F I →
    (∑ i, (X i * M (Y i) - P (X i) * Y i)) = algebraMap k F J →
    (∑ e, W e) = algebraMap k F U →
    let K := IsLocalRing.ResidueField A
    ∃ (j : ℤ) (c : K⸨X⸩)
      (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K))
        (algebraMap k K I) (algebraMap k K J) (algebraMap k K U)),
      (∀ l < j, c.coeff l = 0) ∧ c.coeff j ≠ 0 ∧
      (∀ i, LaurentTermAt (S.x i) (-(n : ℤ)) (ρ (x i))) ∧
      (∀ i, LaurentTermAt (S.y i) (-(n : ℤ)) (ρ (y i))) ∧
      (∀ e, LaurentTermAt (S.edge e) (-(n : ℤ)) (ρ (r e))) ∧
      ∀ e v, f v = (W e)⁻¹ → ρ v = 0 → ((S.edge e)⁻¹).order < 0 := by
  intro f ρ X Y W P M hReg hTrans hSym hDiag hNZ hSq hR hPX hMY hCX hCY hMoment hJ hU
  obtain ⟨j, c, S, hc, hc₀, hx, hy, hr, hPole, _⟩ :=
    exists_transverse_infinity_circular_chart_with_embedding D hz m u n ω x y r w I J U
      hReg hTrans hSym hDiag hNZ hSq hR hPX hMY hCX hCY hMoment hJ hU
  exact ⟨j, c, S, hc, hc₀, hx, hy, hr, hPole⟩

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 6000000 in
/-- The two-maximal-pole exclusion transports through a Taylor chart of a
transverse discrete valuation place. -/
theorem transverse_two_maximal_poles_false
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Algebra k F] [IsScalarTower k A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (u : Aˣ)
    (n : ℕ) (hn : 0 < n) (ω : F) (x y : Fin 4 → A) (r : Fin 6 → A)
    (w : Fin 4 → Fin 4 → F) (a b : Fin 6) (hab : a ≠ b) (I J U : k) (hI : I ≠ 0) :
    let f := algebraMap A F
    let ρ := IsLocalRing.residue A
    let X (i : Fin 4) := f z ^ (-(n : ℤ)) * f (x i)
    let Y (i : Fin 4) := f z ^ (-(n : ℤ)) * f (y i)
    let W (e : Fin 6) := w (fourPairs e).1 (fourPairs e).2
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    (∀ t, f z ^ m * D (f t) ∈ f.range) → f z ^ m * D (f z) = f (u : A) →
    (∀ i j, w i j = w j i) → (∀ i, w i i = 0) → (∀ i j, i ≠ j → w i j ≠ 0) →
    (∀ i j, i ≠ j → (X i - X j) * (Y i - Y j) = (w i j)⁻¹ ^ 2) →
    (∀ e, (W e)⁻¹ = f z ^ (-(n : ℤ)) * f (r e)) →
    ρ (r a) ≠ 0 → (∀ e, e ≠ a → (ρ (r e) ≠ 0 ↔ e = b)) →
    (∃ e, ∃ v : A, f v = (W e)⁻¹ ∧ ρ v = 0) →
    (∀ i, P (P (X i)) = ∑ j, (X j - X i) * w i j ^ 3) →
    (∀ i, M (M (Y i)) = ∑ j, (Y j - Y i) * w i j ^ 3) →
    (∑ i, X i) = 0 → (∑ i, Y i) = 0 →
    (∑ i, X i * Y i) = algebraMap k F I →
    (∑ i, (X i * M (Y i) - P (X i) * Y i)) = algebraMap k F J →
    (∑ e, W e) = algebraMap k F U → False := by
  intro f ρ X Y W P M hReg hTrans hSym hDiag hNZ hSq hR ha hRest hZero hPX hMY hCX hCY hMoment hJ hU
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  obtain ⟨j, c, S, hc, hc₀, hx, hy, hr, hPole⟩ := exists_transverse_infinity_circular_chart D hz m u n ω x y r w I J U
    hReg hTrans hSym hDiag hNZ hSq hR hPX hMY hCX hCY hMoment hJ hU
  obtain ⟨e, v, hv, hv₀⟩ := hZero
  exact S.two_maximal_poles_false (k := k) c (-(n : ℤ)) j (neg_neg_of_pos (by exact_mod_cast hn)) hc hc₀
    ((map_ne_zero_iff (algebraMap k K) (algebraMap k K).injective).mpr hI)
    (fun a => ρ (x a)) (fun a => ρ (y a)) (fun e => ρ (r e)) hx hy hr a b hab ha hRest ⟨e, hPole e v hv hv₀⟩

end SaariVerification
