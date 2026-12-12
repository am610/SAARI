import Saari.EqualMassDimTwo.FlowBoxSpec
import Mathlib

/-!
# Equal-Mass (`no_dim_two`): the exact formal flow box from Taylor maps

`saari_equal_mass.tex` Section 4.2 (`sec:d2-coefficient-continuation`).  From `FlowBoxData K X` we construct a field
embedding `emb : L → K((ξ))((z))` (outer Laurent variable `z`, inner `ξ`) with
`X = z^{-m} ∂_ξ` coefficientwise, `ord_z (emb f) = addVal f` on `O`, and constants fixed.

Construction (only Taylor maps of derivations, no power-series substitution):

* `tay Δ σ : R →ₐ[K] S⟦X⟧`, `f ↦ ∑ σ (Δⁿ f) / n! Xⁿ` for a derivation `Δ` of a commutative
  `K`-algebra `R` and a point `σ : R →ₐ[K] S`;
* `T = tay Y ρ : B → K⟦z⟧` (transversal curve), `T ϖ = z · w`, `w` a unit;
* on `B[t]` (`t` stands for `(z / ϖ)^m`) the derivation `D` with `D b = t · u⁻¹ · G b` and
  `D t = -m t² u⁻¹ a` (the pull-back of `z^m X`), the point `σ : B[t] → K⟦z⟧`, `t ↦ w^{-m}`;
* `emb b = J (tay D σ b)`, where `J : K⟦z⟧⟦ξ⟧ → K((ξ))((z))` swaps the two variables.

The time reparametrisation is thus built into `D`: `∂_ξ (emb b) = emb(t) · emb(u⁻¹) · emb(G b)` and
`emb(t) · emb(ϖ)^m = z^m` (an ODE-uniqueness argument), whence `∂_ξ ∘ emb = z^m · emb ∘ X`.
-/

namespace Saari.EqualMass

namespace DimTwoFlowBox

/-! ## 1. The general Taylor homomorphism of a derivation -/

/-- `(n + 1) • coeff (n + 1) F = coeff n F'` with scalars in `K`. -/
lemma succ_smul_coeff (K : Type*) {S : Type*} [Field K] [CommRing S] [Algebra K S] (F : PowerSeries S) (n : ℕ) :
    ((n + 1 : ℕ) : K) • PowerSeries.coeff (n + 1) F =
      PowerSeries.coeff n (PowerSeries.derivative (R := S) F) := by
  rw [PowerSeries.coeff_derivative, Algebra.smul_def, mul_comm]
  simp

lemma coeff_succ_ext (K : Type*) {S : Type*} [Field K] [CharZero K] [CommRing S] [Algebra K S] {n : ℕ} {F G : PowerSeries S}
    (h : PowerSeries.coeff n (PowerSeries.derivative (R := S) F) =
      PowerSeries.coeff n (PowerSeries.derivative (R := S) G)) :
    PowerSeries.coeff (n + 1) F = PowerSeries.coeff (n + 1) G := by
  have hn : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [← succ_smul_coeff K, ← succ_smul_coeff K] at h
  simpa [smul_smul, inv_mul_cancel₀ hn] using congrArg (fun x => ((n + 1 : ℕ) : K)⁻¹ • x) h

lemma derivative_mul_C {S : Type*} [CommRing S] (F : PowerSeries S) (c : S) :
    PowerSeries.derivative (R := S) (F * PowerSeries.C c) =
      PowerSeries.derivative (R := S) F * PowerSeries.C c := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_derivative]
  ring

section Tay

variable {K R S : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S]

/-- Taylor expansion `f ↦ ∑ σ (Δⁿ f) / n! Xⁿ`. -/
noncomputable def tayFun (Δ : Derivation K R R) (σ : R →ₐ[K] S) (f : R) : PowerSeries S :=
  PowerSeries.mk fun n => ((n.factorial : K))⁻¹ • σ (Δ^[n] f)

omit [CharZero K] in
lemma coeff_tayFun (Δ : Derivation K R R) (σ : R →ₐ[K] S) (f : R) (n : ℕ) :
    PowerSeries.coeff n (tayFun Δ σ f) = ((n.factorial : K))⁻¹ • σ (Δ^[n] f) :=
  PowerSeries.coeff_mk n _

omit [CharZero K] in
lemma tayFun_add (Δ : Derivation K R R) (σ : R →ₐ[K] S) (f g : R) :
    tayFun Δ σ (f + g) = tayFun Δ σ f + tayFun Δ σ g := by
  ext n
  simp [coeff_tayFun, iterate_map_add, smul_add]

lemma derivative_tayFun (Δ : Derivation K R R) (σ : R →ₐ[K] S) (f : R) :
    PowerSeries.derivative (R := S) (tayFun Δ σ f) = tayFun Δ σ (Δ f) := by
  ext n
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [← succ_smul_coeff K, coeff_tayFun, coeff_tayFun, Function.iterate_succ_apply,
    smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

lemma tayFun_mul (Δ : Derivation K R R) (σ : R →ₐ[K] S) (f g : R) :
    tayFun Δ σ (f * g) = tayFun Δ σ f * tayFun Δ σ g := by
  ext n
  induction n generalizing f g with
  | zero => simp [coeff_tayFun, PowerSeries.coeff_mul]
  | succ n ih =>
    apply coeff_succ_ext K
    rw [derivative_tayFun, Derivation.leibniz, Derivation.leibniz, derivative_tayFun,
      derivative_tayFun, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, tayFun_add,
      map_add, map_add, ih, ih]

omit [CharZero K] in
lemma tayFun_const (Δ : Derivation K R R) (σ : R →ₐ[K] S) {e : R} (he : Δ e = 0) :
    tayFun Δ σ e = PowerSeries.C (σ e) := by
  ext n
  rw [coeff_tayFun, PowerSeries.coeff_C]
  cases n with
  | zero => simp
  | succ n => rw [Function.iterate_succ_apply, he, iterate_map_zero]; simp

/-- The Taylor map as a `K`-algebra homomorphism `R → S⟦X⟧`. -/
noncomputable def tay (Δ : Derivation K R R) (σ : R →ₐ[K] S) : R →ₐ[K] PowerSeries S where
  toFun := tayFun Δ σ
  map_one' := by simpa using tayFun_const Δ σ Δ.map_one_eq_zero
  map_mul' := tayFun_mul Δ σ
  map_zero' := by simpa using tayFun_const Δ σ (map_zero Δ)
  map_add' := tayFun_add Δ σ
  commutes' c := by
    rw [tayFun_const Δ σ (Δ.map_algebraMap c), AlgHom.commutes]
    exact PowerSeries.algebraMap_apply.symm

lemma coeff_tay (Δ : Derivation K R R) (σ : R →ₐ[K] S) (f : R) (n : ℕ) :
    PowerSeries.coeff n (tay Δ σ f) = ((n.factorial : K))⁻¹ • σ (Δ^[n] f) :=
  coeff_tayFun Δ σ f n

lemma constantCoeff_tay (Δ : Derivation K R R) (σ : R →ₐ[K] S) (f : R) :
    PowerSeries.constantCoeff (tay Δ σ f) = σ f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_tay]
  simp

lemma derivative_tay (Δ : Derivation K R R) (σ : R →ₐ[K] S) (f : R) :
    PowerSeries.derivative (R := S) (tay Δ σ f) = tay Δ σ (Δ f) :=
  derivative_tayFun Δ σ f

lemma tay_const (Δ : Derivation K R R) (σ : R →ₐ[K] S) {e : R} (he : Δ e = 0) :
    tay Δ σ e = PowerSeries.C (σ e) :=
  tayFun_const Δ σ he

lemma map_tay {S' : Type*} [CommRing S'] [Algebra K S'] (Δ : Derivation K R R) (σ : R →ₐ[K] S)
    (φ : S →ₐ[K] S') (f : R) :
    PowerSeries.map (φ : S →+* S') (tay Δ σ f) = tay Δ (φ.comp σ) f := by
  ext n
  rw [PowerSeries.coeff_map, coeff_tay, coeff_tay]
  simp

/-- An eigenvector `Δ e = θ e` has Taylor series `σ e` times a series with constant term `1`. -/
lemma tay_eigen (Δ : Derivation K R R) (σ : R →ₐ[K] S) {e θ : R} (he : Δ e = θ * e) :
    ∃ U : PowerSeries S, PowerSeries.constantCoeff U = 1 ∧
      tay Δ σ e = PowerSeries.C (σ e) * U := by
  have hit : ∀ n : ℕ, Δ^[n] e = e * (fun r => θ * r + Δ r)^[n] 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Derivation.leibniz, he,
        smul_eq_mul, smul_eq_mul]
      ring
  refine ⟨PowerSeries.mk fun n => ((n.factorial : K))⁻¹ • σ ((fun r => θ * r + Δ r)^[n] 1), ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp
  · ext n
    rw [coeff_tay, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hit, map_mul, mul_smul_comm]

omit [CharZero K] in
lemma pow_eigen (Δ : Derivation K R R) {e θ : R} (he : Δ e = θ * e) (n : ℕ) :
    Δ (e ^ n) = (n : R) * θ * e ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, he, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

end Tay

/-- Uniqueness for the linear ODE `y' = q y`, `y(0) = 0`. -/
lemma ode_unique (K : Type*) {S : Type*} [Field K] [CharZero K] [CommRing S] [Algebra K S] {y q : PowerSeries S}
    (h : PowerSeries.derivative (R := S) y = q * y) (h0 : PowerSeries.constantCoeff y = 0) : y = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa using h0
    | succ n =>
      rw [map_zero, ← (PowerSeries.coeff (n + 1)).map_zero]
      apply coeff_succ_ext K
      rw [h, map_zero, map_zero, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [ih ij.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega), map_zero, mul_zero]


/-! ## 2. Swapping the two variables of `A⟦z⟧⟦ξ⟧` -/

section Swap

variable {A : Type*} [CommRing A]

/-- The swap of variables on double power series. -/
noncomputable def swFun (f : PowerSeries (PowerSeries A)) : PowerSeries (PowerSeries A) :=
  PowerSeries.mk fun i => PowerSeries.mk fun j => PowerSeries.coeff i (PowerSeries.coeff j f)

lemma coeff_swFun (f : PowerSeries (PowerSeries A)) (i j : ℕ) :
    PowerSeries.coeff j (PowerSeries.coeff i (swFun f)) =
      PowerSeries.coeff i (PowerSeries.coeff j f) := by
  simp [swFun]

/-- The swap of variables as a ring homomorphism. -/
noncomputable def sw : PowerSeries (PowerSeries A) →+* PowerSeries (PowerSeries A) where
  toFun := swFun
  map_one' := by
    ext i j
    rw [coeff_swFun, PowerSeries.coeff_one, PowerSeries.coeff_one]
    rcases i with _ | i <;> rcases j with _ | j <;> simp
  map_mul' f g := by
    ext i j
    simp only [coeff_swFun, PowerSeries.coeff_mul, map_sum]
    rw [Finset.sum_comm]
  map_zero' := by
    ext i j
    simp [coeff_swFun]
  map_add' f g := by
    ext i j
    simp [coeff_swFun]

lemma coeff_sw (f : PowerSeries (PowerSeries A)) (i j : ℕ) :
    PowerSeries.coeff j (PowerSeries.coeff i (sw f)) =
      PowerSeries.coeff i (PowerSeries.coeff j f) :=
  coeff_swFun f i j

lemma sw_C (g : PowerSeries A) :
    sw (PowerSeries.C g) = PowerSeries.map (PowerSeries.C (R := A)) g := by
  ext i j
  rw [coeff_sw, PowerSeries.coeff_map, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

lemma coeff_zero_sw (g : PowerSeries (PowerSeries A)) :
    PowerSeries.coeff 0 (sw g) = PowerSeries.map (PowerSeries.constantCoeff (R := A)) g := by
  ext j
  rw [coeff_sw, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma sw_derivative (g : PowerSeries (PowerSeries A)) (i : ℕ) :
    PowerSeries.derivative (R := A) (PowerSeries.coeff i (sw g)) =
      PowerSeries.coeff i (sw (PowerSeries.derivative (R := PowerSeries A) g)) := by
  ext j
  rw [PowerSeries.coeff_derivative, coeff_sw, coeff_sw, PowerSeries.coeff_derivative,
    show ((j : PowerSeries A) + 1) = PowerSeries.C ((j : A) + 1) by simp, PowerSeries.coeff_mul_C]

end Swap

/-! ## 3. The derivation `d/dξ` of `K((ξ))` and the coefficientwise derivation of `K((ξ))((z))` -/

section Laurent

open HahnSeries

/-- Every Laurent series becomes a power series after multiplication by a power of the variable. -/
lemma exists_pow_mul_eq_ofPowerSeries {R : Type*} [CommRing R] (x : LaurentSeries R) :
    ∃ (N : ℕ) (p : PowerSeries R),
      (single (1 : ℤ) (1 : R)) ^ N * x = ofPowerSeries ℤ R p := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = ((-x.order).toNat : ℤ) + x.order :=
    ⟨((-x.order).toNat + x.order).toNat, by omega⟩
  refine ⟨(-x.order).toNat, PowerSeries.X ^ k * x.powerSeriesPart, ?_⟩
  rw [map_mul, ofPowerSeries_X_pow, hk, single_pow]
  conv_lhs => rw [← x.single_order_mul_powerSeriesPart, ← mul_assoc, single_mul_single]
  simp

/-- Transfer of a "Leibniz defect" identity from power series to Laurent series. -/
lemma leibniz_transfer {R : Type*} [CommRing R]
    (Λ : LaurentSeries R → LaurentSeries R → LaurentSeries R)
    (h1 : ∀ x y, Λ (single 1 1 * x) y = single 1 1 * Λ x y)
    (h2 : ∀ x y, Λ x (single 1 1 * y) = single 1 1 * Λ x y)
    (h0 : ∀ p q : PowerSeries R, Λ (ofPowerSeries ℤ R p) (ofPowerSeries ℤ R q) = 0)
    (x y : LaurentSeries R) : Λ x y = 0 := by
  have hz : IsUnit (single (1 : ℤ) (1 : R)) :=
    IsUnit.of_mul_eq_one (single (-1 : ℤ) (1 : R)) (by rw [single_mul_single]; simp)
  have h1' : ∀ (N : ℕ) x y, Λ (single 1 1 ^ N * x) y = single 1 1 ^ N * Λ x y := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => intro x y; rw [pow_succ', mul_assoc, h1, ih, mul_assoc]
  have h2' : ∀ (N : ℕ) x y, Λ x (single 1 1 ^ N * y) = single 1 1 ^ N * Λ x y := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => intro x y; rw [pow_succ', mul_assoc, h2, ih, mul_assoc]
  obtain ⟨N, p, hp⟩ := exists_pow_mul_eq_ofPowerSeries x
  obtain ⟨M, q, hq⟩ := exists_pow_mul_eq_ofPowerSeries y
  have := h0 p q
  rw [← hp, ← hq, h1', h2'] at this
  exact ((hz.pow M).mul_right_eq_zero).mp (((hz.pow N).mul_right_eq_zero).mp this)

variable (K : Type*) [Field K]

lemma lderiv_coeff (f : LaurentSeries K) (n : ℤ) :
    (LaurentSeries.derivative K f).coeff n = ((n + 1 : ℤ) : K) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

lemma lderiv_single_mul (x : LaurentSeries K) :
    LaurentSeries.derivative K (single 1 1 * x) = x + single 1 1 * LaurentSeries.derivative K x := by
  ext n
  rw [lderiv_coeff, coeff_add, coeff_single_mul, coeff_single_mul, lderiv_coeff]
  simp only [add_sub_cancel_right, sub_add_cancel, one_mul]
  push_cast
  ring

lemma coeff_ofPowerSeries_neg {R : Type*} [Semiring R] (p : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (ofPowerSeries ℤ R p).coeff n = 0 := by
  rw [PowerSeries.coeff_coe]; simp [hn]

lemma lderiv_ofPowerSeries (p : PowerSeries K) :
    LaurentSeries.derivative K (ofPowerSeries ℤ K p) =
      ofPowerSeries ℤ K (PowerSeries.derivative (R := K) p) := by
  ext n
  rw [lderiv_coeff]
  by_cases hn : n < 0
  · rw [coeff_ofPowerSeries_neg _ hn]
    by_cases h1 : n + 1 < 0
    · rw [coeff_ofPowerSeries_neg _ h1, mul_zero]
    · have : n + 1 = 0 := by omega
      simp [this]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, ofPowerSeries_apply_coeff,
      ofPowerSeries_apply_coeff, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- `d/dξ` on `K((ξ))`. -/
noncomputable def laurentDeriv : Derivation K (LaurentSeries K) (LaurentSeries K) where
  toFun := LaurentSeries.derivative K
  map_add' := (LaurentSeries.derivative K).map_add
  map_smul' c f := by
    have hc : algebraMap K (LaurentSeries K) c = HahnSeries.C c := by
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
      rfl
    rw [Algebra.smul_def, hc, HahnSeries.C_mul_eq_smul, map_smul]
    rfl
  map_one_eq_zero' := by
    ext n
    change (LaurentSeries.derivative K 1).coeff n = _
    rw [lderiv_coeff, coeff_one]
    by_cases h : n + 1 = 0
    · simp [h]
    · simp [h]
  leibniz' a b := by
    have := leibniz_transfer
      (fun x y => LaurentSeries.derivative K (x * y) -
        (x * LaurentSeries.derivative K y + y * LaurentSeries.derivative K x))
      (fun x y => by
        simp only [mul_assoc, lderiv_single_mul]
        ring)
      (fun x y => by
        simp only [mul_left_comm x (single 1 1) y, lderiv_single_mul]
        ring)
      (fun p q => by
        rw [← map_mul, lderiv_ofPowerSeries, lderiv_ofPowerSeries, lderiv_ofPowerSeries,
          Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
        ring) a b
    change LaurentSeries.derivative K (a * b) =
      a * LaurentSeries.derivative K b + b * LaurentSeries.derivative K a
    exact sub_eq_zero.mp this

theorem laurentDeriv_coeff (f : LaurentSeries K) (n : ℤ) :
    (laurentDeriv K f).coeff n = ((n + 1 : ℤ) : K) * f.coeff (n + 1) :=
  lderiv_coeff K f n

theorem laurentDeriv_X : laurentDeriv K (HahnSeries.single 1 1) = 1 := by
  ext n
  rw [laurentDeriv_coeff, coeff_one]
  by_cases h : n = 0
  · simp [h]
  · rw [coeff_single_of_ne (by omega), mul_zero]; simp [h]

theorem laurentDeriv_eq_zero_iff [CharZero K] (f : LaurentSeries K) :
    laurentDeriv K f = 0 ↔ ∃ c : K, f = HahnSeries.C c := by
  constructor
  · intro h
    refine ⟨f.coeff 0, ?_⟩
    ext k
    rw [C_apply]
    by_cases hk : k = 0
    · rw [hk, coeff_single_same]
    · rw [coeff_single_of_ne hk]
      have := congrArg (fun g : LaurentSeries K => g.coeff (k - 1)) h
      simp only [laurentDeriv_coeff, sub_add_cancel, coeff_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (Int.cast_ne_zero.mpr hk)
  · rintro ⟨c, rfl⟩
    ext n
    rw [laurentDeriv_coeff, C_apply, coeff_zero]
    by_cases h : n + 1 = 0
    · simp [h]
    · rw [coeff_single_of_ne h, mul_zero]

lemma laurentDeriv_ofPowerSeries (p : PowerSeries K) :
    laurentDeriv K (ofPowerSeries ℤ K p) = ofPowerSeries ℤ K (PowerSeries.derivative (R := K) p) :=
  lderiv_ofPowerSeries K p

/-- The coefficientwise derivation `∂_ξ` on `K((ξ))((z))`. -/
noncomputable def coefDeriv (x : LaurentSeries (LaurentSeries K)) :
    LaurentSeries (LaurentSeries K) :=
  x.map (laurentDeriv K)

lemma coefDeriv_coeff (x : LaurentSeries (LaurentSeries K)) (n : ℤ) :
    (coefDeriv K x).coeff n = laurentDeriv K (x.coeff n) := rfl

lemma coefDeriv_single_mul (x : LaurentSeries (LaurentSeries K)) :
    coefDeriv K (single 1 1 * x) = single 1 1 * coefDeriv K x := by
  ext n
  rw [coefDeriv_coeff, coeff_single_mul, coeff_single_mul, coefDeriv_coeff, one_mul, one_mul]

lemma coefDeriv_ofPowerSeries (P : PowerSeries (LaurentSeries K)) :
    coefDeriv K (ofPowerSeries ℤ _ P) =
      ofPowerSeries ℤ _ (PowerSeries.mk fun n => laurentDeriv K (PowerSeries.coeff n P)) := by
  ext n
  rw [coefDeriv_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs <;> simp

lemma coefDeriv_mul (x y : LaurentSeries (LaurentSeries K)) :
    coefDeriv K (x * y) = x * coefDeriv K y + coefDeriv K x * y := by
  have := leibniz_transfer
    (fun x y => coefDeriv K (x * y) - (x * coefDeriv K y + coefDeriv K x * y))
    (fun x y => by
      simp only [mul_assoc, coefDeriv_single_mul]
      ring)
    (fun x y => by
      simp only [mul_left_comm x (single 1 1) y, coefDeriv_single_mul]
      ring)
    (fun P Q => by
      rw [← map_mul, coefDeriv_ofPowerSeries, coefDeriv_ofPowerSeries, coefDeriv_ofPowerSeries,
        ← map_mul, ← map_mul, ← map_add, sub_eq_zero]
      congr 1
      ext1 n
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_add, map_sum,
        Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _) x y
  simpa [sub_eq_zero] using this

end Laurent

/-! ## 4. The map `J : K⟦z⟧⟦ξ⟧ → K((ξ))((z))` -/

section J

open HahnSeries

variable (K : Type*) [Field K]

/-- Swap the variables and pass to iterated Laurent series (outer variable `z`, inner `ξ`). -/
noncomputable def J : PowerSeries (PowerSeries K) →+* LaurentSeries (LaurentSeries K) :=
  ((ofPowerSeries ℤ (LaurentSeries K)).comp (PowerSeries.map (ofPowerSeries ℤ K))).comp sw

lemma J_apply (g : PowerSeries (PowerSeries K)) :
    J K g = ofPowerSeries ℤ _ (PowerSeries.map (ofPowerSeries ℤ K) (sw g)) := rfl

lemma J_C_C (c : K) :
    J K (PowerSeries.C (PowerSeries.C c)) = HahnSeries.C (HahnSeries.C c) := by
  rw [J_apply, sw_C, PowerSeries.map_C, PowerSeries.map_C, ofPowerSeries_C, ofPowerSeries_C]

lemma J_C_X : J K (PowerSeries.C PowerSeries.X) = single 1 1 := by
  rw [J_apply, sw_C, PowerSeries.map_X, PowerSeries.map_X, ofPowerSeries_X]

lemma J_coeff_zero (g : PowerSeries (PowerSeries K)) :
    (J K g).coeff 0 =
      ofPowerSeries ℤ K (PowerSeries.map (PowerSeries.constantCoeff (R := K)) g) := by
  have := ofPowerSeries_apply_coeff (Γ := ℤ) (PowerSeries.map (ofPowerSeries ℤ K) (sw g)) 0
  rwa [Nat.cast_zero, PowerSeries.coeff_map, coeff_zero_sw] at this

lemma J_coeff_neg (g : PowerSeries (PowerSeries K)) {n : ℤ} (hn : n < 0) : (J K g).coeff n = 0 :=
  coeff_ofPowerSeries_neg _ hn

lemma coefDeriv_J (g : PowerSeries (PowerSeries K)) :
    coefDeriv K (J K g) = J K (PowerSeries.derivative (R := PowerSeries K) g) := by
  rw [J_apply, J_apply, coefDeriv_ofPowerSeries]
  congr 1
  ext1 n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_map,
    laurentDeriv_ofPowerSeries, sw_derivative]

lemma J_orderTop (g : PowerSeries (PowerSeries K))
    (hg : PowerSeries.map (PowerSeries.constantCoeff (R := K)) g ≠ 0) : (J K g).orderTop = 0 := by
  apply le_antisymm
  · have h : (J K g).coeff 0 ≠ 0 := by
      rw [J_coeff_zero]
      exact fun h => hg (ofPowerSeries_injective (by rw [h, map_zero]))
    exact_mod_cast orderTop_le_of_coeff_ne_zero h
  · rw [le_orderTop_iff_forall]
    intro j hj
    exact J_coeff_neg K g (by exact_mod_cast hj)

/-- `constantCoeff` as a `K`-algebra homomorphism. -/
noncomputable def ccAlg : PowerSeries K →ₐ[K] K :=
  { PowerSeries.constantCoeff (R := K) with
    commutes' := fun c => by simp }

end J

/-! ## 5. The flow box of `FlowBoxData` -/

section Main

open HahnSeries

variable {K : Type*} {O L : Type*} [Field K] [CharZero K] [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field L] [Algebra K O] [Algebra K L] [Algebra O L]
  [IsScalarTower K O L] [IsFractionRing O L] {X : Derivation K L L} (FD : FlowBoxData K (O := O) X)

namespace FlowBoxData

/-- Taylor expansion along the transverse derivation `Y` at the point `ρ`. -/
noncomputable def T : FD.B →ₐ[K] PowerSeries K := tay FD.YB FD.ρ

lemma exists_w : ∃ w : (PowerSeries K)ˣ, FD.T FD.ϖ = PowerSeries.X * (w : PowerSeries K) ∧
    PowerSeries.constantCoeff (w : PowerSeries K) = FD.ρ (FD.YB FD.ϖ) := by
  have h0 : PowerSeries.constantCoeff (FD.T FD.ϖ) = 0 := by
    rw [T, constantCoeff_tay]
    exact FD.hρm _ (by rw [FD.hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self _)
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hc : PowerSeries.constantCoeff g = FD.ρ (FD.YB FD.ϖ) := by
    have h1 : PowerSeries.coeff 1 (FD.T FD.ϖ) = FD.ρ (FD.YB FD.ϖ) := by
      rw [T, coeff_tay]
      simp
    rwa [hg, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
  have hu : IsUnit g :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hc]; exact isUnit_iff_ne_zero.mpr FD.hYϖ)
  exact ⟨hu.unit, hg, hc⟩

/-- `T ϖ = z · w`. -/
noncomputable def w : (PowerSeries K)ˣ := FD.exists_w.choose

lemma T_ϖ : FD.T FD.ϖ = PowerSeries.X * (FD.w : PowerSeries K) := FD.exists_w.choose_spec.1

lemma constantCoeff_w :
    PowerSeries.constantCoeff (FD.w : PowerSeries K) = FD.ρ (FD.YB FD.ϖ) :=
  FD.exists_w.choose_spec.2

/-- `G` acting on the coefficients of `B[t]`. -/
noncomputable def Gc : Derivation K (Polynomial FD.B) (Polynomial FD.B) :=
  PolynomialModule.equivPolynomialSelf.compDer FD.GB.mapCoeffs

omit [CharZero K] in
lemma Gc_C (b : FD.B) : FD.Gc (Polynomial.C b) = Polynomial.C (FD.GB b) := by
  simp [Gc, ← Polynomial.monomial_zero_left]

omit [CharZero K] in
lemma Gc_X : FD.Gc Polynomial.X = 0 := by
  simp [Gc, ← Polynomial.monomial_one_one_eq_X]

/-- `t · u⁻¹`. -/
noncomputable def κt : Polynomial FD.B := Polynomial.X * Polynomial.C FD.uinv

/-- `t · u⁻¹ · a`, the logarithmic derivative of `ϖ` along `D`. -/
noncomputable def θ : Polynomial FD.B := FD.κt * Polynomial.C FD.a

/-- The pull-back of `z^m X` to `B[t]`: `D b = t u⁻¹ G b`, `D t = -m t² u⁻¹ a`. -/
noncomputable def D : Derivation K (Polynomial FD.B) (Polynomial FD.B) :=
  FD.κt • FD.Gc + (-(FD.m : Polynomial FD.B) * FD.θ * Polynomial.X) •
    (Polynomial.derivative' (R := FD.B)).restrictScalars K

omit [CharZero K] in
lemma D_C (b : FD.B) : FD.D (Polynomial.C b) = FD.κt * Polynomial.C (FD.GB b) := by
  simp [D, Gc_C, Polynomial.derivative']

omit [CharZero K] in
lemma D_X : FD.D Polynomial.X = -(FD.m : Polynomial FD.B) * FD.θ * Polynomial.X := by
  simp [D, Gc_X, Polynomial.derivative']

omit [CharZero K] in
lemma D_Cϖ : FD.D (Polynomial.C FD.ϖ) = FD.θ * Polynomial.C FD.ϖ := by
  rw [D_C, FD.hGϖ, map_mul, θ]
  ring

omit [CharZero K] in
lemma D_κt : FD.D FD.κt =
    FD.κt ^ 2 * Polynomial.C (FD.u * FD.GB FD.uinv - FD.m • FD.a) := by
  have hu' : (Polynomial.C FD.uinv : Polynomial FD.B) * Polynomial.C FD.u = 1 := by
    rw [← map_mul, mul_comm, FD.hu, map_one]
  rw [κt, Derivation.leibniz, D_C, D_X, θ, κt, smul_eq_mul, smul_eq_mul, map_sub, map_mul,
    map_zsmul, zsmul_eq_mul]
  linear_combination (-(Polynomial.X ^ 2 * Polynomial.C FD.uinv * Polynomial.C (FD.GB FD.uinv))) * hu'

/-- The point of `B[t]`: `b ↦ T b`, `t ↦ w^{-m}`. -/
noncomputable def σ : Polynomial FD.B →ₐ[K] PowerSeries K :=
  Polynomial.aevalTower FD.T ((FD.w ^ (-FD.m) : (PowerSeries K)ˣ) : PowerSeries K)

lemma σ_C (b : FD.B) : FD.σ (Polynomial.C b) = FD.T b := Polynomial.aevalTower_C _ _ _

lemma σ_X : FD.σ Polynomial.X = ((FD.w ^ (-FD.m) : (PowerSeries K)ˣ) : PowerSeries K) :=
  Polynomial.aevalTower_X _ _

/-- The point of `B[t]` on the divisor. -/
noncomputable def ρ' : Polynomial FD.B →ₐ[K] K := (ccAlg K).comp FD.σ

lemma ρ'_C (b : FD.B) : FD.ρ' (Polynomial.C b) = FD.ρ b := by
  change PowerSeries.constantCoeff (FD.σ (Polynomial.C b)) = _
  rw [σ_C, T, constantCoeff_tay]

lemma ρ_uinv_ne : FD.ρ FD.uinv ≠ 0 := by
  intro h
  have := congrArg FD.ρ FD.hu
  rw [map_mul, h, mul_zero, map_one] at this
  exact zero_ne_one this

lemma ρ'_κt : FD.ρ' FD.κt = FD.ρ (FD.YB FD.ϖ) ^ (-FD.m) * FD.ρ FD.uinv := by
  rw [κt, map_mul, ρ'_C]
  congr 1
  change PowerSeries.constantCoeff (FD.σ Polynomial.X) = _
  rw [σ_X, ← FD.constantCoeff_w]
  have := Units.val_zpow_eq_zpow_val
    (Units.map (PowerSeries.constantCoeff (R := K)).toMonoidHom FD.w) (-FD.m)
  rw [← map_zpow] at this
  exact this

lemma ρ'_κt_ne : FD.ρ' FD.κt ≠ 0 := by
  rw [ρ'_κt]
  exact mul_ne_zero (zpow_ne_zero _ FD.hYϖ) FD.ρ_uinv_ne

/-- Leading term of the reparametrised Taylor expansion on the divisor. -/
lemma lead (k : ℕ) : ∀ (p : Polynomial FD.B) (b : FD.B), (∀ j < k, FD.ρ (FD.GB^[j] b) = 0) →
    FD.ρ' (FD.D^[k] (p * Polynomial.C b)) = FD.ρ' p * FD.ρ' FD.κt ^ k * FD.ρ (FD.GB^[k] b) := by
  induction k with
  | zero => intro p b _; simp [ρ'_C]
  | succ k ih =>
    intro p b h
    rw [Function.iterate_succ_apply, Derivation.leibniz, D_C, smul_eq_mul, smul_eq_mul,
      iterate_map_add, map_add,
      show p * (FD.κt * Polynomial.C (FD.GB b)) = (p * FD.κt) * Polynomial.C (FD.GB b) by ring,
      show Polynomial.C b * FD.D p = FD.D p * Polynomial.C b by ring,
      ih _ _ (fun j hj => by
        rw [← Function.iterate_succ_apply]; exact h (j + 1) (by omega)),
      ih _ _ (fun j hj => h j (by omega)), h k (Nat.lt_succ_self k), Function.iterate_succ_apply,
      map_mul]
    ring

lemma tay_ρ'_ne_zero (b : FD.B) (hb : (b : O) ∉ IsLocalRing.maximalIdeal O) :
    tay FD.D FD.ρ' (Polynomial.C b) ≠ 0 := by
  classical
  have hex := FD.hinj b hb
  intro h0
  have := congrArg (PowerSeries.coeff (Nat.find hex)) h0
  rw [coeff_tay, map_zero, ← one_mul (Polynomial.C b),
    FD.lead _ 1 b (fun j hj => not_not.mp (Nat.find_min hex hj)), map_one, one_mul] at this
  have h3 := Nat.find_spec hex
  have h4 := FD.ρ'_κt_ne
  have h5 : ((Nat.find hex).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp [smul_eq_mul, h3, h4, h5] at this

/-- `tay(t) · tay(ϖ)^p · z^q = tay(ϖ)^q · z^p` for `p - q = m`. -/
lemma tay_X_rel (p q : ℕ) (hpq : (p : ℤ) - q = FD.m) :
    tay FD.D FD.σ Polynomial.X * tay FD.D FD.σ (Polynomial.C FD.ϖ) ^ p *
        PowerSeries.C PowerSeries.X ^ q =
      tay FD.D FD.σ (Polynomial.C FD.ϖ) ^ q * PowerSeries.C PowerSeries.X ^ p := by
  obtain ⟨e, he_def⟩ : ∃ e : Polynomial FD.B, e = Polynomial.X * Polynomial.C FD.ϖ ^ p := ⟨_, rfl⟩
  obtain ⟨f, hf_def⟩ : ∃ f : Polynomial FD.B, f = Polynomial.C FD.ϖ ^ q := ⟨_, rfl⟩
  have hm : (FD.m : Polynomial FD.B) = (p : Polynomial FD.B) - (q : Polynomial FD.B) := by
    rw [← hpq]; push_cast; ring
  have hf : FD.D f = (q : Polynomial FD.B) * FD.θ * f := by
    rw [hf_def]; exact pow_eigen FD.D FD.D_Cϖ q
  have he : FD.D e = (q : Polynomial FD.B) * FD.θ * e := by
    rw [he_def, Derivation.leibniz, pow_eigen FD.D FD.D_Cϖ p, D_X, hm, smul_eq_mul, smul_eq_mul]
    ring
  have hy : tay FD.D FD.σ e * PowerSeries.C (FD.σ f) - tay FD.D FD.σ f * PowerSeries.C (FD.σ e)
      = 0 := by
    apply ode_unique K (q := tay FD.D FD.σ ((q : Polynomial FD.B) * FD.θ))
    · rw [map_sub, derivative_mul_C, derivative_mul_C, derivative_tay, derivative_tay, he, hf]
      simp only [map_mul]
      ring
    · rw [map_sub, map_mul, map_mul, constantCoeff_tay, constantCoeff_tay,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C]
      ring
  have hE := sub_eq_zero.mp hy
  simp only [he_def, hf_def, map_mul, map_pow, σ_X, σ_C, T_ϖ, mul_pow] at hE
  have hw : ((FD.w ^ (-FD.m) : (PowerSeries K)ˣ) : PowerSeries K) * (FD.w : PowerSeries K) ^ p =
      (FD.w : PowerSeries K) ^ q := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add]
    congr 2
    omega
  have hw' : PowerSeries.C ((FD.w ^ (-FD.m) : (PowerSeries K)ˣ) : PowerSeries K) *
      PowerSeries.C (FD.w : PowerSeries K) ^ p = PowerSeries.C (FD.w : PowerSeries K) ^ q := by
    rw [← map_pow, ← map_mul, hw, map_pow]
  have hcu : IsUnit (PowerSeries.C (FD.w : PowerSeries K) ^ q) :=
    (FD.w.isUnit.map (PowerSeries.C (R := PowerSeries K))).pow q
  have key : tay FD.D FD.σ Polynomial.X * tay FD.D FD.σ (Polynomial.C FD.ϖ) ^ p *
        PowerSeries.C PowerSeries.X ^ q * PowerSeries.C (FD.w : PowerSeries K) ^ q =
      tay FD.D FD.σ (Polynomial.C FD.ϖ) ^ q * PowerSeries.C PowerSeries.X ^ p *
        PowerSeries.C (FD.w : PowerSeries K) ^ q := by
    linear_combination hE +
      (tay FD.D FD.σ (Polynomial.C FD.ϖ) ^ q * PowerSeries.C PowerSeries.X ^ p) * hw'
  exact hcu.mul_left_injective key

/-- The embedding on `B`. -/
noncomputable def embB : FD.B →+* LaurentSeries (LaurentSeries K) :=
  ((J K).comp (tay FD.D FD.σ : Polynomial FD.B →+* PowerSeries (PowerSeries K))).comp Polynomial.C

lemma embB_apply (b : FD.B) : FD.embB b = J K (tay FD.D FD.σ (Polynomial.C b)) := rfl

/-- The image of the auxiliary variable `t`; it equals `z^m · emb(ϖ)^{-m}`. -/
noncomputable def Tt : LaurentSeries (LaurentSeries K) := J K (tay FD.D FD.σ Polynomial.X)

lemma embB_rel (p q : ℕ) (hpq : (p : ℤ) - q = FD.m) :
    FD.Tt * FD.embB FD.ϖ ^ p * single (1 : ℤ) (1 : LaurentSeries K) ^ q =
      FD.embB FD.ϖ ^ q * single (1 : ℤ) (1 : LaurentSeries K) ^ p := by
  have := congrArg (J K) (FD.tay_X_rel p q hpq)
  rwa [map_mul, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, J_C_X] at this

lemma coefDeriv_embB (b : FD.B) :
    coefDeriv K (FD.embB b) = FD.Tt * FD.embB FD.uinv * FD.embB (FD.GB b) := by
  rw [embB_apply, coefDeriv_J, derivative_tay, D_C, κt, map_mul, map_mul, map_mul, map_mul]
  rfl

lemma embB_algebraMap (c : K) :
    FD.embB (algebraMap K FD.B c) = HahnSeries.C (HahnSeries.C c) := by
  rw [embB_apply, ← Polynomial.algebraMap_apply, AlgHom.commutes, PowerSeries.algebraMap_apply,
    PowerSeries.algebraMap_apply, ← J_C_C]
  rfl

lemma embB_orderTop_of_notMem (b : FD.B) (hb : (b : O) ∉ IsLocalRing.maximalIdeal O) :
    (FD.embB b).orderTop = 0 := by
  refine J_orderTop K _ ?_
  have := map_tay FD.D FD.σ (ccAlg K) (Polynomial.C b)
  intro h
  exact FD.tay_ρ'_ne_zero b hb (this.symm.trans h)

lemma embB_ϖ : ∃ V : LaurentSeries (LaurentSeries K), V.orderTop = 0 ∧
    FD.embB FD.ϖ = single 1 1 * V := by
  obtain ⟨U, hU1, hU⟩ := tay_eigen FD.D FD.σ FD.D_Cϖ
  refine ⟨J K (PowerSeries.C (FD.w : PowerSeries K) * U), J_orderTop K _ ?_, ?_⟩
  · intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hU1, mul_one,
      PowerSeries.constantCoeff_C, FD.constantCoeff_w, map_zero] at this
    exact FD.hYϖ this
  · rw [embB_apply, hU, σ_C, T_ϖ, map_mul PowerSeries.C, mul_assoc, map_mul, J_C_X]

lemma embB_ϖ_orderTop : (FD.embB FD.ϖ).orderTop = ((1 : ℤ) : WithTop ℤ) := by
  obtain ⟨V, hV, h⟩ := FD.embB_ϖ
  rw [h, orderTop_mul, hV, orderTop_single one_ne_zero, add_zero]

lemma embB_ϖ_pow_orderTop (k : ℕ) : (FD.embB FD.ϖ ^ k).orderTop = ((k : ℤ) : WithTop ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, orderTop_mul, ih, embB_ϖ_orderTop]
    norm_cast

omit [CharZero K] in
/-- Every nonzero element of `O` is `ϖ^k b / h` with `b, h ∈ B` units of `O`. -/
lemma exists_factor (f : O) (hf : f ≠ 0) : ∃ (k : ℕ) (h b : FD.B),
    (h : O) ∉ IsLocalRing.maximalIdeal O ∧ (b : O) ∉ IsLocalRing.maximalIdeal O ∧
      IsDiscreteValuationRing.addVal O f = k ∧ (h : O) * f = (FD.ϖ : O) ^ k * (b : O) := by
  obtain ⟨k, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hf FD.hϖ
  obtain ⟨b, h, hh, hb⟩ := FD.hEFT (v : O)
  refine ⟨k, h, b, hh, ?_, IsDiscreteValuationRing.addVal_def' v FD.hϖ k, by rw [← hb]; ring⟩
  intro hbm
  apply hh
  have : (h : O) = (b : O) * ((v⁻¹ : Oˣ) : O) := by rw [← hb, mul_assoc, Units.mul_inv, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ hbm

lemma embB_injective : Function.Injective FD.embB := by
  rw [injective_iff_map_eq_zero]
  intro b hb0
  by_contra hne
  have hne' : (b : O) ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨k, h, b', hh, hb', -, heq⟩ := FD.exists_factor _ hne'
  have heq' : h * b = FD.ϖ ^ k * b' := Subtype.ext (by simpa using heq)
  have h1 := congrArg (fun x => (FD.embB x).orderTop) heq'
  simp only [map_mul, map_pow, hb0, mul_zero, orderTop_zero, orderTop_mul,
    embB_ϖ_pow_orderTop, FD.embB_orderTop_of_notMem _ hb', add_zero] at h1
  exact WithTop.coe_ne_top h1.symm

/-- `B → L`. -/
noncomputable def toL : FD.B →+* L := (algebraMap O L).comp (FD.B.val : FD.B →+* O)

omit [CharZero K] in
lemma toL_apply (b : FD.B) : FD.toL b = algebraMap O L (b : O) := rfl

omit [CharZero K] in
lemma toL_injective : Function.Injective FD.toL :=
  (IsFractionRing.injective O L).comp Subtype.val_injective

omit [CharZero K] in
lemma coe_ne_zero_of_notMem {h : FD.B} (hh : (h : O) ∉ IsLocalRing.maximalIdeal O) :
    FD.toL h ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ FD.toL_injective]
  rintro rfl
  exact hh (by simp)

omit [CharZero K] in
/-- `L` is the fraction field of `B`. -/
lemma exists_toL_div (z : L) : ∃ b h : FD.B, FD.toL h ≠ 0 ∧ z = FD.toL b / FD.toL h := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := O) z
  obtain ⟨b1, h1, hh1, e1⟩ := FD.hEFT x
  obtain ⟨b2, h2, hh2, e2⟩ := FD.hEFT y
  have hy0 : algebraMap O L y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr (nonZeroDivisors.ne_zero hy)
  have n1 := FD.coe_ne_zero_of_notMem hh1
  have n2 := FD.coe_ne_zero_of_notMem hh2
  have e1' : FD.toL b1 = FD.toL h1 * algebraMap O L x := by
    rw [toL_apply, toL_apply, ← e1, map_mul]
  have e2' : FD.toL b2 = FD.toL h2 * algebraMap O L y := by
    rw [toL_apply, toL_apply, ← e2, map_mul]
  refine ⟨b1 * h2, b2 * h1, ?_, ?_⟩
  · rw [map_mul, e2']
    exact mul_ne_zero (mul_ne_zero n2 hy0) n1
  · rw [map_mul, map_mul, e1', e2']
    field_simp

omit [CharZero K] in
lemma isFractionRing : IsFractionRing FD.B L := by
  have : FaithfulSMul FD.B L := (faithfulSMul_iff_algebraMap_injective FD.B L).mpr FD.toL_injective
  refine IsFractionRing.of_field (R := FD.B) (K := L) fun z => ?_
  obtain ⟨b, h, -, hz⟩ := FD.exists_toL_div z
  exact ⟨b, h, hz⟩

/-- The flow-box embedding `L → K((ξ))((z))`. -/
noncomputable def emb : L →+* LaurentSeries (LaurentSeries K) :=
  haveI := FD.isFractionRing
  IsFractionRing.lift (A := FD.B) (K := L) (g := FD.embB) FD.embB_injective

lemma emb_toL (b : FD.B) : FD.emb (FD.toL b) = FD.embB b := by
  have := FD.isFractionRing
  exact IsFractionRing.lift_algebraMap FD.embB_injective b

lemma emb_coe (b : FD.B) : FD.emb (algebraMap O L (b : O)) = FD.embB b := FD.emb_toL b

lemma Tt_mul_zpow : FD.Tt * FD.embB FD.ϖ ^ FD.m = single FD.m 1 := by
  obtain ⟨p, q, hpq⟩ : ∃ p q : ℕ, (p : ℤ) - q = FD.m :=
    ⟨FD.m.toNat, (-FD.m).toNat, by omega⟩
  have rel := FD.embB_rel p q hpq
  have hϖ : FD.embB FD.ϖ ≠ 0 := by
    intro h
    have := FD.embB_ϖ_orderTop
    rw [h, orderTop_zero] at this
    exact WithTop.coe_ne_top this.symm
  have hz : (single (1 : ℤ) (1 : LaurentSeries K)) ≠ 0 := single_ne_zero one_ne_zero
  have hzq : single FD.m (1 : LaurentSeries K) * single (1 : ℤ) (1 : LaurentSeries K) ^ q =
      single (1 : ℤ) (1 : LaurentSeries K) ^ p := by
    rw [single_pow, single_pow, single_mul_single]
    simp only [one_pow, mul_one, nsmul_eq_mul]
    rw [show FD.m + (q : ℤ) = (p : ℤ) by omega]
  have hϖm : FD.embB FD.ϖ ^ FD.m * FD.embB FD.ϖ ^ q = FD.embB FD.ϖ ^ p := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hϖ]
    congr 1
    omega
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero q hϖ) (pow_ne_zero q hz))
  linear_combination rel + (FD.Tt * single (1 : ℤ) (1 : LaurentSeries K) ^ q) * hϖm -
    FD.embB FD.ϖ ^ q * hzq

lemma coefDeriv_emb_toL (b : FD.B) :
    coefDeriv K (FD.emb (FD.toL b)) = single FD.m 1 * FD.emb (X (FD.toL b)) := by
  rw [emb_toL, coefDeriv_embB]
  have hG := congrArg FD.emb (FD.hGX (b : O))
  rw [← FD.hGB, emb_coe, map_mul, map_mul, map_zpow₀, emb_coe, emb_coe] at hG
  have huu : FD.embB FD.u * FD.embB FD.uinv = 1 := by rw [← map_mul, FD.hu, map_one]
  rw [hG, toL_apply]
  linear_combination
    (FD.emb (X (algebraMap O L (b : O))) * FD.embB FD.ϖ ^ FD.m * FD.Tt) * huu +
      FD.emb (X (algebraMap O L (b : O))) * FD.Tt_mul_zpow

/-- `∂_ξ ∘ emb = z^m · emb ∘ X`. -/
lemma coefDeriv_emb (f : L) :
    coefDeriv K (FD.emb f) = single FD.m 1 * FD.emb (X f) := by
  obtain ⟨b, h, hh, hf⟩ := FD.exists_toL_div f
  have hf' : f * FD.toL h = FD.toL b := by rw [hf, div_mul_cancel₀ _ hh]
  have h1 := FD.coefDeriv_emb_toL b
  rw [← hf', map_mul, coefDeriv_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
    map_mul, map_mul, FD.coefDeriv_emb_toL h] at h1
  have hne : FD.emb (FD.toL h) ≠ 0 := (map_ne_zero _).mpr hh
  apply mul_right_cancel₀ hne
  linear_combination h1

/-- The reparametrised Taylor map on the divisor (the `z⁰`-coefficient of `emb` on `B`). -/
noncomputable def r : FD.B →+* PowerSeries K :=
  (tay FD.D FD.ρ' : Polynomial FD.B →+* PowerSeries K).comp Polynomial.C

lemma r_apply (b : FD.B) : FD.r b = tay FD.D FD.ρ' (Polynomial.C b) := rfl

lemma emb_coeff_zero (b : FD.B) :
    (FD.emb (algebraMap O L (b : O))).coeff 0 = ofPowerSeries ℤ K (FD.r b) := by
  rw [emb_coe, embB_apply, J_coeff_zero, r_apply]
  congr 1

/-- **The exact formal flow box** (Section 4.2): an embedding `emb : L → K((ξ))((z))` (outer
variable `z`, inner variable `ξ`) fixing constants, with `X = z^{-m} ∂_ξ` coefficientwise and
`ord_z ∘ emb = addVal` on `O`.

Last clause (the divisor): on `B` the `z⁰`-coefficient of `emb` is a ring homomorphism
`r : B → K⟦ξ⟧` with `r b (0) = ρ b` and `∂_ξ (r b) = θ · r (G b)`, i.e. `r b` is the Taylor series
`∑ ρ (Gⁿ b) / n! sⁿ` of `b` along `G` at `ρ` in the reparametrised time `ξ`, `ds/dξ = θ`; the unit
`θ` is determined by `θ(0) = ρ (Y ϖ)^{-m} ρ (u⁻¹)` and `∂_ξ θ = θ² · r (u G(u⁻¹) - m a)`. -/
theorem exists_flowBox (FD : FlowBoxData K (O := O) X) :
    ∃ emb : L →+* LaurentSeries (LaurentSeries K),
      (∀ c : K, emb (algebraMap K L c) = HahnSeries.C (HahnSeries.C c)) ∧
      (∀ (f : L) (n : ℤ), (emb (X f)).coeff n = laurentDeriv K ((emb f).coeff (n + FD.m))) ∧
      (∀ f : O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal O f = k ∧
          (emb (algebraMap O L f)).orderTop = ((k : ℤ) : WithTop ℤ)) ∧
      ∃ (r : FD.B →+* PowerSeries K) (θ : (PowerSeries K)ˣ),
        (∀ b : FD.B, (emb (algebraMap O L (b : O))).coeff 0 =
          HahnSeries.ofPowerSeries ℤ K (r b)) ∧
        (∀ b : FD.B, PowerSeries.constantCoeff (r b) = FD.ρ b) ∧
        (∀ b : FD.B, PowerSeries.derivative (R := K) (r b) = (θ : PowerSeries K) * r (FD.GB b)) ∧
        PowerSeries.constantCoeff (θ : PowerSeries K) =
          FD.ρ (FD.YB FD.ϖ) ^ (-FD.m) * FD.ρ FD.uinv ∧
        PowerSeries.derivative (R := K) (θ : PowerSeries K) =
          (θ : PowerSeries K) ^ 2 * r (FD.u * FD.GB FD.uinv - FD.m • FD.a) := by
  have hθ : IsUnit (tay FD.D FD.ρ' FD.κt) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (by rw [constantCoeff_tay]; exact isUnit_iff_ne_zero.mpr FD.ρ'_κt_ne)
  refine ⟨FD.emb, ?_, ?_, ?_, FD.r, hθ.unit, FD.emb_coeff_zero, ?_, ?_, ?_, ?_⟩
  · intro c
    have : algebraMap K O c = ((algebraMap K FD.B c : FD.B) : O) := rfl
    rw [IsScalarTower.algebraMap_apply K O L, this, emb_coe, embB_algebraMap]
  · intro f n
    have h := congrArg (fun x => x.coeff (n + FD.m)) (FD.coefDeriv_emb f)
    simp only [coefDeriv_coeff, coeff_single_mul_add, one_mul] at h
    exact h.symm
  · intro f hf
    obtain ⟨k, h, b, hh, hb, hk, heq⟩ := FD.exists_factor f hf
    refine ⟨k, hk, ?_⟩
    have h1 := congrArg (fun x => (FD.emb (algebraMap O L x)).orderTop) heq
    simp only [map_mul, map_pow, emb_coe, orderTop_mul, embB_ϖ_pow_orderTop,
      FD.embB_orderTop_of_notMem _ hh, FD.embB_orderTop_of_notMem _ hb, zero_add, add_zero] at h1
    exact h1
  · intro b
    rw [r_apply, constantCoeff_tay, ρ'_C]
  · intro b
    rw [IsUnit.unit_spec, r_apply, derivative_tay, D_C, map_mul]
    rfl
  · rw [IsUnit.unit_spec, constantCoeff_tay, ρ'_κt]
  · rw [IsUnit.unit_spec, derivative_tay, D_κt, map_mul, map_pow]
    rfl

end FlowBoxData

end Main

end DimTwoFlowBox

end Saari.EqualMass
