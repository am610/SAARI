import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

/-!
A derivation killing the uniformizer preserves its powers. The
elements on which it eventually vanishes modulo a power are closed
under ring operations and inversion of units with constant residue.
-/
namespace SaariVerification

open Function

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Some iterated derivative of the element belongs to the ideal. -/
def DerivationNilpotentMod (D : Derivation k A A) (I : Ideal A) (a : A) : Prop :=
  ∃ i : ℕ, ((D : A → A)^[i]) a ∈ I

private theorem iterate_derivation_add (D : Derivation k A A) (n : ℕ) (a b : A) :
    ((D : A → A)^[n]) (a + b) = ((D : A → A)^[n]) a + ((D : A → A)^[n]) b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem iterate_derivation_neg (D : Derivation k A A) (n : ℕ) (a : A) :
    ((D : A → A)^[n]) (-a) = -((D : A → A)^[n]) a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_neg]

theorem iterate_derivation_sub (D : Derivation k A A) (n : ℕ) (a b : A) :
    ((D : A → A)^[n]) (a - b) = ((D : A → A)^[n]) a - ((D : A → A)^[n]) b := by
  simp only [sub_eq_add_neg, iterate_derivation_add, iterate_derivation_neg]

theorem iterate_derivation_mem_ideal (D : Derivation k A A) (I : Ideal A)
    (hD : ∀ {a}, a ∈ I → D a ∈ I) {a : A} (ha : a ∈ I) (n : ℕ) :
    ((D : A → A)^[n]) a ∈ I := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hD ih

private theorem iterate_derivation_mem_ideal_of_le (D : Derivation k A A) (I : Ideal A)
    (hD : ∀ {a}, a ∈ I → D a ∈ I) {a : A} {m n : ℕ} (hm : m ≤ n)
    (ha : ((D : A → A)^[m]) a ∈ I) : ((D : A → A)^[n]) a ∈ I := by
  rw [← Nat.sub_add_cancel hm, Function.iterate_add_apply]
  exact iterate_derivation_mem_ideal D I hD ha (n - m)

theorem derivation_nilpotent_mod_add (D : Derivation k A A) (I : Ideal A)
    (hD : ∀ {a}, a ∈ I → D a ∈ I) {a b : A}
    (ha : DerivationNilpotentMod D I a) (hb : DerivationNilpotentMod D I b) :
    DerivationNilpotentMod D I (a + b) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  refine ⟨max m n, ?_⟩
  rw [iterate_derivation_add]
  exact I.add_mem (iterate_derivation_mem_ideal_of_le D I hD (le_max_left _ _) hm)
    (iterate_derivation_mem_ideal_of_le D I hD (le_max_right _ _) hn)

theorem derivation_nilpotent_mod_neg (D : Derivation k A A) (I : Ideal A) {a : A}
    (ha : DerivationNilpotentMod D I a) : DerivationNilpotentMod D I (-a) := by
  obtain ⟨n, hn⟩ := ha
  exact ⟨n, iterate_derivation_neg D n a ▸ I.neg_mem hn⟩

private theorem iterate_derivation_mul_mem (D : Derivation k A A) (I : Ideal A)
    (hD : ∀ {a}, a ∈ I → D a ∈ I) (s m n : ℕ) (hs : m + n = s)
    (a b : A) (ha : ((D : A → A)^[m]) a ∈ I) (hb : ((D : A → A)^[n]) b ∈ I) :
    ((D : A → A)^[s]) (a * b) ∈ I := by
  induction s using Nat.strong_induction_on generalizing m n a b with
  | h s ih =>
    cases m with
    | zero => exact iterate_derivation_mem_ideal D I hD (I.mul_mem_right b ha) s
    | succ m =>
      cases n with
      | zero => exact iterate_derivation_mem_ideal D I hD (I.mul_mem_left a hb) s
      | succ n =>
        have ha' : ((D : A → A)^[m]) (D a) ∈ I := by
          simpa only [Function.iterate_succ_apply] using ha
        have hb' : ((D : A → A)^[n]) (D b) ∈ I := by
          simpa only [Function.iterate_succ_apply] using hb
        have h₁ := ih (s - 1) (by omega) (m + 1) n (by omega) a (D b) ha hb'
        have h₂ := ih (s - 1) (by omega) (n + 1) m (by omega) b (D a) hb ha'
        rw [show s = (s - 1) + 1 by omega, Function.iterate_succ_apply, D.leibniz,
          smul_eq_mul, smul_eq_mul, iterate_derivation_add]
        exact I.add_mem h₁ h₂

theorem derivation_nilpotent_mod_mul (D : Derivation k A A) (I : Ideal A)
    (hD : ∀ {a}, a ∈ I → D a ∈ I) {a b : A}
    (ha : DerivationNilpotentMod D I a) (hb : DerivationNilpotentMod D I b) :
    DerivationNilpotentMod D I (a * b) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  exact ⟨m + n, iterate_derivation_mul_mem D I hD (m + n) m n rfl a b hm hn⟩

theorem derivation_nilpotent_mod_pow (D : Derivation k A A) (I : Ideal A)
    (hD : ∀ {a}, a ∈ I → D a ∈ I) {a : A}
    (ha : DerivationNilpotentMod D I a) (n : ℕ) : DerivationNilpotentMod D I (a ^ n) := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    simpa only [pow_zero, Function.iterate_one, Derivation.map_one_eq_zero] using I.zero_mem
  | succ n ih =>
    rw [pow_succ]
    exact derivation_nilpotent_mod_mul D I hD ih ha

theorem derivation_mul_horizontal_pow (D : Derivation k A A) {z : A}
    (hz : D z = 0) (n : ℕ) (a : A) : D (z ^ n * a) = z ^ n * D a := by
  rw [D.leibniz, D.leibniz_pow]
  simp only [hz, smul_zero, smul_eq_mul, mul_zero, add_zero]

theorem iterate_derivation_mul_horizontal_pow (D : Derivation k A A) {z : A}
    (hz : D z = 0) (n i : ℕ) (a : A) :
    ((D : A → A)^[i]) (z ^ n * a) = z ^ n * ((D : A → A)^[i]) a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivation_mul_horizontal_pow D hz]

theorem derivation_preserves_horizontal_power (D : Derivation k A A) {z : A}
    (hz : D z = 0) (n : ℕ) {a : A} (ha : a ∈ Ideal.span {z ^ n}) :
    D a ∈ Ideal.span {z ^ n} := by
  rw [Ideal.mem_span_singleton] at ha ⊢
  obtain ⟨b, rfl⟩ := ha
  rw [derivation_mul_horizontal_pow D hz]
  exact dvd_mul_right _ _

theorem derivation_nilpotent_mod_derivative (D : Derivation k A A) (I : Ideal A)
    (hD : ∀ {a}, a ∈ I → D a ∈ I) {a : A} (ha : DerivationNilpotentMod D I a) :
    DerivationNilpotentMod D I (D a) := by
  obtain ⟨n, hn⟩ := ha
  refine ⟨n, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  exact hD hn

theorem derivation_nilpotent_mod_of_derivative (D : Derivation k A A) (I : Ideal A) {a : A}
    (ha : DerivationNilpotentMod D I (D a)) : DerivationNilpotentMod D I a := by
  obtain ⟨n, hn⟩ := ha
  exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

theorem derivation_nilpotent_mod_power_of_le (D : Derivation k A A) (z : A)
    {m n : ℕ} (hmn : m ≤ n) {a : A}
    (ha : DerivationNilpotentMod D (Ideal.span {z ^ n}) a) :
    DerivationNilpotentMod D (Ideal.span {z ^ m}) a := by
  obtain ⟨r, hr⟩ := ha
  rw [Ideal.mem_span_singleton] at hr
  exact ⟨r, Ideal.mem_span_singleton.mpr ((pow_dvd_pow z hmn).trans hr)⟩

theorem derivation_nilpotent_mod_horizontal_scale (D : Derivation k A A) {z : A} (hz : D z = 0)
    (m n : ℕ) {a : A} (ha : DerivationNilpotentMod D (Ideal.span {z ^ n}) a) :
    DerivationNilpotentMod D (Ideal.span {z ^ (m + n)}) (z ^ m * a) := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hr
  refine ⟨r, Ideal.mem_span_singleton.mpr ⟨s, ?_⟩⟩
  rw [iterate_derivation_mul_horizontal_pow D hz, hs, pow_add, mul_assoc]

theorem derivation_nilpotent_mod_unscale_horizontal [IsDomain A] (D : Derivation k A A)
    {z : A} (hz₀ : z ≠ 0) (hz : D z = 0) (m n : ℕ) {a : A}
    (ha : DerivationNilpotentMod D (Ideal.span {z ^ (m + n)}) (z ^ m * a)) :
    DerivationNilpotentMod D (Ideal.span {z ^ n}) a := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hr
  refine ⟨r, Ideal.mem_span_singleton.mpr ⟨s, ?_⟩⟩
  apply mul_left_cancel₀ (pow_ne_zero m hz₀)
  simpa only [iterate_derivation_mul_horizontal_pow D hz, pow_add, mul_assoc] using hs

/-- Inversion of a unit whose first derivative is divisible by the
    horizontal parameter preserves eventual vanishing modulo each
    power of that parameter. -/
theorem derivation_nilpotent_mod_pow_unit_inv [IsDomain A] (D : Derivation k A A)
    {z : A} (hz₀ : z ≠ 0) (hz : D z = 0) (N : ℕ) (u : Aˣ)
    (hNil : DerivationNilpotentMod D (Ideal.span {z ^ N}) (u : A))
    (hDu : z ∣ D (u : A)) :
    DerivationNilpotentMod D (Ideal.span {z ^ N}) (↑u⁻¹ : A) := by
  obtain ⟨a, ha⟩ := hDu
  obtain ⟨i, hi⟩ := hNil
  have hUp (n : ℕ) (hn : n ≤ N) : ((D : A → A)^[i]) (u : A) ∈ Ideal.span {z ^ n} := by
    rw [Ideal.mem_span_singleton] at hi ⊢
    exact (pow_dvd_pow z hn).trans hi
  have hInv : D (↑u⁻¹ : A) = -(↑u⁻¹ : A) ^ 2 * D (u : A) := by
    simpa only [smul_eq_mul] using D.leibniz_of_mul_eq_one (Units.inv_mul u)
  have hIt (n : ℕ) (a : A) : ((D : A → A)^[n]) (z * a) = z * ((D : A → A)^[n]) a := by
    simpa only [pow_one] using iterate_derivation_mul_horizontal_pow D hz 1 n a
  suffices h : ∀ j ≤ N, DerivationNilpotentMod D (Ideal.span {z ^ j}) (↑u⁻¹ : A) from h N le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_⟩
    simp [Ideal.mem_span_singleton]
  | succ j ih =>
    intro hj
    let I := Ideal.span {z ^ j}
    have hI {a : A} (ha : a ∈ I) : D a ∈ I := derivation_preserves_horizontal_power D hz j ha
    have hAt : ((D : A → A)^[i]) (D (u : A)) ∈ Ideal.span {z ^ (j + 1)} := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact derivation_preserves_horizontal_power D hz _ (hUp _ hj)
    rw [ha, hIt, Ideal.mem_span_singleton, pow_succ'] at hAt
    obtain ⟨a', ha'⟩ := hAt
    have hA : DerivationNilpotentMod D I a := by
      refine ⟨i, Ideal.mem_span_singleton.mpr ⟨a', ?_⟩⟩
      apply mul_left_cancel₀ hz₀
      simpa only [mul_assoc] using ha'
    have hu := ih (by omega)
    have hSquare : DerivationNilpotentMod D I ((↑u⁻¹ : A) ^ 2) := by
      rw [pow_two]
      exact derivation_nilpotent_mod_mul D I hI hu hu
    obtain ⟨r, hr⟩ := derivation_nilpotent_mod_mul D I hI
      (derivation_nilpotent_mod_neg D I hSquare) hA
    refine ⟨r + 1, ?_⟩
    have hProd : D (↑u⁻¹ : A) = z * (-(↑u⁻¹ : A) ^ 2 * a) := by rw [hInv, ha]; ring
    rw [Function.iterate_succ_apply, hProd, hIt, Ideal.mem_span_singleton, pow_succ']
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hr
    exact ⟨b, by rw [hb, mul_assoc]⟩

/-- A unit with constant residue has eventually vanishing derivatives
    modulo a horizontal power if its square does. -/
theorem derivation_nilpotent_mod_pow_of_unit_sq {K : Type*} [Field K] [CharZero K]
    [Algebra K A] [IsDomain A] (D : Derivation K A A)
    {z : A} (hz₀ : z ≠ 0) (hz : D z = 0) (N : ℕ) (u : Aˣ)
    (hNil : DerivationNilpotentMod D (Ideal.span {z ^ N}) ((u : A) ^ 2))
    (hDu : z ∣ D (u : A)) :
    DerivationNilpotentMod D (Ideal.span {z ^ N}) (u : A) := by
  obtain ⟨a, ha⟩ := hDu
  let b := 2 * (u : A) * a
  have hSquare : D ((u : A) ^ 2) = 2 * (u : A) * D (u : A) := by
    rw [D.leibniz_pow]
    norm_num [smul_eq_mul, nsmul_eq_mul]
    ring
  have hDivided : D ((u : A) ^ 2) = z * b := by
    rw [hSquare, ha]
    dsimp only [b]
    ring
  let H := algebraMap K A ((2 : K)⁻¹)
  have hTwo : H * 2 = 1 := by
    have h : ((2 : K)⁻¹ * 2) = 1 := inv_mul_cancel₀ (by norm_num)
    simpa only [H, map_mul, map_ofNat, map_one] using congrArg (algebraMap K A) h
  have hDu' : D (u : A) = z * (H * (↑u⁻¹ : A) * b) := by
    calc
      D (u : A) = (H * 2) * ((u : A) * (↑u⁻¹ : A)) * D (u : A) := by
        rw [hTwo, Units.mul_inv, one_mul, one_mul]
      _ = H * (↑u⁻¹ : A) * D ((u : A) ^ 2) := by rw [hSquare]; ring
      _ = _ := by rw [hDivided]; ring
  suffices h : ∀ j ≤ N, DerivationNilpotentMod D (Ideal.span {z ^ j}) (u : A) from h N le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨0, by simp [Ideal.mem_span_singleton]⟩
  | succ j ih =>
    intro hj
    let I := Ideal.span {z ^ j}
    have hI {a : A} (ha : a ∈ I) : D a ∈ I := derivation_preserves_horizontal_power D hz j ha
    have hTarget : DerivationNilpotentMod D (Ideal.span {z ^ (j + 1)}) (D ((u : A) ^ 2)) :=
      derivation_nilpotent_mod_derivative D _ (derivation_preserves_horizontal_power D hz (j + 1))
        (derivation_nilpotent_mod_power_of_le D z hj hNil)
    have hb : DerivationNilpotentMod D I b :=
      derivation_nilpotent_mod_unscale_horizontal D hz₀ hz 1 j (by
        simpa only [Nat.add_comm 1 j, pow_one, ← hDivided] using hTarget)
    have hInv := derivation_nilpotent_mod_pow_unit_inv D hz₀ hz j u (ih (by omega)) ⟨a, ha⟩
    have hH : DerivationNilpotentMod D I H :=
      ⟨1, by simpa only [Function.iterate_one, H, D.map_algebraMap] using I.zero_mem⟩
    have hProd := derivation_nilpotent_mod_mul D I hI (derivation_nilpotent_mod_mul D I hI hH hInv) hb
    apply derivation_nilpotent_mod_of_derivative D
    simpa only [Nat.add_comm 1 j, pow_one, ← hDu'] using
      derivation_nilpotent_mod_horizontal_scale D hz 1 j hProd

end SaariVerification
