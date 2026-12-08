import SaariVerification.DVRUniformizerOrder
import SaariVerification.LocalDifferentialOrder

namespace SaariVerification

variable {k A F : Type*} [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field F] [Algebra k F] [Algebra A F] [IsFractionRing A F]

omit [IsDomain A] [IsDiscreteValuationRing A] in
private theorem tangent_derivation_of_factored {z : A} (hz : Irreducible z)
    (D : Derivation k F F) (n : ℤ) (u : A) :
    let f := algebraMap A F
    (∀ a : A, D (f a) ∈ f.range) → D (f z) / f z ∈ f.range →
      ∃ a : A, D (f z ^ n * f u) = f z ^ n * f a := by
  intro f hD hLog
  let Z := f z
  have hz₀ : Z ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective A F)).mpr hz.ne_zero
  have hInt : (n : F) ∈ f.range := ⟨n, map_intCast f n⟩
  have hR : (n : F) * (D Z / Z) * f u + D (f u) ∈ f.range :=
    f.range.add_mem (f.range.mul_mem (f.range.mul_mem hInt hLog) ⟨u, rfl⟩) (hD u)
  obtain ⟨a, ha⟩ := hR
  refine ⟨a, ?_⟩
  change D (Z ^ n * f u) = Z ^ n * f a
  rw [ha, D.leibniz, D.leibniz_zpow]
  simp only [smul_eq_mul, zsmul_eq_mul, div_eq_mul_inv]
  rw [zpow_sub₀ hz₀, zpow_one, div_eq_mul_inv]
  ring

/-- If a tangent angular coefficient has a pole, its square fixes the
acceleration order on every regular circular coordinate that is a unit. -/
theorem tangent_circular_acceleration_singular_order {z : A} (hz : Irreducible z)
    (D : Derivation k F F) (ω γ : F) (b : ℤ) (hb : b < 0) (x : Aˣ) :
    let f := algebraMap A F
    let T (v : F) := D v + ω * v
    (∀ a : A, D (f a) ∈ f.range) → D (f z) / f z ∈ f.range → γ ∈ f.range →
      HasUniformizerOrder f z ω b →
      HasUniformizerOrder f z (T (T (f (x : A))) - γ * T (f (x : A))) (2 * b) := by
  intro f T hD hLog hγ hω
  let R := f.range
  let Z := f z
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hz₀ : Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z
  obtain ⟨u, hu⟩ := hω
  have hω' : HasUniformizerOrder f z ω b := ⟨u, hu⟩
  obtain ⟨a, ha⟩ := tangent_derivation_of_factored hz D b (u : A) hD hLog
  have hDa : D ω = Z ^ b * f a := hu.symm ▸ ha
  let X := f (x : A)
  let v := D X
  have hv : v ∈ R := hD _
  have hDv : D v ∈ R := by
    obtain ⟨c, hc⟩ := hv
    rw [← hc]
    exact hD c
  have hDX : X ∈ R := ⟨x, rfl⟩
  have hZ (n : ℤ) : HasUniformizerOrder f z (Z ^ n) n := ⟨1, by simp [Z]⟩
  have hbNeg : Z ^ (-b) ∈ R := ((hZ (-b)).regular_iff hf hz₀ hzM).2 (by omega)
  have hTwo : (2 : F) ∈ R := ⟨2, map_ofNat f 2⟩
  let c := Z ^ (-b) * (D v - γ * v) + f a * X + (2 * f (u : A) * v - γ * f (u : A) * X)
  have hC : c ∈ R := by
    exact R.add_mem
      (R.add_mem (R.mul_mem hbNeg (R.sub_mem hDv (R.mul_mem hγ hv))) (R.mul_mem ⟨a, rfl⟩ hDX))
      (R.sub_mem (R.mul_mem (R.mul_mem hTwo ⟨u, rfl⟩) hv)
        (R.mul_mem (R.mul_mem hγ ⟨u, rfl⟩) hDX))
  have hExpansion : T (T X) - γ * T X = ω ^ 2 * X + c * Z ^ b := by
    have hPow : Z ^ (-b) * Z ^ b = 1 := by rw [← zpow_add₀ hz₀, neg_add_cancel, zpow_zero]
    change D (D X + ω * X) + ω * (D X + ω * X) - γ * (D X + ω * X) = _
    rw [map_add D, D.leibniz, smul_eq_mul, smul_eq_mul, hDa]
    change D v + (ω * v + X * (Z ^ b * f a)) + ω * (v + ω * X) - γ * (v + ω * X) = _
    dsimp only [c]
    rw [hu]
    linear_combination (-(D v - γ * v)) * hPow
  rw [show T (T (f (x : A))) - γ * T (f (x : A)) = _ from hExpansion]
  have hLead := (hω'.pow hz₀ 2).mul hz₀ (HasUniformizerOrder.of_unit (f := f) (z := z) x)
  simp only [Nat.cast_ofNat, add_zero] at hLead
  exact hLead.add_regular_mul_of_lt hz₀ hzM (hZ b) (by omega) hC

/-- Different strong and weak force orders rule out a pole in the scaled
angular coefficient at a tangent place. -/
theorem tangent_circular_rate_regular_of_force_orders {z : A} (hz : Irreducible z)
    (D : Derivation k F F) (ω γ : F) (x y : Aˣ) (p q : ℤ) (hpq : p < q) :
    let f := algebraMap A F
    let T (v : F) := D v + ω * v
    let acc (v : F) := T (T v) - γ * T v
    (∀ a : A, D (f a) ∈ f.range) → D (f z) / f z ∈ f.range → γ ∈ f.range →
      HasUniformizerOrder f z (acc (f (x : A))) p →
      (f z ^ (-q) * acc (f (y : A))) ∈ f.range → ω ∈ f.range := by
  intro f T acc hD hLog hγ hX hY
  by_contra hω
  have hNe : ω ≠ 0 := fun he => hω (he ▸ f.range.zero_mem)
  obtain ⟨b, u, hu⟩ := discrete_valuation_fraction_unit_power hz hNe
  have hOrd : HasUniformizerOrder f z ω b := ⟨u, hu⟩
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z
  have hb : b < 0 := lt_of_not_ge (fun h => hω ((hOrd.regular_iff hf hz₀ hzM).mpr h))
  have hx := tangent_circular_acceleration_singular_order hz D ω γ b hb x hD hLog hγ hOrd
  have hy := tangent_circular_acceleration_singular_order hz D ω γ b hb y hD hLog hγ hOrd
  have hP := HasUniformizerOrder.order_unique hf hz₀ hzM hX hx
  have hQ := ((hy.scale hz₀ (-q)).regular_iff hf hz₀ hzM).mp hY
  omega

omit [IsDomain A] [IsDiscreteValuationRing A] in
/-- With regular angular and time correction terms, tangent covariant
acceleration preserves divisibility by each uniformizer power. -/
theorem tangent_circular_acceleration_preserves_order {z : A} (hz : Irreducible z)
    (D : Derivation k F F) (ω γ : F) (n : ℤ) (x : A) :
    let f := algebraMap A F
    let T (v : F) := D v + ω * v
    (∀ a : A, D (f a) ∈ f.range) → D (f z) / f z ∈ f.range →
    ω ∈ f.range → γ ∈ f.range →
    f z ^ (-n) * (T (T (f z ^ n * f x)) - γ * T (f z ^ n * f x)) ∈ f.range := by
  intro f T hD hLog hω hγ
  let Z := f z
  have hz₀ : Z ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective A F)).mpr hz.ne_zero
  obtain ⟨b, hb⟩ := hω
  obtain ⟨c, hc⟩ := hγ
  have hStep (a : A) : ∃ u : A, T (Z ^ n * f a) = Z ^ n * f u := by
    obtain ⟨u, hu⟩ := tangent_derivation_of_factored hz D n a hD hLog
    refine ⟨u + b * a, ?_⟩
    change D (Z ^ n * f a) + ω * (Z ^ n * f a) = _
    rw [hu, ← hb, map_add, map_mul]
    ring
  obtain ⟨u, hu⟩ := hStep x
  obtain ⟨v, hv⟩ := hStep u
  refine ⟨v - c * u, ?_⟩
  rw [hu, hv, ← hc, map_sub, map_mul]
  change f v - f c * f u = Z ^ (-n) * (Z ^ n * f v - f c * (Z ^ n * f u))
  have hPow : Z ^ (-n) * Z ^ n = 1 := by rw [← zpow_add₀ hz₀, neg_add_cancel, zpow_zero]
  linear_combination -(f v - f c * f u) * hPow

/-- Once the strong and weak forces make the angular term regular, a
strong force on a higher-order component bounds its order from below. -/
theorem tangent_circular_force_order_ge {z : A} (hz : Irreducible z)
    (D : Derivation k F F) (ω γ : F) (x y : Aˣ) (a : A) (p q n : ℤ) (hpq : p < q) :
    let f := algebraMap A F
    let T (v : F) := D v + ω * v
    let acc (v : F) := T (T v) - γ * T v
    (∀ a : A, D (f a) ∈ f.range) → D (f z) / f z ∈ f.range → γ ∈ f.range →
    HasUniformizerOrder f z (acc (f (x : A))) p →
    f z ^ (-q) * acc (f (y : A)) ∈ f.range →
    HasUniformizerOrder f z (acc (f z ^ n * f a)) p → ω ∈ f.range ∧ n ≤ p := by
  intro f T acc hD hLog hγ hStrong hWeak hSmall
  have hω := tangent_circular_rate_regular_of_force_orders hz D ω γ x y p q hpq
    hD hLog hγ hStrong hWeak
  have hReg := tangent_circular_acceleration_preserves_order hz D ω γ n a hD hLog hω hγ
  have hf := IsFractionRing.injective A F
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z
  have h := ((hSmall.scale hz₀ (-n)).regular_iff hf hz₀ hzM).mp hReg
  exact ⟨hω, by omega⟩

end SaariVerification
