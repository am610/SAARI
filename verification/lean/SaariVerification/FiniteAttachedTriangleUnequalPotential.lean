import SaariVerification.FiniteAttachedTriangleMaximal

namespace SaariVerification

set_option maxHeartbeats 5500000 in
/-- For two maximal signed lengths and two weaker ones, regularity
of the potential fixes the first possible coefficient of the
difference between the maximal divided squares. -/
theorem attached_triangle_unequal_potential_difference {A F : Type*}
    [CommRing A] [IsLocalRing A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz : f z ≠ 0)
    (hzR : IsLocalRing.residue A z = 0)
    (s t : ℕ) (ht : 0 < t) (hst : t < s) (U : A) (u v a b : Aˣ)
    (hPotential : (f (z ^ s * (u : A)))⁻¹ + (f (z ^ s * (v : A)))⁻¹ +
      (f (z ^ t * (a : A)))⁻¹ + (f (z ^ t * (b : A)))⁻¹ = f U) :
    let ρ := IsLocalRing.residue A
    let β := ρ (u : A)
    let γ := ρ (a : A)
    let η := ρ (b : A)
    ρ (v : A) = -β ∧
    ∃ c : A, (u : A) ^ 2 - (v : A) ^ 2 = z ^ (s - t) * c ∧
      ρ c = 2 * (β ^ 3 / γ + β ^ 3 / η) := by
  intro ρ β γ η
  let Z := f z
  let l := s - t
  have hPow : Z ^ s = Z ^ l * Z ^ t := by rw [← pow_add, Nat.sub_add_cancel hst.le]
  have huF (x : Aˣ) : f (x : A) ≠ 0 := (x.map f.toMonoidHom).ne_zero
  have hClear (n : ℕ) (x : Aˣ) : Z ^ n * (f (z ^ n * (x : A)))⁻¹ = (f (x : A))⁻¹ := by
    rw [map_mul, map_pow, ← show Z = f z from rfl, mul_inv_rev,
      mul_comm ((f (x : A))⁻¹) ((Z ^ n)⁻¹), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hz), one_mul]
  have hWeak (x : Aˣ) :
      Z ^ s * (f (z ^ t * (x : A)))⁻¹ = Z ^ l * (f (x : A))⁻¹ := by
    rw [hPow, mul_assoc, hClear]
  let c₀ : A := z ^ t * U - (↑a⁻¹ : A) - (↑b⁻¹ : A)
  have hMax : (f (u : A))⁻¹ + (f (v : A))⁻¹ = Z ^ l * f c₀ := by
    have he := congrArg (fun x => Z ^ s * x) hPotential
    change Z ^ s * _ = Z ^ s * f U at he
    simp only [mul_add, hClear s, hWeak] at he
    rw [hPow] at he
    simp only [c₀, map_sub, map_mul, map_pow, map_units_inv, ← show Z = f z from rfl]
    linear_combination he
  have hLocal : (↑u⁻¹ : A) + (↑v⁻¹ : A) = z ^ l * c₀ := by
    apply hf
    simpa only [map_add, map_mul, map_pow, map_units_inv] using hMax
  have hZero (n : ℕ) (hn : n ≠ 0) (x : A) : ρ (z ^ n * x) = 0 := by
    rw [map_mul, map_pow, hzR, zero_pow hn, zero_mul]
  have hOpp : ρ (v : A) = -β := by
    have he := congrArg ρ hLocal
    rw [map_add, map_units_inv, map_units_inv, hZero l (Nat.sub_ne_zero_of_lt hst)] at he
    apply inv_injective
    rw [inv_neg]
    exact eq_neg_of_add_eq_zero_right he
  let c : A := (u : A) * (v : A) * ((u : A) - (v : A)) * c₀
  have hSquare : (u : A) ^ 2 - (v : A) ^ 2 = z ^ l * c := by
    apply hf
    have hRewrite : Z ^ l * f c = f (u : A) * f (v : A) *
        (f (u : A) - f (v : A)) * (Z ^ l * f c₀) := by
      simp only [c, map_mul, map_sub]
      ring
    rw [map_mul, map_pow, ← show Z = f z from rfl, hRewrite, ← hMax, map_sub, map_pow, map_pow]
    field_simp [huF u, huF v]
    ring
  have hResidue₀ : ρ c₀ = -γ⁻¹ - η⁻¹ := by
    dsimp only [c₀]
    rw [map_sub, map_sub, hZero t ht.ne', map_units_inv, map_units_inv, zero_sub]
  refine ⟨hOpp, c, hSquare, ?_⟩
  simp only [c, map_mul, map_sub, hOpp, hResidue₀,
    ← show β = ρ (u : A) from rfl, div_eq_mul_inv]
  ring

end SaariVerification
