import SaariVerification.CurveDerivationCompatibility
import SaariVerification.UniformizerLaurentExpansion
import SaariVerification.LogLaurentDerivation

/-!
At a transverse place of a curve, the uniformizer expansion sends the
physical derivation to the Laurent Euler derivation with its time factor.
-/
namespace SaariVerification

open scoped LaurentSeries PowerSeries

universe u

/-- For a place with algebraic residue over algebraically closed ground
constants, the ground field gives a section of the residue map. -/
theorem residue_section_of_algebraically_closed {k A : Type*}
    [Field k] [IsAlgClosed k] [CommRing A] [IsLocalRing A] [Algebra k A]
    [Algebra.IsAlgebraic k (IsLocalRing.ResidueField A)] :
    ∃ s : IsLocalRing.ResidueField A →ₐ[k] A,
      ∀ c, IsLocalRing.residue A (s c) = c := by
  let K := IsLocalRing.ResidueField A
  let e : k ≃ₐ[k] K := AlgEquiv.ofBijective (Algebra.ofId k K)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let s := (Algebra.ofId k A).comp e.symm.toAlgHom
  refine ⟨s, fun c => ?_⟩
  change algebraMap k K (e.symm c) = c
  exact e.apply_symm_apply c

set_option maxHeartbeats 1700000 in
/-- At a transverse place the Laurent image of physical differentiation
is the Euler derivative multiplied by the image of the transverse unit
and the prescribed negative power of the uniformizer. -/
theorem exists_differential_uniformizer_expansion {k A F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra k F]
    [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    [Algebra.IsAlgebraic k (IsLocalRing.ResidueField A)]
    (D : Derivation k F F) (hDim : Algebra.trdeg k F ≤ 1)
    {z : A} (hz : Irreducible z) (m : ℕ) (u : Aˣ)
    (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F (u : A)) :
    let K := IsLocalRing.ResidueField A
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let E := laurentEulerWithCoefficients (0 : Derivation k K K)
    ∃ f : A →ₐ[k] K⟦X⟧, ∃ g : F →ₐ[k] K⸨X⸩,
      f z = PowerSeries.X ∧
      (∀ a, PowerSeries.constantCoeff K (f a) = IsLocalRing.residue A a) ∧
      (∀ a, g (algebraMap A F a) = (f a : K⸨X⸩)) ∧
      ∀ a, g (D a) = (t ^ (-((m + 1 : ℕ) : ℤ)) * (f (u : A) : K⸨X⸩)) * E (g a) := by
  intro K t E
  obtain ⟨s, hs⟩ := residue_section_of_algebraically_closed (k := k) (A := A)
  obtain ⟨f, g, hf, hRes, -, hg⟩ := exists_uniformizer_laurent_expansion (F := F) s hs hz
  let Z := algebraMap A F z
  have hDZ : D Z ≠ 0 := by
    intro he
    rw [show algebraMap A F z = Z from rfl, he, mul_zero] at hTransverse
    exact (u.map (algebraMap A F).toMonoidHom).ne_zero hTransverse.symm
  have hGZ : g Z = t := by
    rw [hg z, hf]
    exact PowerSeries.coe_X
  have hEt : E t = t := by
    apply HahnSeries.ext
    funext n
    change (laurentEulerWithCoefficients (0 : Derivation k K K) t).coeff n = t.coeff n
    rw [laurentEulerWithCoefficients_coeff]
    by_cases h : n = 1
    · subst n
      simp
    · simp only [t, HahnSeries.coeff_single_of_ne h, Derivation.zero_apply, mul_zero, add_zero]
  have hUt : t ^ m * g (D Z) = (f (u : A) : K⸨X⸩) := by
    have he := congrArg g hTransverse
    rw [map_mul, map_pow, hg (u : A)] at he
    change g Z ^ m * g (D Z) = _ at he
    rwa [hGZ] at he
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let c := t ^ (-((m + 1 : ℕ) : ℤ)) * (f (u : A) : K⸨X⸩)
  have hEAdd (x y : K⸨X⸩) : E (x + y) = E x + E y := E.map_add x y
  have hEMul (x y : K⸨X⸩) : E (x * y) = x * E y + y * E x := by
    rw [E.leibniz, smul_eq_mul, smul_eq_mul]
  have hEC (a : k) : E (algebraMap k K⸨X⸩ a) = 0 := E.map_algebraMap a
  have hEOne : E 1 = 0 := E.map_one_eq_zero
  let E' : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule := by
    letI : Module k K⸨X⸩ := Algebra.toModule
    exact
      { toFun := fun x => c * E x
        map_add' := fun x y => by rw [hEAdd, mul_add]
        map_smul' := fun a x => by
          change c * E (algebraMap k K⸨X⸩ a * x) = algebraMap k K⸨X⸩ a * (c * E x)
          rw [hEMul, hEC, mul_zero, add_zero, mul_left_comm]
        map_one_eq_zero' := by
          change c * E 1 = 0
          rw [hEOne, mul_zero]
        leibniz' := fun x y => by
          change c * E (x * y) = x * (c * E y) + y * (c * E x)
          simp only [hEMul, smul_eq_mul, mul_add]
          ring }
  have hDeriv : E' (g Z) = g (D Z) := by
    change c * E (g Z) = _
    rw [hGZ, hEt]
    dsimp only [c]
    rw [← hUt, zpow_neg, zpow_natCast, pow_succ]
    rw [mul_inv_rev, mul_assoc t⁻¹, ← mul_assoc (t ^ m)⁻¹,
      inv_mul_cancel₀ (pow_ne_zero m ht), one_mul,
      mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht, mul_one]
  have hZtrans : Transcendental k Z := transcendental_iff_injective.mpr
    (aeval_injective_of_nonconstant_derivative D Z hDZ)
  have hAll := curve_derivation_compatible_of_parameter g D E' Z hZtrans hDim hDeriv
  exact ⟨f, g, hf, hRes, hg, fun a => (hAll a).symm⟩

end SaariVerification
