import SaariVerification.PowerSeriesUnitRoot
import SaariVerification.TransverseLaurentPhysicalTime

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries

set_option synthInstance.maxHeartbeats 210000 in
set_option maxHeartbeats 7400000 in
/-- A finite transverse Laurent solution can be reexpanded in a
parameter whose physical-time factor is a constant times a monomial. -/
theorem exists_transverse_physical_time_parameter {K : Type*} [Field K] [CharZero K]
    (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let F := IsLocalRing.ResidueField A
    let t : L := HahnSeries.single 1 1
    let s : F⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : A) : L)) (0 : Derivation K K K)
    ∃ (z : A) (P : A →ₐ[K] F⟦X⟧) (g : L →ₐ[K] F⸨X⸩),
      Irreducible z ∧ P z = PowerSeries.X ∧
      (∀ a, PowerSeries.constantCoeff F (P a) = IsLocalRing.residue A a) ∧
      (∀ a, g (algebraMap A L a) = (P a : F⸨X⸩)) ∧
      ∀ x, g (D x) = (s ^ (-(N : ℤ)) * algebraMap K F⸨X⸩ (PowerSeries.constantCoeff K (c : A))) *
        laurentEulerWithCoefficients (0 : Derivation K F F) (g x) := by
  intro A L F t s D
  letI : Module K L := Algebra.toModule
  letI : @IsScalarTower K A L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := A) (A := L) (fun _ => rfl)
  let f := algebraMap A L
  let ρ := PowerSeries.constantCoeff K
  obtain ⟨v, hv, hTime⟩ := exists_transverse_laurent_physical_time (k := K) N hN c
  let μ := ρ (v : A)
  let a := c.map ρ.toMonoidHom
  have hμ : μ ≠ 0 := (v.map ρ.toMonoidHom).ne_zero
  have hScale : (N : K) * μ = (a : K)⁻¹ := by
    change (N : K) * ρ (v : A) = (ρ (c : A))⁻¹
    rw [hv, mul_comm (N : K), div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  let b := (PowerSeries.C K μ⁻¹) * (v : A)
  have hb : ρ b = 1 := by
    rw [show b = PowerSeries.C K μ⁻¹ * (v : A) from rfl, map_mul, PowerSeries.constantCoeff_C]
    exact inv_mul_cancel₀ hμ
  obtain ⟨u, hu⟩ := powerSeries_exists_unit_root_of_constantCoeff_one N hN b hb
  let z := (PowerSeries.X : A) * (u : A)
  have hz : Irreducible z := (irreducible_mul_units u).mpr PowerSeries.X_irreducible
  let m := N - 1
  have hm : m + 1 = N := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN.ne')
  have hLift (b₀ : K) : f (PowerSeries.C K b₀) = algebraMap K L b₀ := rfl
  have hT : PowerSeries.C K μ * z ^ N = (PowerSeries.X : A) ^ N * (v : A) := by
    change PowerSeries.C K μ * ((PowerSeries.X : A) * (u : A)) ^ N = _
    rw [mul_pow, hu]
    calc
      _ = PowerSeries.X ^ N * ((PowerSeries.C K μ * PowerSeries.C K μ⁻¹) * (v : A)) := by dsimp only [b]; ring
      _ = _ := by rw [← map_mul, mul_inv_cancel₀ hμ, map_one, one_mul]
  have hIdentity : algebraMap K L ((N : K) * μ) * (f z ^ m * D (f z)) = 1 := by
    have hMap : f (PowerSeries.C K μ * z ^ N) = algebraMap K L μ * f z ^ N := by
      rw [map_mul f (PowerSeries.C K μ) (z ^ N), map_pow f z N, hLift μ]
    calc
      _ = D (f (PowerSeries.C K μ * z ^ N)) := by
        rw [hMap, D.leibniz, D.map_algebraMap, smul_zero, add_zero,
          D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul (algebraMap K L), map_natCast]
        change (N : L) * algebraMap K L μ * (f z ^ m * D (f z)) = _
        dsimp only [m]
        simp only [smul_eq_mul]
        ring
      _ = _ := by
        rw [hT]
        exact hTime
  let U := a.map (algebraMap K A).toMonoidHom
  have hU : f (U : A) = algebraMap K L (a : K) := hLift _
  have hTrans : f z ^ (m : ℤ) * D (f z) = f (U : A) := by
    rw [zpow_natCast, hU]
    apply mul_left_cancel₀ ((map_ne_zero (algebraMap K L)).mpr (inv_ne_zero a.ne_zero))
    rw [← hScale, hIdentity, hScale, map_inv₀,
      inv_mul_cancel₀ ((map_ne_zero (algebraMap K L)).mpr a.ne_zero)]
  have hfZ : f z = t * f (u : A) := by
    change f ((PowerSeries.X : A) * (u : A)) = _
    rw [map_mul, show f (PowerSeries.X : A) = t from PowerSeries.coe_X]
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hPower : t ^ m * t ^ (-(N : ℤ)) * t = 1 := by
    calc
      _ = t ^ ((m : ℤ) + -(N : ℤ) + 1) := by rw [zpow_add₀ ht, zpow_add₀ ht, zpow_natCast, zpow_one]
      _ = _ := by rw [show (m : ℤ) + -(N : ℤ) + 1 = 0 by omega, zpow_zero]
  have hReg (q : A) : f z ^ (m : ℤ) * D (f q) ∈ f.range := by
    refine ⟨((u : A) ^ m * (c : A)) * PowerSeries.derivative K q, ?_⟩
    change f _ = f z ^ (m : ℤ) * ((t ^ (-(N : ℤ)) * f (c : A)) *
      laurentEulerWithCoefficients (0 : Derivation K K K) (f q))
    have hEuler : laurentEulerWithCoefficients (0 : Derivation K K K) (f q) =
        t * f (PowerSeries.derivative K q) := laurentEuler_of_powerSeries q
    rw [hEuler, zpow_natCast, hfZ, mul_pow, map_mul f, map_mul f, map_pow f]
    calc
      _ = (t ^ m * t ^ (-(N : ℤ)) * t) * (f (u : A) ^ m * f (c : A) * f (PowerSeries.derivative K q)) := by
        rw [hPower, one_mul]
      _ = _ := by ring
  obtain ⟨P, g, hzP, hConst, hg, hD⟩ := exists_transverse_taylor_laurent_chart D hz (m : ℤ) hReg U hTrans
  have hPUnit : (P (U : A) : F⸨X⸩) = algebraMap K F⸨X⸩ (ρ (c : A)) := by
    change (P (algebraMap K A (a : K)) : F⸨X⸩) = _
    rw [P.commutes]
    rfl
  have hmN : (m : ℤ) + 1 = (N : ℤ) := by omega
  exact ⟨z, P, g, hz, hzP, hConst, hg, fun x => by simpa only [hmN, hPUnit] using hD x⟩

end

end SaariVerification
