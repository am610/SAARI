import SaariVerification.FiniteLaurentNewtonianSystem
import SaariVerification.MonomialTimeLaurentDilation

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4200 in
set_option maxHeartbeats 12000000 in
/-- A finite Newtonian system supported at multiples of `n` descends
to the corresponding compressed time order and keeps its leading residues. -/
theorem exists_compressed_time {k K : Type*}
    [Field k] [Field K] [Algebra k K] (n : ℕ) (hn : 0 < n) (m : ℕ) (a : K) (I J U : k) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let E := scaledLaurentEuler (t ^ (-((n : ℤ) * (m : ℤ))) * HahnSeries.C a) (0 : Derivation k K K)
    let D := scaledLaurentEuler (t ^ (-(m : ℤ)) * HahnSeries.C (a * (n : K))) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K E I J U,
      (∀ i, S.x i ∈ supportedPowerSeries K n) → (∀ i, S.y i ∈ supportedPowerSeries K n) →
      (∀ i j, S.length i j ∈ supportedPowerSeries K n) →
      ∃ T : FiniteLaurentNewtonianSystem k K D I J U,
        (∀ i j, coeff K j (T.x i) = coeff K (n * j) (S.x i) ∧
          coeff K j (T.y i) = coeff K (n * j) (S.y i)) ∧
        (∀ i j l, coeff K l (T.length i j) = coeff K (n * l) (S.length i j)) := by
  intro L t E D S hx hy hr
  let A := K⟦X⟧
  let f : A →+* L := HahnSeries.ofPowerSeries ℤ K
  let φ : L →+* L := laurentDilation n hn
  let g : supportedPowerSeries K n →+* A := powerSeriesCompress n hn
  let x (i : Fin 4) := g ⟨S.x i, hx i⟩
  let y (i : Fin 4) := g ⟨S.y i, hy i⟩
  let R (i j : Fin 4) := g ⟨S.length i j, hr i j⟩
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  have hφ : Function.Injective φ := laurentDilation_injective n hn
  have he (p : supportedPowerSeries K n) : φ (f (g p)) = f p.1 := laurentDilation_of_powerSeriesCompress n hn p
  have hx' (i : Fin 4) : φ (f (x i)) = f (S.x i) := he ⟨S.x i, hx i⟩
  have hy' (i : Fin 4) : φ (f (y i)) = f (S.y i) := he ⟨S.y i, hy i⟩
  have hR' (i j : Fin 4) : φ (f (R i j)) = f (S.length i j) := he ⟨S.length i j, hr i j⟩
  have hD (v : L) : φ (D v) = E (φ v) := laurentDilation_monomial_time_derivation (k := k) n hn (m : ℤ) a v
  have hc (c : k) : φ (algebraMap k L c) = algebraMap k L c := by
    change φ (f (algebraMap k A c)) = f (algebraMap k A c)
    have hc' : f (algebraMap k A c) = HahnSeries.C (algebraMap k K c) := by
      rw [PowerSeries.algebraMap_apply]
      exact HahnSeries.ofPowerSeries_C (Γ := ℤ) _
    rw [hc']
    change laurentDilation n hn (HahnSeries.single 0 (algebraMap k K c)) =
      HahnSeries.single 0 (algebraMap k K c)
    rw [laurentDilation_single, mul_zero]
  have hCentered (p q : Fin 4 → A) (h : ∀ i, φ (f (p i)) = f (q i))
      (hq : (∑ i, q i) = 0) : (∑ i, p i) = 0 := by
    apply hf
    apply hφ
    rw [map_sum f, map_sum φ, map_zero, map_zero]
    simp_rw [h]
    rw [← map_sum f, hq, map_zero]
  have hForce (p q : Fin 4 → A) (h : ∀ i, φ (f (p i)) = f (q i))
      (hq : ∀ i, E (E (f (q i))) = ∑ j, (f (q j) - f (q i)) * (f (S.length i j))⁻¹ ^ 3) (i : Fin 4) :
      D (D (f (p i))) = ∑ j, (f (p j) - f (p i)) * (f (R i j))⁻¹ ^ 3 := by
    apply hφ
    simp only [hD, h, map_sum φ, map_mul φ, map_sub φ, map_pow φ, map_inv₀ φ, hR']
    exact hq i
  have hSym (i j : Fin 4) : R i j = R j i := by
    apply hf
    apply hφ
    rw [hR', hR', S.length_symm]
  have hNZ (i j : Fin 4) (hij : i ≠ j) : R i j ≠ 0 := by
    intro h0
    have h := hR' i j
    rw [h0, map_zero, map_zero] at h
    exact S.length_ne_zero i j hij (hf (h.symm.trans (map_zero f).symm))
  have hSq (i j : Fin 4) : (x i - x j) * (y i - y j) = R i j ^ 2 := by
    apply hf
    apply hφ
    simp only [map_mul, map_sub, map_pow, hx', hy', hR']
    rw [← map_sub f, ← map_sub f, ← map_mul f, ← map_pow f, S.length_sq]
  have hI : (∑ i, f (x i) * f (y i)) = algebraMap k L I := by
    apply hφ
    simp only [map_sum φ, map_mul φ, hx', hy', hc]
    exact S.moment
  have hJ : (∑ i, (f (x i) * D (f (y i)) - D (f (x i)) * f (y i))) = algebraMap k L J := by
    apply hφ
    simp only [map_sum φ, map_mul φ, map_sub φ, hD, hx', hy', hc]
    exact S.angular
  have hK : (∑ i, D (f (x i)) * D (f (y i))) = algebraMap k L U := by
    apply hφ
    simp only [map_sum φ, map_mul φ, hD, hx', hy', hc]
    exact S.kinetic
  have hU : (∑ e : Fin 6, (f (R (fourPairs e).1 (fourPairs e).2))⁻¹) = algebraMap k L U := by
    apply hφ
    simp only [map_sum φ, map_inv₀ φ, hR', hc]
    exact S.potential
  let T : FiniteLaurentNewtonianSystem k K D I J U :=
    ⟨x, y, R, hSym, hNZ, hSq, hForce x S.x hx' S.acceleration_x, hForce y S.y hy' S.acceleration_y,
      hCentered x S.x hx' S.centered_x, hCentered y S.y hy' S.centered_y, hI, hJ, hK, hU⟩
  exact ⟨T, fun i j => ⟨coeff_powerSeriesCompress n hn j ⟨S.x i, hx i⟩,
       coeff_powerSeriesCompress n hn j ⟨S.y i, hy i⟩⟩,
       fun i j l => coeff_powerSeriesCompress n hn l ⟨S.length i j, hr i j⟩⟩

/-- A finite Newtonian system supported at multiples of `n` has a
compressed system with time order two and the same leading residues. -/
theorem exists_compressed {k K : Type*}
    [Field k] [Field K] [Algebra k K] (n : ℕ) (hn : 0 < n) (a : K) (I J U : k) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let E := scaledLaurentEuler (t ^ (-((n : ℤ) * 2)) * HahnSeries.C a) (0 : Derivation k K K)
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (a * (n : K))) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K E I J U,
      (∀ i, S.x i ∈ supportedPowerSeries K n) → (∀ i, S.y i ∈ supportedPowerSeries K n) →
      (∀ i j, S.length i j ∈ supportedPowerSeries K n) →
      ∃ T : FiniteLaurentNewtonianSystem k K D I J U,
        (∀ i j, coeff K j (T.x i) = coeff K (n * j) (S.x i) ∧
          coeff K j (T.y i) = coeff K (n * j) (S.y i)) ∧
        (∀ i j l, coeff K l (T.length i j) = coeff K (n * l) (S.length i j)) :=
  exists_compressed_time n hn 2 a I J U

end

end SaariVerification.FiniteLaurentNewtonianSystem
