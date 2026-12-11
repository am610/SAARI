import SaariVerification.DistanceField
import SaariVerification.NewtonianPolynomialFlow
import SaariVerification.PotentialChart
import SaariVerification.IntegralDimension
import SaariVerification.TranscendenceDrop
import SaariVerification.Relabel
import SaariVerification.Collinear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
The rank-two Gram chart bounds the transcendence degree of the
signed-distance function field and the Krull dimension of the
squared-distance closure.
-/
namespace SaariVerification

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 150000

private theorem scale_diagonal_coefficient {K : Type*} [Field K] (n d : K) (h : d ≠ 0) :
    inertiaDiagonalCoefficient (n / d) * d ^ 2 = 3 * n ^ 2 - 2 * n * d + 3 * d ^ 2 := by
  unfold inertiaDiagonalCoefficient
  field_simp [h]
  ring

theorem chart_coefficient_nonzero {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) (g : R →+* ℂ) (n d : R)
    (n₀ d₀ : ℝ) (hn : g n = n₀) (hd : g d = d₀) (hd₀ : d₀ ≠ 0) :
    f d ≠ 0 ∧ inertiaDiagonalCoefficient (f n / f d) ≠ 0 := by
  have hD : d ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact hd₀ (Complex.ofReal_eq_zero.mp hd.symm)
  have hfD : f d ≠ 0 := (map_ne_zero_iff f hf).mpr hD
  refine ⟨hfD, fun hzero => ?_⟩
  have he : f (3 * n ^ 2 - 2 * n * d + 3 * d ^ 2) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [← scale_diagonal_coefficient _ _ hfD, hzero, zero_mul]
  have hp : 3 * n ^ 2 - 2 * n * d + 3 * d ^ 2 = 0 := (map_eq_zero_iff f hf).mp he
  have hg := congrArg g hp
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat, hn, hd] at hg
  have hr : (3 : ℝ) * n₀ ^ 2 - 2 * n₀ * d₀ + 3 * d₀ ^ 2 = 0 := by exact_mod_cast hg
  rw [← scale_diagonal_coefficient _ _ hd₀] at hr
  exact (mul_pos (inertiaDiagonalCoefficient_positive _) (sq_pos_of_ne_zero hd₀)).ne' hr

namespace NewtonianTrajectory

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)

/-- Principal real Gram minor for the edges 14 and 24. -/
def physicalGramMinor (t : ℝ) : ℝ :=
  let d (i : Fin 6) := (q.fourDistance t i) ^ 2
  d 2 * d 4 - ((d 2 + d 4 - d 0) / 2) ^ 2

theorem physicalGramMinor_ne_zero (t : ℝ)
    (h : (q.x t 0 - q.x t 3) * (q.y t 1 - q.y t 3) -
      (q.y t 0 - q.y t 3) * (q.x t 1 - q.x t 3) ≠ 0) :
    q.physicalGramMinor t ≠ 0 := by
  have he : q.physicalGramMinor t =
      ((q.x t 0 - q.x t 3) * (q.y t 1 - q.y t 3) -
        (q.y t 0 - q.y t 3) * (q.x t 1 - q.x t 3)) ^ 2 := by
    simp [physicalGramMinor, fourDistance, fourPairs, newtonDistance_sq, squaredDistance]
    ring
  rw [he]
  exact pow_ne_zero _ h

variable [q.signedDistanceIdeal.IsPrime]

set_option maxHeartbeats 1500000 in
/-- The signed-distance function field has transcendence degree at most
    three if a physical constant-inertia orbit enters the rank-two chart
    with reference edges 14 and 24. -/
theorem signedDistanceField_trdeg_le_three (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hchart : q.physicalGramMinor t₀ ≠ 0) :
    Algebra.trdeg ℂ q.SignedDistanceField ≤ 3 := by
  letI : CharZero q.SignedDistanceField :=
    charZero_of_injective_algebraMap (algebraMap ℂ q.SignedDistanceField).injective
  let φ := algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
  let ev := q.evalSignedCoordinateRing t₀ ht₀
  let d (i : Fin 6) := (q.signedLength i) ^ 2
  let dR (i : Fin 6) := (q.signedEdge i) ^ 2
  let d₀ (i : Fin 6) := (q.fourDistance t₀ i) ^ 2
  let half := algebraMap ℂ q.SignedDistanceCoordinateRing (1 / 2 : ℂ)
  let A' := dR 2
  let B' := dR 4
  let C' := half * (dR 2 + dR 4 - dR 0)
  let D' := half * (dR 2 + dR 5 - dR 1)
  let E' := half * (dR 4 + dR 5 - dR 3)
  let n := B' * D' - C' * E'
  let Δ := A' * B' - C' ^ 2
  let A := d 2
  let B := d 4
  let C := (d 2 + d 4 - d 0) / 2
  let D := (d 2 + d 5 - d 1) / 2
  let E := (d 4 + d 5 - d 3) / 2
  let F := d 5
  have hmapd (i : Fin 6) : φ (dR i) = d i := map_pow φ _ _
  have hmape (i : Fin 6) : ev (dR i) = (d₀ i : ℂ) := by
    simp only [ev, dR, d₀, map_pow, eval_signedEdge, Complex.ofReal_pow]
  have hφhalf : φ half = 1 / 2 := by
    dsimp only [φ, half]
    rw [← IsScalarTower.algebraMap_apply ℂ q.SignedDistanceCoordinateRing q.SignedDistanceField,
      map_div₀, map_one, map_ofNat]
  have hevhalf : ev half = 1 / 2 := ev.commutes _
  have hφcross (a b c : Fin 6) :
      φ (half * (dR a + dR b - dR c)) = (d a + d b - d c) / 2 := by
    rw [map_mul φ, map_sub φ, map_add φ, hmapd, hmapd, hmapd, hφhalf]
    ring
  have hφΔ : φ Δ = A * B - C ^ 2 := by
    simp only [Δ, A', B', C', map_sub, map_mul, map_pow, hmapd, hφcross]
    rfl
  have hφn : φ n = B * D - C * E := by
    simp only [n, B', C', D', E', map_sub, map_mul, hmapd, hφcross]
    rfl
  let C₀ := (d₀ 2 + d₀ 4 - d₀ 0) / 2
  let D₀ := (d₀ 2 + d₀ 5 - d₀ 1) / 2
  let E₀ := (d₀ 4 + d₀ 5 - d₀ 3) / 2
  have hecross (a b c : Fin 6) :
      ev (half * (dR a + dR b - dR c)) = (((d₀ a + d₀ b - d₀ c) / 2 : ℝ) : ℂ) := by
    push_cast
    simp only [map_mul, map_sub, map_add, hmape, hevhalf]
    ring
  have hevΔ : ev Δ = (q.physicalGramMinor t₀ : ℂ) := by
    simp only [Δ, A', B', C', map_sub, map_mul, map_pow, hmape, hecross,
      physicalGramMinor, d₀, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
  have hevn : ev n = ((d₀ 4 * D₀ - C₀ * E₀ : ℝ) : ℂ) := by
    simp only [n, B', C', D', E', map_sub, map_mul, hmape, hecross, C₀, D₀, E₀,
      Complex.ofReal_sub, Complex.ofReal_mul]
  have hnonzero := chart_coefficient_nonzero φ
    (IsFractionRing.injective q.SignedDistanceCoordinateRing q.SignedDistanceField)
    ev.toRingHom n Δ (d₀ 4 * D₀ - C₀ * E₀) (q.physicalGramMinor t₀) hevn hevΔ hchart
  rw [hφΔ, hφn] at hnonzero
  have hGram : gramDet A B C D E F = 0 := by
    have he := gramDet_from_squared_distances (d 0) (d 1) (d 2) (d 3) (d 4) (d 5)
    change doubledGram (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) = 8 * gramDet A B C D E F at he
    have hz := he.symm.trans q.signedLength_gram
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  obtain ⟨α, β, ha, _, hD, hE, hF⟩ := gram_rank_two_chart A B C D E F hnonzero.1 hGram
  have hH : inertiaDiagonalCoefficient α ≠ 0 := by
    rw [ha]
    exact hnonzero.2
  let S : ℝ := 4 * q.moment t₀
  have hS : 0 < S := mul_pos (by norm_num) (q.moment_positive ht₀)
  let S' := algebraMap ℂ q.SignedDistanceField (S : ℂ)
  have hsum : (∑ i, d i) = S' := q.signedLength_inertia hcenter hI
  have hI' : 3 * (A + B + F) - 2 * (C + D + E) = S' := by
    have he := inertia_from_gram_coordinates (d 0) (d 1) (d 2) (d 3) (d 4) (d 5)
    change d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 3 * (A + B + F) - 2 * (C + D + E) at he
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
    change d 0 + (d 1 + (d 2 + (d 3 + (d 4 + d 5)))) = S' at hsum
    linear_combination hsum - he
  have hdist (i : Fin 6) : squaredDistancesOfGram A B C D E F i = d i := by
    fin_cases i <;> simp [squaredDistancesOfGram, A, B, C, D, E, F] <;> ring
  let x : Fin 4 → q.SignedDistanceField := ![α, β, B, C]
  let w (i : Fin 6) := (q.signedLength i)⁻¹
  have hroot (i : Fin 6) :
      (w i) ^ 2 * gramChartNumerators S' (x 0) (x 1) (x 2) (x 3) i =
        inertiaDiagonalCoefficient (x 0) := by
    change (w i) ^ 2 * gramChartNumerators S' α β B C i = inertiaDiagonalCoefficient α
    rw [gramChartNumerators_eq S' A B C D E F α β hD hE hF hI', hdist]
    dsimp only [w, d]
    field_simp [q.signedLength_ne_zero ht₀ i]
  exact reciprocal_distance_field_trdeg_le S (q.potential t₀) hS x w
    q.signedLength_inverse_generates hH hroot
    (q.signedLength_inverse_sum ht₀ (fun t ht =>
      (q.potential_of_constant_inertia ho hc ht₀ ht hI).1))

omit [q.signedDistanceIdeal.IsPrime] in
/-- Transcendence degree zero of the signed-distance field forces uniform
    rotation. Over the complex numbers every algebraic coordinate is constant. -/
theorem rigid_of_signedDistanceField_trdeg_zero (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hzero : Algebra.trdeg ℂ q.SignedDistanceField = 0) : q.IsRigidRotation := by
  letI : q.signedDistanceIdeal.IsPrime := q.signedDistanceIdeal_isPrime ho hc ⟨t₀, ht₀⟩
  letI : Algebra.IsAlgebraic ℂ q.SignedDistanceField := trdeg_eq_zero_iff.mp hzero
  apply q.rigid_of_constant_distances ho hc hcenter ht₀
  intro t ht i j
  let e := (i, j)
  let φ := algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
  obtain ⟨c, hC⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).2
    (φ (q.signedCoordinate e))
  have he : algebraMap ℂ q.SignedDistanceCoordinateRing c = q.signedCoordinate e := by
    apply IsFractionRing.injective q.SignedDistanceCoordinateRing q.SignedDistanceField
    rw [← IsScalarTower.algebraMap_apply ℂ q.SignedDistanceCoordinateRing q.SignedDistanceField]
    exact hC
  have hcval (τ : ℝ) (hτ : τ ∈ times) : c = q.signedDistanceProfile τ e := by
    simpa only [AlgHom.commutes, eval_signedCoordinate] using
      congrArg (q.evalSignedCoordinateRing τ hτ) he
  exact congrArg (fun d : ℝ => d ^ 2) (Complex.ofReal_injective
    ((hcval t ht).symm.trans (hcval t₀ ht₀)))

omit [q.signedDistanceIdeal.IsPrime] in
/-- A nonrigid constant-inertia orbit entering the specified rank-two chart
    has signed-distance function-field transcendence degree in the range
    from one to three. -/
theorem nonrigid_signedDistanceField_trdeg_range (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hchart : q.physicalGramMinor t₀ ≠ 0) (hn : ¬q.IsRigidRotation) :
    0 < Algebra.trdeg ℂ q.SignedDistanceField ∧ Algebra.trdeg ℂ q.SignedDistanceField ≤ 3 := by
  letI : q.signedDistanceIdeal.IsPrime := q.signedDistanceIdeal_isPrime ho hc ⟨t₀, ht₀⟩
  refine ⟨?_, q.signedDistanceField_trdeg_le_three ho hc hcenter ht₀ hI hchart⟩
  exact bot_lt_iff_ne_bot.mpr (fun he =>
    hn (q.rigid_of_signedDistanceField_trdeg_zero ho hc hcenter ht₀ he))

omit [q.signedDistanceIdeal.IsPrime] in
/-- For a nonrigid constant-inertia trajectory entering the rank-two chart,
    the squared-distance closure has Krull dimension from one to three. -/
theorem nonrigid_distance_ring_krullDim_range_of_chart (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hchart : q.physicalGramMinor t₀ ≠ 0) (hn : ¬q.IsRigidRotation) :
    0 < ringKrullDim q.DistanceCoordinateRing ∧ ringKrullDim q.DistanceCoordinateRing ≤ 3 := by
  letI : q.signedDistanceIdeal.IsPrime := q.signedDistanceIdeal_isPrime ho hc ⟨t₀, ht₀⟩
  refine ⟨lt_of_not_ge (fun h => ?_), ?_⟩
  · letI : Ring.KrullDimLE 0 q.DistanceCoordinateRing := ⟨by simpa using h⟩
    exact hn (q.rigid_of_zero_dimensional_distance_ring ho hc hcenter ht₀)
  · rw [← q.distance_ring_krullDim_eq]
    refine (ringKrullDim_le_trdeg ℂ q.SignedDistanceCoordinateRing).trans ?_
    have hs : Algebra.trdeg ℂ q.SignedDistanceCoordinateRing ≤
        Algebra.trdeg ℂ q.SignedDistanceField :=
      trdeg_le_of_injective (IsScalarTower.toAlgHom ℂ _ _)
        (IsFractionRing.injective q.SignedDistanceCoordinateRing q.SignedDistanceField)
    have h : Algebra.trdeg ℂ q.SignedDistanceCoordinateRing ≤ 3 :=
      hs.trans (q.signedDistanceField_trdeg_le_three ho hc hcenter ht₀ hI hchart)
    have ht : (Algebra.trdeg ℂ q.SignedDistanceCoordinateRing).toNat ≤ 3 := by
      have h3 : (3 : Cardinal) < Cardinal.aleph0 := Cardinal.nat_lt_aleph0 3
      have he := (Cardinal.toNat_le_iff_le_of_lt_aleph0 (h.trans_lt h3) h3).mpr h
      simpa using he
    exact_mod_cast ht

theorem permutation_reference_triangle (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ e : Equiv.Perm (Fin 4), e 0 = i ∧ e 1 = j ∧ e 3 = k := by
  let a := Equiv.swap 3 k
  let b := Equiv.swap 0 (a.symm i)
  have hi : a.symm i ≠ 3 := by
    intro h
    apply hik
    calc
      i = a (a.symm i) := (a.apply_symm_apply i).symm
      _ = k := by rw [h]; exact Equiv.swap_apply_left _ _
  have hb3 : b 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
  let c := b.trans a
  have hc0 : c 0 = i := by simp [c, b]
  have hc3 : c 3 = k := by simp [c, a, hb3]
  have hj (l : Fin 4) (h : c l ≠ j) : c.symm j ≠ l :=
    fun he => h (he ▸ c.apply_symm_apply j)
  have hj0 : c.symm j ≠ 0 := hj 0 (hc0 ▸ hij)
  have hj3 : c.symm j ≠ 3 := hj 3 (hc3 ▸ hjk.symm)
  let d := Equiv.swap 1 (c.symm j)
  have hd0 : d 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj0.symm
  have hd3 : d 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) hj3.symm
  exact ⟨d.trans c, by simp [hd0, hc0], by simp [d], by simp [hd3, hc3]⟩

omit [q.signedDistanceIdeal.IsPrime] in
/-- A nonrigid constant-inertia trajectory with any noncollinear instant
    has squared-distance closure of Krull dimension from one to three. -/
theorem nonrigid_noncollinear_distance_ring_krullDim_range
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬q.IsRigidRotation) {i j k : Fin 4}
    (htriangle : (q.x t₀ i - q.x t₀ k) * (q.y t₀ j - q.y t₀ k) -
      (q.y t₀ i - q.y t₀ k) * (q.x t₀ j - q.x t₀ k) ≠ 0) :
    0 < ringKrullDim q.DistanceCoordinateRing ∧ ringKrullDim q.DistanceCoordinateRing ≤ 3 := by
  have hij : i ≠ j := by intro h; apply htriangle; subst j; ring
  have hik : i ≠ k := by intro h; apply htriangle; subst k; ring
  have hjk : j ≠ k := by intro h; apply htriangle; subst k; ring
  obtain ⟨e, he₀, he₁, he₃⟩ := permutation_reference_triangle i j k hij hik hjk
  have hchart : (q.relabel e).physicalGramMinor t₀ ≠ 0 := by
    apply (q.relabel e).physicalGramMinor_ne_zero
    simpa only [relabel, Function.comp_apply, he₀, he₁, he₃] using htriangle
  rw [← q.relabel_distanceRing_krullDim e]
  apply (q.relabel e).nonrigid_distance_ring_krullDim_range_of_chart ho hc
    (q.relabel_centered e hcenter) ht₀ _ hchart (fun h => hn ((q.relabel_rigid_iff e).mp h))
  simpa only [relabel_moment] using hI

omit [q.signedDistanceIdeal.IsPrime] in
/-- A nonrigid constant-inertia orbit has squared-distance closure of
    Krull dimension from one to three. -/
theorem nonrigid_distance_ring_krullDim_range
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬q.IsRigidRotation) :
    0 < ringKrullDim q.DistanceCoordinateRing ∧ ringKrullDim q.DistanceCoordinateRing ≤ 3 := by
  have h : ¬q.IsCollinear := fun hcol =>
    hn (q.rigid_of_collinear ho hc hcenter hcol ht₀ hI)
  rw [IsCollinear] at h
  push_neg at h
  obtain ⟨t, ht, i, j, k, htriangle⟩ := h
  exact q.nonrigid_noncollinear_distance_ring_krullDim_range ho hc hcenter ht
    (fun τ hτ => (hI τ hτ).trans (hI t ht).symm) hn htriangle

end NewtonianTrajectory
end
end SaariVerification
