import SaariVerification.FiniteBinaryDynamics
import SaariVerification.FiniteBoundaryInertial
import SaariVerification.ReducedFrameBoundary

/-!
The finite binary order calculation applies to an actual reduced
Newtonian orbit when an isolated vanishing edge has a nonzero
circular component at the boundary.
-/
namespace SaariVerification

open scoped BigOperators

theorem rotated_circular_difference_product {K : Type*} [Field K]
    (j s x₁ y₁ x₂ y₂ : K) (hj : j ^ 2 = -1) (hs : s ≠ 0) :
    (s * (x₁ + j * y₁) - s * (x₂ + j * y₂)) *
      (s⁻¹ * (x₁ - j * y₁) - s⁻¹ * (x₂ - j * y₂)) =
        (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  calc
    _ = (s * s⁻¹) * ((x₁ + j * y₁ - (x₂ + j * y₂)) *
        (x₁ - j * y₁ - (x₂ - j * y₂))) := by ring
    _ = _ := by
      rw [mul_inv_cancel₀ hs, one_mul]
      linear_combination -(y₁ - y₂) ^ 2 * hj

private theorem split_relative_binary_force {K ι : Type*} [CommRing K] [Fintype ι]
    [DecidableEq ι] (X : ι → K) (w : ι → ι → K) {a b : ι}
    (hab : a ≠ b) (hw : w b a = w a b) :
    (∑ r, (X r - X a) * w a r ^ 3) - (∑ r, (X r - X b) * w b r ^ 3) =
      -(2 : K) * (X a - X b) * w a b ^ 3 +
        ∑ r ∈ ((Finset.univ : Finset ι).erase a).erase b,
          ((X r - X a) * w a r ^ 3 - (X r - X b) * w b r ^ 3) := by
  have hb : b ∈ (Finset.univ : Finset ι).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hSum (F : ι → K) : (∑ r, F r) =
      (∑ r ∈ ((Finset.univ : Finset ι).erase a).erase b, F r) + F b + F a := by
    rw [Finset.sum_erase_add _ _ hb, Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  rw [hSum (fun r => (X r - X a) * w a r ^ 3),
    hSum (fun r => (X r - X b) * w b r ^ 3), hw,
    Finset.sum_sub_distrib]
  ring

end SaariVerification

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 160000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {times : Set ℝ}
  (q : NewtonianTrajectory ι times) [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : ι} [(q.reducedPhaseIdeal i j).IsPrime]

set_option maxHeartbeats 3000000 in
/-- An isolated nontrue edge of a transverse finite reduced orbit
    has physical-time length order one half. -/
theorem transverse_nontrue_binary_edge_order (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    (hf : Function.Injective (algebraMap A (q.ReducedPhaseFunctionField i j)))
    (z : A) (hz₀ : algebraMap A (q.ReducedPhaseFunctionField i j) z ≠ 0)
    (hz : z ∈ IsLocalRing.maximalIdeal A) (m : ℕ) (ρ : ℤ) (hρ : 0 < ρ)
    {a b : ι} (hab : a ≠ b) (η : ℂ) (hη : η ^ 2 = -1)
    (hLength : let f := algebraMap A (q.ReducedPhaseFunctionField i j)
      let r := q.signedDistanceFieldToReducedPhaseFunctionField hij
        (algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, b)))
      HasUniformizerOrder f z r ρ)
    (hNontrue : let L := q.ReducedPhaseFunctionField i j
      let v := q.reducedFieldCoordinate (i := i) (j := j)
      HasUniformizerOrder (algebraMap A L) z
        ((v (.inl (0, a)) - v (.inl (0, b))) +
          algebraMap ℂ L η * (v (.inl (1, a)) - v (.inl (1, b)))) 0)
    (hPositions : let v := q.reducedFieldCoordinate (i := i) (j := j)
      let T := (algebraMap A (q.ReducedPhaseFunctionField i j)).range
      ∀ k, v (.inl (0, k)) ∈ T ∧ v (.inl (1, k)) ∈ T)
    (hExterior : let v := q.reducedFieldCoordinate (i := i) (j := j)
      let T := (algebraMap A (q.ReducedPhaseFunctionField i j)).range
      ∀ k, k ≠ a → k ≠ b → v (.inr (a, k)) ∈ T ∧ v (.inr (b, k)) ∈ T)
    (hRegular : let f := algebraMap A (q.ReducedPhaseFunctionField i j)
      let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ u, (f z) ^ m * D (f u) ∈ f.range)
    (hTransverse : let f := algebraMap A (q.ReducedPhaseFunctionField i j)
      let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∃ u : Aˣ, (f z) ^ m * D (f z) = f (u : A)) :
    2 * ρ = (m : ℤ) + 1 := by
  let L := q.ReducedPhaseFunctionField i j
  let f : A →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ A L
  let T := f.toRingHom.range
  let v := q.reducedFieldCoordinate (i := i) (j := j)
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  let c := (f z) ^ m
  let δ : Derivation ℂ L L := c • D
  let Ω := q.reducedFieldAngularRate (i := i) (j := j)
  let e := algebraMap ℂ L η
  let r := q.signedDistanceFieldToReducedPhaseFunctionField hij
    (algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, b)))
  let w (l k : ι) := v (.inr (l, k))
  obtain ⟨u, h, _, hs, hsInv⟩ := q.reducedField_exists_approximate_rotation hij ho hc ht₀ hI η
    f hf z hz m 0 hPositions hRegular hTransverse
  let s := f (u : A)
  let ε := f h
  have hSpin : δ s = (e * (c * Ω) + ε) * s := by
    simpa only [pow_zero, one_mul] using hs
  have hSpinInv : δ s⁻¹ = (algebraMap ℂ L (-η) * (c * Ω) + (-ε)) * s⁻¹ := by
    rw [map_neg, neg_mul]
    simpa only [sub_eq_add_neg, pow_zero, one_mul] using hsInv
  let X (k : ι) := s * (v (.inl (0, k)) + e * v (.inl (1, k)))
  let Y (k : ι) := s⁻¹ * (v (.inl (0, k)) + algebraMap ℂ L (-η) * v (.inl (1, k)))
  let V (k : ι) := s * (v (.inl (2, k)) + e * v (.inl (3, k)))
  let W (k : ι) := s⁻¹ * (v (.inl (2, k)) + algebraMap ℂ L (-η) * v (.inl (3, k)))
  let hLaw (X V : ι → L) (ε : L) (k : ι) :=
    δ (X k) = c * V k + ε * X k ∧ δ (V k) =
      c * (∑ l, (X l - X k) * w k l ^ 3) + ε * V k
  have hLawsX (k : ι) : hLaw X V ε k :=
    q.reducedField_rotated_circular_dynamics hij ho hc ⟨t₀, ht₀⟩ η hη c ε s hSpin k
  have hLawsY (k : ι) : hLaw Y W (-ε) k :=
    q.reducedField_rotated_circular_dynamics hij ho hc ⟨t₀, ht₀⟩
      (-η) (by simpa using hη) c (-ε) s⁻¹ hSpinInv k
  have hYformula (k : ι) : Y k = s⁻¹ * (v (.inl (0, k)) - e * v (.inl (1, k))) := by
    dsimp only [Y, e]
    rw [map_neg]
    ring
  have hSord : HasUniformizerOrder f.toRingHom z s 0 := HasUniformizerOrder.of_unit u
  have hIreg : e ∈ T := ⟨algebraMap ℂ A η, f.commutes _⟩
  have hSreg : s ∈ T := ⟨u, rfl⟩
  have hSinvreg : s⁻¹ ∈ T := ((hSord.inv hz₀).regular_iff hf hz₀ hz).mpr (by simp)
  have hXreg (k : ι) : X k ∈ T :=
    T.mul_mem hSreg (T.add_mem (hPositions k).1 (T.mul_mem hIreg (hPositions k).2))
  have hYreg (k : ι) : Y k ∈ T := by
    rw [hYformula]
    exact T.mul_mem hSinvreg (T.sub_mem (hPositions k).1 (T.mul_mem hIreg (hPositions k).2))
  have hXord : HasUniformizerOrder f.toRingHom z (X a - X b) 0 := by
    have h := hSord.mul hz₀ hNontrue
    rw [show X a - X b = s * ((v (.inl (0, a)) - v (.inl (0, b))) +
      e * (v (.inl (1, a)) - v (.inl (1, b)))) by dsimp only [X]; ring]
    simpa only [zero_add] using h
  have he : e ^ 2 = -1 := by
    simpa only [e, map_pow, map_neg, map_one] using congrArg (algebraMap ℂ L) hη
  have hProduct : (X a - X b) * (Y a - Y b) = r ^ 2 := by
    rw [hYformula a, hYformula b]
    dsimp only [X]
    rw [rotated_circular_difference_product _ _ _ _ _ _ he (hSord.ne_zero hz₀)]
    exact q.reducedField_signedDistance_sq hij a b
  have hYord : HasUniformizerOrder f.toRingHom z (Y a - Y b) (2 * ρ) := by
    have hEq : Y a - Y b = (X a - X b)⁻¹ * r ^ 2 := by
      rw [← hProduct, ← mul_assoc, inv_mul_cancel₀ (hXord.ne_zero hz₀), one_mul]
    rw [hEq]
    have h := (hXord.inv hz₀).mul hz₀ (hLength.pow hz₀ 2)
    simpa only [neg_zero, zero_add, Nat.cast_ofNat] using h
  let exterior (X : ι → L) :=
    ∑ k ∈ ((Finset.univ : Finset ι).erase a).erase b,
      ((X k - X a) * w a k ^ 3 - (X k - X b) * w b k ^ 3)
  have hExt (X : ι → L) (hX : ∀ k, X k ∈ T) : exterior X ∈ T := by
    apply T.sum_mem
    intro k hk
    have hkb := (Finset.mem_erase.mp hk).1
    have hka := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    obtain ⟨ha, hb⟩ := hExterior k hka hkb
    exact T.sub_mem (T.mul_mem (T.sub_mem (hX k) (hX a)) (T.pow_mem ha 3))
      (T.mul_mem (T.sub_mem (hX k) (hX b)) (T.pow_mem hb 3))
  have hEdge : w a b = r⁻¹ := by
    have h := q.signedDistance_eq_inverse_reducedReciprocal hij hab
    change r = (w a b)⁻¹ at h
    rw [h, inv_inv]
  have hSym : w b a = w a b := (q.reducedReciprocal_comm hij hab).symm
  have hPair (X V : ι → L) (ε : L) (h : ∀ k, hLaw X V ε k) :
      δ (X a - X b) = c * (V a - V b) + ε * (X a - X b) ∧
      δ (V a - V b) =
        c * (-(2 : L) * (X a - X b) * (r⁻¹) ^ 3 + exterior X) + ε * (V a - V b) := by
    constructor
    · rw [map_sub, (h a).1, (h b).1]
      ring
    · rw [map_sub, (h a).2, (h b).2]
      have hForce := split_relative_binary_force X w hab hSym
      rw [hEdge] at hForce
      change _ - _ = _ + exterior X at hForce
      linear_combination c * hForce
  obtain ⟨d, hd⟩ := hTransverse
  obtain ⟨hKinX, hAccX⟩ := hPair X V ε hLawsX
  obtain ⟨hKinY, hAccY⟩ := hPair Y W (-ε) hLawsY
  exact transverse_nontrue_binary_length_order δ hf hRegular z hz₀ hz d.isUnit hd m ρ hρ
    r (X a - X b) (Y a - Y b) (V a - V b) (W a - W b) ε (-ε) (exterior X) (exterior Y)
    hLength hXord hYord ⟨h, rfl⟩ (T.neg_mem ⟨h, rfl⟩)
    (hExt X hXreg) (hExt Y hYreg)
    (by simpa only [zpow_natCast] using hKinX) (by simpa only [zpow_natCast] using hKinY)
    (by simpa only [zpow_natCast] using hAccX) (by simpa only [zpow_natCast] using hAccY)

end

end SaariVerification.NewtonianTrajectory
