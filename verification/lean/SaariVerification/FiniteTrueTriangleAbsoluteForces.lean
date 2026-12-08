import SaariVerification.FiniteTrueTriangleCritical
import SaariVerification.FiniteTrueTriangleOuterResidues
import SaariVerification.FiniteTrueTriangleRelativeOrders

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 4600000 in
/-- A relative separation is affine on the divisor when the physical
time order exceeds the largest inverse-cube force order. -/
theorem triangle_relative_residue_affine_of_force_order {k A F : Type*}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m s : ℕ) (hm : 3 * s < 2 * m)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (n : Fin 3 → ℕ) (hMax : ∀ i, n i ≤ s) (u : Fin 3 → Aˣ) (p q exterior : A) :
    let r (i : Fin 3) := f (z ^ n i * (u i : A))
    Dtime (Dtime (f p)) = triangleRelativeNewtonForce (f p) (f q) (r 0) (r 1) (r 2) (f exterior) →
    d (d (IsLocalRing.residue A p)) = 0 := by
  intro r hForce
  let Z := f z
  let w (i : Fin 3) := z ^ (3 * (s - n i)) * (↑(u i)⁻¹ : A) ^ 3
  have hZ : Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := by
    rw [hz.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hW (i : Fin 3) : f (w i) = Z ^ (3 * s) * (r i ^ 3)⁻¹ := by
    have hE : Z ^ (3 * s) = Z ^ (3 * (s - n i)) * (Z ^ n i) ^ 3 := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have hi := hMax i
      omega
    rw [hE]
    simp only [w, r, map_mul, map_pow, map_units_inv]
    change Z ^ (3 * (s - n i)) * (f (u i : A))⁻¹ ^ 3 =
      (Z ^ (3 * (s - n i)) * (Z ^ n i) ^ 3) * ((Z ^ n i * f (u i : A)) ^ 3)⁻¹
    rw [mul_pow, mul_inv_rev]
    have hCancel : (Z ^ n i) ^ 3 * ((Z ^ n i) ^ 3)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero 3 (pow_ne_zero (n i) hZ))
    calc
      _ = (Z ^ (3 * (s - n i)) * ((f (u i : A)) ^ 3)⁻¹) *
          ((Z ^ n i) ^ 3 * ((Z ^ n i) ^ 3)⁻¹) := by rw [hCancel, mul_one, inv_pow]
      _ = _ := by ring
  let L := -2 * p * w 0 - q * w 1 + (q - p) * w 2 + z ^ (3 * s) * exterior
  have hL : f L = f z ^ (3 * s) * Dtime (Dtime (f z ^ (0 : ℕ) * f p)) := by
    rw [pow_zero, one_mul, hForce]
    simp only [L, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, hW, Z,
      triangleRelativeNewtonForce, div_eq_mul_inv]
    ring
  exact horizontal_scaled_acceleration_residue_affine f hf Dtime D d hd hZ hzM hDz m hD
    p L 0 (3 * s) (by omega) hL


set_option maxHeartbeats 3700000 in
/-- Subtracting the exact four-body Newton equations gives the two
oriented relative triangle equations. Unit exterior lengths give
regular exterior force differences in the local ring. -/
theorem finite_true_triangle_relative_forces_of_newtonian {k A F : Type*}
    [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (D : Derivation k F F) (x : Fin 4 → A)
    (r : Fin 3 → F) (e : Fin 3 → Aˣ) (W : Fin 4 → Fin 4 → F)
    (hSym : ∀ i j, W i j = W j i)
    (hExt : ∀ j : Fin 3, W 0 j.succ = (f (e j : A))⁻¹)
    (h12 : W 1 2 = (r 0)⁻¹) (h13 : W 1 3 = (r 1)⁻¹) (h23 : W 2 3 = (r 2)⁻¹)
    (hForce : ∀ i, D (D (f (x i))) = ∑ j, (f (x j) - f (x i)) * W i j ^ 3) :
    let p := x 2 - x 1
    let q := x 3 - x 1
    (D (D (f (x 0))) =
      ∑ j, (f (x j.succ) - f (x 0)) * (f (e j : A))⁻¹ ^ 3) ∧
    ∃ a b : A,
      D (D (f p)) = triangleRelativeNewtonForce (f p) (f q) (r 0) (r 1) (r 2) (f a) ∧
      D (D (f q)) = triangleRelativeNewtonForce (f q) (f p) (r 1) (r 0) (r 2) (f b) := by
  intro p q
  let ext (j : Fin 3) := (x 0 - x j.succ) * (↑(e j)⁻¹ : A) ^ 3
  have hOuter (j : Fin 3) : f (ext j) = (f (x 0) - f (x j.succ)) * W j.succ 0 ^ 3 := by
    rw [hSym j.succ 0, hExt]
    simp only [ext, map_mul, map_sub, map_pow, map_units_inv]
  have hOuter₁ : (f (x 0) - f (x 1)) * W 1 0 ^ 3 = f (ext 0) := (hOuter 0).symm
  have hOuter₂ : (f (x 0) - f (x 2)) * W 2 0 ^ 3 = f (ext 1) := (hOuter 1).symm
  have hOuter₃ : (f (x 0) - f (x 3)) * W 3 0 ^ 3 = f (ext 2) := (hOuter 2).symm
  have h21 := (hSym 2 1).trans h12
  have h31 := (hSym 3 1).trans h13
  have h32 := (hSym 3 2).trans h23
  have hA₁ : D (D (f (x 1))) = f (ext 0) + (f (x 2) - f (x 1)) * (r 0)⁻¹ ^ 3 +
      (f (x 3) - f (x 1)) * (r 1)⁻¹ ^ 3 := by
    rw [hForce 1, Fin.sum_univ_four]
    simp only [hOuter₁, sub_self, zero_mul, add_zero, h12, h13]
  have hA₂ : D (D (f (x 2))) = f (ext 1) + (f (x 1) - f (x 2)) * (r 0)⁻¹ ^ 3 +
      (f (x 3) - f (x 2)) * (r 2)⁻¹ ^ 3 := by
    rw [hForce 2, Fin.sum_univ_four]
    simp only [hOuter₂, sub_self, zero_mul, add_zero, h21, h23]
  have hA₃ : D (D (f (x 3))) = f (ext 2) + (f (x 1) - f (x 3)) * (r 1)⁻¹ ^ 3 +
      (f (x 2) - f (x 3)) * (r 2)⁻¹ ^ 3 := by
    rw [hForce 3, Fin.sum_univ_four]
    simp only [hOuter₃, sub_self, zero_mul, add_zero, h31, h32]
  refine ⟨?_, ext 1 - ext 0, ext 2 - ext 0, ?_, ?_⟩
  · rw [hForce 0, Fin.sum_univ_succ, sub_self, zero_mul, zero_add]
    simp only [hExt]
  · simp only [p, q, map_sub, hA₁, hA₂, triangleRelativeNewtonForce, div_eq_mul_inv, inv_pow]
    ring
  · simp only [p, q, map_sub, hA₁, hA₃, triangleRelativeNewtonForce, div_eq_mul_inv, inv_pow]
    ring

set_option maxHeartbeats 10400000 in
/-- In the centered four-body equations, a finite true-edge triangle
forces time order strictly above the length gap and a varying large internal
separation. These conclusions hold for either ordering of its two
nontrue lengths. -/
theorem finite_true_triangle_horizontal_data_of_four_body {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F) (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ p, d (IsLocalRing.residue A p) = IsLocalRing.residue A (D p))
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (m : ℕ)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (X Y : Fin 4 → A) (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (r : Fin 3 → A) (hNonzero : ∀ i, r i ≠ 0)
    (hZero : ∀ i, IsLocalRing.residue A (r i) = 0)
    (e : Fin 3 → Aˣ) (hExterior : ∀ i, (e i : A) ^ 2 = (X 0 - X i.succ) * (Y 0 - Y i.succ))
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (hExt : ∀ j : Fin 3, W 0 j.succ = (f (e j : A))⁻¹)
    (h12 : W 1 2 = (f (r 0))⁻¹) (h13 : W 1 3 = (f (r 1))⁻¹) (h23 : W 2 3 = (f (r 2))⁻¹)
    (hForceX : ∀ i, Dtime (Dtime (f (X i))) = ∑ j, (f (X j) - f (X i)) * W i j ^ 3)
    (hForceY : ∀ i, Dtime (Dtime (f (Y i))) = ∑ j, (f (Y j) - f (Y i)) * W i j ^ 3)
    (I U : k) (hI : I ≠ 0) (hInertia : (∑ i, X i * Y i) = algebraMap k A I)
    (hPotential : (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k F U) :
    let ρ := IsLocalRing.residue A
    let x : Fin 3 → A := ![X 2 - X 1, X 3 - X 1, X 3 - X 2]
    let y : Fin 3 → A := ![Y 2 - Y 1, Y 3 - Y 1, Y 3 - Y 2]
    (∀ i, r i ^ 2 = x i * y i) →
    ρ (X 2) = ρ (X 1) → ρ (X 3) ≠ ρ (X 1) →
    ρ (Y 2) = ρ (Y 1) → ρ (Y 3) = ρ (Y 1) →
    (∃ i, d (ρ (e i : A)) ≠ 0) →
    ∃ (n : Fin 3 → ℕ) (u : Fin 3 → Aˣ), (∀ i, 0 < n i ∧ r i = z ^ n i * (u i : A)) ∧
      3 * n 0 + 3 * (n 0 - min (n 1) (n 2)) < 2 * m ∧ d (ρ (x 1)) ≠ 0 ∧
      d (d (ρ (x 1))) = 0 ∧ ρ (X 0) ≠ 0 ∧ d (ρ (X 0)) = 0 := by
  intro ρ x y hLengths hTrue hLarge hY₂ hY₃ hVar
  have hFactor (i : Fin 3) : ∃ n : ℕ, ∃ u : Aˣ, r i = z ^ n * (u : A) := by
    obtain ⟨n, u, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hNonzero i) hz
    exact ⟨n, u, he.trans (mul_comm _ _)⟩
  choose n u hR using hFactor
  have hn (i : Fin 3) : 0 < n i := by
    apply Nat.pos_of_ne_zero
    intro he
    have h := hZero i
    rw [hR i, he, pow_zero, one_mul] at h
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit) h
  have hSq (i : Fin 3) : x i * y i = (z ^ n i * (u i : A)) ^ 2 := by rw [← hR, hLengths]
  have hU : (∑ i, (f (z ^ n i * (u i : A)))⁻¹) ∈ f.toRingHom.range := by
    refine ⟨algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A), ?_⟩
    change f (algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A)) = _
    simp only [map_sub, map_sum, map_units_inv, f.commutes, ← hR]
    exact (eq_sub_of_add_eq hPotential).symm
  have hX₀ : ρ (x 0) = 0 := by change ρ (X 2 - X 1) = 0; rw [map_sub, hTrue, sub_self]
  have hX₁ : IsUnit (x 1) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (X 3 - X 1) ≠ 0
    rw [map_sub]
    exact sub_ne_zero.mpr hLarge
  have hX₂ : IsUnit (x 2) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (X 3 - X 2) ≠ 0
    rw [map_sub, hTrue]
    exact sub_ne_zero.mpr hLarge
  have hDx (v : Fin 4 → A) :
      v 2 - v 1 = (v 3 - v 1) - (v 3 - v 2) := by ring
  obtain ⟨hOuterX, extX, extH, hForX, hForH⟩ :=
    finite_true_triangle_relative_forces_of_newtonian f Dtime X (f ∘ r) e W hSym hExt h12 h13 h23 hForceX
  obtain ⟨hOuterY, extY, extOtherY, hForY, hForOtherY⟩ :=
    finite_true_triangle_relative_forces_of_newtonian f Dtime Y (f ∘ r) e W hSym hExt h12 h13 h23 hForceY
  have hOrder := finite_true_triangle_relative_order_bounds f hf Dtime D d hd hz hDz m hD
    x y n u hn hX₀ hX₁ hX₂ (hDx X) (hDx Y) hSq hU extX extH extY extOtherY
    (by simpa only [← hR] using hForX) (by simpa only [← hR] using hForH)
    (by simpa only [← hR] using hForY) (by simpa only [← hR] using hForOtherY)
  obtain ⟨hOuter, _, hOuterD, _, hMoving, _⟩ := finite_true_triangle_newtonian_outer_residues f hf Dtime D d hd hz hDz
    m (by have he := hOrder.1; omega) hD X Y hX hY e hExterior hOuterX hOuterY I hI hInertia hTrue hY₂ hY₃ hVar
  have hVary : d (ρ (x 1)) ≠ 0 := by
    change d (ρ (X 3 - X 1)) ≠ 0
    simpa only [map_sub] using hMoving
  obtain ⟨_, _, ht, hLengthOrders, _⟩ := finite_true_triangle_orders f.toRingHom hf hz
    x y n u hn hX₀ hX₁ hX₂ (hDx Y) hSq hU
  have hMax : n 1 ≤ n 0 ∧ n 2 ≤ n 0 := by
    rcases hLengthOrders with ⟨hOne, hTwo, _⟩ | ⟨hTwo, hOne, _⟩
    · exact ⟨hOne.le, by rw [hTwo]; exact ht.le⟩
    · exact ⟨by rw [hOne]; exact ht.le, hTwo.le⟩
  let n' : Fin 3 → ℕ := ![n 1, n 0, n 2]
  let u' : Fin 3 → Aˣ := ![u 1, u 0, u 2]
  have hMax' (i : Fin 3) : n' i ≤ n 0 := by
    fin_cases i
    · exact hMax.1
    · exact le_rfl
    · exact hMax.2
  have hAffine : d (d (ρ (x 1))) = 0 := by
    apply triangle_relative_residue_affine_of_force_order f hf Dtime D d hd hz hDz m (n 0)
      (by have h := hOrder.1; omega) hD n' hMax' u' (x 1) (x 0) extH
    change Dtime (Dtime (f (x 1))) = triangleRelativeNewtonForce (f (x 1)) (f (x 0))
      (f (z ^ n 1 * (u 1 : A))) (f (z ^ n 0 * (u 0 : A))) (f (z ^ n 2 * (u 2 : A))) (f extH)
    rw [← hR 1, ← hR 0, ← hR 2]
    exact hForH
  have hOuter₀ : ρ (X 0) ≠ 0 := by
    intro h
    apply hOuter
    change 4 * ρ (X 0) / 3 = 0
    rw [h, mul_zero, zero_div]
  exact ⟨n, u, fun i => ⟨hn i, hR i⟩, hOrder.2 hVary, hVary, hAffine, hOuter₀, hOuterD⟩

set_option maxHeartbeats 5300000 in
/-- The actual centered four-body geometry supplies the two center
equations and the squared expression for the unpaired exterior length. -/
theorem finite_true_triangle_center_data_of_newtonian {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (Dtime : Derivation k F F) (D : Derivation k A A)
    {z : A} (hz : f z ≠ 0) (hDz : D z = 0) (m s t : ℕ)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (X Y : Fin 4 → A) (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (p : Fin 4 → A)
    (hX₂ : X 2 - X 1 = z ^ (2 * (s - t)) * p 0) (hX₃ : X 3 - X 1 = p 1)
    (hY₂ : Y 2 - Y 1 = z ^ (2 * t) * p 2) (hY₃ : Y 3 - Y 1 = z ^ (2 * s) * p 3)
    (outsideX outsideY : A)
    (hFX : Dtime (Dtime (f (X 0))) = f outsideX)
    (hFY : Dtime (Dtime (f (Y 0))) = f outsideY)
    (u : Aˣ) (hSquare : (u : A) ^ 2 = (X 0 - X 3) * (Y 0 - Y 3)) :
    let α : k := 3⁻¹
    let a := algebraMap k A α
    let centerX := a * (4 * X 0)
    let centerY := a * (4 * Y 0)
    D (D centerX) = z ^ (2 * m) * (a * (4 * outsideX)) ∧
    D (D centerY) = z ^ (2 * m) * (a * (4 * outsideY)) ∧
    (u : A) ^ 2 =
      (centerX + a * (z ^ (2 * (s - t)) * p 0 - p 1 - p 1)) *
      (centerY + a * (z ^ (2 * t) * p 2 - z ^ (2 * s) * p 3 - z ^ (2 * s) * p 3)) := by
  intro α a centerX centerY
  have hA : a * 3 = 1 := by
    change algebraMap k A α * 3 = 1
    rw [← map_ofNat (algebraMap k A) 3, ← map_mul, show α * (3 : k) = 1 from
      inv_mul_cancel₀ (by norm_num), map_one]
  have hCenter (Z : Fin 4 → A) (hZ : ∑ i, Z i = 0) :
      Z 0 - Z 3 =
        a * (4 * Z 0) + a * ((Z 2 - Z 1) - (Z 3 - Z 1) - (Z 3 - Z 1)) := by
    have hSum : Z 0 + Z 1 + Z 2 + Z 3 = 0 := by
      rw [Fin.sum_univ_four] at hZ
      linear_combination hZ
    linear_combination -(Z 0 - Z 3) * hA - a * hSum
  have hClock (x outside : A) (hF : Dtime (Dtime (f x)) = f outside) :
      D (D (a * (4 * x))) = z ^ (2 * m) * (a * (4 * outside)) := by
    have hAcc := horizontal_scaled_acceleration_coefficient f hf Dtime D hz hDz m hD
      x outside 0 0 (2 * m) (by simp) (by simp only [pow_zero, one_mul, hF])
    have hConst : D a = 0 := D.map_algebraMap α
    have hFour : D (4 : A) = 0 := D.map_natCast 4
    have hScale (u : A) : D (a * (4 * u)) = a * (4 * D u) := by
      rw [D.leibniz, D.leibniz, hConst, hFour]
      simp only [smul_eq_mul, mul_zero, add_zero]
    rw [hScale, hScale, hAcc]
    ring
  refine ⟨hClock _ _ hFX, hClock _ _ hFY, ?_⟩
  rw [hSquare, hCenter X hX, hCenter Y hY, hX₂, hX₃, hY₂, hY₃]

end SaariVerification
