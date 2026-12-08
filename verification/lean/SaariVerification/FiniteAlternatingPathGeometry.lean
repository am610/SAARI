import SaariVerification.FiniteBoundaryLabeling
import SaariVerification.FiniteAlternatingPathForces
import SaariVerification.FiniteTriangleCenteredInvariants

namespace SaariVerification

open scoped BigOperators

/-- The alternating zero path has endpoints of the same circular type.
The three complementary signed lengths are units on the finite divisor. -/
theorem alternating_path_reindexed_data {F : Type*} [Field F] [DecidableEq F]
    (p : Equiv.Perm (Fin 4)) (X Y : Fin 4 → F) (r : Fin 6 → F)
    (hSq : ∀ e, r e ^ 2 =
      (X (fourPairs e).1 - X (fourPairs e).2) * (Y (fourPairs e).1 - Y (fourPairs e).2))
    (hX : EdgeMask.ofCoordinates (X (p 0)) (X (p 1)) (X (p 2)) (X (p 3)) =
      ⟨true, false, false, false, false, true⟩)
    (hY : EdgeMask.ofCoordinates (Y (p 0)) (Y (p 1)) (Y (p 2)) (Y (p 3)) =
      ⟨false, false, false, true, false, false⟩) :
    X (p 0) = X (p 1) ∧ X (p 2) = X (p 3) ∧ Y (p 1) = Y (p 2) ∧
    Y (p 0) ≠ Y (p 1) ∧ X (p 2) ≠ X (p 1) ∧ Y (p 3) ≠ Y (p 2) ∧
    (∀ a : Fin 3, r (fourEdgeOrder p (![0, 3, 5] a)) = 0) ∧
    (∀ a : Fin 3, r (fourEdgeOrder p (![1, 2, 4] a)) ≠ 0) := by
  have x01 : X (p 0) = X (p 1) := of_decide_eq_true (congrArg EdgeMask.e12 hX)
  have x23 : X (p 2) = X (p 3) := of_decide_eq_true (congrArg EdgeMask.e34 hX)
  have x12 : X (p 1) ≠ X (p 2) := of_decide_eq_false (congrArg EdgeMask.e23 hX)
  have x02 : X (p 0) ≠ X (p 2) := of_decide_eq_false (congrArg EdgeMask.e13 hX)
  have x03 : X (p 0) ≠ X (p 3) := of_decide_eq_false (congrArg EdgeMask.e14 hX)
  have x13 : X (p 1) ≠ X (p 3) := of_decide_eq_false (congrArg EdgeMask.e24 hX)
  have y12 : Y (p 1) = Y (p 2) := of_decide_eq_true (congrArg EdgeMask.e23 hY)
  have y01 : Y (p 0) ≠ Y (p 1) := of_decide_eq_false (congrArg EdgeMask.e12 hY)
  have y23 : Y (p 2) ≠ Y (p 3) := of_decide_eq_false (congrArg EdgeMask.e34 hY)
  have y02 : Y (p 0) ≠ Y (p 2) := of_decide_eq_false (congrArg EdgeMask.e13 hY)
  have y03 : Y (p 0) ≠ Y (p 3) := of_decide_eq_false (congrArg EdgeMask.e14 hY)
  have y13 : Y (p 1) ≠ Y (p 3) := of_decide_eq_false (congrArg EdgeMask.e24 hY)
  have h (a : Fin 6) := circular_length_equations_reindexed p X Y r hSq a
  refine ⟨x01, x23, y12, y01, x12.symm, y23.symm, ?_, ?_⟩
  · intro a
    apply (pow_eq_zero_iff (n := 2) (by decide)).mp
    fin_cases a
    · exact (h 0).trans (by change (X (p 0) - X (p 1)) * _ = 0; rw [x01, sub_self, zero_mul])
    · exact (h 3).trans (by change _ * (Y (p 1) - Y (p 2)) = 0; rw [y12, sub_self, mul_zero])
    · exact (h 5).trans (by change (X (p 2) - X (p 3)) * _ = 0; rw [x23, sub_self, zero_mul])
  · intro a
    apply (pow_ne_zero_iff (n := 2) (by decide)).mp
    fin_cases a
    · exact (h 1).symm ▸ mul_ne_zero (sub_ne_zero.mpr x02) (sub_ne_zero.mpr y02)
    · exact (h 2).symm ▸ mul_ne_zero (sub_ne_zero.mpr x03) (sub_ne_zero.mpr y03)
    · exact (h 4).symm ▸ mul_ne_zero (sub_ne_zero.mpr x13) (sub_ne_zero.mpr y13)

set_option maxHeartbeats 1600000 in
/-- In the centered path geometry, the product of the middle large
component with the difference of the end large components is twice the
inertia. The exterior squares are linear in the end components for fixed
middle component. -/
theorem alternating_path_inertia_and_exterior_squares {F : Type*} [Field F] [CharZero F]
    (X Y : Fin 4 → F) (hX : ∑ i, X i = 0)
    (hX₁ : X 0 = X 1) (hX₃ : X 2 = X 3) (hY₂ : Y 1 = Y 2) :
    let p := Y 0 - Y 1
    let h := X 2 - X 1
    let q := Y 3 - Y 2
    h * (q - p) = 2 * (∑ i, X i * Y i) ∧
    (X 0 - X 2) * (Y 0 - Y 2) = -h * p ∧
    (X 0 - X 3) * (Y 0 - Y 3) = h * (q - p) ∧
    (X 1 - X 3) * (Y 1 - Y 3) = h * q := by
  intro p h q
  have hSum : X 1 + X 1 + X 2 + X 2 = 0 := by
    simpa only [Fin.sum_univ_four, hX₁, ← hX₃] using hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    dsimp only [h, p, q]
    rw [hX₁, ← hX₃, ← hY₂]
    linear_combination -(Y 0 + Y 3 + 2 * Y 1) * hSum / 2
  · dsimp only [p, h]
    rw [hX₁, ← hY₂]
    ring
  · dsimp only [q, p, h]
    rw [hX₁, ← hX₃, ← hY₂]
    ring
  · dsimp only [q, h]
    rw [← hX₃, hY₂]
    ring

set_option maxHeartbeats 2000000 in
/-- Affine large path components keep the middle component and the difference
of the ends constant. Varying exterior lengths force both ends to vary. -/
theorem alternating_path_affine_residue_geometry {k F : Type*} [Field k] [Field F]
    [CharZero F] [Algebra k F] (D : Derivation k F F) (p h q : F)
    (hp : D (D p) = 0) (hh : D (D h) = 0) (hq : D (D q) = 0)
    (I : k) (hI₀ : I ≠ 0) (hI : h * (q - p) = 2 * algebraMap k F I)
    (e : Fin 3 → F) (he : ∀ i, e i ≠ 0)
    (hSq₀ : e 0 ^ 2 = -h * p) (hSq₁ : e 1 ^ 2 = h * (q - p)) (hSq₂ : e 2 ^ 2 = h * q)
    (hVar : ∃ i, D (e i) ≠ 0) :
    h ≠ 0 ∧ q - p ≠ 0 ∧ D h = 0 ∧ D (q - p) = 0 ∧ D p ≠ 0 ∧ D q = D p := by
  have hProd : h * (q - p) ≠ 0 :=
    hI.trans_ne (mul_ne_zero (by norm_num) ((map_ne_zero_iff _ (algebraMap k F).injective).mpr hI₀))
  have hMiddle : h ≠ 0 := (mul_ne_zero_iff.mp hProd).1
  have hDiff : q - p ≠ 0 := (mul_ne_zero_iff.mp hProd).2
  have hDD : D (D (q - p)) = 0 := by rw [map_sub, map_sub, hq, hp, sub_self]
  have hTwo : D (2 : F) = 0 := D.map_natCast 2
  have hProduct : D (h * (q - p)) = 0 := by
    rw [hI, D.leibniz, hTwo, D.map_algebraMap]
    simp
  obtain ⟨hH, hQP⟩ := derivation_affine_pair_of_constant_product D h (q - p)
    hMiddle hDiff hh hDD hProduct
  have hSame : D q = D p := sub_eq_zero.mp ((map_sub D q p).symm.trans hQP)
  refine ⟨hMiddle, hDiff, hH, hQP, ?_, hSame⟩
  intro hP
  have hQ : D q = 0 := hSame.trans hP
  obtain ⟨i, hi⟩ := hVar
  have hSquare : D (e i ^ 2) = 0 := by
    fin_cases i
    · change D (e 0 ^ 2) = 0
      rw [hSq₀, D.leibniz, map_neg, hH, hP, neg_zero]
      simp
    · change D (e 1 ^ 2) = 0
      rw [hSq₁, hProduct]
    · change D (e 2 ^ 2) = 0
      rw [hSq₂, D.leibniz, hH, hQ]
      simp
  rw [pow_two, D.leibniz] at hSquare
  simp only [smul_eq_mul] at hSquare
  have hc : 2 * e i * D (e i) = 0 := by linear_combination hSquare
  exact hi ((mul_eq_zero.mp hc).resolve_left (mul_ne_zero (by norm_num) (he i)))

set_option maxHeartbeats 3600000 in
/-- The centered horizontal path geometry and varying exterior lengths
supply the affine end parameter and the constant middle separation. -/
theorem alternating_path_horizontal_residue_geometry {k A : Type*}
    [Field k] [CharZero k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (X Y : Fin 4 → A) (e : Fin 3 → Aˣ) (I : k) (hI : I ≠ 0)
    (hX : ∑ i, X i = 0) (hInertia : (∑ i, X i * Y i) = algebraMap k A I)
    (hE₀ : (e 0 : A) ^ 2 = (X 0 - X 2) * (Y 0 - Y 2))
    (hE₁ : (e 1 : A) ^ 2 = (X 0 - X 3) * (Y 0 - Y 3))
    (hE₂ : (e 2 : A) ^ 2 = (X 1 - X 3) * (Y 1 - Y 3)) :
    let ρ := IsLocalRing.residue A
    let x := alternatingPathDifferences X
    let y := alternatingPathDifferences Y
    let p := ρ (y 0)
    let h := ρ (x 1)
    let q := ρ (y 2)
    ρ (X 0) = ρ (X 1) → ρ (X 2) = ρ (X 3) → ρ (Y 1) = ρ (Y 2) →
    d (d p) = 0 → d (d h) = 0 → d (d q) = 0 →
    (∃ i, d (ρ (e i : A)) ≠ 0) →
    h ≠ 0 ∧ q - p ≠ 0 ∧ d h = 0 ∧ d (q - p) = 0 ∧ d p ≠ 0 ∧ d q = d p := by
  intro ρ x y p h q hX₁ hX₃ hY₂ hP hH hQ hVar
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero k K
  have hInertiaρ : (∑ i, ρ (X i) * ρ (Y i)) = algebraMap k K I := by
    simp only [← map_mul, ← map_sum, hInertia]
    rfl
  have hCentered : (∑ i, ρ (X i)) = 0 := by rw [← map_sum, hX, map_zero]
  obtain ⟨hIPath, E₀, E₁, E₂⟩ := alternating_path_inertia_and_exterior_squares
    (ρ ∘ X) (ρ ∘ Y) hCentered hX₁ hX₃ hY₂
  have hPρ : p = ρ (Y 0) - ρ (Y 1) := map_sub ρ _ _
  have hHρ : h = ρ (X 2) - ρ (X 1) := map_sub ρ _ _
  have hQρ : q = ρ (Y 3) - ρ (Y 2) := map_sub ρ _ _
  have hI' : h * (q - p) = 2 * algebraMap k K I := by
    rw [hPρ, hHρ, hQρ, ← hInertiaρ]
    exact hIPath
  have hSqE₀ : ρ (e 0 : A) ^ 2 = -h * p := by
    rw [← map_pow, hE₀, map_mul, map_sub, map_sub, hHρ, hPρ]
    exact E₀
  have hSqE₁ : ρ (e 1 : A) ^ 2 = h * (q - p) := by
    rw [← map_pow, hE₁, map_mul, map_sub, map_sub, hHρ, hPρ, hQρ]
    exact E₁
  have hSqE₂ : ρ (e 2 : A) ^ 2 = h * q := by
    rw [← map_pow, hE₂, map_mul, map_sub, map_sub, hHρ, hQρ]
    exact E₂
  exact alternating_path_affine_residue_geometry d p h q hP hH hQ I hI hI'
    (fun i => ρ (e i : A)) (fun i => (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (e i).isUnit)
    hSqE₀ hSqE₁ hSqE₂ hVar

end SaariVerification
