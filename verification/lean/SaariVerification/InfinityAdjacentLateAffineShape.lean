import SaariVerification.FiniteTrueTrianglePlaceModel
import SaariVerification.InfinityAdjacentAffineInertia
import SaariVerification.InfinityAdjacentMovingResidue

namespace SaariVerification

set_option maxHeartbeats 3600000 in
/-- With the moving coordinate designated as the first large component,
the third force equation fixes the nonconstant affine shape and forces
its delay coefficient to survive. -/
theorem infinity_adjacent_late_affine_shape {k F : Type*}
    [Field k] [Field F] [CharZero k] [CharZero F] [Algebra k F] (d : Derivation k F F)
    (h l x y a β e : F) (U : k) (hU : U ≠ 0) (he : d e = 0)
    (hMove : d h ≠ 0) (hl : l ≠ 0) (hβ : β ≠ 0)
    (hhAff : d (d h) = 0) (hlAff : d (d l) = 0) (hxAff : d (d x) = 0)
    (hyAff : d (d y) = 0) (haAff : d (d a) = 0)
    (hSquare : β ^ 2 = h * a) (hI : (3 * x - h) * (3 * y - l) = 4 * h * l)
    (r : Fin 4 → F) (hr : ∀ i, r i ≠ 0)
    (hSq : ∀ i, r i ^ 2 = (![ -(h * l), x * y, (x - h) * y, x * (y - l)] : Fin 4 → F) i)
    (hVar : ∃ i, d (r i / r 0) ≠ 0)
    (hForce : (-2 * algebraMap k F U) * d (d (d (β ^ 3))) * β ^ 5 = e *
      (4 * d (h * l) * β ^ 2 - 3 * (h * l) * d (β ^ 2))) :
    e ≠ 0 ∧ d l = 0 ∧ d a = 0 ∧ a ≠ 0 ∧
      d (3 * x - h) = 0 ∧ 3 * x - h ≠ 0 ∧ (3 * y - l) * (3 * x - h) = 4 * h * l := by
  let δ : Derivation k F F := (d h)⁻¹ • d
  let v := (d h)⁻¹
  obtain ⟨hParam, hIterations⟩ := affine_residue_derivation_normalization d h hMove hhAff
  change δ h = 1 at hParam
  have hSecond (b : F) (hb : d (d b) = 0) : δ (δ b) = 0 := by
    have hScale := hIterations 2 b
    change δ (δ b) = v ^ 2 * d (d b) at hScale
    rw [hScale, hb, mul_zero]
  have hThird : δ (δ (δ (β ^ 3))) = v ^ 3 * d (d (d (β ^ 3))) := hIterations 3 _
  have hδ (b : F) : δ b = v * d b := rfl
  have hConst : d v = 0 := by
    change d (d h)⁻¹ = 0
    rw [d.leibniz_inv, hhAff, smul_zero]
  let U₀ : derivationConstantSubfield δ := ⟨algebraMap k F U, δ.map_algebraMap U⟩
  let ε : derivationConstantSubfield δ := ⟨v ^ 2 * e, by
    change δ (v ^ 2 * e) = 0
    rw [hδ, d.leibniz, d.leibniz_pow, hConst, he]
    simp⟩
  have hU₀ : U₀ ≠ 0 := by
    intro hZero
    apply hU
    exact (algebraMap k F).injective (by simpa only [map_zero] using congrArg Subtype.val hZero)
  have hForce₀ : (-2 * (U₀ : F)) * δ (δ (δ (β ^ 3))) * β ^ 5 = (ε : F) *
      (4 * δ (h * l) * β ^ 2 - 3 * (h * l) * δ (β ^ 2)) := by
    rw [hThird, hδ (h * l), hδ (β ^ 2)]
    change (-2 * algebraMap k F U) * (v ^ 3 * d (d (d (β ^ 3)))) * β ^ 5 =
      (v ^ 2 * e) * (4 * (v * d (h * l)) * β ^ 2 - 3 * (h * l) * (v * d (β ^ 2)))
    linear_combination v ^ 3 * hForce
  obtain ⟨hε, hδl, hδa, ha⟩ := infinity_adjacent_moving_residue_constants δ h l a β hParam hβ
    (hSecond l hlAff) (hSecond a haAff) hl hSquare U₀ ε hU₀ hForce₀
  have hE : e ≠ 0 := by
    intro hZero
    apply hε
    apply Subtype.ext
    change v ^ 2 * e = 0
    rw [hZero, mul_zero]
  have hTransfer (b : F) (hb : δ b = 0) : d b = 0 := by
    rw [hδ] at hb
    exact (mul_eq_zero.mp hb).resolve_left (inv_ne_zero hMove)
  have hDl := hTransfer l hδl
  have hh : h ≠ 0 := left_ne_zero_of_mul (hSquare ▸ pow_ne_zero _ hβ)
  rcases infinity_adjacent_affine_inertia_cases d h l x y hh hl hDl hhAff hxAff hyAff hI with hFlat | hC
  · obtain ⟨i, hi⟩ := hVar
    exact (hi (infinity_adjacent_affine_pole_ratios_constant d h l x y hh hDl hFlat.1 hFlat.2 r hr hSq i)).elim
  · exact ⟨hE, hDl, hTransfer a hδa, ha, hC.1, hC.2.1, by linear_combination hI⟩

end SaariVerification
