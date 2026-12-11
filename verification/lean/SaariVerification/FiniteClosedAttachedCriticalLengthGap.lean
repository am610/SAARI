import SaariVerification.LaurentSignedReciprocalDefect

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxHeartbeats 7100000 in
/-- If two oriented edge forces agree to a higher degree and their
large circular components do as well, their signed length squares
agree to that relative degree. -/
theorem attached_critical_square_gap_of_edge_force_gap {K : Type*} [Field K] [CharZero K]
    (s j : ℤ) (r g X Z : K⸨X⸩) (β x u v : K) (hβ : β ≠ 0) (hx : x ≠ 0)
    (hr : LaurentTermAt r s β) (hg : LaurentTermAt g s β) (hX : LaurentTermAt X 0 x)
    (hP : LaurentTermAt (X - Z) j u)
    (hF : LaurentTermAt (X * r⁻¹ ^ 3 - Z * g⁻¹ ^ 3) (-3 * s + j) v) :
    ∃ c : K, LaurentTermAt (r ^ 2 - g ^ 2) (2 * s + j) c := by
  let F := X * r⁻¹ ^ 3
  let H := Z * g⁻¹ ^ 3
  have hRF : LaurentTermAt F (-3 * s) (x * β⁻¹ ^ 3) := by
    simpa only [zero_add, mul_neg, neg_mul] using hX.mul (hr.inv hβ).cube
  have hF₀ : x * β⁻¹ ^ 3 ≠ 0 := mul_ne_zero hx (pow_ne_zero 3 (inv_ne_zero hβ))
  have hQ : LaurentTermAt ((F - H) * g ^ 3) j (v * β ^ 3) := by
    convert hF.mul hg.cube using 1
    omega
  have hD := (hP.sub hQ).mul (hRF.inv hF₀)
  have he : ((X - Z) - (F - H) * g ^ 3) * F⁻¹ = r ^ 3 - g ^ 3 := by
    dsimp only [F, H]
    field_simp [hr.ne_zero hβ, hg.ne_zero hβ, hX.ne_zero hx] <;> ring
  change LaurentTermAt (((X - Z) - (F - H) * g ^ 3) * F⁻¹) _ _ at hD
  rw [he] at hD
  have hProd : LaurentTermAt (r * g) (2 * s) (β * β) := by
    simpa only [two_mul] using hr.mul hg
  have hTri := (hr.sq.add hProd).add hg.sq
  have hTri₀ : β ^ 2 + β * β + β ^ 2 ≠ 0 := by
    rw [show β ^ 2 + β * β + β ^ 2 = 3 * β ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)
  have hE := (hD.mul (hTri.inv hTri₀)).mul (hr.add hg)
  have hAlg : (r ^ 3 - g ^ 3) * (r ^ 2 + r * g + g ^ 2)⁻¹ * (r + g) = r ^ 2 - g ^ 2 := by
    rw [show r ^ 3 - g ^ 3 = (r - g) * (r ^ 2 + r * g + g ^ 2) by ring,
      mul_assoc (r - g) (r ^ 2 + r * g + g ^ 2) ((r ^ 2 + r * g + g ^ 2)⁻¹),
      mul_inv_cancel₀ (hTri.ne_zero hTri₀), mul_one]
    ring
  rw [hAlg] at hE
  exact ⟨_, by convert hE using 1; omega⟩

end

end SaariVerification
