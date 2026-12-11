import SaariVerification.FiniteTrueTriangleCritical
import SaariVerification.PowerSeriesSignedRootLift
import SaariVerification.PowerSeriesCoefficientDerivation

namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

/-- The series representatives of a finite weighted balance can be
chosen to satisfy it exactly, with the needed exterior coefficients
unchanged through degree `e`. -/
theorem exact_weighted_potential_of_finite_jet {F : Type*} [Field F]
    (s e : ℕ) (interior exterior total : F⟦X⟧)
    (h : (X : F⟦X⟧) ^ (s + e + 1) ∣ interior + X ^ s * exterior - X ^ s * total) :
    ∃ extended : F⟦X⟧, interior + X ^ s * extended = X ^ s * total ∧
      ∀ n, n ≤ e → coeff F n extended = coeff F n exterior := by
  obtain ⟨tail, hTail⟩ := h
  refine ⟨exterior - X ^ (e + 1) * tail, ?_, ?_⟩
  · rw [mul_sub, ← mul_assoc, ← pow_add, show s + (e + 1) = s + e + 1 by omega]
    linear_combination hTail
  · intro n hn
    rw [map_sub, coeff_X_pow_mul', if_neg (by omega : ¬e + 1 ≤ n), sub_zero]

/-- Internal divided force in the order true plus, large plus, true
minus, and divided nontrue minus. The length arguments are already
inverted. This expression works unchanged in the source ring and in
each target jet. -/
def trueTriangleDividedInteriorForce {A : Type*} [CommRing A] (z : A) (g j δ : ℕ)
    (p : Fin 4 → A) (v : Fin 3 → A) : Fin 4 → A :=
  let a := 2 * g
  ![z ^ j * triangleInteriorRelativeForce z g (z ^ a * p 0) (p 1) (v 0) (v 1) (v 2),
    z ^ δ * triangleInteriorRelativeForce z g (p 1) (z ^ a * p 0) (v 1) (v 0) (v 2),
    z ^ δ * triangleInteriorRelativeForce z g (p 2) (z ^ a * p 3) (v 0) (v 1) (v 2),
    z ^ j * triangleInteriorRelativeForce z g (z ^ a * p 3) (p 2) (v 1) (v 0) (v 2)]

theorem map_trueTriangleDividedInteriorForce {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (z : A) (g j δ : ℕ) (p : Fin 4 → A) (v : Fin 3 → A) (i : Fin 4) :
    f (trueTriangleDividedInteriorForce z g j δ p v i) =
      trueTriangleDividedInteriorForce (f z) g j δ (f ∘ p) (f ∘ v) i := by
  fin_cases i <;>
    simp [trueTriangleDividedInteriorForce, triangleInteriorRelativeForce, map_mul, map_pow, map_ofNat]

private theorem map_reciprocal_of_unit_jet {k A F Q : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    [CommRing Q] [Algebra k Q]
    (q : A →ₐ[k] Q) (φ : F⟦X⟧ →ₐ[k] Q) (u : Aˣ) (l : F⟦X⟧)
    (hu : φ l = q (u : A)) (hLead : constantCoeff F l ≠ 0) :
    φ l⁻¹ = q (↑u⁻¹ : A) := by
  apply (u.map q.toMonoidHom).isUnit.mul_left_cancel
  change q (u : A) * φ l⁻¹ = q (u : A) * q (↑u⁻¹ : A)
  have hInv := congrArg φ (PowerSeries.mul_inv_cancel l hLead)
  rw [map_mul, hu, map_one] at hInv
  rw [hInv, ← map_mul, Units.mul_inv, map_one]

set_option maxHeartbeats 8500000 in
/-- Lift the exact weighted balance and divided Newton equations to
series through the degree needed for an exterior potential pole. -/
theorem finite_true_triangle_divided_series_of_jet_transport {k A F Q : Type*}
    [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Field F] [Algebra k F] [CommRing Q] [Algebra k Q]
    (D : Derivation k A A) (z : A) (m s t e : ℕ) (hst : t < s)
    (hTime : 3 * s + 2 * (s - t) < 2 * m) (he : e ≤ 2 * (s - t))
    (c exteriorForce : Fin 4 → A) (b outsideLength : Fin 3 → Aˣ) (U : k)
    (hSquareP : (b 0 : A) ^ 2 = c 0 * c 2)
    (hSquareH : (b 1 : A) ^ 2 = c 1 * c 3)
    (hSquareR : (b 2 : A) ^ 2 =
      (c 1 - z ^ (2 * (s - t)) * c 0) * (z ^ (2 * (s - t)) * c 3 - c 2))
    (hForce : let j := 2 * m - (3 * s + 2 * (s - t))
      let δ := 2 * m - 3 * s
      let d : Fin 4 → ℕ := ![2 * (s - t), 0, 2 * t, 2 * s]
      ∀ i, D (D (c i)) =
        trueTriangleDividedInteriorForce z (s - t) j δ c (fun a => ↑(b a)⁻¹) i +
          z ^ (2 * m - d i) * exteriorForce i)
    (hPotential : let n : Fin 3 → ℕ := ![s, s, t]
      (∑ i, z ^ (s - n i) * (↑(b i)⁻¹ : A)) + z ^ s * (∑ i, (↑(outsideLength i)⁻¹ : A)) =
        z ^ s * algebraMap k A U)
    (ρ : A →ₐ[k] F) (q : A →ₐ[k] Q) (φ : F⟦X⟧ →ₐ[k] Q)
    (π : Q →ₐ[k] F) (Dq : Derivation k Q Q) (d : Derivation k F F)
    (hSurj : Function.Surjective φ) (hφX : φ X = q z)
    (hπ : ∀ a, π (q a) = ρ a)
    (hRes : ∀ p, π (φ p) = constantCoeff F p)
    (hZero : ∀ p, φ p = 0 ↔ (X : F⟦X⟧) ^ (s + e + 1) ∣ p)
    (hDq : ∀ a, Dq (q a) = q (D a))
    (hDeriv : ∀ p, Dq (φ p) = q (D (c 1)) * φ (powerSeriesCoefficientDerivation d p)) :
    let ds := powerSeriesCoefficientDerivation d
    let n : Fin 3 → ℕ := ![s, s, t]
    let j := 2 * m - (3 * s + 2 * (s - t))
    let δ := 2 * m - 3 * s
    ∃ (p v : Fin 4 → F⟦X⟧) (ell ext : Fin 3 → F⟦X⟧) (exterior : F⟦X⟧),
      (∀ i, φ (p i) = q (c i)) ∧ (∀ i, φ (v i) = q (D (c i))) ∧
      (∀ i, constantCoeff F (p i) = ρ (c i)) ∧
      (∀ i, constantCoeff F (v i) = ρ (D (c i))) ∧
      (∀ i, constantCoeff F (ell i) = ρ (b i : A)) ∧
      (∀ i, φ (ext i) = q (outsideLength i : A)) ∧
      ell 0 ^ 2 = p 0 * p 2 ∧ ell 1 ^ 2 = p 1 * p 3 ∧
      ell 2 ^ 2 = (p 1 - X ^ (2 * (s - t)) * p 0) * (X ^ (2 * (s - t)) * p 3 - p 2) ∧
      (∀ i, (X : F⟦X⟧) ^ (s + e + 1) ∣ v 1 * ds (p i) - v i) ∧
      (∀ i, (X : F⟦X⟧) ^ (s + e + 1) ∣ v 1 * ds (v i) -
        trueTriangleDividedInteriorForce X (s - t) j δ p (fun a => (ell a)⁻¹) i) ∧
      (∀ l, l ≤ e → coeff F l exterior = coeff F l (∑ i, (ext i)⁻¹)) ∧
      (∑ i, X ^ (s - n i) * (ell i)⁻¹) + X ^ s * exterior = X ^ s * C F (algebraMap k F U) := by
  intro ds n j δ
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let a := 2 * (s - t)
  choose p hp using fun i => hSurj (q (c i))
  choose v hv using fun i => hSurj (q (D (c i)))
  choose ext hExt using fun i => hSurj (q (outsideLength i : A))
  have hCoeff {x : A} {p : F⟦X⟧} (hp : φ p = q x) : constantCoeff F p = ρ x :=
    (hRes p).symm.trans ((congrArg π hp).trans (hπ x))
  let sq : Fin 3 → F⟦X⟧ := ![p 0 * p 2, p 1 * p 3,
    (p 1 - X ^ a * p 0) * (X ^ a * p 3 - p 2)]
  have hLiftSq (i : Fin 3) : (q (b i : A)) ^ 2 = φ (sq i) := by
    fin_cases i
    · change (q (b 0 : A)) ^ 2 = φ (p 0 * p 2)
      rw [← map_pow, hSquareP, map_mul, map_mul, hp, hp]
    · change (q (b 1 : A)) ^ 2 = φ (p 1 * p 3)
      rw [← map_pow, hSquareH, map_mul, map_mul, hp, hp]
    · change (q (b 2 : A)) ^ 2 =
        φ ((p 1 - X ^ a * p 0) * (X ^ a * p 3 - p 2))
      rw [← map_pow, hSquareR]
      simp only [a, map_mul, map_sub, map_pow, hp, hφX]
  have hRoot (i : Fin 3) : ∃ l : F⟦X⟧, φ l = q (b i : A) ∧
      constantCoeff F l = ρ (b i : A) ∧ l ^ 2 = sq i := by
    let u := (b i).map q.toMonoidHom
    obtain ⟨l, hl, hConst, hSq⟩ :=
      signed_power_series_square_root_over_jet π φ hSurj hRes (sq i) u (hLiftSq i)
    exact ⟨l, hl, hConst.trans (hπ _), hSq⟩
  choose ell hEll hEll₀ hSquare using hRoot
  have hInv (i : Fin 3) : φ ((ell i)⁻¹) = q (↑(b i)⁻¹ : A) :=
    map_reciprocal_of_unit_jet q φ (b i) (ell i) (hEll i) (by
      rw [hEll₀]
      exact ((b i).map ρ.toRingHom.toMonoidHom).ne_zero)
  have hExtInv (i : Fin 3) : φ ((ext i)⁻¹) = q (↑(outsideLength i)⁻¹ : A) :=
    map_reciprocal_of_unit_jet q φ (outsideLength i) (ext i) (hExt i) (by
      rw [hCoeff (hExt i)]
      exact ((outsideLength i).map ρ.toRingHom.toMonoidHom).ne_zero)
  have hForceMap (i : Fin 4) :
      φ (trueTriangleDividedInteriorForce X (s - t) j δ p (fun a => (ell a)⁻¹) i) =
        q (trueTriangleDividedInteriorForce z (s - t) j δ c (fun a => ↑(b a)⁻¹) i) := by
    change φ.toRingHom _ = q.toRingHom _
    rw [map_trueTriangleDividedInteriorForce, map_trueTriangleDividedInteriorForce]
    rw [show φ.toRingHom X = q.toRingHom z from hφX]
    rw [show φ.toRingHom ∘ p = q.toRingHom ∘ c from funext hp]
    rw [show φ.toRingHom ∘ (fun a => (ell a)⁻¹) =
      q.toRingHom ∘ (fun a => ↑(b a)⁻¹) from funext hInv]
  let orders : Fin 4 → ℕ := ![a, 0, 2 * t, 2 * s]
  have hExteriorOrder (i : Fin 4) : s + e + 1 ≤ 2 * m - orders i := by
    have hi : orders i ≤ 2 * s := by fin_cases i <;> dsimp [orders, a] <;> omega
    omega
  have hExteriorZero (i : Fin 4) : (q z) ^ (2 * m - orders i) = 0 := by
    rw [← hφX, ← map_pow]
    exact (hZero _).mpr (pow_dvd_pow _ (hExteriorOrder i))
  let internal : F⟦X⟧ := ∑ i, X ^ (s - n i) * (ell i)⁻¹
  let outside : F⟦X⟧ := ∑ i, (ext i)⁻¹
  have hGround : φ (C F (algebraMap k F U)) = q (algebraMap k A U) := by
    rw [← PowerSeries.algebraMap_apply, φ.commutes, q.commutes]
  have hBalance : (X : F⟦X⟧) ^ (s + e + 1) ∣
      internal + X ^ s * outside - X ^ s * C F (algebraMap k F U) := by
    apply (hZero _).mp
    have h := congrArg q hPotential
    simp only [map_add, map_sum, map_mul, map_pow] at h
    simp only [internal, outside, map_sub, map_add, map_mul, map_sum, map_pow,
      hφX, hInv, hExtInv, hGround]
    exact sub_eq_zero.mpr h
  obtain ⟨exterior, hExact, hCoefficients⟩ :=
    exact_weighted_potential_of_finite_jet s e internal outside (C F (algebraMap k F U)) hBalance
  refine ⟨p, v, ell, ext, exterior, hp, hv, fun i => hCoeff (hp i), fun i => hCoeff (hv i), hEll₀,
    hExt, hSquare 0, hSquare 1, hSquare 2, ?_, ?_, hCoefficients, hExact⟩
  · intro i
    apply (hZero _).mp
    rw [map_sub, map_mul, hv, ← hDeriv, hp, hDq, hv, sub_self]
  · intro i
    apply (hZero _).mp
    rw [map_sub, map_mul, hv, ← hDeriv, hv, hDq, hForceMap]
    have hF : D (D (c i)) = trueTriangleDividedInteriorForce z (s - t) j δ c
        (fun a => ↑(b a)⁻¹) i + z ^ (2 * m - orders i) * exteriorForce i := hForce i
    rw [hF, map_add, map_mul, map_pow, hExteriorZero, zero_mul, add_zero, sub_self]

/-- If a series maps to an exact uniformizer multiple in the jet,
its coefficient at that order is the residue of the multiplier. -/
theorem powerSeries_coeff_of_uniformizer_jet {k A F Q : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    [CommRing Q] [Algebra k Q]
    (z a : A) (N e : ℕ) (he : e < N) (p : F⟦X⟧)
    (ρ : A →ₐ[k] F) (q : A →ₐ[k] Q) (φ : F⟦X⟧ →ₐ[k] Q) (π : Q →ₐ[k] F)
    (hSurj : Function.Surjective φ) (hφX : φ X = q z)
    (hπ : ∀ a, π (q a) = ρ a) (hRes : ∀ p, π (φ p) = constantCoeff F p)
    (hZero : ∀ p, φ p = 0 ↔ (X : F⟦X⟧) ^ N ∣ p)
    (hValue : φ p = q (z ^ e * a)) : coeff F e p = ρ a := by
  obtain ⟨tail, hTail⟩ := hSurj (q a)
  have hLead : constantCoeff F tail = ρ a := (hRes tail).symm.trans ((congrArg π hTail).trans (hπ a))
  have hDiff : (X : F⟦X⟧) ^ N ∣ p - X ^ e * tail := by
    apply (hZero _).mp
    rw [map_sub, hValue, map_mul, map_pow, map_mul, map_pow, hφX, hTail, sub_self]
  have hCoeff := (PowerSeries.X_pow_dvd_iff.mp hDiff) e he
  rw [map_sub, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, hLead] at hCoeff
  exact sub_eq_zero.mp hCoeff

/-- The first paired exterior correction survives finite-jet transport.
At the relevant order it adds to the single exterior reciprocal. -/
theorem finite_true_triangle_exterior_coefficient_of_jet {k A F Q : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    [CommRing Q] [Algebra k Q]
    (z c : A) (N e : ℕ) (he : e < N)
    (u : Fin 3 → Aˣ) (ext : Fin 3 → F⟦X⟧) (exterior : F⟦X⟧)
    (hPair : (↑(u 0)⁻¹ : A) + ↑(u 1)⁻¹ = z ^ e * c)
    (hCoefficient : coeff F e exterior = coeff F e (∑ i, (ext i)⁻¹))
    (ρ : A →ₐ[k] F) (q : A →ₐ[k] Q) (φ : F⟦X⟧ →ₐ[k] Q) (π : Q →ₐ[k] F)
    (hSurj : Function.Surjective φ) (hφX : φ X = q z)
    (hπ : ∀ a, π (q a) = ρ a) (hRes : ∀ p, π (φ p) = constantCoeff F p)
    (hZero : ∀ p, φ p = 0 ↔ (X : F⟦X⟧) ^ N ∣ p)
    (hExt : ∀ i, φ (ext i) = q (u i : A)) :
    coeff F e exterior = ρ c + coeff F e ((ext 2)⁻¹) := by
  have hInv (i : Fin 3) : φ ((ext i)⁻¹) = q (↑(u i)⁻¹ : A) :=
    map_reciprocal_of_unit_jet q φ (u i) (ext i) (hExt i) (by
      rw [← hRes, hExt, hπ]
      exact ((u i).map ρ.toRingHom.toMonoidHom).ne_zero)
  have hValue : φ ((ext 0)⁻¹ + (ext 1)⁻¹) = q (z ^ e * c) := by
    rw [map_add, hInv, hInv, ← map_add, hPair]
  have hPaired := powerSeries_coeff_of_uniformizer_jet z c N e he
    ((ext 0)⁻¹ + (ext 1)⁻¹) ρ q φ π hSurj hφX hπ hRes hZero hValue
  rw [hCoefficient, Fin.sum_univ_three, map_add, hPaired]

/-- Put the exact divisor-ring Newton equations in the vector form
used by the finite-jet transport. -/
theorem finite_true_triangle_divided_acceleration_system {k A F : Type*}
    [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    (D : Derivation k A A) {z : A} (hz : f z ≠ 0) (hDz : D z = 0)
    (m s t : ℕ) (hst : t < s) (hGap : 3 * s + 2 * (s - t) < 2 * m)
    (hD : ∀ p, f (D p) = f z ^ m * Dtime (f p))
    (b : Fin 3 → Aˣ) (c exterior : Fin 4 → A) :
    let a := 2 * (s - t)
    let j := 2 * m - (3 * s + a)
    let δ := 2 * m - 3 * s
    let d : Fin 4 → ℕ := ![a, 0, 2 * t, 2 * s]
    let r₁ := f z ^ s * f (b 0 : A)
    let r₂ := f z ^ s * f (b 1 : A)
    let r₃ := f z ^ t * f (b 2 : A)
    let px := f z ^ a * f (c 0)
    let qx := f (c 1)
    let py := f z ^ (2 * t) * f (c 2)
    let qy := f z ^ (2 * s) * f (c 3)
    Dtime (Dtime px) = triangleRelativeNewtonForce px qx r₁ r₂ r₃ (f (exterior 0)) →
    Dtime (Dtime qx) = triangleRelativeNewtonForce qx px r₂ r₁ r₃ (f (exterior 1)) →
    Dtime (Dtime py) = triangleRelativeNewtonForce py qy r₁ r₂ r₃ (f (exterior 2)) →
    Dtime (Dtime qy) = triangleRelativeNewtonForce qy py r₂ r₁ r₃ (f (exterior 3)) →
    ∀ i, D (D (c i)) = trueTriangleDividedInteriorForce z (s - t) j δ c
      (fun i => ↑(b i)⁻¹) i + z ^ (2 * m - d i) * exterior i := by
  intro a j δ d r₁ r₂ r₃ px qx py qy hP hH hB hQ i
  obtain ⟨hAP, hAH, hAB, hAQ⟩ := finite_true_triangle_divided_accelerations
    f hf Dtime D hz hDz m s t hst hGap hD (b 0) (b 1) (b 2) (c 0) (c 1) (c 2) (c 3)
    (exterior 0) (exterior 1) (exterior 2) (exterior 3) hP hH hB hQ
  have hδ : j + a = δ := by dsimp only [j, δ, a]; omega
  rw [show 2 * m - (3 * s + 2 * (s - t)) + 2 * (s - t) = δ from hδ] at hAH hAB
  fin_cases i
  · exact hAP
  · exact hAH
  · exact hAB
  · exact hAQ

/-- Recover the leading exterior potential directly from the signed
residues, independently of the chosen series representatives. -/
theorem finite_true_triangle_exterior_constant_coeff_of_jet {k A F Q : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    [CommRing Q] [Algebra k Q]
    (u : Fin 3 → Aˣ) (ext : Fin 3 → F⟦X⟧) (exterior : F⟦X⟧)
    (ρ : A →ₐ[k] F) (q : A →ₐ[k] Q) (φ : F⟦X⟧ →ₐ[k] Q) (π : Q →ₐ[k] F)
    (hπ : ∀ a, π (q a) = ρ a) (hRes : ∀ p, π (φ p) = constantCoeff F p)
    (hExt : ∀ i, φ (ext i) = q (u i : A))
    (hCoeff : coeff F 0 exterior = coeff F 0 (∑ i, (ext i)⁻¹)) :
    coeff F 0 exterior = ∑ i, (ρ (u i : A))⁻¹ := by
  have hLeading (i : Fin 3) : constantCoeff F (ext i) = ρ (u i : A) :=
    (hRes _).symm.trans ((congrArg π (hExt i)).trans (hπ _))
  rw [hCoeff, coeff_zero_eq_constantCoeff, map_sum]
  simp only [constantCoeff_inv, hLeading]

/-- Lift the center components to the same moving clock. Their exterior
accelerations vanish in a jet shorter than the exterior force order. -/
theorem finite_true_triangle_center_series_of_jet_transport {k A F Q : Type*}
    [Field k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    [CommRing Q] [Algebra k Q]
    (D : Derivation k A A) (z clock : A) (N m : ℕ) (hOrder : N ≤ 2 * m)
    (center outside : Fin 2 → A)
    (hForce : ∀ i, D (D (center i)) = z ^ (2 * m) * outside i)
    (ρ : A →ₐ[k] F) (q : A →ₐ[k] Q) (φ : F⟦X⟧ →ₐ[k] Q) (π : Q →ₐ[k] F)
    (Dq : Derivation k Q Q) (d : Derivation k F F) (rate : F⟦X⟧)
    (hSurj : Function.Surjective φ) (hφX : φ X = q z)
    (hπ : ∀ a, π (q a) = ρ a) (hRes : ∀ p, π (φ p) = constantCoeff F p)
    (hZero : ∀ p, φ p = 0 ↔ (X : F⟦X⟧) ^ N ∣ p)
    (hDq : ∀ a, Dq (q a) = q (D a))
    (hDeriv : ∀ p, Dq (φ p) = q (D clock) * φ (powerSeriesCoefficientDerivation d p))
    (hRate : φ rate = q (D clock)) :
    let ds := powerSeriesCoefficientDerivation d
    ∃ (p v : Fin 2 → F⟦X⟧),
      (∀ i, φ (p i) = q (center i)) ∧
      (∀ i, constantCoeff F (p i) = ρ (center i)) ∧
      (∀ i, constantCoeff F (v i) = ρ (D (center i))) ∧
      (∀ i, (X : F⟦X⟧) ^ N ∣ rate * ds (p i) - v i) ∧
      (∀ i, (X : F⟦X⟧) ^ N ∣ rate * ds (v i)) := by
  intro ds
  choose p hp using fun i => hSurj (q (center i))
  choose v hv using fun i => hSurj (q (D (center i)))
  have hLead {a : A} {p : F⟦X⟧} (hp : φ p = q a) :
      constantCoeff F p = ρ a := (hRes p).symm.trans ((congrArg π hp).trans (hπ a))
  have hz : (q z) ^ (2 * m) = 0 := by
    rw [← hφX, ← map_pow]
    exact (hZero _).mpr (pow_dvd_pow _ hOrder)
  refine ⟨p, v, hp, fun i => hLead (hp i), fun i => hLead (hv i), ?_, ?_⟩
  · intro i
    apply (hZero _).mp
    rw [map_sub, map_mul, hRate, ← hDeriv, hp, hDq, hv, sub_self]
  · intro i
    apply (hZero _).mp
    rw [map_mul, hRate, ← hDeriv, hv, hDq, hForce, map_mul, map_pow, hz, zero_mul]

/-- With exact center and divided-position lifts, the unpaired exterior
signed length can be lifted by its squared equation. This changes none
of the reciprocal coefficients visible in the original jet. -/
theorem finite_true_triangle_single_exterior_lift_of_centers {k A F Q : Type*}
    [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Field F] [Algebra k F] [CommRing Q] [Algebra k Q]
    (z x y : A) (g s t N : ℕ) (a : k) (c : Fin 4 → A) (u : Aˣ)
    (hSquare : (u : A) ^ 2 =
      (x + algebraMap k A a * (z ^ (2 * g) * c 0 - c 1 - c 1)) *
      (y + algebraMap k A a * (z ^ (2 * t) * c 2 - z ^ (2 * s) * c 3 - z ^ (2 * s) * c 3)))
    (p : Fin 4 → F⟦X⟧) (xSeries ySeries original : F⟦X⟧)
    (ρ : A →ₐ[k] F) (q : A →ₐ[k] Q) (φ : F⟦X⟧ →ₐ[k] Q) (π : Q →ₐ[k] F)
    (hSurj : Function.Surjective φ) (hφX : φ X = q z)
    (hπ : ∀ a, π (q a) = ρ a) (hRes : ∀ p, π (φ p) = constantCoeff F p)
    (hZero : ∀ p, φ p = 0 ↔ (X : F⟦X⟧) ^ N ∣ p)
    (hP : ∀ i, φ (p i) = q (c i))
    (hX : φ xSeries = q x) (hY : φ ySeries = q y) (hOriginal : φ original = q (u : A)) :
    let S :=
      (xSeries + C F (algebraMap k F a) * (X ^ (2 * g) * p 0 - p 1 - p 1)) *
      (ySeries + C F (algebraMap k F a) * (X ^ (2 * t) * p 2 - X ^ (2 * s) * p 3 - X ^ (2 * s) * p 3))
    ∃ r : F⟦X⟧, r ^ 2 = S ∧ coeff F 0 r = ρ (u : A) ∧
      ∀ n, n < N → coeff F n r⁻¹ = coeff F n original⁻¹ := by
  intro S
  letI : CharZero F := Algebra.charZero_of_charZero k F
  have hGround : φ (C F (algebraMap k F a)) = q (algebraMap k A a) := by
    rw [← PowerSeries.algebraMap_apply, φ.commutes, q.commutes]
  have hSquareJet : (q (u : A)) ^ 2 = φ S := by
    rw [← map_pow, hSquare]
    simp only [S, map_add, map_sub, map_mul, map_pow, hGround, hP, hX, hY, hφX]
  obtain ⟨r, hr, hConst, hSignedSquare⟩ :=
    signed_power_series_square_root_over_jet π φ hSurj hRes S (u.map q.toMonoidHom) hSquareJet
  have hConst' : constantCoeff F r = ρ (u : A) := hConst.trans (hπ _)
  have hOrigConst : constantCoeff F original = ρ (u : A) :=
    (hRes original).symm.trans ((congrArg π hOriginal).trans (hπ _))
  have hNonzero : ρ (u : A) ≠ 0 := (u.map ρ.toRingHom.toMonoidHom).ne_zero
  have hInv := map_reciprocal_of_unit_jet q φ u r hr (hConst'.trans_ne hNonzero)
  have hInvOrig := map_reciprocal_of_unit_jet q φ u original hOriginal
    (hOrigConst.trans_ne hNonzero)
  have hDifference : (X : F⟦X⟧) ^ N ∣ r⁻¹ - original⁻¹ := by
    apply (hZero _).mp
    rw [map_sub, hInv, hInvOrig, sub_self]
  refine ⟨r, hSignedSquare, ?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff, hConst']
  · intro n hn
    exact sub_eq_zero.mp (by simpa only [map_sub] using (PowerSeries.X_pow_dvd_iff.mp hDifference) n hn)

end SaariVerification
