import SaariVerification.HorizontalJetChart
import SaariVerification.FiniteTriangleDividedRecurrence
import SaariVerification.FiniteTriangleHorizontal
import SaariVerification.PowerSeriesSignedRootLift

/-!
The divided horizontal Newtonian equations yield the corresponding
position and velocity series through the first exterior force degree.
-/
namespace SaariVerification

open scoped BigOperators PowerSeries
open PowerSeries

universe u

set_option maxHeartbeats 3900000 in
/-- A differential map on the finite jet carries the divided force and
potential identities to power series with the target coefficients. -/
theorem triangle_delayed_divided_series_identities_of_jet_transport {k A F Q : Type*}
    [Field k] [CharZero k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    [CommRing Q] [Algebra k Q]
    (D : Derivation k A A) (z : A) (L N : ℕ)
    (c : (Fin 3 ⊕ Fin 3) → A) (b r : Fin 3 → Aˣ)
    (hSq : ∀ i, (b i : A) ^ 2 = triangleEdgeProduct (c ∘ Sum.inl) (c ∘ Sum.inr) i)
    (g : (Fin 3 ⊕ Fin 3) → A)
    (hForce : let f := Sum.elim (triangleLiftedForce b (c ∘ Sum.inl)) (triangleLiftedForce b (c ∘ Sum.inr))
      ∀ i, D (D (c i)) = z ^ L * f i + z ^ N * g i)
    (U : k)
    (hPotential : (∑ i, (↑(b i)⁻¹ : A)) + z ^ N * (∑ j, (↑(r j)⁻¹ : A)) = z ^ N * algebraMap k A U)
    (ρ : A →ₐ[k] F) (q : A →ₐ[k] Q) (φ : F⟦X⟧ →ₐ[k] Q)
    (π : Q →ₐ[k] F) (Dq : Derivation k Q Q) (δ : Derivation k F F)
    (hSurj : Function.Surjective φ) (hφX : φ X = q z)
    (hπ : ∀ a, π (q a) = ρ a)
    (hRes : ∀ f, π (φ f) = constantCoeff F f)
    (hZero : ∀ f, φ f = 0 ↔ (X : F⟦X⟧) ^ (N + 1) ∣ f)
    (hDq : ∀ a, Dq (q a) = q (D a))
    (hDeriv : ∀ f, Dq (φ f) = q (D (c (.inl 1) - c (.inl 0))) *
      φ (powerSeriesCoefficientDerivation δ f)) :
    let E := powerSeriesCoefficientDerivation δ
    ∃ (p v : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (ell : Fin 3 → F⟦X⟧),
      let rate := v (.inl 1) - v (.inl 0)
      (∀ i, constantCoeff F (p i) = ρ (c i)) ∧
      (∀ i, constantCoeff F (v i) = ρ (D (c i))) ∧
      (∀ i, constantCoeff F (ell i) = ρ (b i : A)) ∧
      (∀ i, ell i ^ 2 = triangleEdgeProduct (p ∘ Sum.inl) (p ∘ Sum.inr) i) ∧
      (∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (p i) - v i) ∧
      (∀ i, (X : F⟦X⟧) ^ (N + 1) ∣ rate * E (v i) -
        (X ^ L * trianglePowerSeriesForce ell p i + C F (ρ (g i)) * X ^ N)) ∧
      (X : F⟦X⟧) ^ (N + 1) ∣ (∑ i, (ell i)⁻¹) +
        C F (∑ j, (ρ (r j : A))⁻¹) * X ^ N - C F (algebraMap k F U) * X ^ N := by
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let x := c (.inl 1) - c (.inl 0)
  have hKer : RingHom.ker π.toRingHom = Ideal.span {q z} := by
    ext a
    obtain ⟨f, rfl⟩ := hSurj a
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf
      have he : constantCoeff F f = 0 := (hRes f).symm.trans hf
      obtain ⟨b, rfl⟩ := PowerSeries.X_dvd_iff.mpr he
      exact ⟨φ b, by rw [map_mul, hφX]⟩
    · rintro ⟨b, hb⟩
      change π (φ f) = 0
      rw [hb, map_mul, ← hφX, hRes, constantCoeff_X, zero_mul]
  choose p hp using fun i => hSurj (q (c i))
  choose v hv using fun i => hSurj (q (D (c i)))
  have hCoeff {a : A} {p : F⟦X⟧} (ha : φ p = q a) : constantCoeff F p = ρ a :=
    (hRes p).symm.trans ((congrArg π ha).trans (hπ a))
  have hLeft : φ ∘ p ∘ Sum.inl = q ∘ c ∘ Sum.inl := funext (fun i => hp (.inl i))
  have hRight : φ ∘ p ∘ Sum.inr = q ∘ c ∘ Sum.inr := funext (fun i => hp (.inr i))
  have hLiftSq (i : Fin 3) :
      (q (b i : A)) ^ 2 = φ (triangleEdgeProduct (p ∘ Sum.inl) (p ∘ Sum.inr) i) := by
    rw [← map_pow, hSq]
    change q.toRingHom (triangleEdgeProduct (c ∘ Sum.inl) (c ∘ Sum.inr) i) =
      φ.toRingHom (triangleEdgeProduct (p ∘ Sum.inl) (p ∘ Sum.inr) i)
    rw [map_triangle_edge_product, map_triangle_edge_product]
    exact (congrArg₂ (fun a b => triangleEdgeProduct a b i) hLeft hRight).symm
  have hRoot (i : Fin 3) : ∃ ell : F⟦X⟧,
      φ ell = q (b i : A) ∧ constantCoeff F ell = ρ (b i : A) ∧
      ell ^ 2 = triangleEdgeProduct (p ∘ Sum.inl) (p ∘ Sum.inr) i := by
    let u := (b i).map q.toMonoidHom
    obtain ⟨ell, he, h0, hSquare⟩ := signed_power_series_square_root_over_jet π φ hSurj hRes
      (triangleEdgeProduct (p ∘ Sum.inl) (p ∘ Sum.inr) i) u (hLiftSq i)
    exact ⟨ell, he, h0.trans (hπ _), hSquare⟩
  choose ell hEll hEll₀ hSquare using hRoot
  have hInv (i : Fin 3) : φ ((ell i)⁻¹) = q (↑(b i)⁻¹ : A) := by
    have hNonzero : constantCoeff F (ell i) ≠ 0 := by
      rw [hEll₀]
      exact ((b i).map ρ.toRingHom.toMonoidHom).ne_zero
    apply ((b i).map q.toMonoidHom).isUnit.mul_left_cancel
    change q (b i : A) * φ ((ell i)⁻¹) = q (b i : A) * q (↑(b i)⁻¹ : A)
    have he := congrArg φ (PowerSeries.mul_inv_cancel (ell i) hNonzero)
    rw [map_mul, hEll, map_one] at he
    rw [he, ← map_mul, Units.mul_inv, map_one]
  have hWeights : (fun j => φ (((ell j)⁻¹) ^ 3)) = fun j => q ((↑(b j)⁻¹ : A) ^ 3) := by
    funext j
    rw [map_pow, map_pow, hInv]
  let f := Sum.elim (triangleLiftedForce b (c ∘ Sum.inl)) (triangleLiftedForce b (c ∘ Sum.inr))
  have hF (i : Fin 3 ⊕ Fin 3) : φ (trianglePowerSeriesForce ell p i) = q (f i) := by
    cases i with
    | inl j =>
      change φ.toRingHom (triangleWeightedForce (fun a => ((ell a)⁻¹) ^ 3) (p ∘ Sum.inl) j) =
        q.toRingHom (triangleWeightedForce (fun a => (↑(b a)⁻¹ : A) ^ 3) (c ∘ Sum.inl) j)
      rw [map_triangle_weighted_force, map_triangle_weighted_force]
      exact congrArg₂ (fun a b => triangleWeightedForce a b j) hWeights hLeft
    | inr j =>
      change φ.toRingHom (triangleWeightedForce (fun a => ((ell a)⁻¹) ^ 3) (p ∘ Sum.inr) j) =
        q.toRingHom (triangleWeightedForce (fun a => (↑(b a)⁻¹ : A) ^ 3) (c ∘ Sum.inr) j)
      rw [map_triangle_weighted_force, map_triangle_weighted_force]
      exact congrArg₂ (fun a b => triangleWeightedForce a b j) hWeights hRight
  have hZ : (q z) ^ (N + 1) = 0 := by
    have he := (hZero ((X : F⟦X⟧) ^ (N + 1))).mpr (dvd_refl _)
    rwa [map_pow, hφX] at he
  have hTop (a : A) : φ (C F (ρ a) * X ^ N) = q (z ^ N * a) := by
    let e := q a - φ (C F (ρ a))
    have he : e ∈ RingHom.ker π.toRingHom := by
      rw [RingHom.mem_ker]
      change π (q a - φ (C F (ρ a))) = 0
      rw [map_sub, hπ, hRes, constantCoeff_C, sub_self]
    rw [hKer, Ideal.mem_span_singleton] at he
    obtain ⟨j, hj⟩ := he
    have hd : e * (q z) ^ N = 0 := by
      calc
        _ = (q z) ^ (N + 1) * j := by rw [hj, pow_succ (q z) N]; ring
        _ = 0 := by rw [hZ, zero_mul]
    change (q a - φ (C F (ρ a))) * (q z) ^ N = 0 at hd
    rw [sub_mul, sub_eq_zero] at hd
    rw [map_mul, map_pow, hφX, map_mul, map_pow]
    exact hd.symm.trans (mul_comm _ _)
  let rate := v (.inl 1) - v (.inl 0)
  have hRate : φ rate = q (D x) := by
    change φ (v (.inl 1) - v (.inl 0)) = q (D (c (.inl 1) - c (.inl 0)))
    rw [map_sub, hv, hv, map_sub D, map_sub]
  refine ⟨p, v, ell, (fun i => hCoeff (hp i)), (fun i => hCoeff (hv i)), hEll₀, hSquare, ?_, ?_, ?_⟩
  · intro i
    apply (hZero _).mp
    rw [map_sub, map_mul, hRate, ← hDeriv, hp, hDq, hv, sub_self]
  · intro i
    apply (hZero _).mp
    rw [map_sub, map_mul, hRate, ← hDeriv, hv, hDq, map_add, map_mul, map_pow, hφX, hF, hTop,
      hForce, map_add, map_mul, map_pow, sub_self]
  · have hExt : ρ (∑ j, (↑(r j)⁻¹ : A)) = ∑ j, (ρ (r j : A))⁻¹ := by
      simp only [map_sum, map_units_inv]
    have hGround : ρ (algebraMap k A U) = algebraMap k F U := ρ.commutes U
    apply (hZero _).mp
    rw [map_sub, map_add, map_sum, ← hExt, ← hGround, hTop, hTop]
    simp only [hInv]
    have he := congrArg q hPotential
    simp only [map_add, map_sum] at he
    exact sub_eq_zero.mpr he

set_option maxHeartbeats 3900000 in
/-- The divided horizontal force and potential equations with an internal force delay lift to
formal identities through the first exterior degree. The physical
derivative retains the series of the moving edge's velocity. -/
theorem horizontal_triangle_delayed_divided_series_identities {k A B : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hCompat : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (L N : ℕ) (hN : 0 < N)
    (c : (Fin 3 ⊕ Fin 3) → A) (b r : Fin 3 → Aˣ)
    (hMoving : IsUnit (D (c (.inl 1) - c (.inl 0))))
    (hSq : ∀ i, (b i : A) ^ 2 = triangleEdgeProduct (c ∘ Sum.inl) (c ∘ Sum.inr) i)
    (g : (Fin 3 ⊕ Fin 3) → A)
    (hForce : let f := Sum.elim (triangleLiftedForce b (c ∘ Sum.inl)) (triangleLiftedForce b (c ∘ Sum.inr))
      ∀ i, D (D (c i)) = z ^ L * f i + z ^ N * g i)
    (U : k)
    (hPotential : (∑ i, (↑(b i)⁻¹ : A)) + z ^ N * (∑ j, (↑(r j)⁻¹ : A)) = z ^ N * algebraMap k A U) :
    let K := IsLocalRing.ResidueField A
    let ρ := IsLocalRing.residue A
    let δ : Derivation k K K := (ρ (D (c (.inl 1) - c (.inl 0))))⁻¹ • d
    let E := powerSeriesCoefficientDerivation δ
    ∃ (p v : (Fin 3 ⊕ Fin 3) → K⟦X⟧) (ell : Fin 3 → K⟦X⟧),
      let rate := v (.inl 1) - v (.inl 0)
      (∀ i, constantCoeff K (p i) = ρ (c i)) ∧
      (∀ i, constantCoeff K (v i) = ρ (D (c i))) ∧
      (∀ i, constantCoeff K (ell i) = ρ (b i : A)) ∧
      (∀ i, ell i ^ 2 = triangleEdgeProduct (p ∘ Sum.inl) (p ∘ Sum.inr) i) ∧
      (∀ i, (X : K⟦X⟧) ^ (N + 1) ∣ rate * E (p i) - v i) ∧
      (∀ i, (X : K⟦X⟧) ^ (N + 1) ∣ rate * E (v i) -
        (X ^ L * trianglePowerSeriesForce ell p i + C K (ρ (g i)) * X ^ N)) ∧
      (X : K⟦X⟧) ^ (N + 1) ∣ (∑ i, (ell i)⁻¹) +
        C K (∑ j, (ρ (r j : A))⁻¹) * X ^ N - C K (algebraMap k K U) * X ^ N := by
  intro K ρ δ E
  let x := c (.inl 1) - c (.inl 0)
  let I := Ideal.span {z ^ (N + 1)}
  let Q := A ⧸ I
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨π, φ, Dq, hSurj, hφX, -, hπ, -, hRes, hZero, hDq, hDeriv⟩ :=
    horizontal_jet_power_series_chart (B := B) D d hCompat hDim hz hDz (N + 1) (by omega) x hMoving
  let residue : A →ₐ[k] K := {toRingHom := ρ, commutes' := fun _ => rfl}
  exact triangle_delayed_divided_series_identities_of_jet_transport D z L N c b r hSq g hForce U hPotential
    residue q φ π Dq δ hSurj hφX hπ hRes hZero hDq hDeriv

set_option maxHeartbeats 3900000 in
/-- The critical divided horizontal force and potential equations lift to
formal identities through the first exterior degree. The physical
derivative retains the series of the moving edge's velocity. -/
theorem horizontal_triangle_divided_series_identities {k A B : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hCompat : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (N : ℕ) (hN : 0 < N)
    (c : (Fin 3 ⊕ Fin 3) → A) (b r : Fin 3 → Aˣ)
    (hMoving : IsUnit (D (c (.inl 1) - c (.inl 0))))
    (hSq : ∀ i, (b i : A) ^ 2 = triangleEdgeProduct (c ∘ Sum.inl) (c ∘ Sum.inr) i)
    (g : (Fin 3 ⊕ Fin 3) → A)
    (hForce : let f := Sum.elim (triangleLiftedForce b (c ∘ Sum.inl)) (triangleLiftedForce b (c ∘ Sum.inr))
      ∀ i, D (D (c i)) = f i + z ^ N * g i)
    (U : k)
    (hPotential : (∑ i, (↑(b i)⁻¹ : A)) + z ^ N * (∑ j, (↑(r j)⁻¹ : A)) = z ^ N * algebraMap k A U) :
    let K := IsLocalRing.ResidueField A
    let ρ := IsLocalRing.residue A
    let δ : Derivation k K K := (ρ (D (c (.inl 1) - c (.inl 0))))⁻¹ • d
    let E := powerSeriesCoefficientDerivation δ
    ∃ (p v : (Fin 3 ⊕ Fin 3) → K⟦X⟧) (ell : Fin 3 → K⟦X⟧),
      let rate := v (.inl 1) - v (.inl 0)
      (∀ i, constantCoeff K (p i) = ρ (c i)) ∧
      (∀ i, constantCoeff K (v i) = ρ (D (c i))) ∧
      (∀ i, constantCoeff K (ell i) = ρ (b i : A)) ∧
      (∀ i, ell i ^ 2 = triangleEdgeProduct (p ∘ Sum.inl) (p ∘ Sum.inr) i) ∧
      (∀ i, (X : K⟦X⟧) ^ (N + 1) ∣ rate * E (p i) - v i) ∧
      (∀ i, (X : K⟦X⟧) ^ (N + 1) ∣ rate * E (v i) -
        (trianglePowerSeriesForce ell p i + C K (ρ (g i)) * X ^ N)) ∧
      (X : K⟦X⟧) ^ (N + 1) ∣ (∑ i, (ell i)⁻¹) +
        C K (∑ j, (ρ (r j : A))⁻¹) * X ^ N - C K (algebraMap k K U) * X ^ N := by
  have hForce' : let f := Sum.elim (triangleLiftedForce b (c ∘ Sum.inl)) (triangleLiftedForce b (c ∘ Sum.inr))
      ∀ i, D (D (c i)) = z ^ (0 : ℕ) * f i + z ^ N * g i := by
    simpa only [pow_zero, one_mul] using hForce
  simpa only [pow_zero, one_mul] using
    horizontal_triangle_delayed_divided_series_identities (B := B) D d hCompat hDim hz hDz 0 N hN
      c b r hMoving hSq g hForce' U hPotential

/-- Extract the two endpoint terms and the lower-degree convolution
from a timed coefficient identity modulo a specified power. -/
theorem power_series_timed_derivative_coefficient {k F : Type*}
    [CommRing k] [Field F] [Algebra k F] (D : Derivation k F F)
    (rate f g : F⟦X⟧) (n N : ℕ) (hn : n + 1 < N)
    (he : (X : F⟦X⟧) ^ N ∣ rate * powerSeriesCoefficientDerivation D f - g) :
    coeff F 0 rate * D (coeff F (n + 1) f) + coeff F (n + 1) rate * D (coeff F 0 f) +
      (∑ j ∈ Finset.range n, coeff F (j + 1) rate * D (coeff F (n - j) f)) =
      coeff F (n + 1) g := by
  have hz := PowerSeries.X_pow_dvd_iff.mp he (n + 1) hn
  rw [map_sub, sub_eq_zero, powerSeries_coeff_product_endpoints] at hz
  simpa only [powerSeriesCoefficientDerivation_coeff] using hz

end SaariVerification
