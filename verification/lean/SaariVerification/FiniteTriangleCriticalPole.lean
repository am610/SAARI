import SaariVerification.FiniteTriangleCriticalFunctionField
import SaariVerification.FiniteTriangleCriticalNormalizedPole
import SaariVerification.NormalizedSimpleRootForce
import SaariVerification.RationalFunctionFieldFinite

/-!
The critical scalar equations and exterior geometry give an exterior
potential pole in the ambient affine function field.
-/
namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

/-- Local data at a single exterior collision of the divided triangle.
The same place makes the leading internal data regular, exposes the
exterior potential pole, and bounds the exterior force. -/
structure CriticalTriangleExteriorPlace {k F : Type*} [Field k] [Field F] [Algebra k F]
    (D : Derivation k F F) (h l u : F) (r : Fin 3 → F) where
  ring : Subring F
  dvr : IsDiscreteValuationRing ring
  fraction : IsFractionRing ring F
  ground : ∀ c : k, algebraMap k F c ∈ ring
  large_mem : h ∈ ring
  small_mem : l ∈ ring
  rate : ringˣ
  rate_eq : ((rate : ring) : F) = D h
  small_velocity_mem : D l ∈ ring
  scale : ringˣ
  scale_eq : ((scale : ring) : F) = u
  edge : Fin 3
  lengths : Fin 3 → ring
  length_eq : ∀ j, (lengths j : F) = r j
  edge_nonunit : ¬IsUnit (lengths edge)
  other_units : ∀ j, j ≠ edge → IsUnit (lengths j)
  potential_pole : (∑ j, (r j)⁻¹) ∉ ring
  z : ring
  irreducible_z : Irreducible z
  order : ℕ
  regular : ∀ a : ring, (z : F) ^ order * D (a : F) ∈ ring
  speed : ringˣ
  transverse : (z : F) ^ order * D (z : F) = ((speed : ring) : F)
  force_bound : (z : F) ^ (2 * (order + 1)) * (r edge ^ 3)⁻¹ ∈ ring

set_option maxHeartbeats 1500000 in
/-- Constant circular shapes and signed ratios make the leading positions
and velocities regular at the selected exterior place. -/
theorem CriticalTriangleExteriorPlace.regular_triangle_data_of_constant_shape
    {k F : Type u} [Field k] [IsAlgClosed k] [Field F] [CharZero F] [Algebra k F]
    {a b : F} {r : Fin 3 → F} (D : Derivation k F F) (β : Fin 3 → F)
    (P : CriticalTriangleExteriorPlace D a b (β 0) r)
    (hD : D ≠ 0) (hDim : Algebra.trdeg k F ≤ 1)
    (x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0) (hRatios : ∀ i, D (β i / β 0) = 0)
    (p : Fin 3 → k) (hColumn : ∀ i, x i = a * algebraMap k F (p i))
    (hb : b ≠ 0) (hShapeY : ∀ i, D (y i / b) = 0) :
    (∀ i, x i ∈ P.ring ∧ y i ∈ P.ring) ∧
    (∀ i, D (x i) ∈ P.ring ∧ D (y i) ∈ P.ring) ∧
    ∃ u : Fin 3 → P.ringˣ, ∀ i, ((u i : P.ring) : F) = β i := by
  have hOtherColumn (i : Fin 3) : ∃ q : k, y i = b * algebraMap k F q := by
    obtain ⟨q, hq⟩ := derivation_constants_of_trdeg_le_one D hD hDim (hShapeY i)
    refine ⟨q, ?_⟩
    rw [hq, mul_div_cancel₀ _ hb]
  choose q hq using hOtherColumn
  refine ⟨(fun i => ?_), (fun i => ?_), ?_⟩
  · rw [hColumn, hq]
    exact ⟨P.ring.mul_mem P.large_mem (P.ground _), P.ring.mul_mem P.small_mem (P.ground _)⟩
  · rw [hColumn, hq, D.leibniz, D.leibniz, D.map_algebraMap, D.map_algebraMap,
      smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul, smul_eq_mul, ← P.rate_eq]
    exact ⟨P.ring.mul_mem (P.ground _) ((P.rate : P.ring).property),
      P.ring.mul_mem (P.ground _) P.small_velocity_mem⟩
  · let incl := (algebraMap k F).codRestrict P.ring P.ground
    have hScaled (i : Fin 3) : ∃ c : k, c ≠ 0 ∧ algebraMap k F c = β i / β 0 := by
      obtain ⟨c, hEq⟩ := derivation_constants_of_trdeg_le_one D hD hDim (hRatios i)
      refine ⟨c, ?_, hEq⟩
      intro he
      rw [he, map_zero] at hEq
      exact div_ne_zero (hβ i) (hβ 0) hEq.symm
    choose c hc hRatio using hScaled
    let units (i : Fin 3) := P.scale * (Units.mk0 (c i) (hc i)).map incl.toMonoidHom
    refine ⟨units, fun i => ?_⟩
    change ((P.scale : P.ring) : F) * algebraMap k F (c i) = β i
    rw [P.scale_eq, hRatio, mul_div_cancel₀ _ (hβ 0)]

set_option maxHeartbeats 1400000 in
private theorem critical_triangle_exterior_place_of_range {k A F : Type*}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field F] [Algebra k F]
    (g : A →+* F) (hg : Function.Injective g)
    (hFrac : letI : Algebra A F := g.toAlgebra; IsFractionRing A F)
    (hGround : ∀ c : k, algebraMap k F c ∈ g.range)
    (D : Derivation k F F) (h l u : F) (r : Fin 3 → F)
    (H L U R : Aˣ) (hH : g (H : A) = h) (hL : g (L : A) = l) (hU : g (U : A) = u)
    (hR : g (R : A) = D h) (hSmallVelocity : D l ∈ g.range)
    (i : Fin 3) (hi : r i ≠ 0) (s : Fin 3 → A) (hs : ∀ j, g (s j) = r j)
    (hBad : ¬IsUnit (s i)) (hGood : ∀ j, j ≠ i → IsUnit (s j)) (hPole : (∑ j, (r j)⁻¹) ∉ g.range)
    (z : A) (hz : Irreducible z) (m : ℕ) (hRegular : ∀ a : A, g z ^ m * D (g a) ∈ g.range)
    (v : Aˣ) (hv : g z ^ m * D (g z) = g (v : A))
    (hBound : g z ^ (2 * (m + 1)) * (g (s i) ^ 3)⁻¹ ∈ g.range) :
    Nonempty (CriticalTriangleExteriorPlace D h l u r) := by
  let b : A ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ he => hg (congrArg Subtype.val he), RingHom.rangeRestrict_surjective g⟩
  letI : Algebra A F := g.toAlgebra
  letI : IsFractionRing A F := hFrac
  letI : IsLocalRing g.range := b.isLocalRing
  letI : IsPrincipalIdealRing g.range := IsPrincipalIdealRing.of_surjective b.toRingHom b.surjective
  have hNonunit : ¬IsUnit (b (s i)) := by
    intro he
    apply hBad
    have hLift := he.map b.symm.toMonoidHom
    change IsUnit (b.symm (b (s i))) at hLift
    simpa only [RingEquiv.symm_apply_apply] using hLift
  have hNotField : IsLocalRing.maximalIdeal g.range ≠ ⊥ := by
    intro he
    have hMem : b (s i) ∈ IsLocalRing.maximalIdeal g.range :=
      (IsLocalRing.mem_maximalIdeal _).mpr hNonunit
    rw [he, Ideal.mem_bot] at hMem
    have hZero : r i = 0 := (hs i).symm.trans (congrArg Subtype.val hMem)
    exact hi hZero
  have hDvr : IsDiscreteValuationRing g.range := { not_a_field' := hNotField }
  have hFraction : IsFractionRing g.range F := by
    apply IsFractionRing.of_field
    intro a
    obtain ⟨p, q, -, hq⟩ := IsFractionRing.div_surjective (A := A) a
    exact ⟨b p, b q, hq.symm⟩
  refine ⟨{
    ring := g.range
    dvr := hDvr
    fraction := hFraction
    ground := hGround
    large_mem := ⟨(H : A), hH⟩
    small_mem := ⟨(L : A), hL⟩
    rate := R.map b.toMonoidHom
    rate_eq := hR
    small_velocity_mem := hSmallVelocity
    scale := U.map b.toMonoidHom
    scale_eq := hU
    edge := i
    lengths := b ∘ s
    length_eq := hs
    edge_nonunit := hNonunit
    other_units := fun j hj => (hGood j hj).map b.toMonoidHom
    potential_pole := hPole
    z := b z
    irreducible_z := hz.map b.toMulEquiv
    order := m
    regular := ?_
    speed := v.map b.toMonoidHom
    transverse := hv
    force_bound := ?_ }⟩
  · intro a
    obtain ⟨a, rfl⟩ := b.surjective a
    exact hRegular a
  · change g z ^ (2 * (m + 1)) * (r i ^ 3)⁻¹ ∈ g.range
    rw [← hs i]
    exact hBound

/-- At a simple target, differentiation of the large circular scalar
preserves the unit time factor on the rational chart. -/
theorem critical_triangle_rate_unit_at_simple_target {k F : Type*}
    [Field k] [Field F] [Algebra k F]
    (D : Derivation k F F) (x h : F) (a value : k) (num den : k[X])
    (hValue : h = aeval x num / aeval x den)
    (hAt : CriticalTriangleSimpleTargetAt num den value a)
    (hTime : RationalUnitAt x a (D x)) : RationalUnitAt x a (D h) := by
  let q := num.derivative * den - num * den.derivative
  have hq : q.eval a ≠ 0 := by
    simpa only [q, eval_sub, eval_mul] using hAt.2.2
  have hd : (den ^ 2).eval a ≠ 0 := by rw [eval_pow]; exact pow_ne_zero 2 hAt.1
  have hLocal : RationalUnitAt x a ((aeval x q : F) / aeval x (den ^ 2)) :=
    ⟨q, den ^ 2, hq, hd, rfl⟩
  have hRate : D h = (aeval x q / aeval x (den ^ 2)) * D x := by
    rw [hValue, D.leibniz_div, D.map_aeval, D.map_aeval]
    simp only [q, map_sub, map_mul, map_pow, smul_eq_mul, div_eq_mul_inv, inv_pow]
    ring
  rw [hRate]
  exact hLocal.mul hTime

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 1400000 in
/-- A rational chart with a simple exterior target and unit time factor
selects a place with regular leading data and the exterior force bound. -/
theorem triangle_exterior_place_of_rational_chart {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (h l u : F) (hu : u ≠ 0) (hSquare : u ^ 2 = h * l)
    (hWedge : D (h * D l - D h * l) = 0) (hDim : Algebra.trdeg k F ≤ 1)
    (w : k) (hw : w ≠ 0) (p : Fin 3 → k) (hp : Function.Injective p)
    (r : Fin 3 → F) (hr : ∀ j, r j ≠ 0)
    (hGeom : ∀ j, r j ^ 2 = algebraMap k F w * (algebraMap k F w + h * algebraMap k F (p j)))
    (x : F) (num den : k[X]) (hx : D x ≠ 0) (hDen : (aeval x den : F) ≠ 0)
    (hFraction : h = aeval x num / aeval x den) (i : Fin 3) (a : k) (hi : p i ≠ 0)
    (hAt : CriticalTriangleSimpleTargetAt num den (-w / p i) a)
    (hUnitL : RationalUnitAt x a l) (hUnitTime : RationalUnitAt x a (D x)) :
    Nonempty (CriticalTriangleExteriorPlace D h l u r) := by
  obtain ⟨hZero, hSimple, hOther⟩ := critical_triangle_exterior_simple_root w hw p hp num den a i
    hi hAt.1 hAt.2.1 hAt.2.2
  have hUnitRate : RationalUnitAt x a (D h) :=
    critical_triangle_rate_unit_at_simple_target D x h a (-w / p i) num den hFraction hAt hUnitTime
  have hNumA : num.eval a ≠ 0 := by rw [hAt.2.1]; exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hw) hi) hAt.1
  have hUnitH : RationalUnitAt x a h := ⟨num, den, hNumA, hAt.1, hFraction⟩
  have hh : h ≠ 0 := fun he => (pow_ne_zero 2 hu) (by rw [hSquare, he, zero_mul])
  let P (j : Fin 3) := C w * (C w * den + C (p j) * num)
  have hInj := aeval_injective_of_nonconstant_derivative D x hx
  let e : RatFunc k →ₐ[k] F := IsFractionRing.liftAlgHom hInj
  letI : Algebra (RatFunc k) F := e.toRingHom.toAlgebra
  letI : Algebra k[X] F := (aeval x : k[X] →ₐ[k] F).toRingHom.toAlgebra
  letI : IsScalarTower k k[X] F := IsScalarTower.of_algebraMap_eq
    (fun b => ((aeval x : k[X] →ₐ[k] F).commutes b).symm)
  letI : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq (fun b => (e.commutes b).symm)
  have hEval (q : k[X]) : e (algebraMap k[X] (RatFunc k) q) = aeval x q :=
    IsFractionRing.lift_algebraMap (K := RatFunc k) hInj q
  letI : IsScalarTower k[X] (RatFunc k) F := IsScalarTower.of_algebraMap_eq (fun q => (hEval q).symm)
  letI : FiniteDimensional (RatFunc k) F := finiteDimensional_over_rational_of_affine_function_field (B := B) hDim
  have hSq (j : Fin 3) : r j ^ 2 = algebraMap k[X] F (P j) / algebraMap k[X] F den := by
    change r j ^ 2 = aeval x (P j) / aeval x den
    rw [hGeom j, hFraction]
    simp only [P, map_mul, map_add, aeval_C]
    field_simp [hDen]
    exact Or.inl (mul_comm _ _)
  obtain ⟨Q, hQ, hUnder, hDvr, g, s, hg, hLift, hs, hBad, hGood, hPole⟩ :=
    signed_reciprocal_pole_at_normalized_parameter r den P i (hr i) hSq a hAt.1 hZero hOther
  letI : Q.IsPrime := hQ
  let A := Localization.AtPrime Q
  letI : IsDiscreteValuationRing A := hDvr
  letI : IsFractionRing (integralClosure k[X] F) F :=
    integralClosure.isFractionRing_of_finite_extension (RatFunc k) F
  have hFrac : letI : Algebra A F := g.toAlgebra; IsFractionRing A F :=
    fractionField_of_prime_localization Q g hLift
  have hGround (c : k) : algebraMap k F c ∈ g.range := by
    refine ⟨algebraMap (integralClosure k[X] F) A (algebraMap k[X] (integralClosure k[X] F) (C c)), ?_⟩
    rw [hLift, ← IsScalarTower.algebraMap_apply k[X] (integralClosure k[X] F) F]
    exact aeval_C (R := k) (x := x) c
  have hUnit {v : F} (hv : RationalUnitAt x a v) : ∃ U : Aˣ, g (U : A) = v := by
    obtain ⟨N, M, hN, hM, he⟩ := hv
    rw [he]
    exact normalized_polynomial_place_rational_unit a Q hUnder g hLift N M hN hM
  obtain ⟨H, hH⟩ := hUnit hUnitH
  obtain ⟨L, hL⟩ := hUnit hUnitL
  obtain ⟨R, hR⟩ := hUnit hUnitRate
  letI : CharZero F := Algebra.charZero_of_charZero k F
  have hD : D ≠ 0 := by
    intro hd
    exact hx (by rw [hd, Derivation.zero_apply])
  let ω := h * D l - D h * l
  obtain ⟨ω₀, hω₀⟩ := derivation_constants_of_trdeg_le_one D hD hDim hWedge
  have hOmegaLift : ∃ a : A, g a = ω := by
    obtain ⟨W, hW⟩ := hGround ω₀
    exact ⟨W, hW.trans hω₀⟩
  have hVel : (ω + D h * l) * h⁻¹ = D l := by
    change (h * D l - D h * l + D h * l) * h⁻¹ = D l
    rw [sub_add_cancel]
    calc
      h * D l * h⁻¹ = D l * (h * h⁻¹) := by ring
      _ = D l := by rw [mul_inv_cancel₀ hh, mul_one]
  have hSmallVelocity : ∃ a : A, g a = D l := by
    obtain ⟨W, hW⟩ := hOmegaLift
    refine ⟨(W + (R : A) * (L : A)) * (↑H⁻¹ : A), ?_⟩
    have hInv : g (↑H⁻¹ : A) = h⁻¹ := by rw [map_units_inv g H, hH]
    rw [map_mul g, map_add g, map_mul g, hW, hR, hL, hInv, hVel]
  obtain ⟨d, hd⟩ := hUnit hUnitTime
  have hDx : D (algebraMap k[X] F X) = g (d : A) := by
    change D (aeval x X) = g (d : A)
    rw [aeval_X, hd]
  have hS₀ : s i ≠ 0 := by
    intro he
    apply hr i
    rw [← hs i, he, map_zero]
  have hS : g (s i) ^ 2 = algebraMap k[X] F (P i) / algebraMap k[X] F den :=
    (congrArg (fun v : F => v ^ 2) (hs i)).trans (hSq i)
  obtain ⟨z, hz, m, hRegular, ⟨v, hv⟩, hBound⟩ :=
    normalized_simple_root_transverse_force_bound D a Q hUnder g hg hLift
      d hDx (s i) hS₀ (P i) den hS hAt.1 hZero hSimple
  letI : Algebra A F := g.toAlgebra
  letI : IsFractionRing A F := hFrac
  have hScaleSq : u ^ 2 = algebraMap A F (↑(H * L) : A) := by
    change u ^ 2 = g ((H : A) * (L : A))
    rw [map_mul, hH, hL, hSquare]
  obtain ⟨U, hU⟩ := discrete_valuation_unit_of_square_unit (A := A) (F := F) hz u (H * L) hScaleSq
  let assemble := @critical_triangle_exterior_place_of_range k A F
    ‹Field k› (inferInstanceAs (CommRing (Localization.AtPrime Q)))
    (inferInstanceAs (IsDomain (Localization.AtPrime Q))) hDvr ‹Field F› ‹Algebra k F›
  refine assemble g ?_ ?_ ?_ D h l u r H L U R ?_ ?_ ?_ ?_ ?_
    i (hr i) s ?_ ?_ ?_ ?_ z ?_ m ?_ v ?_ ?_
  · exact hg
  · exact hFrac
  · exact hGround
  · exact hH
  · exact hL
  · exact hU.symm
  · exact hR
  · exact hSmallVelocity
  · exact hs
  · exact hBad
  · exact hGood
  · exact hPole
  · exact hz
  · exact hRegular
  · exact hv
  · exact hBound

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 1400000 in
/-- The scalar equations select one normalized exterior pole with
regular leading data, transverse time, and the inverse-cube bound. -/
theorem critical_triangle_exterior_place_of_scalar_dynamics {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (h l u c : F) (hu : u ≠ 0) (hc₀ : c ≠ 0) (hc : D c = 0)
    (hSquare : u ^ 2 = h * l) (hForce : D (D h) = c / u ^ 3 * h)
    (lForce : D (D l) = c / u ^ 3 * l) (hDim : Algebra.trdeg k F ≤ 1)
    (w : k) (hw : w ≠ 0) (p : Fin 3 → k) (hp : Function.Injective p) (hp₀ : ∀ i, p i ≠ 0)
    (r : Fin 3 → F) (hr : ∀ j, r j ≠ 0)
    (hGeom : ∀ j, r j ^ 2 = algebraMap k F w * (algebraMap k F w + h * algebraMap k F (p j))) :
    Nonempty (CriticalTriangleExteriorPlace D h l u r) := by
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let t (j : Fin 3) := -w / p j
  have hW : -w ≠ 0 := neg_ne_zero.mpr hw
  have ht : Function.Injective t := by
    intro i j he
    apply hp
    apply inv_injective
    apply mul_left_cancel₀ hW
    simpa only [t, div_eq_mul_inv] using he
  have ht₀ (j : Fin 3) : t j ≠ 0 := div_ne_zero hW (hp₀ j)
  obtain ⟨x, num, den, hx, hDen, hFraction, i, a, -, hAt, hUnitU, hUnitTime⟩ :=
    critical_triangle_scalar_rational_chart_with_local_units D h l u c hu hc₀ hc hSquare hForce lForce
      hDim t ht ht₀
  have hNumA : num.eval a ≠ 0 := by rw [hAt.2.1]; exact mul_ne_zero (ht₀ i) hAt.1
  have hUnitH : RationalUnitAt x a h := ⟨num, den, hNumA, hAt.1, hFraction⟩
  have hh : h ≠ 0 := fun he => (pow_ne_zero 2 hu) (by rw [hSquare, he, zero_mul])
  have hUnitL : RationalUnitAt x a l := by
    have he : l = u ^ 2 / h := (eq_div_iff hh).mpr (by rw [hSquare, mul_comm])
    rw [he]
    exact (hUnitU.pow 2).div hUnitH
  have hWedge := (critical_triangle_scalar_integrals D h l u c hu hc hSquare hForce lForce).1
  exact triangle_exterior_place_of_rational_chart (B := B) D h l u hu hSquare hWedge hDim
    w hw p hp r hr hGeom x num den hx hDen hFraction i a (hp₀ i) hAt hUnitL hUnitTime

/-- The exterior-potential consequence of the critical scalar equations. -/
theorem critical_triangle_exterior_pole_of_scalar_dynamics {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (h l u c : F) (hu : u ≠ 0) (hc₀ : c ≠ 0) (hc : D c = 0)
    (hSquare : u ^ 2 = h * l) (hForce : D (D h) = c / u ^ 3 * h)
    (lForce : D (D l) = c / u ^ 3 * l) (hDim : Algebra.trdeg k F ≤ 1)
    (w : k) (hw : w ≠ 0) (p : Fin 3 → k) (hp : Function.Injective p) (hp₀ : ∀ i, p i ≠ 0)
    (r : Fin 3 → F) (hr : ∀ j, r j ≠ 0)
    (hGeom : ∀ j, r j ^ 2 = algebraMap k F w * (algebraMap k F w + h * algebraMap k F (p j))) :
    ∃ (A : Subring F), IsDiscreteValuationRing A ∧
      (∑ j, (r j)⁻¹) ∉ A ∧ ∃ (i : Fin 3) (s : Fin 3 → A),
        (∀ j, (s j : F) = r j) ∧ ¬IsUnit (s i) ∧ ∀ j, j ≠ i → IsUnit (s j) := by
  obtain ⟨P⟩ := critical_triangle_exterior_place_of_scalar_dynamics (B := B) D h l u c hu hc₀ hc
    hSquare hForce lForce hDim w hw p hp hp₀ r hr hGeom
  exact ⟨P.ring, P.dvr, P.potential_pole, P.edge, P.lengths, P.length_eq, P.edge_nonunit, P.other_units⟩

end SaariVerification
