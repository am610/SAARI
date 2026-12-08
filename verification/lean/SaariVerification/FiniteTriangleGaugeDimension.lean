import SaariVerification.FiniteTriangleGaugeField
import SaariVerification.LocalPolynomialResidueField
import SaariVerification.RationalFunctionFieldFinite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
The rotation and horizontal time units preserve curve dimension over
the differential constants under the leading triangle equations.
-/
namespace SaariVerification

open IntermediateField Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

universe u

/-- An embedded curve's function-field elements are algebraic over an
    embedded transcendental parameter after extending the ground field. -/
theorem algebraic_over_extended_curve_parameter {k K F : Type u}
    [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (ι : K →ₐ[k] F) (C : Subfield F) (hConstants : ∀ c : k, algebraMap k F c ∈ C)
    (t : K) (hTrans : Transcendental k t) (hDim : Algebra.trdeg k K ≤ 1) (a : K) :
    IsAlgebraic (adjoin C {ι t}) (ι a) := by
  let B := adjoin k {t}
  let E := adjoin C {ι t}
  have hInd : AlgebraicIndependent k (fun _ : PUnit.{u + 1} => t) :=
    algebraicIndependent_unique_type_iff.mpr hTrans
  have hBasis := hInd.isTranscendenceBasis_of_trdeg_le_of_finite
    (by simpa using hDim)
  have hRange : Set.range (fun _ : PUnit.{u + 1} => t) = {t} := by simp
  letI : Algebra.IsAlgebraic B K := by
    have h := hBasis.isAlgebraic_field
    rw [hRange] at h
    exact h
  let kC : k →+* C := (algebraMap k F).codRestrict C hConstants
  letI : Algebra k C := kC.toAlgebra
  letI : IsScalarTower k C F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let E' := E.restrictScalars k
  have hIncl : B.map ι ≤ E' := by
    change (adjoin k {t}).map ι ≤ E'
    rw [adjoin_map]
    apply adjoin_le_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    have he : x = t := Set.mem_singleton_iff.mp hx
    subst x
    exact subset_adjoin C {ι t} (Set.mem_singleton _)
  let f : B →+* E := (ι.toRingHom.comp B.val.toRingHom).codRestrict E.toSubring
    (fun x => hIncl ⟨x, x.property, rfl⟩)
  letI : Algebra B E := f.toAlgebra
  letI : Algebra B F := (ι.toRingHom.comp B.val.toRingHom).toAlgebra
  letI : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ι' : K →ₐ[B] F := { toRingHom := ι.toRingHom, commutes' := fun _ => rfl }
  have he : IsAlgebraic B (ι a) := (Algebra.IsAlgebraic.isAlgebraic a).algHom ι'
  exact he.tower_top E

/-- A derivation that kills the ground constants and preserves the
    generating subfield preserves their compositum. -/
theorem derivation_mem_adjoin_constants {k K F : Type*}
    [CommRing k] [Field K] [Field F] [Algebra k F] (D : Derivation k F F)
    (C : Subfield F) (hC : ∀ c : C, D (c : F) = 0)
    (f : K →+* F) (hBase : ∀ x, D (f x) ∈ Set.range f) :
    ∀ a ∈ adjoin C (Set.range f), D a ∈ adjoin C (Set.range f) := by
  let G := adjoin C (Set.range f)
  let T : IntermediateField C F := {
    carrier := {a | a ∈ G ∧ D a ∈ G}
    zero_mem' := ⟨G.zero_mem, by rw [D.map_zero]; exact G.zero_mem⟩
    one_mem' := ⟨G.one_mem, D.map_one_eq_zero ▸ G.zero_mem⟩
    add_mem' := fun ha hb => ⟨G.add_mem ha.1 hb.1, by
      rw [map_add]; exact G.add_mem ha.2 hb.2⟩
    mul_mem' := fun ha hb => ⟨G.mul_mem ha.1 hb.1, by
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      exact G.add_mem (G.mul_mem ha.1 hb.2) (G.mul_mem hb.1 ha.2)⟩
    algebraMap_mem' := fun c => ⟨G.algebraMap_mem c, by
      change D (c : F) ∈ G
      rw [hC c]
      exact G.zero_mem⟩
    inv_mem' := fun a ha => ⟨G.inv_mem ha.1, by
      rw [D.leibniz_inv, smul_eq_mul, pow_two]
      exact G.mul_mem (G.neg_mem (G.mul_mem (G.inv_mem ha.1) (G.inv_mem ha.1))) ha.2⟩ }
  have hGT : G ≤ T := adjoin_le_iff.mpr (by
    rintro a ⟨x, rfl⟩
    exact ⟨subset_adjoin C _ ⟨x, rfl⟩, subset_adjoin C _ (hBase x)⟩)
  exact fun a ha => (hGT ha).2

/-- If the original residue generators are algebraic over one parameter
    and the differential constants, an algebraic time unit and a rotation
    unit in their compositum do not increase the transcendence degree. -/
theorem triangle_gauge_field_trdeg_le_one {F : Type*} [Field F]
    (C : Subfield F) (t rotation time : F) (base : Set F) (ht : t ∈ base)
    (hBase : ∀ x ∈ base, IsAlgebraic (adjoin C {t}) x)
    (hRot : rotation ∈ adjoin C base)
    (hTime : IsAlgebraic (adjoin C base) time)
    (hGen : ∀ E : IntermediateField C F, base ⊆ E → rotation ∈ E → time ∈ E → E = ⊤) :
    Algebra.trdeg C F ≤ 1 := by
  let B := adjoin C {t}
  let G := adjoin C base
  have hBG : B ≤ G := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (subset_adjoin C base ht))
  letI : Algebra B G := (IntermediateField.inclusion hBG).toRingHom.toAlgebra
  letI : IsScalarTower B G F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let E := (algebraicClosure B F).restrictScalars C
  have hGenAlg : base ⊆ E := by
    intro x hx
    exact mem_algebraicClosure_iff.mpr (hBase x hx)
  have hG : G ≤ E := adjoin_le_iff.mpr hGenAlg
  letI : Algebra.IsAlgebraic B G := by
    constructor
    intro x
    apply (isAlgebraic_algebraMap_iff (algebraMap G F).injective).mp
    exact mem_algebraicClosure_iff.mp (hG x.property)
  have hTimeE : time ∈ E := mem_algebraicClosure_iff.mpr (hTime.restrictScalars B)
  have hTop : E = ⊤ := hGen E hGenAlg (hG hRot) hTimeE
  letI : Algebra.IsAlgebraic B F := by
    constructor
    intro x
    apply mem_algebraicClosure_iff.mp
    show x ∈ E
    rw [hTop]
    exact mem_top
  letI : Algebra.IsAlgebraic (Algebra.adjoin C {t}) F := Algebra.IsAlgebraic.trans _ B F
  simpa only [Cardinal.mk_singleton] using
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk (A := F) C ({t} : Set F))

/-- A logarithmic time equation gives the rate coefficients required
    in the critical time-unit argument. -/
theorem critical_triangle_time_unit_isAlgebraic_of_normalized_derivation {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D δ : Derivation k F F)
    (E : Subfield F) (hConst : ∀ a, D a = 0 → a ∈ E)
    (hStable : ∀ a ∈ E, δ a ∈ E)
    (s h l u l₀ u₀ c : F) (hs : s ≠ 0) (hu : u ≠ 0)
    (m n : ℕ) (hn : 0 < n) (hm : m < 2 * n)
    (hD : ∀ a, D a = s ^ m * δ a) (hLog : δ s = c * s) (hc : c ∈ E)
    (hh : h ∈ E) (hl₀ : l₀ ∈ E) (hu₀ : u₀ ∈ E)
    (hSmall : s ^ (2 * n) * l = l₀) (hScale : s ^ n * u = u₀)
    (hSquare : u ^ 2 = h * l) (hWedge : D (h * D l - D h * l) = 0) : IsAlgebraic E s := by
  have hPow (j : ℕ) : δ (s ^ j) = (j : F) * c * s ^ j := by
    induction j with
    | zero => simp only [pow_zero, δ.map_one_eq_zero, Nat.cast_zero, zero_mul]
    | succ j ih =>
      rw [pow_succ, δ.leibniz, smul_eq_mul, smul_eq_mul, ih, hLog, Nat.cast_succ]
      ring
  let L := δ l₀ - ((2 * n : ℕ) : F) * c * l₀
  have hL : L ∈ E := E.sub_mem (hStable _ hl₀) (E.mul_mem (E.mul_mem (natCast_mem E _) hc) hl₀)
  have hRate : s ^ (2 * n) * D l = s ^ m * L := by
    have he := congrArg δ hSmall
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, hPow] at he
    rw [hD]
    dsimp only [L]
    linear_combination s ^ m * he - (s ^ m * (((2 * n : ℕ) : F) * c)) * hSmall
  exact critical_triangle_time_unit_isAlgebraic D E hConst s h l u l₀ u₀ (δ h) L
    hs hu m n hn hm hh hl₀ hu₀ (hStable _ hh) hL hSmall hScale (hD h) hRate hSquare hWedge

set_option maxHeartbeats 2900000 in
/-- Over its differential constants, the residue field generated by an
    original curve and the two gauge units is still at most a curve.
    The nonzero outer coordinate makes the rotation unit rational in
    the compositum. The time unit is algebraic over that same compositum. -/
theorem triangle_gauged_residue_trdeg_le_one_of_time_algebraic {k K F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Field F] [CharZero F]
    [Algebra k K] [Algebra k F] (ι : K →ₐ[k] F) (d₀ : Derivation k K K)
    (D δ : Derivation k F F) (hd : ∀ a, δ (ι a) = ι (d₀ a))
    (t : K) (ht : d₀ t ≠ 0) (hDim : Algebra.trdeg k K ≤ 1)
    (rotation time : F) (hs : time ≠ 0) (m : ℕ)
    (hD : ∀ a, D a = time ^ m * δ a)
    (w₀ : K) (hw₀ : w₀ ≠ 0) (hRot : D (rotation * ι w₀) = 0)
    (hTime : let C := derivationConstantSubfield D
      let G := adjoin C (Set.range ι)
      rotation ∈ G →
      (∀ a : F, D a = 0 → a ∈ G) → (∀ a ∈ G, δ a ∈ G) → IsAlgebraic G time)
    (hGenerators : let C := derivationConstantSubfield D
      ∀ E : IntermediateField C F, (∀ a, ι a ∈ E) → rotation ∈ E → time ∈ E → E = ⊤) :
    Algebra.trdeg (derivationConstantSubfield D) F ≤ 1 := by
  let C := derivationConstantSubfield D
  let G := adjoin C (Set.range ι)
  have hBase (a : K) : ι a ∈ G := subset_adjoin C _ ⟨a, rfl⟩
  have hConst (a : F) (ha : D a = 0) : a ∈ G := G.algebraMap_mem (⟨a, ha⟩ : C)
  have hδC (a : C) : δ (a : F) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero m hs)
    rw [← hD, mul_zero]
    exact a.property
  have hStable (a : F) (ha : a ∈ G) : δ a ∈ G :=
    derivation_mem_adjoin_constants δ C hδC ι.toRingHom (fun a => ⟨d₀ a, (hd a).symm⟩) a ha
  have hW : ι w₀ ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hw₀
  have hRotation : rotation ∈ G := by
    rw [← mul_div_cancel_right₀ rotation hW]
    exact G.div_mem (hConst _ hRot) (hBase w₀)
  have ht' : Transcendental k t := transcendental_iff_injective.mpr
    (aeval_injective_of_nonconstant_derivative d₀ t ht)
  refine triangle_gauge_field_trdeg_le_one C (ι t) rotation time (Set.range ι) ⟨t, rfl⟩
    ?_ hRotation (hTime hRotation hConst hStable) ?_
  · rintro _ ⟨a, rfl⟩
    exact algebraic_over_extended_curve_parameter ι C (fun c => D.map_algebraMap c) t ht' hDim a
  · intro E hE hR hS
    exact hGenerators E (fun a => hE ⟨a, rfl⟩) hR hS

set_option maxHeartbeats 2900000 in
/-- Over its differential constants, the residue field generated by an
    original curve and the two gauge units is still at most a curve.
    The nonzero outer coordinate makes the rotation unit rational in
    the compositum. The leading triangle equations make the time unit
    algebraic over that same compositum. -/
theorem triangle_gauged_residue_trdeg_le_one {k K F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Field F] [CharZero F]
    [Algebra k K] [Algebra k F] (ι : K →ₐ[k] F) (d₀ : Derivation k K K)
    (D δ : Derivation k F F) (hd : ∀ a, δ (ι a) = ι (d₀ a))
    (t : K) (ht : d₀ t ≠ 0) (hDim : Algebra.trdeg k K ≤ 1)
    (rotation time : F) (hs : time ≠ 0) (m n : ℕ)
    (hD : ∀ a, D a = time ^ m * δ a)
    (w₀ h₀ l₀ u₀ c : K) (hw₀ : w₀ ≠ 0) (hRot : D (rotation * ι w₀) = 0)
    (h l u : F) (hu : u ≠ 0) (hHead : h = rotation * ι h₀)
    (hSmall : time ^ (2 * n) * l = rotation⁻¹ * ι l₀)
    (hScale : time ^ n * u = ι u₀) (hLog : δ time = ι c * time)
    (hLeading : (0 < m ∧ D h ≠ 0 ∧ D (D h) = 0) ∨
      (0 < n ∧ m < 2 * n ∧ u ^ 2 = h * l ∧ D (h * D l - D h * l) = 0))
    (hGenerators : let C := derivationConstantSubfield D
      ∀ E : IntermediateField C F, (∀ a, ι a ∈ E) → rotation ∈ E → time ∈ E → E = ⊤) :
    Algebra.trdeg (derivationConstantSubfield D) F ≤ 1 := by
  refine triangle_gauged_residue_trdeg_le_one_of_time_algebraic ι d₀ D δ hd t ht hDim rotation time hs
    m hD w₀ hw₀ hRot ?_ hGenerators
  intro C G hRotation hConst hStable
  have hBase (a : K) : ι a ∈ G := subset_adjoin C _ ⟨a, rfl⟩
  have hH : h ∈ G := hHead.symm ▸ G.mul_mem hRotation (hBase h₀)
  rcases hLeading with ⟨hm, hVar, hAffine⟩ | ⟨hn, hm, hSq, hWedge⟩
  · exact affine_triangle_time_unit_isAlgebraic D G.toSubfield hConst time h (δ h) m hm
      (hStable h hH) (hD h) hVar hAffine
  · exact critical_triangle_time_unit_isAlgebraic_of_normalized_derivation D δ G.toSubfield
      hConst hStable time h l u (rotation⁻¹ * ι l₀) (ι u₀) (ι c) hs hu m n hn hm hD hLog
      (hBase c) hH (G.mul_mem (G.inv_mem hRotation) (hBase l₀)) (hBase u₀)
      hSmall hScale hSq hWedge

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 3700000 in
/-- The two local polynomial extensions retain curve dimension over
    the differential constants once their leading triangle data satisfy
    the affine or critical equations. -/
theorem local_triangle_gauged_residue_trdeg_le_one {k A : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (D₀ : Derivation k A A)
    (d₀ : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd₀ : ∀ a, d₀ (IsLocalRing.residue A a) = IsLocalRing.residue A (D₀ a))
    (t : IsLocalRing.ResidueField A) (ht : d₀ t ≠ 0)
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let L := Localization.AtPrime (polynomialResidueIdeal B)
    let K := IsLocalRing.ResidueField B
    let F := IsLocalRing.ResidueField L
    let ρ₁ := IsLocalRing.residue B
    let ρ₂ := IsLocalRing.residue L
    let j₁ := (algebraMap A[X] B).comp Polynomial.C
    let j₂ := (algebraMap B[X] L).comp Polynomial.C
    let i₁ := localPolynomialResidueAlgHom (k := k) (A := A)
    let i₂ := localPolynomialResidueAlgHom (k := k) (A := B)
    let ι := i₂.comp i₁
    ∀ (D₁ : Derivation k B B) (d₁ : Derivation k K K)
      (D₂ : Derivation k L L) (d₂ : Derivation k F F),
    (∀ a, d₁ (ρ₁ a) = ρ₁ (D₁ a)) → (∀ a, D₁ (j₁ a) = j₁ (D₀ a)) →
    (∀ a, d₂ (ρ₂ a) = ρ₂ (D₂ a)) →
    ∀ (u : Lˣ) (c : B) (m n : ℕ),
    (u : L) = algebraMap B[X] L X →
    (∀ a, D₂ (j₂ a) = (u : L) ^ m * j₂ (D₁ a)) →
    D₂ (u : L) = -((u : L) ^ m * (j₂ c * (u : L))) →
    let r := i₂ (ρ₁ (algebraMap A[X] B X))
    let s := ρ₂ (u : L)
    ∀ (w₀ h₀ l₀ u₀ : IsLocalRing.ResidueField A) (h l β : F),
    w₀ ≠ 0 → β ≠ 0 → d₂ (r * ι w₀) = 0 →
    h = r * ι h₀ → s ^ (2 * n) * l = r⁻¹ * ι l₀ → s ^ n * β = ι u₀ →
    ((0 < m ∧ d₂ h ≠ 0 ∧ d₂ (d₂ h) = 0) ∨
      (0 < n ∧ m < 2 * n ∧ β ^ 2 = h * l ∧ d₂ (h * d₂ l - d₂ h * l) = 0)) →
    (∃ c₀ : IsLocalRing.ResidueField A, ρ₁ c = i₁ c₀) →
    Algebra.trdeg (derivationConstantSubfield d₂) F ≤ 1 := by
  intro B L K F ρ₁ ρ₂ j₁ j₂ i₁ i₂ ι D₁ d₁ D₂ d₂ hd₁ hD₁ hd₂ u c m n hUnit hD₂ hLog
    r s w₀ h₀ l₀ u₀ h l β hw₀ hβ hRotation hHead hSmall hScale hLeading
  rintro ⟨c₀, hc₀⟩
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let δ : Derivation k F F := (s ^ m)⁻¹ • d₂
  obtain ⟨hAct, hCoeff, hLog'⟩ :=
    local_polynomial_horizontal_residue_derivation D₁ d₁ hd₁ D₂ d₂ u c m hd₂ hD₂ hLog
  have hBase (a : IsLocalRing.ResidueField A) : d₁ (i₁ a) = i₁ (d₀ a) := by
    have he := local_polynomial_residue_derivation_compatible D₀ d₀ hd₀ D₁ d₁ (1 : B) hd₁
      (fun x => (hD₁ x).trans (one_mul _).symm) a
    simpa only [map_one, one_mul] using he
  have hRestrict (a : IsLocalRing.ResidueField A) : δ (ι a) = ι (d₀ a) := by
    change δ (i₂ (i₁ a)) = i₂ (i₁ (d₀ a))
    have he : δ (i₂ (i₁ a)) = i₂ (d₁ (i₁ a)) := hCoeff (i₁ a)
    rw [he, hBase]
  have hRate : δ s = ι (-c₀) * s := by
    have he : δ s = (-i₂ (ρ₁ c)) * s := hLog'
    rw [he, hc₀]
    change (-i₂ (i₁ c₀)) * s = i₂ (i₁ (-c₀)) * s
    rw [map_neg, map_neg]
  have hs : s ≠ 0 := (u.map ρ₂.toMonoidHom).ne_zero
  refine triangle_gauged_residue_trdeg_le_one ι d₀ d₂ δ hRestrict t ht hDim r s hs m n
    hAct w₀ h₀ l₀ u₀ (-c₀) hw₀ hRotation h l β hβ hHead hSmall hScale hRate hLeading ?_
  intro C E hE hR hS
  apply top_unique
  intro x _
  apply local_polynomial_two_residue_mem_of_generators (A := A) E.toSubfield hE hR _ x
  change ρ₂ (algebraMap B[X] L X) ∈ E
  rw [← hUnit]
  exact hS

end SaariVerification
