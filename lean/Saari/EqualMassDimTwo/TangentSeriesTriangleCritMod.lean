import Mathlib

/-!
# Moderate elements and eigenvalue chains (pure differential algebra)

For a subalgebra `O` of a field `F` over a field `C` and a `C`-derivation `d` of `F`, an element is
*moderate* (`IsModerate O d x`) if it lies in a finitely generated `d`-stable `O`-submodule of `F`.
Moderate elements form a `d`-stable subalgebra (`modRing`), and solutions of linear systems with
coefficients in `O` and moderate inhomogeneities are moderate (`IsModerate.of_linear`).

The second half is the "no pole" lemma `EigChain.no_pole`: a finitely generated `ε`-stable module
over a Noetherian `O` with an eigenvalue chain `Λ` modulo `π` cannot contain a nonzero `y` all of
whose multiples `π⁻ᵏ y` are eigenvectors with eigenvalues outside `Λ`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

section CritMod

variable {C F : Type*} [Field C] [Field F] [Algebra C F]

/-- elements of `F` lying in a finitely generated `d`-stable `O`-submodule of `F`. -/
def IsModerate (O : Subalgebra C F) (d : Derivation C F F) (x : F) : Prop :=
  ∃ W : Submodule O F, W.FG ∧ (∀ w ∈ W, d w ∈ W) ∧ x ∈ W

/-- multiplication by an element of `O` preserves an `O`-submodule. -/
theorem critMod_mul_mem {O : Subalgebra C F} (W : Submodule O F) {o x : F} (ho : o ∈ O)
    (hx : x ∈ W) : o * x ∈ W :=
  W.smul_mem (⟨o, ho⟩ : O) hx

/-- multiplication by a scalar of `C` preserves an `O`-submodule. -/
theorem critMod_algebraMap_mul_mem {O : Subalgebra C F} (W : Submodule O F) (c : C) {x : F}
    (hx : x ∈ W) : algebraMap C F c * x ∈ W :=
  critMod_mul_mem W (O.algebraMap_mem c) hx

/-- a derivation stabilising `O` stabilises the span of a set whose elements it maps into the
span. -/
theorem span_deriv_stable {O : Subalgebra C F} {ε : Derivation C F F} (hεO : ∀ o ∈ O, ε o ∈ O)
    (S : Set F) (hS : ∀ g ∈ S, ε g ∈ Submodule.span O S) :
    ∀ w ∈ Submodule.span O S, ε w ∈ Submodule.span O S := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem g hg => exact hS g hg
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul o x hx ih =>
    have h1 : (o • x : F) = (o : F) * x := rfl
    rw [h1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]
    exact add_mem (critMod_mul_mem _ o.2 ih) (critMod_mul_mem _ (hεO _ o.2) hx)

theorem critMod_sup_stable {O : Subalgebra C F} {d : Derivation C F F} {W W' : Submodule O F}
    (h : ∀ w ∈ W, d w ∈ W) (h' : ∀ w ∈ W', d w ∈ W') : ∀ w ∈ W ⊔ W', d w ∈ W ⊔ W' := by
  intro w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (h a ha)) (Submodule.mem_sup_right (h' b hb))

theorem critMod_span_one {O : Subalgebra C F} {d : Derivation C F F} (hO : ∀ x ∈ O, d x ∈ O) :
    (Submodule.span O ({1} : Set F)).FG ∧
      (∀ w ∈ Submodule.span O ({1} : Set F), d w ∈ Submodule.span O ({1} : Set F)) ∧
      ∀ x ∈ O, x ∈ Submodule.span O ({1} : Set F) := by
  refine ⟨Submodule.fg_span_singleton _, span_deriv_stable hO _ ?_, ?_⟩
  · intro g hg
    rw [Set.mem_singleton_iff.mp hg, Derivation.map_one_eq_zero]
    exact zero_mem _
  · intro x hx
    have := critMod_mul_mem (Submodule.span O ({1} : Set F)) hx
      (Submodule.subset_span (Set.mem_singleton (1 : F)))
    rwa [mul_one] at this

theorem IsModerate.of_mem {O : Subalgebra C F} {d : Derivation C F F} (hO : ∀ x ∈ O, d x ∈ O)
    {x : F} (hx : x ∈ O) : IsModerate O d x :=
  ⟨_, (critMod_span_one hO).1, (critMod_span_one hO).2.1, (critMod_span_one hO).2.2 x hx⟩

theorem IsModerate.add {O : Subalgebra C F} {d : Derivation C F F} {x y : F}
    (hx : IsModerate O d x) (hy : IsModerate O d y) : IsModerate O d (x + y) := by
  obtain ⟨W, hfg, hst, hxW⟩ := hx
  obtain ⟨W', hfg', hst', hyW⟩ := hy
  exact ⟨W ⊔ W', hfg.sup hfg', critMod_sup_stable hst hst',
    add_mem (Submodule.mem_sup_left hxW) (Submodule.mem_sup_right hyW)⟩

theorem IsModerate.mul {O : Subalgebra C F} {d : Derivation C F F} {x y : F}
    (hx : IsModerate O d x) (hy : IsModerate O d y) : IsModerate O d (x * y) := by
  obtain ⟨W, hfg, hst, hxW⟩ := hx
  obtain ⟨W', hfg', hst', hyW⟩ := hy
  refine ⟨W * W', hfg.mul hfg', ?_, Submodule.mul_mem_mul hxW hyW⟩
  intro w hw
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro m hm n hn
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm n]
    exact add_mem (Submodule.mul_mem_mul hm (hst' n hn)) (Submodule.mul_mem_mul (hst m hm) hn)
  · intro a b ha hb
    rw [map_add]
    exact add_mem ha hb

theorem IsModerate.deriv {O : Subalgebra C F} {d : Derivation C F F} {x : F}
    (hx : IsModerate O d x) : IsModerate O d (d x) := by
  obtain ⟨W, hfg, hst, hxW⟩ := hx
  exact ⟨W, hfg, hst, hst x hxW⟩

/-- the subalgebra of moderate elements. -/
def modRing (O : Subalgebra C F) (d : Derivation C F F) (hO : ∀ x ∈ O, d x ∈ O) :
    Subalgebra C F where
  carrier := {x | IsModerate O d x}
  mul_mem' := fun ha hb => IsModerate.mul ha hb
  one_mem' := IsModerate.of_mem hO O.one_mem
  add_mem' := fun ha hb => IsModerate.add ha hb
  zero_mem' := IsModerate.of_mem hO O.zero_mem
  algebraMap_mem' := fun r => IsModerate.of_mem hO (O.algebraMap_mem r)

theorem mem_modRing {O : Subalgebra C F} {d : Derivation C F F} {hO : ∀ x ∈ O, d x ∈ O} {x : F} :
    x ∈ modRing O d hO ↔ IsModerate O d x := Iff.rfl

/-- finitely many moderate elements lie in one finitely generated `d`-stable module containing 1 -/
theorem exists_common_module {O : Subalgebra C F} {d : Derivation C F F} (hO : ∀ x ∈ O, d x ∈ O)
    (s : Finset F) (hs : ∀ x ∈ s, IsModerate O d x) :
    ∃ W : Submodule O F, W.FG ∧ (∀ w ∈ W, d w ∈ W) ∧ (1 : F) ∈ W ∧ ∀ x ∈ s, x ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_, (critMod_span_one hO).1, (critMod_span_one hO).2.1,
      (critMod_span_one hO).2.2 1 O.one_mem, by simp⟩
  | insert a s _ ih =>
    obtain ⟨W, hfg, hst, h1, hW⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨W', hfg', hst', haW⟩ := hs a (Finset.mem_insert_self a s)
    refine ⟨W ⊔ W', hfg.sup hfg', critMod_sup_stable hst hst', Submodule.mem_sup_left h1, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Submodule.mem_sup_right haW
    · exact Submodule.mem_sup_left (hW x hx)

/-- **linear step**: a finite family whose derivatives are `O`-combinations of the family plus
moderate elements is moderate. -/
theorem IsModerate.of_linear {O : Subalgebra C F} {d : Derivation C F F} (hO : ∀ x ∈ O, d x ∈ O)
    {n : ℕ} (x : Fin n → F)
    (h : ∀ i, ∃ a ∈ Submodule.span O (Set.range x), ∃ s : F, IsModerate O d s ∧ d (x i) = a + s) :
    ∀ i, IsModerate O d (x i) := by
  choose a ha s hs hd using h
  choose Wi hfg hst hmem using hs
  have hV : ∀ v ∈ ⨆ i, Wi i, d v ∈ ⨆ i, Wi i := by
    intro v hv
    refine Submodule.iSup_induction Wi (motive := fun v => d v ∈ ⨆ i, Wi i) hv ?_ ?_ ?_
    · intro i v hv
      exact Submodule.mem_iSup_of_mem i (hst i v hv)
    · rw [map_zero]
      exact zero_mem _
    · intro u v hu hv
      rw [map_add]
      exact add_mem hu hv
  have hU : ∀ u ∈ Submodule.span O (Set.range x),
      d u ∈ Submodule.span O (Set.range x) ⊔ ⨆ i, Wi i := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      rw [hd i]
      exact add_mem (Submodule.mem_sup_left (ha i))
        (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (hmem i)))
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul o u hu ih =>
      have h1 : (o • u : F) = (o : F) * u := rfl
      rw [h1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm u]
      exact add_mem (critMod_mul_mem _ o.2 ih)
        (critMod_mul_mem _ (hO _ o.2) (Submodule.mem_sup_left hu))
  intro i
  refine ⟨Submodule.span O (Set.range x) ⊔ ⨆ i, Wi i,
    (Submodule.fg_span (Set.finite_range x)).sup (Submodule.fg_iSup _ hfg), ?_,
    Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)⟩
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add]
  exact add_mem (hU u hu) (Submodule.mem_sup_right (hV v hv))

/-- eigenvalue chain of a submodule modulo `π • W`: `EigChain O ε π W Λ W''` means that `W''` has
a finite filtration on whose graded pieces `ε` acts, modulo `π W`, by scalars from `Λ`. -/
inductive EigChain (O : Subalgebra C F) (ε : Derivation C F F) (π : F) (W : Submodule O F) :
    Set C → Submodule O F → Prop
  | bot : EigChain O ε π W ∅ ⊥
  | step {Λ : Set C} {W' W'' : Submodule O F} (lam : C) (h : EigChain O ε π W Λ W')
      (hstep : ∀ w ∈ W'', ∃ a ∈ W', ∃ b ∈ W, ε w - lam • w = a + π * b) :
      EigChain O ε π W (insert lam Λ) W''

/-- an eigenvector with eigenvalue outside the chain which lies in `W'' + π W` lies in `π W`. -/
theorem EigChain.eig_mem_pi {O : Subalgebra C F} {ε : Derivation C F F} {π : F}
    (hεπ : ∃ o ∈ O, ε π = π * o) {W : Submodule O F} (hεW : ∀ w ∈ W, ε w ∈ W)
    {Λ' : Set C} {W'' : Submodule O F} (hch : EigChain O ε π W Λ' W'') :
    ∀ (x : F) (μ₀ : C), μ₀ ∉ Λ' → ε x = μ₀ • x → (∃ a ∈ W'', ∃ b ∈ W, x = a + π * b) →
      ∃ b ∈ W, x = π * b := by
  obtain ⟨o, ho, hπo⟩ := hεπ
  induction hch with
  | bot =>
    rintro x μ₀ - - ⟨a, ha, b, hb, rfl⟩
    rw [Submodule.mem_bot] at ha
    exact ⟨b, hb, by rw [ha, zero_add]⟩
  | @step Λ W' W'' lam _ hstep ih =>
    rintro x μ₀ hμ₀ hεx ⟨a, ha, b, hb, hx⟩
    obtain ⟨a', ha', b', hb', hεa⟩ := hstep a ha
    have hne : μ₀ ≠ lam := fun h => hμ₀ (h ▸ Set.mem_insert _ _)
    have hμΛ : μ₀ ∉ Λ := fun h => hμ₀ (Set.mem_insert_of_mem _ h)
    rw [Algebra.smul_def] at hεa
    have hεx' := hεx
    rw [Algebra.smul_def] at hεx'
    have hL : ε x = ε a + (π * ε b + b * (π * o)) := by
      rw [hx, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hπo]
    have hc : algebraMap C F (μ₀ - lam) ≠ 0 := by
      rw [Ne, map_eq_zero]
      exact sub_ne_zero.mpr hne
    have hkey : algebraMap C F (μ₀ - lam) * x
        = a' + π * (b' + ε b + o * b - algebraMap C F lam * b) := by
      rw [map_sub]
      linear_combination -hεx' + hL + hεa - algebraMap C F lam * hx
    have hBW : b' + ε b + o * b - algebraMap C F lam * b ∈ W :=
      sub_mem (add_mem (add_mem hb' (hεW b hb)) (critMod_mul_mem W ho hb))
        (critMod_algebraMap_mul_mem W lam hb)
    refine ih x μ₀ hμΛ hεx ⟨algebraMap C F (μ₀ - lam)⁻¹ * a',
      critMod_algebraMap_mul_mem W' _ ha',
      algebraMap C F (μ₀ - lam)⁻¹ * (b' + ε b + o * b - algebraMap C F lam * b),
      critMod_algebraMap_mul_mem W _ hBW, ?_⟩
    have h2 : x = (algebraMap C F (μ₀ - lam))⁻¹ * (algebraMap C F (μ₀ - lam) * x) :=
      (inv_mul_cancel_left₀ hc x).symm
    rw [map_inv₀, h2, hkey]
    ring

/-- **no pole in a Fuchsian module**: a finitely generated `ε`-stable module over a Noetherian
ring `O` in which `π` is not invertible, with an eigenvalue chain `Λ` modulo `π`, cannot contain
an element `y ≠ 0` all of whose multiples `π⁻ᵏ y` are eigenvectors with eigenvalues outside `Λ`. -/
theorem EigChain.no_pole {O : Subalgebra C F} [IsNoetherianRing O] {ε : Derivation C F F} {π : F}
    (hπ : π ∈ O) (hπu : π⁻¹ ∉ O) (hεπ : ∃ o ∈ O, ε π = π * o)
    {W : Submodule O F} (hW : W.FG) (hεW : ∀ w ∈ W, ε w ∈ W)
    {Λ : Set C} (hch : EigChain O ε π W Λ W)
    {y : F} (hy0 : y ≠ 0) (hy : y ∈ W) (μ : ℕ → C)
    (hμ : ∀ k, ε (π⁻¹ ^ k * y) = μ k • (π⁻¹ ^ k * y)) (hμΛ : ∀ k, μ k ∉ Λ) : False := by
  have hπ0 : π ≠ 0 := by
    rintro rfl
    apply hπu
    rw [inv_zero]
    exact O.zero_mem
  have hsucc : ∀ k, π⁻¹ ^ (k + 1) * y = π⁻¹ * (π⁻¹ ^ k * y) := fun k => by ring
  have hpred : ∀ k, π⁻¹ ^ k * y = π * (π⁻¹ ^ (k + 1) * y) := fun k => by
    rw [hsucc, mul_inv_cancel_left₀ hπ0]
  by_cases hex : ∃ k, π⁻¹ ^ k * y ∈ W ∧ π⁻¹ ^ (k + 1) * y ∉ W
  · obtain ⟨k, hk, hk'⟩ := hex
    obtain ⟨b, hb, hxb⟩ := EigChain.eig_mem_pi hεπ hεW hch (π⁻¹ ^ k * y) (μ k) (hμΛ k) (hμ k)
      ⟨π⁻¹ ^ k * y, hk, 0, zero_mem _, by rw [mul_zero, add_zero]⟩
    apply hk'
    rw [hsucc, hxb, inv_mul_cancel_left₀ hπ0]
    exact hb
  · push Not at hex
    have hz : ∀ k, π⁻¹ ^ k * y ∈ W := by
      intro k
      induction k with
      | zero => simpa using hy
      | succ k ih => exact hex k ih
    have : IsNoetherian O W := isNoetherian_of_fg_of_noetherian W hW
    let N : ℕ → Submodule O W := fun k => Submodule.span O {(⟨π⁻¹ ^ k * y, hz k⟩ : W)}
    have hmono : Monotone N := by
      refine monotone_nat_of_le_succ fun k => ?_
      refine Submodule.span_le.mpr ?_
      rintro _ rfl
      refine Submodule.mem_span_singleton.mpr ⟨⟨π, hπ⟩, Subtype.ext ?_⟩
      exact (hpred k).symm
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherian O W› ⟨N, hmono⟩
    have hn1 : N n = N (n + 1) := hn (n + 1) (Nat.le_succ n)
    have hmem : (⟨π⁻¹ ^ (n + 1) * y, hz (n + 1)⟩ : W) ∈ N n := by
      rw [hn1]
      exact Submodule.subset_span rfl
    obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.mp hmem
    have ho' : (o : F) * (π⁻¹ ^ n * y) = π⁻¹ ^ (n + 1) * y := congrArg Subtype.val ho
    rw [hsucc] at ho'
    have hne : π⁻¹ ^ n * y ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero hπ0)) hy0
    apply hπu
    rw [← mul_right_cancel₀ hne ho']
    exact o.2

/-- generator form of a chain step. -/
theorem eigStep_of_gens {O : Subalgebra C F} {ε : Derivation C F F} {π : F}
    (hεO : ∀ o ∈ O, ∃ o' ∈ O, ε o = π * o') {W W' : Submodule O F} (hW' : W' ≤ W) (lam : C)
    (hW'step : ∀ w ∈ W', ∃ a ∈ W', ∃ b ∈ W, ε w - lam • w = a + π * b)
    (S : Set F) (hSW : ∀ g ∈ S, g ∈ W)
    (hS : ∀ g ∈ S, ∃ a ∈ W', ∃ b ∈ W, ε g - lam • g = a + π * b) :
    ∀ w ∈ W' ⊔ Submodule.span O S, ∃ a ∈ W', ∃ b ∈ W, ε w - lam • w = a + π * b := by
  have hadd : ∀ x y : F, (∃ a ∈ W', ∃ b ∈ W, ε x - lam • x = a + π * b) →
      (∃ a ∈ W', ∃ b ∈ W, ε y - lam • y = a + π * b) →
      ∃ a ∈ W', ∃ b ∈ W, ε (x + y) - lam • (x + y) = a + π * b := by
    rintro x y ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩
    refine ⟨a₁ + a₂, add_mem ha₁ ha₂, b₁ + b₂, add_mem hb₁ hb₂, ?_⟩
    rw [map_add, smul_add]
    linear_combination h₁ + h₂
  have _ := hW'
  have hspanW : Submodule.span O S ≤ W := Submodule.span_le.mpr hSW
  have hspan : ∀ s ∈ Submodule.span O S, ∃ a ∈ W', ∃ b ∈ W, ε s - lam • s = a + π * b := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem g hg => exact hS g hg
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    | add x y _ _ hx hy => exact hadd x y hx hy
    | smul o x hx ih =>
      obtain ⟨a, ha, b, hb, h⟩ := ih
      obtain ⟨o', ho', hεo⟩ := hεO _ o.2
      have h1 : (o • x : F) = (o : F) * x := rfl
      refine ⟨(o : F) * a, critMod_mul_mem W' o.2 ha, (o : F) * b + o' * x,
        add_mem (critMod_mul_mem W o.2 hb) (critMod_mul_mem W ho' (hspanW hx)), ?_⟩
      rw [Algebra.smul_def] at h
      rw [h1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hεo, Algebra.smul_def]
      linear_combination (o : F) * h
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
  exact hadd u v (hW'step u hu) (hspan v hv)

/-- a finitely generated subalgebra of `F` over the field `C` is a Noetherian ring. -/
theorem isNoetherianRing_adjoin_finite (s : Set F) (hs : s.Finite) :
    IsNoetherianRing (Algebra.adjoin C s) := by
  have hfg : (Algebra.adjoin C s).FG := by
    have := Subalgebra.fg_adjoin_finset (R := C) hs.toFinset
    rwa [Set.Finite.coe_toFinset] at this
  have : Algebra.FiniteType C (Algebra.adjoin C s) := (Subalgebra.fg_iff_finiteType _).mp hfg
  exact Algebra.FiniteType.isNoetherianRing C _

/-- a derivation maps `Algebra.adjoin C s` into a subalgebra `O'` as soon as it does so on the
generators (and `Algebra.adjoin C s ≤ O'`). -/
theorem adjoin_deriv_stable (d : Derivation C F F) (s : Set F)
    (hs : ∀ x ∈ s, d x ∈ Algebra.adjoin C s) : ∀ x ∈ Algebra.adjoin C s, d x ∈ Algebra.adjoin C s := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

end CritMod

end DimTwoTangent
end Saari.EqualMass
