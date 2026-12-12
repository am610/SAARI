import Saari.EqualMassDimOne.TriangleMarchIndepCheck
import Saari.EqualMassDimOne.TriangleMarchCompile

/-!
# Equal-Mass: interpolation of the march relations in `(h, w)` (`0 sorry`)

The march program is checked exactly (module `…MarchIndepCheck`) at finitely many integer nodes
`(h0, w0)`.  This module transfers the tested relations to arbitrary `(h, w)` with `h ≠ 0`:

* the atoms are defined generically in the Laurent algebra `K[h, h⁻¹, w]`
  (`AddMonoidAlgebra K (ℤ × ℕ)`) by folding over the items (`runE`);
* the support of every atom is bounded by linear functionals (`SF`), with bounds checked by `Bool`
  computations (`chk3`, `peLe`);
* a tested relation is a Laurent polynomial supported in a finite list `U`; it vanishes at the
  nodes, so it is zero when the generalised Vandermonde matrix of `(U, nodes)` has an integer left
  inverse up to a nonzero factor (`uniOK`).

`interp_items` is the profile-independent statement.
-/

namespace Saari.EqualMass
namespace NC

open RP

/-! ## The fold environment -/

section Fold
variable {A : Type} [DecidableEq A]

/-- One item: a simple item defines its atom, a test does nothing. -/
def stepE {R : Type*} [CommRing R] (iinv : ℤ → R) (e : A → R) : Item A → A → R
  | .simple c0 a rest => Function.update e a (-(iinv c0) * ev e rest)
  | .test _ => e

def runE {R : Type*} [CommRing R] (iinv : ℤ → R) (e : A → R) (items : List (Item A)) : A → R :=
  items.foldl (stepE iinv) e

/-- The simple items as uniqueness steps. -/
def toUs : List (Item A) → List (UStep A)
  | [] => []
  | .simple c0 a rest :: its => .simple c0 a rest :: toUs its
  | .test _ :: its => toUs its

omit [DecidableEq A] in
lemma mem_toUs : ∀ (items : List (Item A)) (u : UStep A), u ∈ toUs items →
    ∃ c0 a rest, u = .simple c0 a rest ∧ Item.simple c0 a rest ∈ items
  | [], u, h => by simp [toUs] at h
  | .test _ :: its, u, h => by
    obtain ⟨c0, a, rest, h1, h2⟩ := mem_toUs its u h
    exact ⟨c0, a, rest, h1, List.mem_cons_of_mem _ h2⟩
  | .simple c1 a1 r1 :: its, u, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨c1, a1, r1, rfl, List.mem_cons_self⟩
    · obtain ⟨c0, a, rest, h1, h2⟩ := mem_toUs its u h
      exact ⟨c0, a, rest, h1, List.mem_cons_of_mem _ h2⟩

omit [DecidableEq A] in
lemma ev_congr {R : Type*} [CommRing R] (e e' : A → R) (p : PE A)
    (h : ∀ t ∈ p, ∀ b ∈ t.2, e b = e' b) : ev e p = ev e' p := by
  unfold ev
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [tev]
  rw [show t.2.map e = t.2.map e' from List.map_congr_left fun b hb => h t ht b hb]

omit [DecidableEq A] in
lemma ev_map {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (e : A → R) :
    ∀ p : PE A, ψ (ev e p) = ev (fun a => ψ (e a)) p
  | [] => by simp
  | t :: p => by
    rw [ev_cons, ev_cons, map_add, ev_map ψ e p]
    congr 1
    simp only [tev, map_mul, map_intCast, map_list_prod, List.map_map]
    rfl

lemma ok_simple {known : List A} {c0 : ℤ} {a : A} {rest : PE A}
    (h : (UStep.simple c0 a rest).ok known = true) :
    c0 ≠ 0 ∧ a ∉ known ∧ ∀ t ∈ rest, ∀ b ∈ t.2, b ∈ known := by
  simp only [UStep.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨hc0, hna⟩, hrest⟩ := h
  exact ⟨hc0, hna, fun t ht b hb => by simpa using hrest t ht b hb⟩

lemma runE_known {R : Type*} [CommRing R] (iinv : ℤ → R) :
    ∀ (items : List (Item A)) (known : List A) (e : A → R),
      scopeOK known (toUs items) = true → ∀ b ∈ known, runE iinv e items b = e b
  | [], _, _, _, _, _ => rfl
  | .test _ :: its, known, e, h, b, hb => runE_known iinv its known e h b hb
  | .simple c0 a rest :: its, known, e, h, b, hb => by
    simp only [toUs, scopeOK, Bool.and_eq_true] at h
    obtain ⟨_, hna, _⟩ := ok_simple h.1
    have := runE_known iinv its (a :: known) (stepE iinv e (.simple c0 a rest)) h.2 b
      (List.mem_cons_of_mem _ hb)
    show runE iinv (stepE iinv e (.simple c0 a rest)) its b = e b
    rw [this]
    exact Function.update_of_ne (fun hba => hna (by rw [← hba]; exact hb)) _ _

lemma runE_rel {R : Type*} [CommRing R] (iinv : ℤ → R)
    (hinv : ∀ c : ℤ, c ≠ 0 → (c : R) * iinv c = 1) :
    ∀ (items : List (Item A)) (known : List A) (e : A → R),
      scopeOK known (toUs items) = true → ∀ c0 a rest, Item.simple c0 a rest ∈ items →
      ev (runE iinv e items) ((c0, [a]) :: rest) = 0
  | [], _, _, _, _, _, _, hm => by simp at hm
  | .test _ :: its, known, e, h, c0, a, rest, hm =>
    runE_rel iinv hinv its known e h c0 a rest (by simpa using hm)
  | .simple c1 a1 r1 :: its, known, e, h, c0, a, rest, hm => by
    simp only [toUs, scopeOK, Bool.and_eq_true] at h
    obtain ⟨hc, hna, hrest⟩ := ok_simple h.1
    rcases List.mem_cons.mp hm with heq | hm'
    · injection heq with e1 e2 e3
      subst e1 e2 e3
      have hk := runE_known iinv its (a :: known) (stepE iinv e (.simple c0 a rest)) h.2
      have h1 : ev (runE iinv (stepE iinv e (.simple c0 a rest)) its) ((c0, [a]) :: rest) =
          ev (stepE iinv e (.simple c0 a rest)) ((c0, [a]) :: rest) := ev_congr _ _ _ (by
        intro t ht b hb
        rcases List.mem_cons.mp ht with rfl | ht
        · have hb' : b = a := by simpa using hb
          subst hb'
          exact hk b List.mem_cons_self
        · exact hk b (List.mem_cons_of_mem _ (hrest t ht b hb)))
      show ev (runE iinv (stepE iinv e (.simple c0 a rest)) its) _ = 0
      rw [h1, ev_cons]
      have h2 : ev (stepE iinv e (.simple c0 a rest)) rest = ev e rest := ev_congr _ _ _
        (fun t ht b hb => Function.update_of_ne (fun hba => hna (by rw [← hba]; exact hrest t ht b hb)) _ _)
      have h3 : stepE iinv e (.simple c0 a rest) a = -(iinv c0) * ev e rest :=
        Function.update_self _ _ _
      rw [h2]
      simp only [tev, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [h3]
      linear_combination (-(ev e rest)) * hinv c0 hc
    · exact runE_rel iinv hinv its (a1 :: known) _ h.2 c0 a rest hm'

lemma runE_map {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (iinv : ℤ → R)
    (iinv' : ℤ → S) (hi : ∀ c, ψ (iinv c) = iinv' c) :
    ∀ (items : List (Item A)) (e : A → R),
      (fun a => ψ (runE iinv e items a)) = runE iinv' (fun a => ψ (e a)) items
  | [], _ => rfl
  | .test _ :: its, e => runE_map ψ iinv iinv' hi its e
  | .simple c0 a rest :: its, e => by
    show (fun b => ψ (runE iinv (stepE iinv e (.simple c0 a rest)) its b)) =
      runE iinv' (stepE iinv' (fun a => ψ (e a)) (.simple c0 a rest)) its
    rw [runE_map ψ iinv iinv' hi its]
    congr 1
    funext b
    simp only [stepE, Function.update_apply]
    split_ifs
    · rw [map_mul, map_neg, hi, ev_map]
    · rfl

end Fold

/-! ## Ring homomorphisms and literals -/

section LitMap
variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

lemma evL1_map (q : R) : ∀ c : List ℤ, φ (evL1 q c) = evL1 (φ q) c
  | [] => by simp [evL1]
  | c :: cs => by simp [evL1, evL1_map q cs]

lemma evL2_map (q h : R) : ∀ r : List (List ℤ), φ (evL2 q h r) = evL2 (φ q) (φ h) r
  | [] => by simp [evL2]
  | c :: cs => by simp [evL2, evL1_map, evL2_map q h cs]

lemma evL3_map (q h w : R) : ∀ r : List (List (List ℤ)),
    φ (evL3 q h w r) = evL3 (φ q) (φ h) (φ w) r
  | [] => by simp [evL3]
  | c :: cs => by simp [evL3, evL2_map, evL3_map q h w cs]

lemma lev_map (x : R) : ∀ l : List R, φ (lev x l) = lev (φ x) (l.map φ)
  | [] => by simp [lev]
  | c :: cs => by simp [lev, lev_map x cs]

lemma litVal_map (x q h w : R) (a : Lit) :
    φ (litVal x q h w a) = litVal (φ x) (φ q) (φ h) (φ w) a := by
  unfold litVal
  rw [lev_map, List.map_map]
  congr 1
  exact List.map_congr_left fun r _ => evL3_map φ q h w r

end LitMap

/-! ## Laurent polynomials in `(h, w)` and their supports -/

section Supp
variable {K : Type*} [Field K]

/-- `K[h, h⁻¹, w]`. -/
abbrev LA (K : Type*) [Field K] := AddMonoidAlgebra K (ℤ × ℕ)

/-- The functional `d` on the exponent `p` of `h^p.1 w^p.2`. -/
def dot (d : ℤ × ℤ) (p : ℤ × ℕ) : ℤ := d.1 * p.1 + d.2 * (p.2 : ℤ)

lemma dot_add (d : ℤ × ℤ) (p p' : ℤ × ℕ) : dot d (p + p') = dot d p + dot d p' := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- The support of `g` satisfies the bounds `s` for the first `n` functionals `d`. -/
def SF (n : ℕ) (d : ℕ → ℤ × ℤ) (s : ℕ → ℤ) (g : LA K) : Prop :=
  ∀ p ∈ g.coeff.support, ∀ k < n, dot (d k) p ≤ s k

variable {n : ℕ} {d : ℕ → ℤ × ℤ}

lemma SF_zero (s : ℕ → ℤ) : SF n d s (0 : LA K) := fun p hp => by simp at hp

lemma SF_mono {s t : ℕ → ℤ} {g : LA K} (h : SF n d s g) (hst : ∀ k < n, s k ≤ t k) :
    SF n d t g := fun p hp k hk => (h p hp k hk).trans (hst k hk)

lemma SF_add {s : ℕ → ℤ} {g g' : LA K} (h : SF n d s g) (h' : SF n d s g') :
    SF n d s (g + g') := fun p hp k hk => by
  rcases Finset.mem_union.mp (Finsupp.support_add hp) with h1 | h1
  · exact h p h1 k hk
  · exact h' p h1 k hk

lemma SF_neg {s : ℕ → ℤ} {g : LA K} (h : SF n d s g) : SF n d s (-g) := fun p hp k hk =>
  h p (by rwa [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg] at hp) k hk

lemma SF_mul {s t : ℕ → ℤ} {g g' : LA K} (h : SF n d s g) (h' : SF n d t g') :
    SF n d (fun k => s k + t k) (g * g') := fun p hp k hk => by
  obtain ⟨p1, h1, p2, h2, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset g g' hp)
  rw [dot_add]
  exact add_le_add (h p1 h1 k hk) (h' p2 h2 k hk)

lemma SF_single {s : ℕ → ℤ} (p : ℤ × ℕ) (c : K) (h : ∀ k < n, dot (d k) p ≤ s k) :
    SF n d s (AddMonoidAlgebra.single p c : LA K) := fun p' hp' k hk => by
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp')
  subst this
  exact h k hk

/-- Constants. -/
noncomputable def cA : K →+* LA K := AddMonoidAlgebra.singleZeroRingHom

lemma SF_cA (c : K) : SF n d (fun _ => 0) (cA c) :=
  SF_single 0 c fun k _ => by simp [dot]

lemma SF_cmul {s : ℕ → ℤ} {g : LA K} (c : K) (h : SF n d s g) : SF n d s (cA c * g) :=
  SF_mono (SF_mul (SF_cA c) h) fun k _ => by simp

lemma SF_sum {s : ℕ → ℤ} : ∀ l : List (LA K), (∀ g ∈ l, SF n d s g) → SF n d s l.sum
  | [], _ => by simpa using SF_zero s
  | g :: l, h => by
    rw [List.sum_cons]
    exact SF_add (h g (by simp)) (SF_sum l fun g' hg' => h g' (by simp [hg']))

noncomputable def Hh : LA K := AddMonoidAlgebra.single (1, 0) 1
noncomputable def Ww : LA K := AddMonoidAlgebra.single (0, 1) 1
noncomputable def Hi : LA K := AddMonoidAlgebra.single (-1, 0) 1

lemma SF_Hh : SF n d (fun k => (d k).1) (Hh : LA K) := SF_single _ _ fun k _ => by simp [dot]
lemma SF_Ww : SF n d (fun k => (d k).2) (Ww : LA K) := SF_single _ _ fun k _ => by simp [dot]
lemma SF_Hi : SF n d (fun k => -(d k).1) (Hi : LA K) := SF_single _ _ fun k _ => by simp [dot]

lemma SF_Hi_pow : ∀ m : ℕ, SF n d (fun k => -(m : ℤ) * (d k).1) ((Hi : LA K) ^ m)
  | 0 => by
    rw [pow_zero, AddMonoidAlgebra.one_def]
    exact SF_single _ _ fun k _ => by simp [dot]
  | m + 1 => by
    rw [pow_succ]
    exact SF_mono (SF_mul (SF_Hi_pow m) SF_Hi) fun k _ => by push_cast; linarith

/-! ### Supports of literals -/

def chk2 (n : ℕ) (d : ℕ → ℤ × ℤ) (s : ℕ → ℤ) : List (List ℤ) → Bool
  | [] => true
  | c :: cs => (c.isEmpty || (List.range n).all fun k => decide (0 ≤ s k)) &&
      chk2 n d (fun k => s k - (d k).1) cs

def chk3 (n : ℕ) (d : ℕ → ℤ × ℤ) (s : ℕ → ℤ) : List (List (List ℤ)) → Bool
  | [] => true
  | r :: rs => chk2 n d s r && chk3 n d (fun k => s k - (d k).2) rs

lemma SF_evL2 (q : K) : ∀ (r : List (List ℤ)) (s : ℕ → ℤ), chk2 n d s r = true →
    SF n d s (evL2 (cA q) (Hh : LA K) r)
  | [], s, _ => SF_zero s
  | c :: cs, s, h => by
    simp only [chk2, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true,
      List.mem_range, decide_eq_true_eq] at h
    rw [evL2]
    refine SF_add ?_ (SF_mono (SF_mul SF_Hh (SF_evL2 q cs _ h.2)) fun k _ => by simp)
    rcases h.1 with rfl | h0
    · simpa [evL1] using SF_zero (K := K) s
    · rw [← evL1_map cA q c]
      exact SF_mono (SF_cA _) h0

lemma SF_evL3 (q : K) : ∀ (r : List (List (List ℤ))) (s : ℕ → ℤ), chk3 n d s r = true →
    SF n d s (evL3 (cA q) (Hh : LA K) Ww r)
  | [], s, _ => SF_zero s
  | c :: cs, s, h => by
    simp only [chk3, Bool.and_eq_true] at h
    rw [evL3]
    exact SF_add (SF_evL2 q c s h.1)
      (SF_mono (SF_mul SF_Ww (SF_evL3 q cs _ h.2)) fun k _ => by simp)

lemma SF_lev (x : K) {s : ℕ → ℤ} : ∀ l : List (LA K), (∀ g ∈ l, SF n d s g) →
    SF n d s (lev (cA x) l)
  | [], _ => SF_zero s
  | g :: l, h => by
    rw [lev]
    exact SF_add (h g (by simp)) (SF_cmul x (SF_lev x l fun g' hg' => h g' (by simp [hg'])))

/-- The literal with `h`, `w` generic. -/
noncomputable def litA (x q : K) (a : Lit) : LA K := litVal (cA x) (cA q) Hh Ww a

lemma SF_litA (x q : K) (a : Lit) (s : ℕ → ℤ) (h : a.all (chk3 n d s) = true) :
    SF n d s (litA x q a) := by
  unfold litA litVal
  refine SF_lev x _ fun g hg => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
  exact SF_evL3 q r s (List.all_eq_true.mp h r hr)

/-! ### Supports of expressions -/

variable {A : Type}

def peLe (n : ℕ) (sf : A → ℕ → ℤ) (p : PE A) (t : ℕ → ℤ) : Bool :=
  p.all fun term => (List.range n).all fun k => decide ((term.2.map fun b => sf b k).sum ≤ t k)

lemma SF_prod (e : A → LA K) (sf : A → ℕ → ℤ) (he : ∀ a, SF n d (sf a) (e a)) :
    ∀ l : List A, SF n d (fun k => (l.map fun b => sf b k).sum) (l.map e).prod
  | [] => by
    simp only [List.map_nil, List.prod_nil, List.sum_nil]
    rw [AddMonoidAlgebra.one_def]
    exact SF_single _ _ fun k _ => by simp [dot]
  | b :: l => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact SF_mul (he b) (SF_prod e sf he l)

lemma SF_ev (e : A → LA K) (sf : A → ℕ → ℤ) (he : ∀ a, SF n d (sf a) (e a)) (p : PE A)
    (t : ℕ → ℤ) (h : peLe n sf p t = true) : SF n d t (ev e p) := by
  unfold ev
  refine SF_sum _ fun g hg => ?_
  obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp hg
  simp only [peLe, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have h1 : tev e term = cA (term.1 : K) * (term.2.map e).prod := by
    simp only [tev, map_intCast]
  rw [h1]
  exact SF_mono (SF_cmul _ (SF_prod e sf he term.2)) (h term hterm)

end Supp

/-! ## Evaluation at a point -/

section Eval
variable {K : Type*} [Field K]

noncomputable def monoHom (h w : K) (hh : h ≠ 0) : Multiplicative (ℤ × ℕ) →* K where
  toFun p := h ^ (Multiplicative.toAdd p).1 * w ^ (Multiplicative.toAdd p).2
  map_one' := by simp
  map_mul' p p' := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add₀ hh, pow_add]; ring

/-- Evaluation `K[h, h⁻¹, w] → K` at `(h, w)`, `h ≠ 0`. -/
noncomputable def psi (h w : K) (hh : h ≠ 0) : LA K →ₐ[K] K :=
  AddMonoidAlgebra.lift K K (ℤ × ℕ) (monoHom h w hh)

lemma psi_single (h w : K) (hh : h ≠ 0) (p : ℤ × ℕ) (c : K) :
    psi h w hh (AddMonoidAlgebra.single p c) = c * (h ^ p.1 * w ^ p.2) := by
  rw [psi, AddMonoidAlgebra.lift_single]
  rfl

lemma psi_cA (h w : K) (hh : h ≠ 0) (c : K) : psi h w hh (cA c) = c := by
  show psi h w hh (AddMonoidAlgebra.single 0 c) = c
  rw [psi_single]; simp

lemma psi_Hh (h w : K) (hh : h ≠ 0) : psi h w hh Hh = h := by
  rw [Hh, psi_single]; simp

lemma psi_Ww (h w : K) (hh : h ≠ 0) : psi h w hh Ww = w := by
  rw [Ww, psi_single]; simp

lemma psi_Hi (h w : K) (hh : h ≠ 0) : psi h w hh Hi = h⁻¹ := by
  rw [Hi, psi_single]; simp

lemma psi_litA (x q h w : K) (hh : h ≠ 0) (a : Lit) :
    psi h w hh (litA x q a) = litVal x q h w a := by
  have := litVal_map (psi h w hh : LA K →+* K) (cA x) (cA q) Hh Ww a
  simp only [RingHom.coe_coe, psi_cA, psi_Hh, psi_Ww] at this
  exact this

lemma psi_sum (h w : K) (hh : h ≠ 0) (U : List (ℤ × ℕ)) (hU : U.Nodup) (R : LA K)
    (hs : ∀ p ∈ R.coeff.support, p ∈ U) :
    psi h w hh R = (U.map fun u => R.coeff u * (h ^ u.1 * w ^ u.2)).sum := by
  rw [psi, AddMonoidAlgebra.lift_apply,
    Finsupp.sum_of_support_subset (s := U.toFinset) _
      (fun p hp => List.mem_toFinset.mpr (hs p hp)) _ (fun _ _ => by simp),
    List.sum_toFinset _ hU]
  rfl

/-! ### Generators -/

def hexp (r4 : ℕ) : List ℕ → List ℕ → ℕ
  | f :: fs, k :: ks => (if f = r4 then k else 0) + hexp r4 fs ks
  | _, _ => 0

lemma mval_h (kv kv' : ℕ → K) (r4 : ℕ) (h : K) (h4 : kv r4 = h * kv' r4) :
    ∀ fac v : List ℕ, (∀ f ∈ fac, f ≠ r4 → kv f = kv' f) →
      mval kv fac v = h ^ hexp r4 fac v * mval kv' fac v
  | [], _, _ => by simp [mval, hexp]
  | _ :: _, [], _ => by simp [mval, hexp]
  | f :: fs, k :: ks, hf => by
    have ih := mval_h kv kv' r4 h h4 fs ks (fun g hg => hf g (by simp [hg]))
    simp only [mval, hexp, ih]
    by_cases hfr : f = r4
    · subst hfr
      rw [ite_eq_left rfl, h4, pow_add, mul_pow]; ring
    · rw [ite_eq_right hfr, hf f (by simp) hfr, zero_add]; ring

lemma mval_congr (kv kv' : ℕ → K) : ∀ fac v : List ℕ, (∀ f ∈ fac, kv f = kv' f) →
    mval kv fac v = mval kv' fac v
  | [], _, _ => by simp [mval]
  | _ :: _, [], _ => by simp [mval]
  | f :: fs, k :: ks, hf => by
    simp only [mval, hf f (by simp), mval_congr kv kv' fs ks (fun g hg => hf g (by simp [hg]))]

/-- The literal of register `r`. -/
def litAt (prog : List Ins) (r : ℕ) : Lit :=
  match prog[r]? with
  | some (.lit a) => a
  | _ => []

def isLitAt (prog : List Ins) (r : ℕ) : Bool :=
  match prog[r]? with
  | some (.lit _) => true
  | _ => false

/-- The values of the literal registers. -/
def lkv (prog : List Ins) (x q h w : K) (r : ℕ) : K := litVal x q h w (litAt prog r)

lemma kv_lit {x q h w : K} {prog : List Ins} {kv : ℕ → K} (T : Trace x q h w prog kv) (r : ℕ)
    (hl : isLitAt prog r = true) : kv r = lkv prog x q h w r := by
  unfold isLitAt at hl
  unfold lkv litAt
  split at hl
  · next a heq => exact T.hlit r a heq
  · simp at hl

variable {A : Type}

/-- The generic value of a generator atom. -/
noncomputable def gA (prog : List Ins) (fac : List ℕ) (r4 : ℕ) (num : A → ℕ)
    (dexp : A → List ℕ) (x q : K) (b : A) : LA K :=
  cA ((mval (lkv prog x q 1 0) fac (dexp b))⁻¹) * Hi ^ hexp r4 fac (dexp b) *
    litA x q (litAt prog (num b))

def genOK (n : ℕ) (d : ℕ → ℤ × ℤ) (sf : A → ℕ → ℤ) (prog : List Ins) (fac : List ℕ) (r4 : ℕ)
    (num : A → ℕ) (dexp : A → List ℕ) (b : A) : Bool :=
  (litAt prog (num b)).all (chk3 n d fun k => sf b k + (hexp r4 fac (dexp b) : ℤ) * (d k).1)

lemma SF_gA {n : ℕ} {d : ℕ → ℤ × ℤ} {sf : A → ℕ → ℤ} {prog : List Ins} {fac : List ℕ} {r4 : ℕ}
    {num : A → ℕ} {dexp : A → List ℕ} (x q : K) {b : A}
    (h : genOK n d sf prog fac r4 num dexp b = true) :
    SF n d (sf b) (gA prog fac r4 num dexp x q b) :=
  SF_mono (SF_mul (SF_mul (SF_cA _) (SF_Hi_pow _)) (SF_litA x q _ _ h)) fun k _ =>
    le_of_eq (by ring)

lemma psi_gA {prog : List Ins} {fac : List ℕ} {r4 : ℕ} {num : A → ℕ} {dexp : A → List ℕ}
    (x q : K) (h4 : ∀ h w : K, lkv prog x q h w r4 = h * lkv prog x q 1 0 r4)
    (hconst : ∀ f ∈ fac, f ≠ r4 → ∀ h w : K, lkv prog x q h w f = lkv prog x q 1 0 f)
    (h w : K) (hh : h ≠ 0) (b : A) :
    psi h w hh (gA prog fac r4 num dexp x q b) = fenv (lkv prog x q h w) fac num dexp b := by
  unfold gA fenv
  rw [map_mul, map_mul, map_pow, psi_cA, psi_Hi, psi_litA,
    mval_h (lkv prog x q h w) (lkv prog x q 1 0) r4 h (h4 h w) fac (dexp b)
      (fun f hf hne => hconst f hf hne h w)]
  rw [div_eq_mul_inv, mul_inv, inv_pow]
  show _ * _ * lkv prog x q h w (num b) = _
  ring

/-! ### Checks of the items -/

def itemOK (n : ℕ) (sf : A → ℕ → ℤ) (sU : List (ℕ → ℤ)) [DecidableEq A] (known : List A) :
    Item A → Bool
  | .simple _ a rest => peLe n sf rest (sf a)
  | .test rel => (sU.any fun s => peLe n sf rel s) && rel.all fun t => t.2.all fun b => known.contains b

lemma SF_run [DecidableEq A] {n : ℕ} {d : ℕ → ℤ × ℤ} (sf : A → ℕ → ℤ) (sU : List (ℕ → ℤ))
    (known : List A) (iinv : ℤ → LA K) (hi : ∀ c, ∃ c', iinv c = cA c') :
    ∀ (items : List (Item A)) (e : A → LA K), (∀ a, SF n d (sf a) (e a)) →
      items.all (itemOK n sf sU known) = true → ∀ a, SF n d (sf a) (runE iinv e items a)
  | [], _, he, _, a => he a
  | .test _ :: its, e, he, h, a => by
    rw [List.all_cons, Bool.and_eq_true] at h
    exact SF_run sf sU known iinv hi its e he h.2 a
  | .simple c0 b rest :: its, e, he, h, a => by
    rw [List.all_cons, Bool.and_eq_true] at h
    refine SF_run sf sU known iinv hi its _ (fun a' => ?_) h.2 a
    simp only [stepE, Function.update_apply]
    split_ifs with hab
    · subst hab
      obtain ⟨c', hc'⟩ := hi c0
      rw [hc', neg_mul]
      exact SF_neg (SF_cmul c' (SF_ev e sf he rest _ h.1))
    · exact he a'

end Eval

/-! ## Unisolvence -/

section Uni
variable {K : Type*} [Field K]

lemma sum_swap {α β M : Type*} [AddCommMonoid M] (l2 : List β) (f : α → β → M) :
    ∀ l1 : List α, (l1.map fun a => (l2.map fun b => f a b).sum).sum =
      (l2.map fun b => (l1.map fun a => f a b).sum).sum
  | [] => by simp
  | a :: l1 => by
    simp only [List.map_cons, List.sum_cons, sum_swap l2 f l1, List.sum_map_add]

lemma sum_ite_nodup {α : Type*} [DecidableEq α] (g : α → K) (c : K) (u : α) :
    ∀ U : List α, U.Nodup → u ∈ U → (U.map fun u' => g u' * (if u = u' then c else 0)).sum = g u * c
  | [], _, h => by simp at h
  | v :: vs, hn, h => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.sum_cons]
    by_cases huv : u = v
    · subst huv
      have h0 : (vs.map fun u' => g u' * (if u = u' then c else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hy
        rw [ite_eq_right (fun e : u = u' => hn.1 (by rw [e]; exact hu')), mul_zero]
      rw [h0, ite_eq_left rfl, add_zero]
    · rw [ite_eq_right huv, mul_zero, zero_add]
      exact sum_ite_nodup g c u vs hn.2 ((List.mem_cons.mp h).resolve_left huv)

/-- Entry of the scaled Vandermonde matrix times the weight. -/
def uniT (E : ℕ) (nc : (ℤ × ℤ) × ℤ) (u' : ℤ × ℕ) : ℤ :=
  nc.2 * nc.1.1 ^ ((E : ℤ) + u'.1).toNat * nc.1.2 ^ u'.2

/-- `W * (h0^(E+e) w0^j) = den • 1`. -/
def uniOK (U : List (ℤ × ℕ)) (nd : List (ℤ × ℤ)) (W : List (List ℤ)) (E : ℕ) (den : ℤ) : Bool :=
  (List.zip U W).all fun uw => U.all fun u' =>
    decide (((List.zip nd uw.2).map fun nc => uniT E nc u').sum = if uw.1 = u' then den else 0)

theorem uni [CharZero K] {U : List (ℤ × ℕ)} {nd : List (ℤ × ℤ)} {W : List (List ℤ)} {E : ℕ}
    {den : ℤ} (hU : U.Nodup) (hlen : U.length ≤ W.length) (hden : den ≠ 0)
    (hE : ∀ u ∈ U, 0 ≤ (E : ℤ) + u.1) (hW : uniOK U nd W E den = true)
    (hnz : ∀ nn ∈ nd, nn.1 ≠ 0) (R : LA K) (hs : ∀ p ∈ R.coeff.support, p ∈ U)
    (hz : ∀ nn ∈ nd, ∀ hn : ((nn.1 : ℤ) : K) ≠ 0, psi (nn.1 : K) (nn.2 : K) hn R = 0) : R = 0 := by
  have key : ∀ u ∈ U, R.coeff u = 0 := by
    intro u hu
    have hmem0 : u ∈ (List.zip U W).map Prod.fst := by rw [List.map_fst_zip hlen]; exact hu
    obtain ⟨⟨u0, row⟩, hmem, rfl⟩ := List.mem_map.mp hmem0
    simp only [uniOK, List.all_eq_true, decide_eq_true_eq] at hW
    have hrow := hW _ hmem
    have hS : ((List.zip nd row).map fun nc : (ℤ × ℤ) × ℤ => (nc.2 : K) * (nc.1.1 : K) ^ E *
        (U.map fun u' => R.coeff u' * ((nc.1.1 : K) ^ u'.1 * (nc.1.2 : K) ^ u'.2)).sum).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨nc, hnc, rfl⟩ := List.mem_map.mp hy
      have hn : nc.1 ∈ nd := (List.of_mem_zip hnc).1
      have hn0 : ((nc.1.1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ hn)
      rw [← psi_sum _ _ hn0 U hU R hs, hz _ hn hn0, mul_zero]
    have h2 : ∀ nc ∈ List.zip nd row, (fun nc : (ℤ × ℤ) × ℤ => (nc.2 : K) * (nc.1.1 : K) ^ E *
        (U.map fun u' => R.coeff u' * ((nc.1.1 : K) ^ u'.1 * (nc.1.2 : K) ^ u'.2)).sum) nc =
        (fun nc : (ℤ × ℤ) × ℤ => (U.map fun u' => R.coeff u' * ((uniT E nc u' : ℤ) : K)).sum) nc := by
      intro nc hnc
      have hn : nc.1 ∈ nd := (List.of_mem_zip hnc).1
      have hn0 : ((nc.1.1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ hn)
      show _ * (U.map _).sum = (U.map _).sum
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun u' hu' => ?_
      have e1 : ((nc.1.1 : ℤ) : K) ^ E * ((nc.1.1 : ℤ) : K) ^ u'.1 =
          ((nc.1.1 : ℤ) : K) ^ ((E : ℤ) + u'.1).toNat := by
        rw [← zpow_natCast _ ((E : ℤ) + u'.1).toNat, Int.toNat_of_nonneg (hE u' hu'),
          zpow_add₀ hn0, zpow_natCast]
      simp only [uniT]
      push_cast
      rw [← e1]; ring
    rw [List.map_congr_left h2, sum_swap] at hS
    have h3 : ∀ u' ∈ U, (fun u' : ℤ × ℕ => ((List.zip nd row).map fun nc : (ℤ × ℤ) × ℤ =>
        R.coeff u' * ((uniT E nc u' : ℤ) : K)).sum) u' =
        (fun u' : ℤ × ℕ => R.coeff u' * (if u0 = u' then (den : K) else 0)) u' := by
      intro u' hu'
      show (List.map _ _).sum = _
      rw [List.sum_map_mul_left]
      congr 1
      have := congrArg (Int.cast : ℤ → K) (hrow u' hu')
      rw [Int.cast_list_sum, List.map_map] at this
      rw [show (List.map (fun nc : (ℤ × ℤ) × ℤ => ((uniT E nc u' : ℤ) : K)) (List.zip nd row)) =
        List.map ((Int.cast : ℤ → K) ∘ fun nc => uniT E nc u') (List.zip nd row) from rfl, this]
      split_ifs <;> simp
    rw [List.map_congr_left h3, sum_ite_nodup _ _ u0 U hU hu] at hS
    exact (mul_eq_zero.mp hS).resolve_right (Int.cast_ne_zero.mpr hden)
  apply AddMonoidAlgebra.ext
  ext p
  by_cases hp : p ∈ R.coeff.support
  · simpa using key p (hs p hp)
  · simpa using Finsupp.notMem_support_iff.mp hp

end Uni

/-! ## Splitting the read-back check -/

lemma recsOK_append {A : Type} [DecidableEq A] (look : ℕ → Option Ins) (one fuel : ℕ)
    (fac : List ℕ) (num : A → ℕ) (dexp : A → List ℕ) :
    ∀ (its1 : List (Item A)) (R1 : List TRec) (its2 : List (Item A)) (R2 : List TRec),
      recsOK look one fuel fac num dexp its1 R1 = true →
      recsOK look one fuel fac num dexp its2 R2 = true →
      recsOK look one fuel fac num dexp (its1 ++ its2) (R1 ++ R2) = true
  | [], [], _, _, _, h2 => h2
  | [], _ :: _, _, _, h1, _ => by simp [recsOK] at h1
  | _ :: _, [], _, _, h1, _ => by simp [recsOK] at h1
  | it :: its, R :: Rs, its2, R2, h1, h2 => by
    simp only [recsOK, Bool.and_eq_true] at h1
    simp only [List.cons_append, recsOK, Bool.and_eq_true]
    exact ⟨h1.1, recsOK_append look one fuel fac num dexp its Rs its2 R2 h1.2 h2⟩

/-! ## The interpolation theorem -/

/-- **Interpolation.** If the program has a trace at every node, the read-back check holds and
the support data are consistent, then at every `(h, w)` with `h ≠ 0` there is an environment
satisfying all items whose generator atoms are the literal fractions. -/
theorem interp_items {A : Type} [DecidableEq A] {K : Type*} [Field K] [CharZero K]
    {prog : List Ins} {one fuel : ℕ} {fac : List ℕ} {r4 : ℕ} {num : A → ℕ} {dexp : A → List ℕ}
    {items : List (Item A)} {recs : List TRec} {gens : List A}
    {n : ℕ} {d : ℕ → ℤ × ℤ} {sf : A → ℕ → ℤ} {sU : List (ℕ → ℤ)}
    {U : List (ℤ × ℕ)} {nd : List (ℤ × ℤ)} {W : List (List ℤ)} {E : ℕ} {den : ℤ}
    (hscope : scopeOK gens (toUs items) = true)
    (hgen : gens.all (genOK n d sf prog fac r4 num dexp) = true)
    (hitems : items.all (itemOK n sf sU ((toUs items).map UStep.piv ++ gens)) = true)
    (hrecs : recsOK (lookI (mkIdx prog)) one fuel fac num dexp items recs = true)
    (hlitreg : (fac ++ gens.map num).all (isLitAt prog) = true)
    (hUs : ∀ s ∈ sU, ∀ p : ℤ × ℕ, (∀ k < n, dot (d k) p ≤ s k) → p ∈ U)
    (hU : U.Nodup) (hlen : U.length ≤ W.length) (hden : den ≠ 0)
    (hE : ∀ u ∈ U, 0 ≤ (E : ℤ) + u.1) (hW : uniOK U nd W E den = true)
    (hnz : ∀ nn ∈ nd, nn.1 ≠ 0) (x q : K)
    (hT : ∀ nn ∈ nd, ∃ kv : ℕ → K, Trace x q ((nn.1 : ℤ) : K) ((nn.2 : ℤ) : K) prog kv)
    (h4 : ∀ h w : K, lkv prog x q h w r4 = h * lkv prog x q 1 0 r4)
    (hconst : ∀ f ∈ fac, f ≠ r4 → ∀ h w : K, lkv prog x q h w f = lkv prog x q 1 0 f)
    (hfac : ∀ f ∈ fac, lkv prog x q 1 0 f ≠ 0) (h w : K) (hh : h ≠ 0) :
    ∃ e' : A → K, (∀ it ∈ items, ev e' it.rel = 0) ∧
      ∀ b ∈ gens, e' b = fenv (lkv prog x q h w) fac num dexp b := by
  classical
  let iA : ℤ → LA K := fun c => cA ((c : K)⁻¹)
  let iK : ℤ → K := fun c => (c : K)⁻¹
  let e0 : A → LA K := fun b => if b ∈ gens then gA prog fac r4 num dexp x q b else 0
  let ef : A → LA K := runE iA e0 items
  have hinvK : ∀ c : ℤ, c ≠ 0 → (c : K) * iK c = 1 := fun c hc =>
    mul_inv_cancel₀ (Int.cast_ne_zero.mpr hc)
  have hSF0 : ∀ a, SF n d (sf a) (e0 a) := by
    intro a
    show SF n d (sf a) (if a ∈ gens then gA prog fac r4 num dexp x q a else 0)
    split_ifs with ha
    · exact SF_gA x q (List.all_eq_true.mp hgen a ha)
    · exact SF_zero _
  have hSF : ∀ a, SF n d (sf a) (ef a) :=
    SF_run sf sU _ iA (fun c => ⟨_, rfl⟩) items e0 hSF0 hitems
  have hev : ∀ (h w : K) (hh : h ≠ 0),
      (fun a => psi h w hh (ef a)) = runE iK (fun a => psi h w hh (e0 a)) items :=
    fun h w hh => runE_map (psi h w hh : LA K →+* K) iA iK (fun c => psi_cA h w hh _) items e0
  have hgens : ∀ (h w : K) (hh : h ≠ 0), ∀ b ∈ gens,
      psi h w hh (ef b) = fenv (lkv prog x q h w) fac num dexp b := by
    intro h w hh b hb
    show psi h w hh (runE iA e0 items b) = _
    rw [runE_known iA items gens e0 hscope b hb]
    show psi h w hh (if b ∈ gens then gA prog fac r4 num dexp x q b else 0) = _
    rw [ite_eq_left hb]
    exact psi_gA x q h4 hconst h w hh b
  have hsimple : ∀ (h w : K) (hh : h ≠ 0), ∀ c0 a rest, Item.simple c0 a rest ∈ items →
      ev (fun a => psi h w hh (ef a)) ((c0, [a]) :: rest) = 0 := by
    intro h w hh c0 a rest hm
    rw [hev]
    exact runE_rel iK hinvK items gens _ hscope c0 a rest hm
  refine ⟨fun a => psi h w hh (ef a), ?_, hgens h w hh⟩
  intro it hit
  cases it with
  | simple c0 a rest => exact hsimple h w hh c0 a rest hit
  | test rel =>
    have hio := List.all_eq_true.mp hitems _ hit
    simp only [itemOK, Bool.and_eq_true] at hio
    obtain ⟨s0, hs0, hle0⟩ := List.any_eq_true.mp hio.1
    have hR : ev ef rel = 0 := by
      refine uni hU hlen hden hE hW hnz _
        (fun p hp => hUs s0 hs0 p (SF_ev ef sf hSF rel s0 hle0 p hp)) ?_
      intro nn hnn hn0
      obtain ⟨kv, T⟩ := hT nn hnn
      have hmap := ev_map (psi (nn.1 : K) (nn.2 : K) hn0 : LA K →+* K) ef rel
      rw [RingHom.coe_coe] at hmap
      rw [hmap]
      have hlr : ∀ r ∈ fac ++ gens.map num, kv r = lkv prog x q (nn.1 : K) (nn.2 : K) r :=
        fun r hr => kv_lit T r (List.all_eq_true.mp hlitreg r hr)
      have hkfac : ∀ f ∈ fac, kv f ≠ 0 := by
        intro f hf
        rw [hlr f (List.mem_append_left _ hf)]
        by_cases h4' : f = r4
        · subst h4'
          rw [h4]
          exact mul_ne_zero hn0 (hfac f hf)
        · rw [hconst f hf h4']
          exact hfac f hf
      have hfall := recs_sound T (lookI_mkIdx _) hkfac items recs hrecs
      have hag : ∀ b ∈ gens, (fun a => psi (nn.1 : K) (nn.2 : K) hn0 (ef a)) b =
          fenv kv fac num dexp b := by
        intro b hb
        show psi (nn.1 : K) (nn.2 : K) hn0 (ef b) = _
        rw [hgens _ _ hn0 b hb]
        unfold fenv
        rw [hlr (num b) (List.mem_append_right _ (List.mem_map_of_mem hb)),
          mval_congr kv (lkv prog x q (nn.1 : K) (nn.2 : K)) fac (dexp b)
            (fun f hf => hlr f (List.mem_append_left _ hf))]
      have hpiv := agree_steps (fun a => psi (nn.1 : K) (nn.2 : K) hn0 (ef a))
        (fenv kv fac num dexp) (toUs items) gens hag hscope
        (fun u hu => by
          obtain ⟨c0, a, rest, rfl, hm⟩ := mem_toUs items u hu
          exact ⟨hsimple _ _ hn0 c0 a rest hm, hfall _ hm⟩)
        (fun rel piv hm => by
          obtain ⟨c0, a, rest, he, _⟩ := mem_toUs items _ hm
          cases he)
      have hagree : ∀ t ∈ rel, ∀ b ∈ t.2, (fun a => psi (nn.1 : K) (nn.2 : K) hn0 (ef a)) b =
          fenv kv fac num dexp b := by
        intro t ht b hb
        have hk : b ∈ (toUs items).map UStep.piv ++ gens := by
          have := List.all_eq_true.mp (List.all_eq_true.mp hio.2 t ht) b hb
          simpa using this
        rcases List.mem_append.mp hk with h1 | h1
        · exact hpiv b h1
        · exact hag b h1
      rw [ev_congr _ _ rel hagree]
      exact hfall _ hit
    have hmap := ev_map (psi h w hh : LA K →+* K) ef rel
    rw [RingHom.coe_coe] at hmap
    show ev (fun a => psi h w hh (ef a)) rel = 0
    rw [← hmap, hR, map_zero]

end NC
end Saari.EqualMass
