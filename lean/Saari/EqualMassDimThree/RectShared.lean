import Saari.EqualMassDimThree.RectCertHelpers

open Set
open scoped Polynomial

namespace Saari.EqualMass

set_option maxRecDepth 64000

lemma poly2MajValid_X :
    Poly2MajValid ⟨1, 1⟩ (Polynomial.X : Polynomial (Polynomial ℤ)) := by
  have heq : (Polynomial.X : Polynomial (Polynomial ℤ)) = listToPolyInt2 [[], [1]] := by
    simp [listToPolyInt2, listToPolyInt]
  rw [heq]
  simpa [listPoly2Maj, evalList2AbsSum, evalListAbsSum] using
    poly2MajValid_listToPolyInt2 [[], [1]] 1 (by omega) (by decide)

lemma m1_zero : Poly1MajValid majZero (0 : Polynomial ℤ) :=
  HasPolyMajorant.valid_zero (R := Polynomial ℤ)
lemma m1_one : Poly1MajValid ⟨1, 1⟩ (1 : Polynomial ℤ) :=
  HasPolyMajorant.valid_one (R := Polynomial ℤ)
lemma m1_add {p q : MajPair} {x y : Polynomial ℤ}
    (hx : Poly1MajValid p x) (hy : Poly1MajValid q y) :
    Poly1MajValid (majAdd p q) (x + y) :=
  HasPolyMajorant.valid_add (R := Polynomial ℤ) hx hy
lemma m1_sub {p q : MajPair} {x y : Polynomial ℤ}
    (hx : Poly1MajValid p x) (hy : Poly1MajValid q y) :
    Poly1MajValid (majAdd p q) (x - y) :=
  HasPolyMajorant.valid_sub (R := Polynomial ℤ) hx hy
lemma m1_mul {p q : MajPair} {x y : Polynomial ℤ}
    (hx : Poly1MajValid p x) (hy : Poly1MajValid q y) :
    Poly1MajValid (majMul p q) (x * y) :=
  HasPolyMajorant.valid_mul (R := Polynomial ℤ) hx hy

lemma m2_zero : Poly2MajValid majZero (0 : Polynomial (Polynomial ℤ)) :=
  HasPolyMajorant.valid_zero (R := Polynomial (Polynomial ℤ))
lemma m2_one : Poly2MajValid ⟨1, 1⟩ (1 : Polynomial (Polynomial ℤ)) :=
  HasPolyMajorant.valid_one (R := Polynomial (Polynomial ℤ))
lemma m2_add {p q : MajPair} {x y : Polynomial (Polynomial ℤ)}
    (hx : Poly2MajValid p x) (hy : Poly2MajValid q y) :
    Poly2MajValid (majAdd p q) (x + y) :=
  HasPolyMajorant.valid_add (R := Polynomial (Polynomial ℤ)) hx hy
lemma m2_sub {p q : MajPair} {x y : Polynomial (Polynomial ℤ)}
    (hx : Poly2MajValid p x) (hy : Poly2MajValid q y) :
    Poly2MajValid (majAdd p q) (x - y) :=
  HasPolyMajorant.valid_sub (R := Polynomial (Polynomial ℤ)) hx hy
lemma m2_mul {p q : MajPair} {x y : Polynomial (Polynomial ℤ)}
    (hx : Poly2MajValid p x) (hy : Poly2MajValid q y) :
    Poly2MajValid (majMul p q) (x * y) :=
  HasPolyMajorant.valid_mul (R := Polynomial (Polynomial ℤ)) hx hy
lemma m2_pow {p : MajPair} {x : Polynomial (Polynomial ℤ)}
    (hx : Poly2MajValid p x) : ∀ n : ℕ, Poly2MajValid (majPow p n) (x ^ n)
  | 0 => m2_one
  | n + 1 => by rw [pow_succ]; exact m2_mul (m2_pow hx n) hx

lemma m3_zero : Poly3TDegValid majZero (0 : PolyInt3) := poly3TDegValid_zero
lemma m3_add {p q : MajPair} {x y : PolyInt3}
    (hx : Poly3TDegValid p x) (hy : Poly3TDegValid q y) :
    Poly3TDegValid (majAdd p q) (x + y) := poly3TDegValid_add hx hy
lemma m3_sub {p q : MajPair} {x y : PolyInt3}
    (hx : Poly3TDegValid p x) (hy : Poly3TDegValid q y) :
    Poly3TDegValid (majAdd p q) (x - y) := poly3TDegValid_sub hx hy
lemma m3_mul {p q : MajPair} {x y : PolyInt3}
    (hx : Poly3TDegValid p x) (hy : Poly3TDegValid q y) :
    Poly3TDegValid (majMul p q) (x * y) := poly3TDegValid_mul hx hy
lemma m3_pow {p : MajPair} {x : PolyInt3}
    (hx : Poly3TDegValid p x) : ∀ n : ℕ, Poly3TDegValid (majPow p n) (x ^ n)
  | 0 => poly3TDegValid_one
  | n + 1 => by rw [pow_succ]; exact m3_mul (m3_pow hx n) hx

theorem sound_eval_fast {R : Type*} [CommRing R] (φ : R →+* ℤ)
    (w₁ w₂ dsq u : R) (b c p q y : BiQuad R w₁ w₂)
    {w1_B w2_B dsq_B u_B : ℤ} {b_B c_B p_B q_B : BiQuad ℤ w1_B w2_B}
    {K : ℕ} {specs : List (ℕ × BiQuad ℤ w1_B w2_B)}
    (hchk : checkFastPotScaledSpecs w1_B w2_B dsq_B u_B b_B c_B p_B q_B K specs = true)
    (tgt_B : BiQuad ℤ w1_B w2_B) {k : ℕ}
    (hw1 : φ w₁ = w1_B) (hw2 : φ w₂ = w2_B)
    (hdsq : φ dsq = dsq_B) (hu : φ u = u_B)
    (hb : bqEqComponents (BiQuad.mapHom φ w₁ w₂ b) b_B)
    (hc : bqEqComponents (BiQuad.mapHom φ w₁ w₂ c) c_B)
    (hp : bqEqComponents (BiQuad.mapHom φ w₁ w₂ p) p_B)
    (hq : bqEqComponents (BiQuad.mapHom φ w₁ w₂ q) q_B)
    (hy : bqEqComponents (BiQuad.mapHom φ w₁ w₂ y) tgt_B)
    (hmem : (k, tgt_B) ∈ specs) (hk : k ≤ K) :
    BiQuad.mapHom φ w₁ w₂
      (rectPotScaled (BiQuad.inlHom w₁ w₂ dsq) (BiQuad.inlHom w₁ w₂ u) b c p q K k) =
      BiQuad.mapHom φ w₁ w₂ y :=
  checkFastPotScaledSpecs_sound_eval φ w₁ w₂ dsq u b c p q y hw1 hw2 hdsq hu hb hc hp hq hchk hy hmem hk

lemma bqEq_zero {R : Type*} [CommRing R] (φ : R →+* ℤ) (w₁ w₂ : R) (w1_B w2_B : ℤ) :
    bqEqComponents (BiQuad.mapHom φ w₁ w₂ 0) (0 : BiQuad ℤ w1_B w2_B) :=
  ⟨map_zero φ, map_zero φ, map_zero φ, map_zero φ⟩

lemma bqEq_one {R : Type*} [CommRing R] (φ : R →+* ℤ) (w₁ w₂ : R) (w1_B w2_B : ℤ) :
    bqEqComponents (BiQuad.mapHom φ w₁ w₂ 1) (1 : BiQuad ℤ w1_B w2_B) :=
  ⟨map_one φ, map_zero φ, map_zero φ, map_zero φ⟩

lemma bqEq_gen1 {R : Type*} [CommRing R] (φ : R →+* ℤ) (w₁ w₂ : R) (w1_B w2_B : ℤ) :
    bqEqComponents (BiQuad.mapHom φ w₁ w₂ (BiQuad.gen1 w₁ w₂)) (BiQuad.gen1 w1_B w2_B) :=
  ⟨map_zero φ, map_one φ, map_zero φ, map_zero φ⟩

lemma bqEq_gen2 {R : Type*} [CommRing R] (φ : R →+* ℤ) (w₁ w₂ : R) (w1_B w2_B : ℤ) :
    bqEqComponents (BiQuad.mapHom φ w₁ w₂ (BiQuad.gen2 w₁ w₂)) (BiQuad.gen2 w1_B w2_B) :=
  ⟨map_zero φ, map_zero φ, map_one φ, map_zero φ⟩

lemma bqEq_inl {R : Type*} [CommRing R] (φ : R →+* ℤ) (w₁ w₂ r : R) (w1_B w2_B : ℤ)
    {r_B : ℤ} (hr : φ r = r_B) :
    bqEqComponents (BiQuad.mapHom φ w₁ w₂ (BiQuad.inlHom w₁ w₂ r)) (BiQuad.inlHom w1_B w2_B r_B) :=
  ⟨by rw [BiQuad.mapHom_c0, BiQuad.inlHom_c0, BiQuad.inlHom_c0]; exact hr,
   map_zero φ, map_zero φ, map_zero φ⟩

lemma bqEq_mk0 {R : Type*} [CommRing R] (φ : R →+* ℤ) (w₁ w₂ a : R) (w1_B w2_B : ℤ)
    {a_B : ℤ} (ha : φ a = a_B) :
    bqEqComponents (BiQuad.mapHom φ w₁ w₂ ⟨a, 0, 0, 0⟩) (⟨a_B, 0, 0, 0⟩ : BiQuad ℤ w1_B w2_B) :=
  ⟨by rw [BiQuad.mapHom_c0]; exact ha, map_zero φ, map_zero φ, map_zero φ⟩

lemma bqEq_mk1 {R : Type*} [CommRing R] (φ : R →+* ℤ) (w₁ w₂ a : R) (w1_B w2_B : ℤ)
    {a_B : ℤ} (ha : φ a = a_B) :
    bqEqComponents (BiQuad.mapHom φ w₁ w₂ ⟨0, a, 0, 0⟩) (⟨0, a_B, 0, 0⟩ : BiQuad ℤ w1_B w2_B) :=
  ⟨map_zero φ, by rw [BiQuad.mapHom_c1]; exact ha, map_zero φ, map_zero φ⟩

lemma bqEq_mk3 {R : Type*} [CommRing R] (φ : R →+* ℤ) (w₁ w₂ a : R) (w1_B w2_B : ℤ)
    {a_B : ℤ} (ha : φ a = a_B) :
    bqEqComponents (BiQuad.mapHom φ w₁ w₂ ⟨0, 0, 0, a⟩) (⟨0, 0, 0, a_B⟩ : BiQuad ℤ w1_B w2_B) :=
  ⟨map_zero φ, map_zero φ, map_zero φ, by rw [BiQuad.mapHom_c3]; exact ha⟩


/-! ### Kernel-reducible balanced Kronecker unpacking (size budget): recovers the trimmed
coefficient rows of a bivariate integer polynomial from its value at `(2^w, 2^(w*D))`. -/

def sbForceNat {α : Type} (v : ℕ) (k : ℕ → α) : α :=
  match Nat.add v 1 with
  | 0 => k 0
  | Nat.succ n => k n

def sbRow (B half : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, x =>
    sbForceNat (x / B) fun x' =>
      match sbRow B half n x' with
      | [] => if x % B = half then [] else [Int.subNatNat (x % B) half]
      | y :: ys => Int.subNatNat (x % B) half :: y :: ys

def sbRows (B half D : ℕ) : ℕ → ℕ → List (List ℤ)
  | 0, _ => []
  | m + 1, x =>
    sbForceNat (x / B ^ D) fun x' =>
      match sbRows B half D m x', sbRow B half D (x % B ^ D) with
      | [], [] => []
      | [], y :: ys => [y :: ys]
      | r :: rs, [] => [] :: r :: rs
      | r :: rs, y :: ys => (y :: ys) :: r :: rs

def sbUnpack2 (w D m : ℕ) (V : ℤ) : List (List ℤ) :=
  sbRows (2 ^ w) (2 ^ (w - 1)) D m
    (Int.toNat (V + Int.ofNat (2 ^ (w - 1) * ((2 ^ (w * (D * m)) - 1) / (2 ^ w - 1)))))

end Saari.EqualMass
