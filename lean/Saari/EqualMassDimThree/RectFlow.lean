import Saari.EqualMassDimThree.Kronecker

/-!
# Equal-Mass `d = 3`: Biquadratic Extension Ring, Universal `δ`-Scaled Cleared-Denominator Rectangle Jet Flow, `L₁`-Majorant Kronecker Verifier, & `unitRectConfig` Bridge (`0 sorry`)

Verified in Lean with `0 sorry` and `0` custom axioms:
1. **`BiQuad R w₁ w₂` (`0 sorry`):**
   Rank-4 commutative ring extension `R[β, κ] / (β² - w₁, κ² - w₂)` with canonical ring
   homomorphisms `inlHom`, `mapHom`, and `liftHom`.
2. **`rectPotScaled` & `rectPotScaled_homog` (`0 sorry`):**
   Universal cleared-denominator 17-component rectangle jet recursion over any `[CommRing R]`,
   commuting with arbitrary ring homomorphisms (`map_rectPotScaled`) and satisfying exact
   weighted homogeneity
   `rectPotScaled (δ² * dsq) u (δ b) (δ c) (δ p) (δ q) K k = δᵏ * rectPotScaled dsq u b c p q K k`.
3. **`Poly1Majorant` / `Poly2Majorant` & CPS-Strict `BiQuad ℤ` Kronecker Verifier (`0 sorry`):**
   Sharp 4-component `(deg_u, L₁)` majorant tracker + CPS-strict integer evaluator proving
   univariate (`ℤ[u]`) and bivariate (`ℤ[u][t]`) `BiQuad` jet identities in pure kernel `decide`
   (zero `native_decide`, zero stored intermediate series tables).
4. **Exact `Saari.EqualMassJetFlow` Bridge at `unitRectConfig u` (`u ∈ Ioo 0 1`, `0 sorry`):**
   - `jetFrameAxis_unitRectConfig`, `jetShapeVecC_unitRectConfig`, `exists_rectVelVec_params`,
   - `rect_ad_zero_of_first_jet` (`a = 0 ∧ d = 0` at `k = 1`),
   - `aeval_splitKineticQuad_unitRect_ad_zero` (Case A `B = 0` and Case B virial equation),
   - `aeval_jetPotDeriv_unitRect_ad_zero` (Case B -> `rectPotScaled 1`),
   - `aeval_homogComponent_jetPotDeriv_unitRect_ad_zero` (Case A -> `rectPotScaled 0`),
   - `rectPotScaled_two_eq` & `rectPotScaled_three_eq` (`k = 2` linear system and `k = 3` 3-branch split).
-/

open scoped BigOperators Polynomial
open Finset Set

namespace Saari.EqualMass

/-! ## 1. Biquadratic Ring Extension `BiQuad R w₁ w₂` (`R[β, κ] / (β² - w₁, κ² - w₂)`) -/

@[ext]
structure BiQuad (R : Type*) (w₁ w₂ : R) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  deriving DecidableEq

namespace BiQuad

section CommRing
variable {R : Type*} [CommRing R] {w₁ w₂ : R}

instance : Zero (BiQuad R w₁ w₂) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (BiQuad R w₁ w₂) := ⟨⟨1, 0, 0, 0⟩⟩
instance instAdd : Add (BiQuad R w₁ w₂) :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance instNeg : Neg (BiQuad R w₁ w₂) :=
  ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩
instance instSub : Sub (BiQuad R w₁ w₂) :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩
instance instMul : Mul (BiQuad R w₁ w₂) := ⟨fun x y =>
  ⟨x.c0 * y.c0 + w₁ * x.c1 * y.c1 + w₂ * x.c2 * y.c2 + w₁ * w₂ * x.c3 * y.c3,
   x.c0 * y.c1 + x.c1 * y.c0 + w₂ * (x.c2 * y.c3 + x.c3 * y.c2),
   x.c0 * y.c2 + x.c2 * y.c0 + w₁ * (x.c1 * y.c3 + x.c3 * y.c1),
   x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1⟩⟩
instance : NatCast (BiQuad R w₁ w₂) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : IntCast (BiQuad R w₁ w₂) := ⟨fun z => ⟨z, 0, 0, 0⟩⟩

@[simp] lemma zero_c0 : (0 : BiQuad R w₁ w₂).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : BiQuad R w₁ w₂).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : BiQuad R w₁ w₂).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : BiQuad R w₁ w₂).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : BiQuad R w₁ w₂).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : BiQuad R w₁ w₂).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : BiQuad R w₁ w₂).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : BiQuad R w₁ w₂).c3 = 0 := rfl
@[simp] lemma add_c0 (x y : BiQuad R w₁ w₂) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : BiQuad R w₁ w₂) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : BiQuad R w₁ w₂) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : BiQuad R w₁ w₂) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma neg_c0 (x : BiQuad R w₁ w₂) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : BiQuad R w₁ w₂) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : BiQuad R w₁ w₂) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 (x : BiQuad R w₁ w₂) : (-x).c3 = -x.c3 := rfl
@[simp] lemma sub_c0 (x y : BiQuad R w₁ w₂) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : BiQuad R w₁ w₂) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : BiQuad R w₁ w₂) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 (x y : BiQuad R w₁ w₂) : (x - y).c3 = x.c3 - y.c3 := rfl

@[simp] lemma mul_c0 (x y : BiQuad R w₁ w₂) :
    (x * y).c0 = x.c0 * y.c0 + w₁ * x.c1 * y.c1 + w₂ * x.c2 * y.c2 + w₁ * w₂ * x.c3 * y.c3 := rfl
@[simp] lemma mul_c1 (x y : BiQuad R w₁ w₂) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + w₂ * (x.c2 * y.c3 + x.c3 * y.c2) := rfl
@[simp] lemma mul_c2 (x y : BiQuad R w₁ w₂) :
    (x * y).c2 = x.c0 * y.c2 + x.c2 * y.c0 + w₁ * (x.c1 * y.c3 + x.c3 * y.c1) := rfl
@[simp] lemma mul_c3 (x y : BiQuad R w₁ w₂) :
    (x * y).c3 = x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1 := rfl

instance : CommRing (BiQuad R w₁ w₂) where
  add := (· + ·)
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero := 0
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast := Nat.cast
  natCast_zero := by ext; exact Nat.cast_zero; rfl; rfl; rfl
  natCast_succ n := by
    ext
    · exact Nat.cast_succ n
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
  intCast := Int.cast
  intCast_ofNat n := by ext; exact Int.cast_natCast n; rfl; rfl; rfl
  intCast_negSucc n := by
    ext
    · exact Int.cast_negSucc n
    · exact neg_zero.symm
    · exact neg_zero.symm
    · exact neg_zero.symm
  npow := npowRec
  mul_comm a b := by ext <;> simp <;> ring

@[simp] lemma natCast_c0 (n : ℕ) : (n : BiQuad R w₁ w₂).c0 = (n : R) := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : BiQuad R w₁ w₂).c1 = 0 := rfl
@[simp] lemma natCast_c2 (n : ℕ) : (n : BiQuad R w₁ w₂).c2 = 0 := rfl
@[simp] lemma natCast_c3 (n : ℕ) : (n : BiQuad R w₁ w₂).c3 = 0 := rfl
@[simp] lemma intCast_c0 (z : ℤ) : (z : BiQuad R w₁ w₂).c0 = (z : R) := rfl
@[simp] lemma intCast_c1 (z : ℤ) : (z : BiQuad R w₁ w₂).c1 = 0 := rfl
@[simp] lemma intCast_c2 (z : ℤ) : (z : BiQuad R w₁ w₂).c2 = 0 := rfl
@[simp] lemma intCast_c3 (z : ℤ) : (z : BiQuad R w₁ w₂).c3 = 0 := rfl

def inlHom (w₁ w₂ : R) : R →+* BiQuad R w₁ w₂ where
  toFun r := ⟨r, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma inlHom_c0 (r : R) : (inlHom w₁ w₂ r).c0 = r := rfl
@[simp] lemma inlHom_c1 (r : R) : (inlHom w₁ w₂ r).c1 = 0 := rfl
@[simp] lemma inlHom_c2 (r : R) : (inlHom w₁ w₂ r).c2 = 0 := rfl
@[simp] lemma inlHom_c3 (r : R) : (inlHom w₁ w₂ r).c3 = 0 := rfl

def gen1 (w₁ w₂ : R) : BiQuad R w₁ w₂ := ⟨0, 1, 0, 0⟩
def gen2 (w₁ w₂ : R) : BiQuad R w₁ w₂ := ⟨0, 0, 1, 0⟩

def mapHom {S : Type*} [CommRing S] (φ : R →+* S) (w₁ w₂ : R) :
    BiQuad R w₁ w₂ →+* BiQuad S (φ w₁) (φ w₂) where
  toFun x := ⟨φ x.c0, φ x.c1, φ x.c2, φ x.c3⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_add, map_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [map_add]

@[simp] lemma mapHom_c0 {S : Type*} [CommRing S] (φ : R →+* S) (x : BiQuad R w₁ w₂) :
    (mapHom φ w₁ w₂ x).c0 = φ x.c0 := rfl
@[simp] lemma mapHom_c1 {S : Type*} [CommRing S] (φ : R →+* S) (x : BiQuad R w₁ w₂) :
    (mapHom φ w₁ w₂ x).c1 = φ x.c1 := rfl
@[simp] lemma mapHom_c2 {S : Type*} [CommRing S] (φ : R →+* S) (x : BiQuad R w₁ w₂) :
    (mapHom φ w₁ w₂ x).c2 = φ x.c2 := rfl
@[simp] lemma mapHom_c3 {S : Type*} [CommRing S] (φ : R →+* S) (x : BiQuad R w₁ w₂) :
    (mapHom φ w₁ w₂ x).c3 = φ x.c3 := rfl

def liftHom {S : Type*} [CommRing S] (φ : R →+* S) {w₁ w₂ : R}
    (s₁ s₂ : S) (hs1 : s₁ ^ 2 = φ w₁) (hs2 : s₂ ^ 2 = φ w₂) :
    BiQuad R w₁ w₂ →+* S where
  toFun x := φ x.c0 + φ x.c1 * s₁ + φ x.c2 * s₂ + φ x.c3 * (s₁ * s₂)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp [map_add]; ring
  map_mul' x y := by
    simp only [mul_c0, mul_c1, mul_c2, mul_c3, map_add, map_mul]
    calc φ x.c0 * φ y.c0 + φ w₁ * φ x.c1 * φ y.c1 + φ w₂ * φ x.c2 * φ y.c2 +
          φ w₁ * φ w₂ * φ x.c3 * φ y.c3 +
        (φ x.c0 * φ y.c1 + φ x.c1 * φ y.c0 + φ w₂ * (φ x.c2 * φ y.c3 + φ x.c3 * φ y.c2)) * s₁ +
        (φ x.c0 * φ y.c2 + φ x.c2 * φ y.c0 + φ w₁ * (φ x.c1 * φ y.c3 + φ x.c3 * φ y.c1)) * s₂ +
        (φ x.c0 * φ y.c3 + φ x.c3 * φ y.c0 + φ x.c1 * φ y.c2 + φ x.c2 * φ y.c1) * (s₁ * s₂)
      = (φ x.c0 + φ x.c1 * s₁ + φ x.c2 * s₂ + φ x.c3 * (s₁ * s₂)) *
        (φ y.c0 + φ y.c1 * s₁ + φ y.c2 * s₂ + φ y.c3 * (s₁ * s₂)) -
        (s₁ ^ 2 - φ w₁) * (φ x.c1 * φ y.c1 + (φ x.c1 * φ y.c3 + φ x.c3 * φ y.c1) * s₂ +
          φ x.c3 * φ y.c3 * s₂ ^ 2) -
        (s₂ ^ 2 - φ w₂) * (φ x.c2 * φ y.c2 + (φ x.c2 * φ y.c3 + φ x.c3 * φ y.c2) * s₁ +
          φ w₁ * φ x.c3 * φ y.c3) := by ring
      _ = (φ x.c0 + φ x.c1 * s₁ + φ x.c2 * s₂ + φ x.c3 * (s₁ * s₂)) *
          (φ y.c0 + φ y.c1 * s₁ + φ y.c2 * s₂ + φ y.c3 * (s₁ * s₂)) := by
          rw [hs1, hs2, sub_self, sub_self, zero_mul, zero_mul, sub_zero, sub_zero]

@[simp] lemma liftHom_apply {S : Type*} [CommRing S] (φ : R →+* S) {w₁ w₂ : R}
    (s₁ s₂ : S) (hs1 : s₁ ^ 2 = φ w₁) (hs2 : s₂ ^ 2 = φ w₂) (x : BiQuad R w₁ w₂) :
    liftHom φ s₁ s₂ hs1 hs2 x = φ x.c0 + φ x.c1 * s₁ + φ x.c2 * s₂ + φ x.c3 * (s₁ * s₂) := rfl

@[simp] lemma liftHom_inl {S : Type*} [CommRing S] (φ : R →+* S) {w₁ w₂ : R}
    (s₁ s₂ : S) (hs1 : s₁ ^ 2 = φ w₁) (hs2 : s₂ ^ 2 = φ w₂) (r : R) :
    liftHom φ s₁ s₂ hs1 hs2 (inlHom w₁ w₂ r) = φ r := by
  simp [liftHom, inlHom]

@[simp] lemma liftHom_gen1 {S : Type*} [CommRing S] (φ : R →+* S) {w₁ w₂ : R}
    (s₁ s₂ : S) (hs1 : s₁ ^ 2 = φ w₁) (hs2 : s₂ ^ 2 = φ w₂) :
    liftHom φ s₁ s₂ hs1 hs2 (gen1 w₁ w₂) = s₁ := by
  simp [liftHom, gen1]

@[simp] lemma liftHom_gen2 {S : Type*} [CommRing S] (φ : R →+* S) {w₁ w₂ : R}
    (s₁ s₂ : S) (hs1 : s₁ ^ 2 = φ w₁) (hs2 : s₂ ^ 2 = φ w₂) :
    liftHom φ s₁ s₂ hs1 hs2 (gen2 w₁ w₂) = s₂ := by
  simp [liftHom, gen2]

end CommRing
end BiQuad

/-! ## 2. Universal `δ`-Scaled Cleared-Denominator 17-Component Rectangle Flow -/

def rectGetAt {R : Type*} [Zero R] : List R → ℕ → R
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => rectGetAt xs i

lemma rectGetAt_eq_getD {R : Type*} [Zero R] (xs : List R) (i : ℕ) :
    rectGetAt xs i = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp [rectGetAt, List.getD]
  | cons x xs ih =>
    cases i with
    | zero => simp [rectGetAt, List.getD]
    | succ j => simpa [rectGetAt, List.getD] using ih j

def rectGetRow {R : Type*} : List (List R) → ℕ → List R
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, m + 1 => rectGetRow rs m

lemma rectGetRow_eq_getD {R : Type*} (rows : List (List R)) (m : ℕ) :
    rectGetRow rows m = rows.getD m [] := by
  induction rows generalizing m with
  | nil => simp [rectGetRow, List.getD]
  | cons r rs ih =>
    cases m with
    | zero => simp [rectGetRow, List.getD]
    | succ j => simpa [rectGetRow, List.getD] using ih j

def rectBinomConvAux {R : Type*} [CommRing R] (A B : List R) (k : ℕ) : ℕ → R
  | 0 => rectGetAt A 0 * rectGetAt B k
  | i + 1 =>
      (Nat.choose k (i + 1) : R) * rectGetAt A (i + 1) * rectGetAt B (k - (i + 1)) +
        rectBinomConvAux A B k i

def rectBinomConv {R : Type*} [CommRing R] (A B : List R) (k : ℕ) : R :=
  rectBinomConvAux A B k k

lemma rectBinomConv_eq_sum {R : Type*} [CommRing R] (A B : List R) (k : ℕ) :
    rectBinomConv A B k =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : R) * rectGetAt A i * rectGetAt B (k - i) := by
  unfold rectBinomConv
  have haux : ∀ m : ℕ, rectBinomConvAux A B k m =
      ∑ i ∈ Finset.range (m + 1),
        (Nat.choose k i : R) * rectGetAt A i * rectGetAt B (k - i) := by
    intro m
    induction m with
    | zero => simp [rectBinomConvAux]
    | succ m ih =>
      dsimp only [rectBinomConvAux]
      rw [ih, Finset.sum_range_succ _ (m + 1), add_comm]
  exact haux k

@[ext]
structure RectFlowState (R : Type*) where
  g : List (List R)
  om : List R
  r2 : List (List R)
  r3 : List (List R)

def rectFlowEdgeIdx (a b : ℕ) : ℕ :=
  if (a == 0 && b == 1) || (a == 1 && b == 0) then 0
  else if (a == 0 && b == 2) || (a == 2 && b == 0) then 1
  else if (a == 0 && b == 3) || (a == 3 && b == 0) then 2
  else if (a == 1 && b == 2) || (a == 2 && b == 1) then 3
  else if (a == 1 && b == 3) || (a == 3 && b == 1) then 4
  else 5

def rectFlowInit {R : Type*} [CommRing R] (u b c p q : R) : RectFlowState R :=
  let x := 1 - u * u
  let y := 2 * u
  let d := 1 + u * u
  let M0 := 2 * x * y * d
  let v0 := 2 * q
  let v1 := -(4 * u * b + 2 * p)
  let v2 := -2 * x * c
  let v3 := -4 * u * b
  let v4 := 2 * (-x * c + q)
  let v5 := -2 * p
  let g0 : List (List R) := [
    [2 * x * y * y], [2 * x * y * y], [2 * x * x * y], [0], [2 * x * x * y],
    [M0 * v0], [M0 * v1], [M0 * v2], [M0 * v3], [M0 * v4], [M0 * v5],
    [2 * y * d * d], [M0], [2 * x * d * d], [2 * x * d * d], [M0], [2 * y * d * d]
  ]
  let om0 := [rectBinomConv (rectGetRow g0 13) (rectGetRow g0 6) 0]
  let r2_0 := (List.range 6).map (fun e =>
    [rectBinomConv (rectGetRow g0 (11 + e)) (rectGetRow g0 (11 + e)) 0])
  let r3_0 := (List.range 6).map (fun e =>
    [rectBinomConv (rectGetRow r2_0 e) (rectGetRow g0 (11 + e)) 0])
  RectFlowState.mk g0 om0 r2_0 r3_0

def rectFlowStep {R : Type*} [CommRing R] (dsq u : R) (st : RectFlowState R) (j : ℕ) :
    RectFlowState R :=
  let x := 1 - u * u
  let y := 2 * u
  let d := 1 + u * u
  let M0 := 2 * x * y * d
  let M0_2 := M0 * M0
  let M0_4 := M0_2 * M0_2
  let xy := x * y
  let xy2 := dsq * xy * xy
  let pos1 (i : ℕ) : List R :=
    if i == 0 then rectGetRow st.g 0
    else if i == 1 then rectGetRow st.g 1
    else if i == 2 then rectGetRow st.g 3
    else []
  let pos2 (i : ℕ) : List R :=
    if i == 1 then rectGetRow st.g 2
    else if i == 2 then rectGetRow st.g 4
    else []
  let vel1 (i : ℕ) : List R :=
    if i == 0 then rectGetRow st.g 5
    else if i == 1 then rectGetRow st.g 7
    else if i == 2 then rectGetRow st.g 9
    else []
  let vel2 (i : ℕ) : List R :=
    if i == 0 then rectGetRow st.g 6
    else if i == 1 then rectGetRow st.g 8
    else if i == 2 then rectGetRow st.g 10
    else []
  let subL (a b : List R) : List R :=
    (List.range (j + 1)).map (fun k => rectGetAt a k - rectGetAt b k)
  let acc1 (i : ℕ) : R :=
    ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
      if k == i then s
      else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k))
        (subL (pos1 k) (pos1 i)) j) 0
  let acc2 (i : ℕ) : R :=
    ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
      if k == i then s
      else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k))
        (subL (pos2 k) (pos2 i)) j) 0
  let rd (i k : ℕ) : R :=
    let dp1 := subL (pos1 k) (pos1 i)
    let dv1 := subL (vel1 k) (vel1 i)
    let dp2 := subL (pos2 k) (pos2 i)
    let dv2 := subL (vel2 k) (vel2 i)
    let dotL := (List.range (j + 1)).map
      (fun r => rectBinomConv dp1 dv1 r + rectBinomConv dp2 dv2 r);
    -(xy * rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) dotL j)
  let a13 := acc1 3
  let a23 := acc2 3
  let nv : List R := [
    M0_4 * xy * rectGetAt (rectGetRow st.g 5) j,
    M0_4 * xy * rectGetAt (rectGetRow st.g 7) j + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 2) j,
    M0_4 * xy * rectGetAt (rectGetRow st.g 8) j - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 1) j,
    M0_4 * xy * rectGetAt (rectGetRow st.g 9) j + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 4) j,
    M0_4 * xy * rectGetAt (rectGetRow st.g 10) j - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 3) j,
    xy2 * (acc1 0 - a13) + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 6) j,
    xy2 * (acc2 0 - a23) - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 5) j,
    xy2 * (acc1 1 - a13) + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 8) j,
    xy2 * (acc2 1 - a23) - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 7) j,
    xy2 * (acc1 2 - a13) + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 10) j,
    xy2 * (acc2 2 - a23) - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 9) j,
    rd 0 1, rd 0 2, rd 0 3, rd 1 2, rd 1 3, rd 2 3
  ]
  let gNext := (List.range 17).map (fun m => rectGetRow st.g m ++ [rectGetAt nv m])
  let j1 := j + 1
  let omNext := st.om ++ [rectBinomConv (rectGetRow gNext 13) (rectGetRow gNext 6) j1]
  let r2Next := (List.range 6).map (fun e =>
    rectGetRow st.r2 e ++
      [rectBinomConv (rectGetRow gNext (11 + e)) (rectGetRow gNext (11 + e)) j1])
  let r3Next := (List.range 6).map (fun e =>
    rectGetRow st.r3 e ++
      [rectBinomConv (rectGetRow r2Next e) (rectGetRow gNext (11 + e)) j1])
  RectFlowState.mk gNext omNext r2Next r3Next

def rectFlowSteps {R : Type*} [CommRing R] (dsq u : R) :
    ℕ → ℕ → RectFlowState R → RectFlowState R
  | 0, _, st => st
  | k + 1, j, st => rectFlowSteps dsq u k (j + 1) (rectFlowStep dsq u st j)

def rectFlowRun {R : Type*} [CommRing R] (dsq u b c p q : R) (K : ℕ) : RectFlowState R :=
  rectFlowSteps dsq u K 0 (rectFlowInit u b c p q)

def rectPotScaled {R : Type*} [CommRing R] (dsq u b c p q : R) (K k : ℕ) : R :=
  let st := rectFlowRun dsq u b c p q K
  rectGetAt (rectGetRow st.g 11) k + rectGetAt (rectGetRow st.g 12) k +
    rectGetAt (rectGetRow st.g 13) k + rectGetAt (rectGetRow st.g 14) k +
    rectGetAt (rectGetRow st.g 15) k + rectGetAt (rectGetRow st.g 16) k

/-! ### Ring-Homomorphism Commutation (`map_rectPotScaled`) -/

private lemma map_rectGetAt {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (xs : List R) (i : ℕ) :
    φ (rectGetAt xs i) = rectGetAt (xs.map φ) i := by
  induction xs generalizing i with
  | nil => simp [rectGetAt]
  | cons x xs ih =>
    cases i with
    | zero => simp [rectGetAt]
    | succ j => simpa [rectGetAt] using ih j

private lemma map_rectGetRow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (rows : List (List R)) (m : ℕ) :
    (rectGetRow rows m).map φ = rectGetRow (rows.map (List.map φ)) m := by
  induction rows generalizing m with
  | nil => simp [rectGetRow]
  | cons r rs ih =>
    cases m with
    | zero => simp [rectGetRow]
    | succ j => simpa [rectGetRow] using ih j

private lemma map_rectBinomConv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A B : List R) (k : ℕ) :
    φ (rectBinomConv A B k) = rectBinomConv (A.map φ) (B.map φ) k := by
  rw [rectBinomConv_eq_sum, rectBinomConv_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_natCast, map_rectGetAt]

def RectFlowState.map {R S : Type*} (f : R → S) (st : RectFlowState R) : RectFlowState S :=
  ⟨st.g.map (List.map f), st.om.map f, st.r2.map (List.map f), st.r3.map (List.map f)⟩

private lemma map_rectFlowInit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u b c p q : R) :
    (rectFlowInit u b c p q).map φ = rectFlowInit (φ u) (φ b) (φ c) (φ p) (φ q) := by
  unfold rectFlowInit RectFlowState.map
  have hg0 : ([
      [2 * (1 - u * u) * (2 * u) * (2 * u)],
      [2 * (1 - u * u) * (2 * u) * (2 * u)],
      [2 * (1 - u * u) * (1 - u * u) * (2 * u)],
      [0],
      [2 * (1 - u * u) * (1 - u * u) * (2 * u)],
      [(2 * (1 - u * u) * (2 * u) * (1 + u * u)) * (2 * q)],
      [(2 * (1 - u * u) * (2 * u) * (1 + u * u)) * -(4 * u * b + 2 * p)],
      [(2 * (1 - u * u) * (2 * u) * (1 + u * u)) * (-2 * (1 - u * u) * c)],
      [(2 * (1 - u * u) * (2 * u) * (1 + u * u)) * (-4 * u * b)],
      [(2 * (1 - u * u) * (2 * u) * (1 + u * u)) * (2 * (-(1 - u * u) * c + q))],
      [(2 * (1 - u * u) * (2 * u) * (1 + u * u)) * (-2 * p)],
      [2 * (2 * u) * (1 + u * u) * (1 + u * u)],
      [2 * (1 - u * u) * (2 * u) * (1 + u * u)],
      [2 * (1 - u * u) * (1 + u * u) * (1 + u * u)],
      [2 * (1 - u * u) * (1 + u * u) * (1 + u * u)],
      [2 * (1 - u * u) * (2 * u) * (1 + u * u)],
      [2 * (2 * u) * (1 + u * u) * (1 + u * u)]
    ] : List (List R)).map (List.map φ) = [
      [2 * (1 - φ u * φ u) * (2 * φ u) * (2 * φ u)],
      [2 * (1 - φ u * φ u) * (2 * φ u) * (2 * φ u)],
      [2 * (1 - φ u * φ u) * (1 - φ u * φ u) * (2 * φ u)],
      [0],
      [2 * (1 - φ u * φ u) * (1 - φ u * φ u) * (2 * φ u)],
      [(2 * (1 - φ u * φ u) * (2 * φ u) * (1 + φ u * φ u)) * (2 * φ q)],
      [(2 * (1 - φ u * φ u) * (2 * φ u) * (1 + φ u * φ u)) * -(4 * φ u * φ b + 2 * φ p)],
      [(2 * (1 - φ u * φ u) * (2 * φ u) * (1 + φ u * φ u)) * (-2 * (1 - φ u * φ u) * φ c)],
      [(2 * (1 - φ u * φ u) * (2 * φ u) * (1 + φ u * φ u)) * (-4 * φ u * φ b)],
      [(2 * (1 - φ u * φ u) * (2 * φ u) * (1 + φ u * φ u)) * (2 * (-(1 - φ u * φ u) * φ c + φ q))],
      [(2 * (1 - φ u * φ u) * (2 * φ u) * (1 + φ u * φ u)) * (-2 * φ p)],
      [2 * (2 * φ u) * (1 + φ u * φ u) * (1 + φ u * φ u)],
      [2 * (1 - φ u * φ u) * (2 * φ u) * (1 + φ u * φ u)],
      [2 * (1 - φ u * φ u) * (1 + φ u * φ u) * (1 + φ u * φ u)],
      [2 * (1 - φ u * φ u) * (1 + φ u * φ u) * (1 + φ u * φ u)],
      [2 * (1 - φ u * φ u) * (2 * φ u) * (1 + φ u * φ u)],
      [2 * (2 * φ u) * (1 + φ u * φ u) * (1 + φ u * φ u)]
    ] := by
    simp [map_add, map_sub, map_mul, map_neg, map_zero, map_one, map_ofNat]
  have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
  dsimp only
  apply RectFlowState.ext
  · exact hg0
  · dsimp only
    simp only [List.map_cons, List.map_nil, map_rectBinomConv, map_rectGetRow, hg0]
  · dsimp only
    rw [hr6]
    simp only [List.map_cons, List.map_nil, map_rectBinomConv, map_rectGetRow, hg0]
  · dsimp only
    rw [hr6]
    simp only [List.map_cons, List.map_nil, map_rectBinomConv, map_rectGetRow, hg0]

private lemma map_rectFlowStep {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (dsq u : R) (st : RectFlowState R) (j : ℕ) :
    (rectFlowStep dsq u st j).map φ = rectFlowStep (φ dsq) (φ u) (st.map φ) j := by
  unfold rectFlowStep RectFlowState.map
  dsimp only
  have hpos1 : ∀ i, (if i == 0 then rectGetRow st.g 0 else if i == 1 then rectGetRow st.g 1
      else if i == 2 then rectGetRow st.g 3 else []).map φ =
      (if i == 0 then rectGetRow (st.g.map (List.map φ)) 0
       else if i == 1 then rectGetRow (st.g.map (List.map φ)) 1
       else if i == 2 then rectGetRow (st.g.map (List.map φ)) 3 else []) := by
    intro i; split_ifs <;> simp [map_rectGetRow]
  have hpos2 : ∀ i, (if i == 1 then rectGetRow st.g 2 else if i == 2 then rectGetRow st.g 4 else []).map φ =
      (if i == 1 then rectGetRow (st.g.map (List.map φ)) 2
       else if i == 2 then rectGetRow (st.g.map (List.map φ)) 4 else []) := by
    intro i; split_ifs <;> simp [map_rectGetRow]
  have hvel1 : ∀ i, (if i == 0 then rectGetRow st.g 5 else if i == 1 then rectGetRow st.g 7
      else if i == 2 then rectGetRow st.g 9 else []).map φ =
      (if i == 0 then rectGetRow (st.g.map (List.map φ)) 5
       else if i == 1 then rectGetRow (st.g.map (List.map φ)) 7
       else if i == 2 then rectGetRow (st.g.map (List.map φ)) 9 else []) := by
    intro i; split_ifs <;> simp [map_rectGetRow]
  have hvel2 : ∀ i, (if i == 0 then rectGetRow st.g 6 else if i == 1 then rectGetRow st.g 8
      else if i == 2 then rectGetRow st.g 10 else []).map φ =
      (if i == 0 then rectGetRow (st.g.map (List.map φ)) 6
       else if i == 1 then rectGetRow (st.g.map (List.map φ)) 8
       else if i == 2 then rectGetRow (st.g.map (List.map φ)) 10 else []) := by
    intro i; split_ifs <;> simp [map_rectGetRow]
  have hsubL : ∀ (a b : List R),
      ((List.range (j + 1)).map (fun k => rectGetAt a k - rectGetAt b k)).map φ =
      (List.range (j + 1)).map (fun k => rectGetAt (a.map φ) k - rectGetAt (b.map φ) k) := by
    intro a b
    rw [List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp [map_sub, map_rectGetAt]
  let nvR : List R :=
    let x := 1 - u * u; let y := 2 * u; let d := 1 + u * u
    let M0 := 2 * x * y * d; let M0_2 := M0 * M0; let M0_4 := M0_2 * M0_2
    let xy := x * y; let xy2 := dsq * xy * xy
    let pos1 (i : ℕ) := if i == 0 then rectGetRow st.g 0 else if i == 1 then rectGetRow st.g 1 else if i == 2 then rectGetRow st.g 3 else []
    let pos2 (i : ℕ) := if i == 1 then rectGetRow st.g 2 else if i == 2 then rectGetRow st.g 4 else []
    let vel1 (i : ℕ) := if i == 0 then rectGetRow st.g 5 else if i == 1 then rectGetRow st.g 7 else if i == 2 then rectGetRow st.g 9 else []
    let vel2 (i : ℕ) := if i == 0 then rectGetRow st.g 6 else if i == 1 then rectGetRow st.g 8 else if i == 2 then rectGetRow st.g 10 else []
    let subL (a b : List R) := (List.range (j + 1)).map (fun k => rectGetAt a k - rectGetAt b k)
    let acc1 (i : ℕ) := ([0, 1, 2, 3] : List ℕ).foldl (fun s k => if k == i then s else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (subL (pos1 k) (pos1 i)) j) 0
    let acc2 (i : ℕ) := ([0, 1, 2, 3] : List ℕ).foldl (fun s k => if k == i then s else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (subL (pos2 k) (pos2 i)) j) 0
    let rd (i k : ℕ) :=
      let dp1 := subL (pos1 k) (pos1 i); let dv1 := subL (vel1 k) (vel1 i)
      let dp2 := subL (pos2 k) (pos2 i); let dv2 := subL (vel2 k) (vel2 i)
      let dotL := (List.range (j + 1)).map (fun r => rectBinomConv dp1 dv1 r + rectBinomConv dp2 dv2 r);
      -(xy * rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) dotL j)
    let a13 := acc1 3; let a23 := acc2 3
    [ M0_4 * xy * rectGetAt (rectGetRow st.g 5) j,
      M0_4 * xy * rectGetAt (rectGetRow st.g 7) j + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 2) j,
      M0_4 * xy * rectGetAt (rectGetRow st.g 8) j - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 1) j,
      M0_4 * xy * rectGetAt (rectGetRow st.g 9) j + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 4) j,
      M0_4 * xy * rectGetAt (rectGetRow st.g 10) j - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 3) j,
      xy2 * (acc1 0 - a13) + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 6) j,
      xy2 * (acc2 0 - a23) - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 5) j,
      xy2 * (acc1 1 - a13) + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 8) j,
      xy2 * (acc2 1 - a23) - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 7) j,
      xy2 * (acc1 2 - a13) + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 10) j,
      xy2 * (acc2 2 - a23) - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 9) j,
      rd 0 1, rd 0 2, rd 0 3, rd 1 2, rd 1 3, rd 2 3 ]
  let nvS : List S :=
    let u' := φ u; let dsq' := φ dsq
    let x := 1 - u' * u'; let y := 2 * u'; let d := 1 + u' * u'
    let M0 := 2 * x * y * d; let M0_2 := M0 * M0; let M0_4 := M0_2 * M0_2
    let xy := x * y; let xy2 := dsq' * xy * xy
    let gS := st.g.map (List.map φ); let omS := st.om.map φ; let r3S := st.r3.map (List.map φ)
    let pos1 (i : ℕ) := if i == 0 then rectGetRow gS 0 else if i == 1 then rectGetRow gS 1 else if i == 2 then rectGetRow gS 3 else []
    let pos2 (i : ℕ) := if i == 1 then rectGetRow gS 2 else if i == 2 then rectGetRow gS 4 else []
    let vel1 (i : ℕ) := if i == 0 then rectGetRow gS 5 else if i == 1 then rectGetRow gS 7 else if i == 2 then rectGetRow gS 9 else []
    let vel2 (i : ℕ) := if i == 0 then rectGetRow gS 6 else if i == 1 then rectGetRow gS 8 else if i == 2 then rectGetRow gS 10 else []
    let subL (a b : List S) := (List.range (j + 1)).map (fun k => rectGetAt a k - rectGetAt b k)
    let acc1 (i : ℕ) := ([0, 1, 2, 3] : List ℕ).foldl (fun s k => if k == i then s else s + rectBinomConv (rectGetRow r3S (rectFlowEdgeIdx i k)) (subL (pos1 k) (pos1 i)) j) 0
    let acc2 (i : ℕ) := ([0, 1, 2, 3] : List ℕ).foldl (fun s k => if k == i then s else s + rectBinomConv (rectGetRow r3S (rectFlowEdgeIdx i k)) (subL (pos2 k) (pos2 i)) j) 0
    let rd (i k : ℕ) :=
      let dp1 := subL (pos1 k) (pos1 i); let dv1 := subL (vel1 k) (vel1 i)
      let dp2 := subL (pos2 k) (pos2 i); let dv2 := subL (vel2 k) (vel2 i)
      let dotL := (List.range (j + 1)).map (fun r => rectBinomConv dp1 dv1 r + rectBinomConv dp2 dv2 r);
      -(xy * rectBinomConv (rectGetRow r3S (rectFlowEdgeIdx i k)) dotL j)
    let a13 := acc1 3; let a23 := acc2 3
    [ M0_4 * xy * rectGetAt (rectGetRow gS 5) j,
      M0_4 * xy * rectGetAt (rectGetRow gS 7) j + M0_2 * xy * rectBinomConv omS (rectGetRow gS 2) j,
      M0_4 * xy * rectGetAt (rectGetRow gS 8) j - M0_2 * xy * rectBinomConv omS (rectGetRow gS 1) j,
      M0_4 * xy * rectGetAt (rectGetRow gS 9) j + M0_2 * xy * rectBinomConv omS (rectGetRow gS 4) j,
      M0_4 * xy * rectGetAt (rectGetRow gS 10) j - M0_2 * xy * rectBinomConv omS (rectGetRow gS 3) j,
      xy2 * (acc1 0 - a13) + M0_2 * xy * rectBinomConv omS (rectGetRow gS 6) j,
      xy2 * (acc2 0 - a23) - M0_2 * xy * rectBinomConv omS (rectGetRow gS 5) j,
      xy2 * (acc1 1 - a13) + M0_2 * xy * rectBinomConv omS (rectGetRow gS 8) j,
      xy2 * (acc2 1 - a23) - M0_2 * xy * rectBinomConv omS (rectGetRow gS 7) j,
      xy2 * (acc1 2 - a13) + M0_2 * xy * rectBinomConv omS (rectGetRow gS 10) j,
      xy2 * (acc2 2 - a23) - M0_2 * xy * rectBinomConv omS (rectGetRow gS 9) j,
      rd 0 1, rd 0 2, rd 0 3, rd 1 2, rd 1 3, rd 2 3 ]
  have hnv_map : nvR.map φ = nvS := by
    have hacc1_m : ∀ i, φ (([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k))
          ((List.range (j + 1)).map (fun r =>
            rectGetAt (if k == 0 then rectGetRow st.g 0 else if k == 1 then rectGetRow st.g 1 else if k == 2 then rectGetRow st.g 3 else []) r -
            rectGetAt (if i == 0 then rectGetRow st.g 0 else if i == 1 then rectGetRow st.g 1 else if i == 2 then rectGetRow st.g 3 else []) r)) j) 0) =
        ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s else s + rectBinomConv (rectGetRow (st.r3.map (List.map φ)) (rectFlowEdgeIdx i k))
          ((List.range (j + 1)).map (fun r =>
            rectGetAt (if k == 0 then rectGetRow (st.g.map (List.map φ)) 0 else if k == 1 then rectGetRow (st.g.map (List.map φ)) 1 else if k == 2 then rectGetRow (st.g.map (List.map φ)) 3 else []) r -
            rectGetAt (if i == 0 then rectGetRow (st.g.map (List.map φ)) 0 else if i == 1 then rectGetRow (st.g.map (List.map φ)) 1 else if i == 2 then rectGetRow (st.g.map (List.map φ)) 3 else []) r)) j) 0 := by
      intro i; dsimp only [List.foldl]
      have step_a : ∀ (s : R) (k : ℕ),
          φ (if k == i then s else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k))
            ((List.range (j + 1)).map (fun r =>
              rectGetAt (if k == 0 then rectGetRow st.g 0 else if k == 1 then rectGetRow st.g 1 else if k == 2 then rectGetRow st.g 3 else []) r -
              rectGetAt (if i == 0 then rectGetRow st.g 0 else if i == 1 then rectGetRow st.g 1 else if i == 2 then rectGetRow st.g 3 else []) r)) j) =
          if k == i then φ s else φ s + rectBinomConv (rectGetRow (st.r3.map (List.map φ)) (rectFlowEdgeIdx i k))
            ((List.range (j + 1)).map (fun r =>
              rectGetAt (if k == 0 then rectGetRow (st.g.map (List.map φ)) 0 else if k == 1 then rectGetRow (st.g.map (List.map φ)) 1 else if k == 2 then rectGetRow (st.g.map (List.map φ)) 3 else []) r -
              rectGetAt (if i == 0 then rectGetRow (st.g.map (List.map φ)) 0 else if i == 1 then rectGetRow (st.g.map (List.map φ)) 1 else if i == 2 then rectGetRow (st.g.map (List.map φ)) 3 else []) r)) j := by
        intro s k; cases hki : (k == i)
        · simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_rectBinomConv,
            map_rectGetRow, hsubL, hpos1]
        · simp only [↓reduceIte]
      rw [step_a _ 3, step_a _ 2, step_a _ 1, step_a _ 0, map_zero]
    have hacc2_m : ∀ i, φ (([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k))
          ((List.range (j + 1)).map (fun r =>
            rectGetAt (if k == 1 then rectGetRow st.g 2 else if k == 2 then rectGetRow st.g 4 else []) r -
            rectGetAt (if i == 1 then rectGetRow st.g 2 else if i == 2 then rectGetRow st.g 4 else []) r)) j) 0) =
        ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s else s + rectBinomConv (rectGetRow (st.r3.map (List.map φ)) (rectFlowEdgeIdx i k))
          ((List.range (j + 1)).map (fun r =>
            rectGetAt (if k == 1 then rectGetRow (st.g.map (List.map φ)) 2 else if k == 2 then rectGetRow (st.g.map (List.map φ)) 4 else []) r -
            rectGetAt (if i == 1 then rectGetRow (st.g.map (List.map φ)) 2 else if i == 2 then rectGetRow (st.g.map (List.map φ)) 4 else []) r)) j) 0 := by
      intro i; dsimp only [List.foldl]
      have step_a : ∀ (s : R) (k : ℕ),
          φ (if k == i then s else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k))
            ((List.range (j + 1)).map (fun r =>
              rectGetAt (if k == 1 then rectGetRow st.g 2 else if k == 2 then rectGetRow st.g 4 else []) r -
              rectGetAt (if i == 1 then rectGetRow st.g 2 else if i == 2 then rectGetRow st.g 4 else []) r)) j) =
          if k == i then φ s else φ s + rectBinomConv (rectGetRow (st.r3.map (List.map φ)) (rectFlowEdgeIdx i k))
            ((List.range (j + 1)).map (fun r =>
              rectGetAt (if k == 1 then rectGetRow (st.g.map (List.map φ)) 2 else if k == 2 then rectGetRow (st.g.map (List.map φ)) 4 else []) r -
              rectGetAt (if i == 1 then rectGetRow (st.g.map (List.map φ)) 2 else if i == 2 then rectGetRow (st.g.map (List.map φ)) 4 else []) r)) j := by
        intro s k; cases hki : (k == i)
        · simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_rectBinomConv,
            map_rectGetRow, hsubL, hpos2]
        · simp only [↓reduceIte]
      rw [step_a _ 3, step_a _ 2, step_a _ 1, step_a _ 0, map_zero]
    have hrd_m : ∀ i k,
        φ (-((1 - u * u) * (2 * u) * rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k))
          ((List.range (j + 1)).map (fun r =>
            rectBinomConv
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 0 then rectGetRow st.g 0 else if k == 1 then rectGetRow st.g 1 else if k == 2 then rectGetRow st.g 3 else []) s -
                rectGetAt (if i == 0 then rectGetRow st.g 0 else if i == 1 then rectGetRow st.g 1 else if i == 2 then rectGetRow st.g 3 else []) s))
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 0 then rectGetRow st.g 5 else if k == 1 then rectGetRow st.g 7 else if k == 2 then rectGetRow st.g 9 else []) s -
                rectGetAt (if i == 0 then rectGetRow st.g 5 else if i == 1 then rectGetRow st.g 7 else if i == 2 then rectGetRow st.g 9 else []) s)) r +
            rectBinomConv
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 1 then rectGetRow st.g 2 else if k == 2 then rectGetRow st.g 4 else []) s -
                rectGetAt (if i == 1 then rectGetRow st.g 2 else if i == 2 then rectGetRow st.g 4 else []) s))
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 0 then rectGetRow st.g 6 else if k == 1 then rectGetRow st.g 8 else if k == 2 then rectGetRow st.g 10 else []) s -
                rectGetAt (if i == 0 then rectGetRow st.g 6 else if i == 1 then rectGetRow st.g 8 else if i == 2 then rectGetRow st.g 10 else []) s)) r)) j)) =
        -((1 - φ u * φ u) * (2 * φ u) * rectBinomConv (rectGetRow (st.r3.map (List.map φ)) (rectFlowEdgeIdx i k))
          ((List.range (j + 1)).map (fun r =>
            rectBinomConv
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 0 then rectGetRow (st.g.map (List.map φ)) 0 else if k == 1 then rectGetRow (st.g.map (List.map φ)) 1 else if k == 2 then rectGetRow (st.g.map (List.map φ)) 3 else []) s -
                rectGetAt (if i == 0 then rectGetRow (st.g.map (List.map φ)) 0 else if i == 1 then rectGetRow (st.g.map (List.map φ)) 1 else if i == 2 then rectGetRow (st.g.map (List.map φ)) 3 else []) s))
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 0 then rectGetRow (st.g.map (List.map φ)) 5 else if k == 1 then rectGetRow (st.g.map (List.map φ)) 7 else if k == 2 then rectGetRow (st.g.map (List.map φ)) 9 else []) s -
                rectGetAt (if i == 0 then rectGetRow (st.g.map (List.map φ)) 5 else if i == 1 then rectGetRow (st.g.map (List.map φ)) 7 else if i == 2 then rectGetRow (st.g.map (List.map φ)) 9 else []) s)) r +
            rectBinomConv
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 1 then rectGetRow (st.g.map (List.map φ)) 2 else if k == 2 then rectGetRow (st.g.map (List.map φ)) 4 else []) s -
                rectGetAt (if i == 1 then rectGetRow (st.g.map (List.map φ)) 2 else if i == 2 then rectGetRow (st.g.map (List.map φ)) 4 else []) s))
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 0 then rectGetRow (st.g.map (List.map φ)) 6 else if k == 1 then rectGetRow (st.g.map (List.map φ)) 8 else if k == 2 then rectGetRow (st.g.map (List.map φ)) 10 else []) s -
                rectGetAt (if i == 0 then rectGetRow (st.g.map (List.map φ)) 6 else if i == 1 then rectGetRow (st.g.map (List.map φ)) 8 else if i == 2 then rectGetRow (st.g.map (List.map φ)) 10 else []) s)) r)) j) := by
      intro i k
      simp only [map_neg, map_mul, map_sub, map_one, map_ofNat,
        map_rectBinomConv, map_rectGetRow]
      apply congrArg (fun z => -((1 - φ u * φ u) * (2 * φ u) *
        rectBinomConv (rectGetRow (st.r3.map (List.map φ)) (rectFlowEdgeIdx i k)) z j))
      rw [List.map_map]
      refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp_apply, map_add, map_rectBinomConv, hsubL, hpos1, hpos2, hvel1, hvel2]
    dsimp only [nvR, nvS]
    simp only [List.map_cons, List.map_nil, hrd_m, hacc1_m, hacc2_m,
      map_add, map_sub, map_mul, map_one, map_ofNat,
      map_rectGetAt, map_rectGetRow, map_rectBinomConv]
  have hgNext : ((List.range 17).map (fun m => rectGetRow st.g m ++ [rectGetAt nvR m])).map (List.map φ) =
      (List.range 17).map (fun m => rectGetRow (st.g.map (List.map φ)) m ++ [rectGetAt nvS m]) := by
    rw [List.map_map]
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp_apply, List.map_append, List.map_cons, List.map_nil,
      map_rectGetRow, map_rectGetAt, hnv_map]
  have hr2Next : ((List.range 6).map (fun e =>
      rectGetRow st.r2 e ++ [rectBinomConv
        (rectGetRow ((List.range 17).map (fun m => rectGetRow st.g m ++ [rectGetAt nvR m])) (11 + e))
        (rectGetRow ((List.range 17).map (fun m => rectGetRow st.g m ++ [rectGetAt nvR m])) (11 + e))
        (j + 1)])).map (List.map φ) =
      (List.range 6).map (fun e =>
      rectGetRow (st.r2.map (List.map φ)) e ++ [rectBinomConv
        (rectGetRow ((List.range 17).map (fun m => rectGetRow (st.g.map (List.map φ)) m ++ [rectGetAt nvS m])) (11 + e))
        (rectGetRow ((List.range 17).map (fun m => rectGetRow (st.g.map (List.map φ)) m ++ [rectGetAt nvS m])) (11 + e))
        (j + 1)]) := by
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, List.map_append, List.map_cons, List.map_nil,
      map_rectGetRow, map_rectBinomConv, hgNext]
  dsimp only [nvR, nvS] at hgNext hr2Next
  apply RectFlowState.ext
  · exact hgNext
  · dsimp only
    simp only [List.map_append, List.map_cons, List.map_nil, map_rectBinomConv,
      map_rectGetRow, hgNext]
  · exact hr2Next
  · dsimp only
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, List.map_append, List.map_cons, List.map_nil,
      map_rectGetRow, map_rectBinomConv, hgNext, hr2Next]

theorem map_rectPotScaled {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (dsq u b c p q : R) (K k : ℕ) :
    φ (rectPotScaled dsq u b c p q K k) =
      rectPotScaled (φ dsq) (φ u) (φ b) (φ c) (φ p) (φ q) K k := by
  have hsteps : ∀ (n j : ℕ) (st : RectFlowState R),
      (rectFlowSteps dsq u n j st).map φ = rectFlowSteps (φ dsq) (φ u) n j (st.map φ) := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro j st
      dsimp only [rectFlowSteps]
      rw [ih, map_rectFlowStep]
  have hrun : (rectFlowRun dsq u b c p q K).map φ =
      rectFlowRun (φ dsq) (φ u) (φ b) (φ c) (φ p) (φ q) K := by
    unfold rectFlowRun
    rw [hsteps, map_rectFlowInit]
  unfold rectPotScaled
  dsimp only
  simp only [map_add, map_rectGetAt, map_rectGetRow]
  have hg : (rectFlowRun dsq u b c p q K).g.map (List.map φ) =
      (rectFlowRun (φ dsq) (φ u) (φ b) (φ c) (φ p) (φ q) K).g :=
    congrArg RectFlowState.g hrun
  rw [hg]

/-! ### Exact `δ`-Weighted Homogeneity (`rectPotScaled_homog`) -/

private def rectVelShift (m : ℕ) : ℕ :=
  if 5 ≤ m ∧ m < 11 then 1 else 0

private lemma rectVelShift_eq (m : ℕ) :
    rectVelShift m =
      match m with
      | 5 | 6 | 7 | 8 | 9 | 10 => 1
      | _ => 0 := by
  unfold rectVelShift
  by_cases h : 5 ≤ m ∧ m < 11
  · have hc : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [h, ↓reduceIte]
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega

private lemma rectVelShift_0 : rectVelShift 0 = 0 := rfl
private lemma rectVelShift_1 : rectVelShift 1 = 0 := rfl
private lemma rectVelShift_2 : rectVelShift 2 = 0 := rfl
private lemma rectVelShift_3 : rectVelShift 3 = 0 := rfl
private lemma rectVelShift_4 : rectVelShift 4 = 0 := rfl
private lemma rectVelShift_5 : rectVelShift 5 = 1 := rfl
private lemma rectVelShift_6 : rectVelShift 6 = 1 := rfl
private lemma rectVelShift_7 : rectVelShift 7 = 1 := rfl
private lemma rectVelShift_8 : rectVelShift 8 = 1 := rfl
private lemma rectVelShift_9 : rectVelShift 9 = 1 := rfl
private lemma rectVelShift_10 : rectVelShift 10 = 1 := rfl
private lemma rectVelShift_11 : rectVelShift 11 = 0 := rfl
private lemma rectVelShift_12 : rectVelShift 12 = 0 := rfl
private lemma rectVelShift_13 : rectVelShift 13 = 0 := rfl
private lemma rectVelShift_14 : rectVelShift 14 = 0 := rfl
private lemma rectVelShift_15 : rectVelShift 15 = 0 := rfl
private lemma rectVelShift_16 : rectVelShift 16 = 0 := rfl

private lemma rectVelShift_fin0 : rectVelShift (0 : Fin 17).val = 0 := rfl
private lemma rectVelShift_fin1 : rectVelShift (1 : Fin 17).val = 0 := rfl
private lemma rectVelShift_fin2 : rectVelShift (2 : Fin 17).val = 0 := rfl
private lemma rectVelShift_fin3 : rectVelShift (3 : Fin 17).val = 0 := rfl
private lemma rectVelShift_fin4 : rectVelShift (4 : Fin 17).val = 0 := rfl
private lemma rectVelShift_fin5 : rectVelShift (5 : Fin 17).val = 1 := rfl
private lemma rectVelShift_fin6 : rectVelShift (6 : Fin 17).val = 1 := rfl
private lemma rectVelShift_fin7 : rectVelShift (7 : Fin 17).val = 1 := rfl
private lemma rectVelShift_fin8 : rectVelShift (8 : Fin 17).val = 1 := rfl
private lemma rectVelShift_fin9 : rectVelShift (9 : Fin 17).val = 1 := rfl
private lemma rectVelShift_fin10 : rectVelShift (10 : Fin 17).val = 1 := rfl
private lemma rectVelShift_fin11 : rectVelShift (11 : Fin 17).val = 0 := rfl
private lemma rectVelShift_fin12 : rectVelShift (12 : Fin 17).val = 0 := rfl
private lemma rectVelShift_fin13 : rectVelShift (13 : Fin 17).val = 0 := rfl
private lemma rectVelShift_fin14 : rectVelShift (14 : Fin 17).val = 0 := rfl
private lemma rectVelShift_fin15 : rectVelShift (15 : Fin 17).val = 0 := rfl
private lemma rectVelShift_fin16 : rectVelShift (16 : Fin 17).val = 0 := rfl

private def RectFlowWeighted {R : Type*} [CommRing R] (δ : R) (n : ℕ)
    (stS st : RectFlowState R) : Prop :=
  stS.g.length = 17 ∧ st.g.length = 17 ∧
  stS.om.length = n + 1 ∧ st.om.length = n + 1 ∧
  stS.r2.length = 6 ∧ st.r2.length = 6 ∧
  stS.r3.length = 6 ∧ st.r3.length = 6 ∧
  (∀ m < 17, (rectGetRow stS.g m).length = n + 1 ∧ (rectGetRow st.g m).length = n + 1 ∧
    ∀ i ≤ n, rectGetAt (rectGetRow stS.g m) i =
      δ ^ (i + rectVelShift m) * rectGetAt (rectGetRow st.g m) i) ∧
  (∀ i ≤ n, rectGetAt stS.om i = δ ^ (i + 1) * rectGetAt st.om i) ∧
  (∀ e < 6, (rectGetRow stS.r2 e).length = n + 1 ∧ (rectGetRow st.r2 e).length = n + 1 ∧
    ∀ i ≤ n, rectGetAt (rectGetRow stS.r2 e) i = δ ^ i * rectGetAt (rectGetRow st.r2 e) i) ∧
  (∀ e < 6, (rectGetRow stS.r3 e).length = n + 1 ∧ (rectGetRow st.r3 e).length = n + 1 ∧
    ∀ i ≤ n, rectGetAt (rectGetRow stS.r3 e) i = δ ^ i * rectGetAt (rectGetRow st.r3 e) i)

private lemma rectBinomConv_weighted {R : Type*} [CommRing R] (δ : R)
    {AS A BS B : List R} {k eA eB : ℕ}
    (hA : ∀ i ≤ k, rectGetAt AS i = δ ^ (i + eA) * rectGetAt A i)
    (hB : ∀ i ≤ k, rectGetAt BS i = δ ^ (i + eB) * rectGetAt B i) :
    rectBinomConv AS BS k = δ ^ (k + eA + eB) * rectBinomConv A B k := by
  rw [rectBinomConv_eq_sum, rectBinomConv_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [hA i (by omega), hB (k - i) (by omega)]
  have hexp : (i + eA) + ((k - i) + eB) = k + eA + eB := by omega
  calc (Nat.choose k i : R) * (δ ^ (i + eA) * rectGetAt A i) *
        (δ ^ (k - i + eB) * rectGetAt B (k - i))
      = (δ ^ (i + eA) * δ ^ (k - i + eB)) *
          ((Nat.choose k i : R) * rectGetAt A i * rectGetAt B (k - i)) := by ring
    _ = δ ^ (k + eA + eB) * ((Nat.choose k i : R) * rectGetAt A i * rectGetAt B (k - i)) := by
          rw [← pow_add, hexp]

private lemma rectGetAt_append_singleton {R : Type*} [Zero R] (xs : List R) (v : R)
    {n i : ℕ} (hlen : xs.length = n) :
    rectGetAt (xs ++ [v]) i = if i < n then rectGetAt xs i else if i = n then v else 0 := by
  subst hlen
  simp only [rectGetAt_eq_getD]
  by_cases hi : i < xs.length
  · simp [List.getD, List.getElem?_append_left hi, hi]
  · by_cases heq : i = xs.length
    · subst heq
      simp [List.getD]
    · have hnone1 : (xs ++ [v])[i]? = none := List.getElem?_eq_none (by simp; omega)
      simp [List.getD, hnone1, hi, heq]

private lemma rectGetRow_map_range {R : Type*} (n : ℕ) (f : ℕ → List R) {m : ℕ} (hm : m < n) :
    rectGetRow ((List.range n).map f) m = f m := by
  rw [rectGetRow_eq_getD]
  simp [List.getD, hm]

private lemma rectGetAt_map_range {R : Type*} [Zero R] (n : ℕ) (f : ℕ → R) {m : ℕ} (hm : m < n) :
    rectGetAt ((List.range n).map f) m = f m := by
  rw [rectGetAt_eq_getD]
  simp [List.getD, hm]

theorem rectPotScaled_homog {R : Type*} [CommRing R]
    (δ dsq u b c p q : R) (K k : ℕ) (hk : k ≤ K) :
    rectPotScaled (δ ^ 2 * dsq) u (δ * b) (δ * c) (δ * p) (δ * q) K k =
      δ ^ k * rectPotScaled dsq u b c p q K k := by
  have hinit : RectFlowWeighted δ 0
      (rectFlowInit u (δ * b) (δ * c) (δ * p) (δ * q))
      (rectFlowInit u b c p q) := by
    have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
    unfold RectFlowWeighted rectFlowInit
    dsimp only
    rw [hr6]
    dsimp only [List.map]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro m hm
      have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
          m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        (refine ⟨rfl, rfl, fun i hi => ?_⟩
         have hi0 : i = 0 := by omega
         subst hi0
         rw [rectVelShift_eq]
         dsimp only [rectGetRow, rectGetAt, Nat.add_zero]
         simp only [pow_zero, pow_one]
         ring)
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      dsimp only [rectGetRow, rectGetAt, rectBinomConv, rectBinomConvAux]
      ring
    · intro e he
      have he_c : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
      rcases he_c with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        (refine ⟨rfl, rfl, fun i hi => ?_⟩
         have hi0 : i = 0 := by omega
         subst hi0
         dsimp only [rectGetRow, rectGetAt, rectBinomConv, rectBinomConvAux]
         ring)
    · intro e he
      have he_c : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
      rcases he_c with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        (refine ⟨rfl, rfl, fun i hi => ?_⟩
         have hi0 : i = 0 := by omega
         subst hi0
         dsimp only [rectGetRow, rectGetAt, rectBinomConv, rectBinomConvAux]
         ring)
  have hstep : ∀ (j : ℕ) (stS st : RectFlowState R),
      RectFlowWeighted δ j stS st →
      RectFlowWeighted δ (j + 1) (rectFlowStep (δ ^ 2 * dsq) u stS j) (rectFlowStep dsq u st j) := by
    intro j stS st hw
    rcases hw with ⟨hglS, hgl, homlS, homl, hr2lS, hr2l, hr3lS, hr3l, hgW, homW, hr2W, hr3W⟩
    have hpos1W : ∀ (idx : ℕ), idx < 4 → ∀ i ≤ j,
        rectGetAt (if idx == 0 then rectGetRow stS.g 0 else if idx == 1 then rectGetRow stS.g 1
          else if idx == 2 then rectGetRow stS.g 3 else []) i =
        δ ^ i * rectGetAt (if idx == 0 then rectGetRow st.g 0 else if idx == 1 then rectGetRow st.g 1
          else if idx == 2 then rectGetRow st.g 3 else []) i := by
      intro idx hidx i hi
      have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · simpa [rectVelShift] using (hgW 0 (by omega)).2.2 i hi
      · simpa [rectVelShift] using (hgW 1 (by omega)).2.2 i hi
      · simpa [rectVelShift] using (hgW 3 (by omega)).2.2 i hi
      · simp [rectGetAt, List.getD]
    have hpos2W : ∀ (idx : ℕ), idx < 4 → ∀ i ≤ j,
        rectGetAt (if idx == 1 then rectGetRow stS.g 2 else if idx == 2 then rectGetRow stS.g 4 else []) i =
        δ ^ i * rectGetAt (if idx == 1 then rectGetRow st.g 2 else if idx == 2 then rectGetRow st.g 4 else []) i := by
      intro idx hidx i hi
      have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · simp [rectGetAt, List.getD]
      · simpa [rectVelShift] using (hgW 2 (by omega)).2.2 i hi
      · simpa [rectVelShift] using (hgW 4 (by omega)).2.2 i hi
      · simp [rectGetAt, List.getD]
    have hvel1W : ∀ (idx : ℕ), idx < 4 → ∀ i ≤ j,
        rectGetAt (if idx == 0 then rectGetRow stS.g 5 else if idx == 1 then rectGetRow stS.g 7
          else if idx == 2 then rectGetRow stS.g 9 else []) i =
        δ ^ (i + 1) * rectGetAt (if idx == 0 then rectGetRow st.g 5 else if idx == 1 then rectGetRow st.g 7
          else if idx == 2 then rectGetRow st.g 9 else []) i := by
      intro idx hidx i hi
      have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · simpa [rectVelShift] using (hgW 5 (by omega)).2.2 i hi
      · simpa [rectVelShift] using (hgW 7 (by omega)).2.2 i hi
      · simpa [rectVelShift] using (hgW 9 (by omega)).2.2 i hi
      · simp [rectGetAt, List.getD]
    have hvel2W : ∀ (idx : ℕ), idx < 4 → ∀ i ≤ j,
        rectGetAt (if idx == 0 then rectGetRow stS.g 6 else if idx == 1 then rectGetRow stS.g 8
          else if idx == 2 then rectGetRow stS.g 10 else []) i =
        δ ^ (i + 1) * rectGetAt (if idx == 0 then rectGetRow st.g 6 else if idx == 1 then rectGetRow st.g 8
          else if idx == 2 then rectGetRow st.g 10 else []) i := by
      intro idx hidx i hi
      have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · simpa [rectVelShift] using (hgW 6 (by omega)).2.2 i hi
      · simpa [rectVelShift] using (hgW 8 (by omega)).2.2 i hi
      · simpa [rectVelShift] using (hgW 10 (by omega)).2.2 i hi
      · simp [rectGetAt, List.getD]
    have hedge_lt : ∀ a b, rectFlowEdgeIdx a b < 6 := by
      intro a b; unfold rectFlowEdgeIdx; split_ifs <;> omega
    have hsubW : ∀ {aS bS a b : List R} {e : ℕ},
        (∀ i ≤ j, rectGetAt aS i = δ ^ (i + e) * rectGetAt a i) →
        (∀ i ≤ j, rectGetAt bS i = δ ^ (i + e) * rectGetAt b i) →
        ∀ i ≤ j, rectGetAt ((List.range (j + 1)).map (fun k => rectGetAt aS k - rectGetAt bS k)) i =
          δ ^ (i + e) * rectGetAt ((List.range (j + 1)).map (fun k => rectGetAt a k - rectGetAt b k)) i := by
      intro aS bS a b e ha hb i hi
      rw [rectGetAt_map_range (j + 1) _ (by omega), rectGetAt_map_range (j + 1) _ (by omega),
          ha i hi, hb i hi]
      ring
    let subL (a b : List R) := (List.range (j + 1)).map (fun k => rectGetAt a k - rectGetAt b k)
    have hacc1 : ∀ idx < 4,
        ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
          if k == idx then s
          else s + rectBinomConv (rectGetRow stS.r3 (rectFlowEdgeIdx idx k))
            (subL (if k == 0 then rectGetRow stS.g 0 else if k == 1 then rectGetRow stS.g 1 else if k == 2 then rectGetRow stS.g 3 else [])
                  (if idx == 0 then rectGetRow stS.g 0 else if idx == 1 then rectGetRow stS.g 1 else if idx == 2 then rectGetRow stS.g 3 else [])) j) 0 =
        δ ^ j * ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
          if k == idx then s
          else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx idx k))
            (subL (if k == 0 then rectGetRow st.g 0 else if k == 1 then rectGetRow st.g 1 else if k == 2 then rectGetRow st.g 3 else [])
                  (if idx == 0 then rectGetRow st.g 0 else if idx == 1 then rectGetRow st.g 1 else if idx == 2 then rectGetRow st.g 3 else [])) j) 0 := by
      intro idx hidx
      have hterm : ∀ k < 4,
          rectBinomConv (rectGetRow stS.r3 (rectFlowEdgeIdx idx k))
            (subL (if k == 0 then rectGetRow stS.g 0 else if k == 1 then rectGetRow stS.g 1 else if k == 2 then rectGetRow stS.g 3 else [])
                  (if idx == 0 then rectGetRow stS.g 0 else if idx == 1 then rectGetRow stS.g 1 else if idx == 2 then rectGetRow stS.g 3 else [])) j =
          δ ^ j * rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx idx k))
            (subL (if k == 0 then rectGetRow st.g 0 else if k == 1 then rectGetRow st.g 1 else if k == 2 then rectGetRow st.g 3 else [])
                  (if idx == 0 then rectGetRow st.g 0 else if idx == 1 then rectGetRow st.g 1 else if idx == 2 then rectGetRow st.g 3 else [])) j := by
        intro k hk
        simpa using rectBinomConv_weighted δ (eA := 0) (eB := 0)
          (by simpa using (hr3W (rectFlowEdgeIdx idx k) (hedge_lt idx k)).2.2)
          (hsubW (e := 0) (by simpa using hpos1W k hk) (by simpa using hpos1W idx hidx))
      dsimp only [List.foldl]
      rw [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega)]
      have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> (simp; ring)
    have hacc2 : ∀ idx < 4,
        ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
          if k == idx then s
          else s + rectBinomConv (rectGetRow stS.r3 (rectFlowEdgeIdx idx k))
            (subL (if k == 1 then rectGetRow stS.g 2 else if k == 2 then rectGetRow stS.g 4 else [])
                  (if idx == 1 then rectGetRow stS.g 2 else if idx == 2 then rectGetRow stS.g 4 else [])) j) 0 =
        δ ^ j * ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
          if k == idx then s
          else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx idx k))
            (subL (if k == 1 then rectGetRow st.g 2 else if k == 2 then rectGetRow st.g 4 else [])
                  (if idx == 1 then rectGetRow st.g 2 else if idx == 2 then rectGetRow st.g 4 else [])) j) 0 := by
      intro idx hidx
      have hterm : ∀ k < 4,
          rectBinomConv (rectGetRow stS.r3 (rectFlowEdgeIdx idx k))
            (subL (if k == 1 then rectGetRow stS.g 2 else if k == 2 then rectGetRow stS.g 4 else [])
                  (if idx == 1 then rectGetRow stS.g 2 else if idx == 2 then rectGetRow stS.g 4 else [])) j =
          δ ^ j * rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx idx k))
            (subL (if k == 1 then rectGetRow st.g 2 else if k == 2 then rectGetRow st.g 4 else [])
                  (if idx == 1 then rectGetRow st.g 2 else if idx == 2 then rectGetRow st.g 4 else [])) j := by
        intro k hk
        simpa using rectBinomConv_weighted δ (eA := 0) (eB := 0)
          (by simpa using (hr3W (rectFlowEdgeIdx idx k) (hedge_lt idx k)).2.2)
          (hsubW (e := 0) (by simpa using hpos2W k hk) (by simpa using hpos2W idx hidx))
      dsimp only [List.foldl]
      rw [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega)]
      have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> (simp; ring)
    have hrd : ∀ idx < 4, ∀ k < 4,
        -((1 - u * u) * (2 * u) * rectBinomConv (rectGetRow stS.r3 (rectFlowEdgeIdx idx k))
          ((List.range (j + 1)).map (fun r =>
            rectBinomConv
              (subL (if k == 0 then rectGetRow stS.g 0 else if k == 1 then rectGetRow stS.g 1 else if k == 2 then rectGetRow stS.g 3 else [])
                    (if idx == 0 then rectGetRow stS.g 0 else if idx == 1 then rectGetRow stS.g 1 else if idx == 2 then rectGetRow stS.g 3 else []))
              (subL (if k == 0 then rectGetRow stS.g 5 else if k == 1 then rectGetRow stS.g 7 else if k == 2 then rectGetRow stS.g 9 else [])
                    (if idx == 0 then rectGetRow stS.g 5 else if idx == 1 then rectGetRow stS.g 7 else if idx == 2 then rectGetRow stS.g 9 else [])) r +
            rectBinomConv
              (subL (if k == 1 then rectGetRow stS.g 2 else if k == 2 then rectGetRow stS.g 4 else [])
                    (if idx == 1 then rectGetRow stS.g 2 else if idx == 2 then rectGetRow stS.g 4 else []))
              (subL (if k == 0 then rectGetRow stS.g 6 else if k == 1 then rectGetRow stS.g 8 else if k == 2 then rectGetRow stS.g 10 else [])
                    (if idx == 0 then rectGetRow stS.g 6 else if idx == 1 then rectGetRow stS.g 8 else if idx == 2 then rectGetRow stS.g 10 else [])) r)) j) =
        δ ^ (j + 1) * (-((1 - u * u) * (2 * u) * rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx idx k))
          ((List.range (j + 1)).map (fun r =>
            rectBinomConv
              (subL (if k == 0 then rectGetRow st.g 0 else if k == 1 then rectGetRow st.g 1 else if k == 2 then rectGetRow st.g 3 else [])
                    (if idx == 0 then rectGetRow st.g 0 else if idx == 1 then rectGetRow st.g 1 else if idx == 2 then rectGetRow st.g 3 else []))
              (subL (if k == 0 then rectGetRow st.g 5 else if k == 1 then rectGetRow st.g 7 else if k == 2 then rectGetRow st.g 9 else [])
                    (if idx == 0 then rectGetRow st.g 5 else if idx == 1 then rectGetRow st.g 7 else if idx == 2 then rectGetRow st.g 9 else [])) r +
            rectBinomConv
              (subL (if k == 1 then rectGetRow st.g 2 else if k == 2 then rectGetRow st.g 4 else [])
                    (if idx == 1 then rectGetRow st.g 2 else if idx == 2 then rectGetRow st.g 4 else []))
              (subL (if k == 0 then rectGetRow st.g 6 else if k == 1 then rectGetRow st.g 8 else if k == 2 then rectGetRow st.g 10 else [])
                    (if idx == 0 then rectGetRow st.g 6 else if idx == 1 then rectGetRow st.g 8 else if idx == 2 then rectGetRow st.g 10 else [])) r)) j)) := by
      intro idx hidx k hk
      have hdot : ∀ r ≤ j,
          rectGetAt ((List.range (j + 1)).map (fun r =>
            rectBinomConv
              (subL (if k == 0 then rectGetRow stS.g 0 else if k == 1 then rectGetRow stS.g 1 else if k == 2 then rectGetRow stS.g 3 else [])
                    (if idx == 0 then rectGetRow stS.g 0 else if idx == 1 then rectGetRow stS.g 1 else if idx == 2 then rectGetRow stS.g 3 else []))
              (subL (if k == 0 then rectGetRow stS.g 5 else if k == 1 then rectGetRow stS.g 7 else if k == 2 then rectGetRow stS.g 9 else [])
                    (if idx == 0 then rectGetRow stS.g 5 else if idx == 1 then rectGetRow stS.g 7 else if idx == 2 then rectGetRow stS.g 9 else [])) r +
            rectBinomConv
              (subL (if k == 1 then rectGetRow stS.g 2 else if k == 2 then rectGetRow stS.g 4 else [])
                    (if idx == 1 then rectGetRow stS.g 2 else if idx == 2 then rectGetRow stS.g 4 else []))
              (subL (if k == 0 then rectGetRow stS.g 6 else if k == 1 then rectGetRow stS.g 8 else if k == 2 then rectGetRow stS.g 10 else [])
                    (if idx == 0 then rectGetRow stS.g 6 else if idx == 1 then rectGetRow stS.g 8 else if idx == 2 then rectGetRow stS.g 10 else [])) r)) r =
          δ ^ (r + 1) * rectGetAt ((List.range (j + 1)).map (fun r =>
            rectBinomConv
              (subL (if k == 0 then rectGetRow st.g 0 else if k == 1 then rectGetRow st.g 1 else if k == 2 then rectGetRow st.g 3 else [])
                    (if idx == 0 then rectGetRow st.g 0 else if idx == 1 then rectGetRow st.g 1 else if idx == 2 then rectGetRow st.g 3 else []))
              (subL (if k == 0 then rectGetRow st.g 5 else if k == 1 then rectGetRow st.g 7 else if k == 2 then rectGetRow st.g 9 else [])
                    (if idx == 0 then rectGetRow st.g 5 else if idx == 1 then rectGetRow st.g 7 else if idx == 2 then rectGetRow st.g 9 else [])) r +
            rectBinomConv
              (subL (if k == 1 then rectGetRow st.g 2 else if k == 2 then rectGetRow st.g 4 else [])
                    (if idx == 1 then rectGetRow st.g 2 else if idx == 2 then rectGetRow st.g 4 else []))
              (subL (if k == 0 then rectGetRow st.g 6 else if k == 1 then rectGetRow st.g 8 else if k == 2 then rectGetRow st.g 10 else [])
                    (if idx == 0 then rectGetRow st.g 6 else if idx == 1 then rectGetRow st.g 8 else if idx == 2 then rectGetRow st.g 10 else [])) r)) r := by
        intro r hr
        rw [rectGetAt_map_range (j + 1) _ (by omega), rectGetAt_map_range (j + 1) _ (by omega)]
        have h1 := rectBinomConv_weighted δ (k := r) (eA := 0) (eB := 1)
          (fun i hi => by
            rw [add_zero]
            exact hsubW (e := 0)
              (fun s hs => by rw [add_zero]; exact hpos1W k hk s hs)
              (fun s hs => by rw [add_zero]; exact hpos1W idx hidx s hs) i (le_trans hi hr))
          (fun i hi => hsubW (e := 1) (hvel1W k hk) (hvel1W idx hidx) i (le_trans hi hr))
        have h2 := rectBinomConv_weighted δ (k := r) (eA := 0) (eB := 1)
          (fun i hi => by
            rw [add_zero]
            exact hsubW (e := 0)
              (fun s hs => by rw [add_zero]; exact hpos2W k hk s hs)
              (fun s hs => by rw [add_zero]; exact hpos2W idx hidx s hs) i (le_trans hi hr))
          (fun i hi => hsubW (e := 1) (hvel2W k hk) (hvel2W idx hidx) i (le_trans hi hr))
        simp only [add_zero] at h1 h2
        rw [h1, h2, ← mul_add]
      have hbc := rectBinomConv_weighted δ (k := j) (eA := 0) (eB := 1)
        (by simpa using (hr3W (rectFlowEdgeIdx idx k) (hedge_lt idx k)).2.2) hdot
      simp only [add_zero] at hbc
      rw [hbc]
      ring
    have hgNextW : ∀ m < 17,
        (rectGetRow ((rectFlowStep (δ ^ 2 * dsq) u stS j).g) m).length = j + 2 ∧
        (rectGetRow ((rectFlowStep dsq u st j).g) m).length = j + 2 ∧
        ∀ i ≤ j + 1,
          rectGetAt (rectGetRow ((rectFlowStep (δ ^ 2 * dsq) u stS j).g) m) i =
          δ ^ (i + rectVelShift m) *
            rectGetAt (rectGetRow ((rectFlowStep dsq u st j).g) m) i := by
      intro m hm
      unfold rectFlowStep
      dsimp only
      rw [rectGetRow_map_range 17 _ hm, rectGetRow_map_range 17 _ hm]
      obtain ⟨hlS, hl, hgi⟩ := hgW m hm
      refine ⟨by simp [hlS], by simp [hl], fun i hi => ?_⟩
      rw [rectGetAt_append_singleton _ _ hlS, rectGetAt_append_singleton _ _ hl]
      by_cases hlt : i < j + 1
      · simp only [hlt, ↓reduceIte]
        exact hgi i (by omega)
      · have heq : i = j + 1 := by omega
        subst heq
        simp only [lt_irrefl, ↓reduceIte]
        have hm_c : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
            m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 := by omega
        rcases hm_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [rectVelShift_0]; dsimp only [rectGetAt]
          have h5 := (hgW 5 (by omega)).2.2 j le_rfl
          rw [rectVelShift_5] at h5; rw [h5]; simp only [add_zero]; ring
        · rw [rectVelShift_1]; dsimp only [rectGetAt]
          have h7 := (hgW 7 (by omega)).2.2 j le_rfl; rw [rectVelShift_7] at h7
          have hc2 := rectBinomConv_weighted δ (k := j) (eA := 1) (eB := 0) homW
            (by simpa [rectVelShift] using (hgW 2 (by omega)).2.2)
          rw [h7, hc2]; simp only [add_zero]; ring
        · rw [rectVelShift_2]; dsimp only [rectGetAt]
          have h8 := (hgW 8 (by omega)).2.2 j le_rfl; rw [rectVelShift_8] at h8
          have hc1 := rectBinomConv_weighted δ (k := j) (eA := 1) (eB := 0) homW
            (by simpa [rectVelShift] using (hgW 1 (by omega)).2.2)
          rw [h8, hc1]; simp only [add_zero]; ring
        · rw [rectVelShift_3]; dsimp only [rectGetAt]
          have h9 := (hgW 9 (by omega)).2.2 j le_rfl; rw [rectVelShift_9] at h9
          have hc4 := rectBinomConv_weighted δ (k := j) (eA := 1) (eB := 0) homW
            (by simpa [rectVelShift] using (hgW 4 (by omega)).2.2)
          rw [h9, hc4]; simp only [add_zero]; ring
        · rw [rectVelShift_4]; dsimp only [rectGetAt]
          have h10 := (hgW 10 (by omega)).2.2 j le_rfl; rw [rectVelShift_10] at h10
          have hc3 := rectBinomConv_weighted δ (k := j) (eA := 1) (eB := 0) homW
            (by simpa [rectVelShift] using (hgW 3 (by omega)).2.2)
          rw [h10, hc3]; simp only [add_zero]; ring
        · rw [rectVelShift_5]; dsimp only [rectGetAt]
          have hc6 := rectBinomConv_weighted δ (k := j) (eA := 1) (eB := 1) homW
            (by simpa [rectVelShift] using (hgW 6 (by omega)).2.2)
          have hexp : δ ^ (j + 1 + 1) = δ ^ 2 * δ ^ j := by rw [← pow_add]; congr 1; omega
          rw [hacc1 0 (by omega), hacc1 3 (by omega), hc6, hexp]; ring
        · rw [rectVelShift_6]; dsimp only [rectGetAt]
          have hc5 := rectBinomConv_weighted δ (k := j) (eA := 1) (eB := 1) homW
            (by simpa [rectVelShift] using (hgW 5 (by omega)).2.2)
          have hexp : δ ^ (j + 1 + 1) = δ ^ 2 * δ ^ j := by rw [← pow_add]; congr 1; omega
          rw [hacc2 0 (by omega), hacc2 3 (by omega), hc5, hexp]; ring
        · rw [rectVelShift_7]; dsimp only [rectGetAt]
          have hc8 := rectBinomConv_weighted δ (k := j) (eA := 1) (eB := 1) homW
            (by simpa [rectVelShift] using (hgW 8 (by omega)).2.2)
          have hexp : δ ^ (j + 1 + 1) = δ ^ 2 * δ ^ j := by rw [← pow_add]; congr 1; omega
          rw [hacc1 1 (by omega), hacc1 3 (by omega), hc8, hexp]; ring
        · rw [rectVelShift_8]; dsimp only [rectGetAt]
          have hc7 := rectBinomConv_weighted δ (k := j) (eA := 1) (eB := 1) homW
            (by simpa [rectVelShift] using (hgW 7 (by omega)).2.2)
          have hexp : δ ^ (j + 1 + 1) = δ ^ 2 * δ ^ j := by rw [← pow_add]; congr 1; omega
          rw [hacc2 1 (by omega), hacc2 3 (by omega), hc7, hexp]; ring
        · rw [rectVelShift_9]; dsimp only [rectGetAt]
          have hc10 := rectBinomConv_weighted δ (k := j) (eA := 1) (eB := 1) homW
            (by simpa [rectVelShift] using (hgW 10 (by omega)).2.2)
          have hexp : δ ^ (j + 1 + 1) = δ ^ 2 * δ ^ j := by rw [← pow_add]; congr 1; omega
          rw [hacc1 2 (by omega), hacc1 3 (by omega), hc10, hexp]; ring
        · rw [rectVelShift_10]; dsimp only [rectGetAt]
          have hc9 := rectBinomConv_weighted δ (k := j) (eA := 1) (eB := 1) homW
            (by simpa [rectVelShift] using (hgW 9 (by omega)).2.2)
          have hexp : δ ^ (j + 1 + 1) = δ ^ 2 * δ ^ j := by rw [← pow_add]; congr 1; omega
          rw [hacc2 2 (by omega), hacc2 3 (by omega), hc9, hexp]; ring
        · rw [rectVelShift_11]; dsimp only [rectGetAt]; simp only [add_zero]; exact hrd 0 (by omega) 1 (by omega)
        · rw [rectVelShift_12]; dsimp only [rectGetAt]; simp only [add_zero]; exact hrd 0 (by omega) 2 (by omega)
        · rw [rectVelShift_13]; dsimp only [rectGetAt]; simp only [add_zero]; exact hrd 0 (by omega) 3 (by omega)
        · rw [rectVelShift_14]; dsimp only [rectGetAt]; simp only [add_zero]; exact hrd 1 (by omega) 2 (by omega)
        · rw [rectVelShift_15]; dsimp only [rectGetAt]; simp only [add_zero]; exact hrd 1 (by omega) 3 (by omega)
        · rw [rectVelShift_16]; dsimp only [rectGetAt]; simp only [add_zero]; exact hrd 2 (by omega) 3 (by omega)
    have hr2NextW : ∀ e < 6,
        (rectGetRow ((rectFlowStep (δ ^ 2 * dsq) u stS j).r2) e).length = j + 2 ∧
        (rectGetRow ((rectFlowStep dsq u st j).r2) e).length = j + 2 ∧
        ∀ i ≤ j + 1,
          rectGetAt (rectGetRow ((rectFlowStep (δ ^ 2 * dsq) u stS j).r2) e) i =
          δ ^ i * rectGetAt (rectGetRow ((rectFlowStep dsq u st j).r2) e) i := by
      intro e he
      have hr2S_eq : rectGetRow (rectFlowStep (δ ^ 2 * dsq) u stS j).r2 e =
          rectGetRow stS.r2 e ++ [rectBinomConv
            (rectGetRow (rectFlowStep (δ ^ 2 * dsq) u stS j).g (11 + e))
            (rectGetRow (rectFlowStep (δ ^ 2 * dsq) u stS j).g (11 + e)) (j + 1)] := by
        unfold rectFlowStep; dsimp only; exact rectGetRow_map_range 6 _ he
      have hr2_eq : rectGetRow (rectFlowStep dsq u st j).r2 e =
          rectGetRow st.r2 e ++ [rectBinomConv
            (rectGetRow (rectFlowStep dsq u st j).g (11 + e))
            (rectGetRow (rectFlowStep dsq u st j).g (11 + e)) (j + 1)] := by
        unfold rectFlowStep; dsimp only; exact rectGetRow_map_range 6 _ he
      rw [hr2S_eq, hr2_eq]
      obtain ⟨hlS, hl, hri⟩ := hr2W e he
      refine ⟨by simp [hlS], by simp [hl], fun i hi => ?_⟩
      rw [rectGetAt_append_singleton _ _ hlS, rectGetAt_append_singleton _ _ hl]
      by_cases hlt : i < j + 1
      · simp only [hlt, ↓reduceIte]; exact hri i (by omega)
      · have heq : i = j + 1 := by omega
        subst heq
        simp only [lt_irrefl, ↓reduceIte]
        have hge := (hgNextW (11 + e) (by omega)).2.2
        have hsh : rectVelShift (11 + e) = 0 := by unfold rectVelShift; split_ifs <;> omega
        have hge0 : ∀ i ≤ j + 1,
            rectGetAt (rectGetRow (rectFlowStep (δ ^ 2 * dsq) u stS j).g (11 + e)) i =
              δ ^ (i + 0) * rectGetAt (rectGetRow (rectFlowStep dsq u st j).g (11 + e)) i := by
          intro i hi; simpa [hsh] using hge i hi
        simpa using rectBinomConv_weighted δ (k := j + 1) (eA := 0) (eB := 0) hge0 hge0
    unfold RectFlowWeighted
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgNextW, ?_, hr2NextW, ?_⟩
    · dsimp only [rectFlowStep]; rw [List.length_map, List.length_range]
    · dsimp only [rectFlowStep]; rw [List.length_map, List.length_range]
    · dsimp only [rectFlowStep]; rw [List.length_append, homlS]; rfl
    · dsimp only [rectFlowStep]; rw [List.length_append, homl]; rfl
    · dsimp only [rectFlowStep]; rw [List.length_map, List.length_range]
    · dsimp only [rectFlowStep]; rw [List.length_map, List.length_range]
    · dsimp only [rectFlowStep]; rw [List.length_map, List.length_range]
    · dsimp only [rectFlowStep]; rw [List.length_map, List.length_range]
    · intro i hi
      have homS_eq : (rectFlowStep (δ ^ 2 * dsq) u stS j).om =
          stS.om ++ [rectBinomConv
            (rectGetRow (rectFlowStep (δ ^ 2 * dsq) u stS j).g 13)
            (rectGetRow (rectFlowStep (δ ^ 2 * dsq) u stS j).g 6) (j + 1)] := rfl
      have hom_eq : (rectFlowStep dsq u st j).om =
          st.om ++ [rectBinomConv
            (rectGetRow (rectFlowStep dsq u st j).g 13)
            (rectGetRow (rectFlowStep dsq u st j).g 6) (j + 1)] := rfl
      rw [homS_eq, hom_eq, rectGetAt_append_singleton _ _ homlS,
          rectGetAt_append_singleton _ _ homl]
      by_cases hlt : i < j + 1
      · simp only [hlt, ↓reduceIte]; exact homW i (by omega)
      · have heq : i = j + 1 := by omega
        subst heq
        simp only [lt_irrefl, ↓reduceIte]
        have h13 : ∀ i ≤ j + 1,
            rectGetAt (rectGetRow (rectFlowStep (δ ^ 2 * dsq) u stS j).g 13) i =
              δ ^ (i + 0) * rectGetAt (rectGetRow (rectFlowStep dsq u st j).g 13) i :=
          fun i hi => by simpa only [rectVelShift_13] using (hgNextW 13 (by omega)).2.2 i hi
        have h6 : ∀ i ≤ j + 1,
            rectGetAt (rectGetRow (rectFlowStep (δ ^ 2 * dsq) u stS j).g 6) i =
              δ ^ (i + 1) * rectGetAt (rectGetRow (rectFlowStep dsq u st j).g 6) i :=
          fun i hi => by simpa only [rectVelShift_6] using (hgNextW 6 (by omega)).2.2 i hi
        simpa only [add_zero] using rectBinomConv_weighted δ (k := j + 1) (eA := 0) (eB := 1) h13 h6
    · intro e he
      have hr3S_eq : rectGetRow (rectFlowStep (δ ^ 2 * dsq) u stS j).r3 e =
          rectGetRow stS.r3 e ++ [rectBinomConv
            (rectGetRow (rectFlowStep (δ ^ 2 * dsq) u stS j).r2 e)
            (rectGetRow (rectFlowStep (δ ^ 2 * dsq) u stS j).g (11 + e)) (j + 1)] := by
        unfold rectFlowStep; dsimp only; exact rectGetRow_map_range 6 _ he
      have hr3_eq : rectGetRow (rectFlowStep dsq u st j).r3 e =
          rectGetRow st.r3 e ++ [rectBinomConv
            (rectGetRow (rectFlowStep dsq u st j).r2 e)
            (rectGetRow (rectFlowStep dsq u st j).g (11 + e)) (j + 1)] := by
        unfold rectFlowStep; dsimp only; exact rectGetRow_map_range 6 _ he
      rw [hr3S_eq, hr3_eq]
      obtain ⟨hlS, hl, hri⟩ := hr3W e he
      refine ⟨by simp [hlS], by simp [hl], fun i hi => ?_⟩
      rw [rectGetAt_append_singleton _ _ hlS, rectGetAt_append_singleton _ _ hl]
      by_cases hlt : i < j + 1
      · simp only [hlt, ↓reduceIte]; exact hri i (by omega)
      · have heq : i = j + 1 := by omega
        subst heq
        simp only [lt_irrefl, ↓reduceIte]
        have hsh : rectVelShift (11 + e) = 0 := by unfold rectVelShift; split_ifs <;> omega
        simpa using rectBinomConv_weighted δ (k := j + 1) (eA := 0) (eB := 0)
          (by simpa using (hr2NextW e he).2.2)
          (by simpa [hsh] using (hgNextW (11 + e) (by omega)).2.2)
  have hrun : ∀ (n j : ℕ) (stS st : RectFlowState R),
      RectFlowWeighted δ j stS st →
      RectFlowWeighted δ (j + n)
        (rectFlowSteps (δ ^ 2 * dsq) u n j stS)
        (rectFlowSteps dsq u n j st) := by
    intro n
    induction n with
    | zero => intro j stS st hw; dsimp only [rectFlowSteps]; simpa using hw
    | succ n ih =>
      intro j stS st hw
      dsimp only [rectFlowSteps]
      simpa [Nat.add_assoc, Nat.add_comm 1 n] using ih (j + 1) _ _ (hstep j stS st hw)
  have hK := hrun K 0 _ _ hinit
  rw [zero_add] at hK
  obtain ⟨_, _, _, _, _, _, _, _, hgK, _, _, _⟩ := hK
  unfold rectPotScaled rectFlowRun
  dsimp only
  have h11 := (hgK 11 (by omega)).2.2 k hk
  have h12 := (hgK 12 (by omega)).2.2 k hk
  have h13 := (hgK 13 (by omega)).2.2 k hk
  have h14 := (hgK 14 (by omega)).2.2 k hk
  have h15 := (hgK 15 (by omega)).2.2 k hk
  have h16 := (hgK 16 (by omega)).2.2 k hk
  dsimp [rectVelShift] at h11 h12 h13 h14 h15 h16
  rw [h11, h12, h13, h14, h15, h16]
  ring

/-! ## 3. CPS-Strict `BiQuad ℤ` Evaluator & Intrinsic `L₁` Majorant Tracker (`0 sorry`) -/

def strictNatK {A : Type*} (n : ℕ) (k : ℕ → A) : A :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

lemma strictNatK_eq {A : Type*} (n : ℕ) (k : ℕ → A) : strictNatK n k = k n := by
  cases n <;> rfl

def strictIntK {A : Type*} (x : ℤ) (k : ℤ → A) : A :=
  match x with
  | Int.ofNat n => strictNatK n (fun n' => k (Int.ofNat n'))
  | Int.negSucc n => strictNatK n (fun n' => k (Int.negSucc n'))

lemma strictIntK_eq {A : Type*} (x : ℤ) (k : ℤ → A) : strictIntK x k = k x := by
  cases x <;> simp [strictIntK, strictNatK_eq]

def fastIntMul (a b : ℤ) : ℤ :=
  if a == 0 || b == 0 then 0 else a * b

lemma fastIntMul_eq (a b : ℤ) : fastIntMul a b = a * b := by
  unfold fastIntMul
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · simp [ha, hb]

def strictBiQuadK {w₁ w₂ : ℤ} {A : Type*} (q : BiQuad ℤ w₁ w₂) (k : BiQuad ℤ w₁ w₂ → A) : A :=
  match q with
  | BiQuad.mk a b c d =>
    strictIntK a (fun a' =>
      strictIntK b (fun b' =>
        strictIntK c (fun c' =>
          strictIntK d (fun d' =>
            k (BiQuad.mk a' b' c' d')))))

lemma strictBiQuadK_eq {w₁ w₂ : ℤ} {A : Type*} (q : BiQuad ℤ w₁ w₂) (k : BiQuad ℤ w₁ w₂ → A) :
    strictBiQuadK q k = k q := by
  cases q
  simp [strictBiQuadK, strictIntK_eq]

def strictListBQK {w₁ w₂ : ℤ} {A : Type*} :
    List (BiQuad ℤ w₁ w₂) → (List (BiQuad ℤ w₁ w₂) → A) → A
  | [], k => k []
  | x :: xs, k => strictBiQuadK x (fun x' => strictListBQK xs (fun xs' => k (x' :: xs')))

lemma strictListBQK_eq {w₁ w₂ : ℤ} {A : Type*} (xs : List (BiQuad ℤ w₁ w₂))
    (k : List (BiQuad ℤ w₁ w₂) → A) : strictListBQK xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [strictListBQK, strictBiQuadK_eq, ih]

def strictList2BQK {w₁ w₂ : ℤ} {A : Type*} :
    List (List (BiQuad ℤ w₁ w₂)) → (List (List (BiQuad ℤ w₁ w₂)) → A) → A
  | [], k => k []
  | r :: rs, k => strictListBQK r (fun r' => strictList2BQK rs (fun rs' => k (r' :: rs')))

lemma strictList2BQK_eq {w₁ w₂ : ℤ} {A : Type*} (rs : List (List (BiQuad ℤ w₁ w₂)))
    (k : List (List (BiQuad ℤ w₁ w₂)) → A) : strictList2BQK rs k = k rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => simp [strictList2BQK, strictListBQK_eq, ih]

def strictStateBQK {w₁ w₂ : ℤ} {A : Type*} (st : RectFlowState (BiQuad ℤ w₁ w₂))
    (k : RectFlowState (BiQuad ℤ w₁ w₂) → A) : A :=
  match st with
  | RectFlowState.mk g om r2 r3 =>
    strictList2BQK g (fun g' =>
      strictListBQK om (fun om' =>
        strictList2BQK r2 (fun r2' =>
          strictList2BQK r3 (fun r3' =>
            k (RectFlowState.mk g' om' r2' r3')))))

lemma strictStateBQK_eq {w₁ w₂ : ℤ} {A : Type*} (st : RectFlowState (BiQuad ℤ w₁ w₂))
    (k : RectFlowState (BiQuad ℤ w₁ w₂) → A) : strictStateBQK st k = k st := by
  cases st
  simp [strictStateBQK, strictList2BQK_eq, strictListBQK_eq]

def fastBQMul {w₁ w₂ : ℤ} (x y : BiQuad ℤ w₁ w₂) : BiQuad ℤ w₁ w₂ :=
  let w12 := fastIntMul w₁ w₂
  ⟨fastIntMul x.c0 y.c0 + fastIntMul w₁ (fastIntMul x.c1 y.c1) +
     fastIntMul w₂ (fastIntMul x.c2 y.c2) + fastIntMul w12 (fastIntMul x.c3 y.c3),
   fastIntMul x.c0 y.c1 + fastIntMul x.c1 y.c0 +
     fastIntMul w₂ (fastIntMul x.c2 y.c3 + fastIntMul x.c3 y.c2),
   fastIntMul x.c0 y.c2 + fastIntMul x.c2 y.c0 +
     fastIntMul w₁ (fastIntMul x.c1 y.c3 + fastIntMul x.c3 y.c1),
   fastIntMul x.c0 y.c3 + fastIntMul x.c3 y.c0 +
     fastIntMul x.c1 y.c2 + fastIntMul x.c2 y.c1⟩

lemma fastBQMul_eq {w₁ w₂ : ℤ} (x y : BiQuad ℤ w₁ w₂) : fastBQMul x y = x * y := by
  ext <;> simp [fastBQMul, fastIntMul_eq] <;> ring

def binomIntFast : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomIntFast n k + binomIntFast n (k + 1)

lemma binomIntFast_eq (n k : ℕ) : binomIntFast n k = (Nat.choose n k : ℤ) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [binomIntFast]
  | succ n ih =>
    cases k with
    | zero => simp [binomIntFast]
    | succ k =>
      simp [binomIntFast, ih, Nat.choose_succ_succ, add_comm]

def fastBQScale {w₁ w₂ : ℤ} (s : ℤ) (x : BiQuad ℤ w₁ w₂) : BiQuad ℤ w₁ w₂ :=
  ⟨fastIntMul s x.c0, fastIntMul s x.c1, fastIntMul s x.c2, fastIntMul s x.c3⟩

lemma fastBQScale_eq {w₁ w₂ : ℤ} (s : ℤ) (x : BiQuad ℤ w₁ w₂) :
    fastBQScale s x = BiQuad.inlHom w₁ w₂ s * x := by
  ext <;> simp [fastBQScale, BiQuad.inlHom, fastIntMul_eq]

def fastBinomConvAux {w₁ w₂ : ℤ} (A B : List (BiQuad ℤ w₁ w₂)) (k : ℕ) :
    ℕ → BiQuad ℤ w₁ w₂
  | 0 => fastBQMul (rectGetAt A 0) (rectGetAt B k)
  | i + 1 =>
      fastBQScale (binomIntFast k (i + 1))
        (fastBQMul (rectGetAt A (i + 1)) (rectGetAt B (k - (i + 1)))) +
        fastBinomConvAux A B k i

def fastBinomConv {w₁ w₂ : ℤ} (A B : List (BiQuad ℤ w₁ w₂)) (k : ℕ) : BiQuad ℤ w₁ w₂ :=
  fastBinomConvAux A B k k

lemma fastBinomConv_eq {w₁ w₂ : ℤ} (A B : List (BiQuad ℤ w₁ w₂)) (k : ℕ) :
    fastBinomConv A B k = rectBinomConv A B k := by
  unfold fastBinomConv rectBinomConv
  have haux : ∀ m, fastBinomConvAux A B k m = rectBinomConvAux A B k m := by
    intro m
    induction m with
    | zero => simp [fastBinomConvAux, rectBinomConvAux, fastBQMul_eq]
    | succ m ih =>
      dsimp only [fastBinomConvAux, rectBinomConvAux]
      rw [ih, fastBQScale_eq, fastBQMul_eq, binomIntFast_eq, ← mul_assoc]
      have hcast : BiQuad.inlHom w₁ w₂ (Nat.choose k (m + 1) : ℤ) =
          (Nat.choose k (m + 1) : BiQuad ℤ w₁ w₂) := by
        ext <;> simp
      rw [hcast]
  exact haux k

def fastFlowStepBQ {w₁ w₂ : ℤ} (dsq u : ℤ) (st : RectFlowState (BiQuad ℤ w₁ w₂)) (j : ℕ) :
    RectFlowState (BiQuad ℤ w₁ w₂) :=
  strictIntK (1 - u * u) (fun x =>
  strictIntK (2 * u) (fun y =>
  strictIntK (1 + u * u) (fun d =>
  strictIntK (2 * x * y * d) (fun M0 =>
  strictIntK (M0 * M0) (fun M0_2 =>
  strictIntK (M0_2 * M0_2) (fun M0_4 =>
  strictIntK (x * y) (fun xy =>
  strictIntK (dsq * xy * xy) (fun xy2 =>
    let pos1 (i : ℕ) := if i == 0 then rectGetRow st.g 0 else if i == 1 then rectGetRow st.g 1 else if i == 2 then rectGetRow st.g 3 else []
    let pos2 (i : ℕ) := if i == 1 then rectGetRow st.g 2 else if i == 2 then rectGetRow st.g 4 else []
    let vel1 (i : ℕ) := if i == 0 then rectGetRow st.g 5 else if i == 1 then rectGetRow st.g 7 else if i == 2 then rectGetRow st.g 9 else []
    let vel2 (i : ℕ) := if i == 0 then rectGetRow st.g 6 else if i == 1 then rectGetRow st.g 8 else if i == 2 then rectGetRow st.g 10 else []
    let subL (a b : List (BiQuad ℤ w₁ w₂)) :=
      (List.range (j + 1)).map (fun k => rectGetAt a k - rectGetAt b k)
    let acc1 (i : ℕ) :=
      ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s
        else s + fastBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (subL (pos1 k) (pos1 i)) j) 0
    let acc2 (i : ℕ) :=
      ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s
        else s + fastBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (subL (pos2 k) (pos2 i)) j) 0
    let rd (i k : ℕ) :=
      let dp1 := subL (pos1 k) (pos1 i)
      let dv1 := subL (vel1 k) (vel1 i)
      let dp2 := subL (pos2 k) (pos2 i)
      let dv2 := subL (vel2 k) (vel2 i)
      let dotL := (List.range (j + 1)).map (fun r => fastBinomConv dp1 dv1 r + fastBinomConv dp2 dv2 r)
      fastBQScale (-xy) (fastBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) dotL j)
    let a13 := acc1 3
    let a23 := acc2 3
    let nv : List (BiQuad ℤ w₁ w₂) := [
      fastBQScale (M0_4 * xy) (rectGetAt (rectGetRow st.g 5) j),
      fastBQScale (M0_4 * xy) (rectGetAt (rectGetRow st.g 7) j) + fastBQScale (M0_2 * xy) (fastBinomConv st.om (rectGetRow st.g 2) j),
      fastBQScale (M0_4 * xy) (rectGetAt (rectGetRow st.g 8) j) - fastBQScale (M0_2 * xy) (fastBinomConv st.om (rectGetRow st.g 1) j),
      fastBQScale (M0_4 * xy) (rectGetAt (rectGetRow st.g 9) j) + fastBQScale (M0_2 * xy) (fastBinomConv st.om (rectGetRow st.g 4) j),
      fastBQScale (M0_4 * xy) (rectGetAt (rectGetRow st.g 10) j) - fastBQScale (M0_2 * xy) (fastBinomConv st.om (rectGetRow st.g 3) j),
      fastBQScale xy2 (acc1 0 - a13) + fastBQScale (M0_2 * xy) (fastBinomConv st.om (rectGetRow st.g 6) j),
      fastBQScale xy2 (acc2 0 - a23) - fastBQScale (M0_2 * xy) (fastBinomConv st.om (rectGetRow st.g 5) j),
      fastBQScale xy2 (acc1 1 - a13) + fastBQScale (M0_2 * xy) (fastBinomConv st.om (rectGetRow st.g 8) j),
      fastBQScale xy2 (acc2 1 - a23) - fastBQScale (M0_2 * xy) (fastBinomConv st.om (rectGetRow st.g 7) j),
      fastBQScale xy2 (acc1 2 - a13) + fastBQScale (M0_2 * xy) (fastBinomConv st.om (rectGetRow st.g 10) j),
      fastBQScale xy2 (acc2 2 - a23) - fastBQScale (M0_2 * xy) (fastBinomConv st.om (rectGetRow st.g 9) j),
      rd 0 1, rd 0 2, rd 0 3, rd 1 2, rd 1 3, rd 2 3
    ]
    let gNext := (List.range 17).map (fun m => rectGetRow st.g m ++ [rectGetAt nv m])
    let j1 := j + 1
    let omNext := st.om ++ [fastBinomConv (rectGetRow gNext 13) (rectGetRow gNext 6) j1]
    let r2Next := (List.range 6).map (fun e =>
      rectGetRow st.r2 e ++ [fastBinomConv (rectGetRow gNext (11 + e)) (rectGetRow gNext (11 + e)) j1])
    let r3Next := (List.range 6).map (fun e =>
      rectGetRow st.r3 e ++ [fastBinomConv (rectGetRow r2Next e) (rectGetRow gNext (11 + e)) j1])
    RectFlowState.mk gNext omNext r2Next r3Next))))))))

lemma fastFlowStepBQ_eq {w₁ w₂ : ℤ} (dsq u : ℤ) (st : RectFlowState (BiQuad ℤ w₁ w₂)) (j : ℕ) :
    fastFlowStepBQ dsq u st j =
      rectFlowStep (BiQuad.inlHom w₁ w₂ dsq) (BiQuad.inlHom w₁ w₂ u) st j := by
  unfold fastFlowStepBQ rectFlowStep
  simp only [strictIntK_eq, fastBinomConv_eq, fastBQScale_eq]
  have hinl_x : BiQuad.inlHom w₁ w₂ (1 - u * u) =
      1 - BiQuad.inlHom w₁ w₂ u * BiQuad.inlHom w₁ w₂ u := by
    rw [map_sub, map_one, map_mul]
  have hinl_y : BiQuad.inlHom w₁ w₂ (2 * u) = 2 * BiQuad.inlHom w₁ w₂ u := by
    rw [map_mul]; rfl
  have hinl_d : BiQuad.inlHom w₁ w₂ (1 + u * u) =
      1 + BiQuad.inlHom w₁ w₂ u * BiQuad.inlHom w₁ w₂ u := by
    rw [map_add, map_one, map_mul]
  have hsc : ∀ (a b : ℤ), BiQuad.inlHom w₁ w₂ (a * b) =
      BiQuad.inlHom w₁ w₂ a * BiQuad.inlHom w₁ w₂ b := map_mul _
  have hneg : ∀ (a : ℤ) (z : BiQuad ℤ w₁ w₂),
      BiQuad.inlHom w₁ w₂ (-a) * z = -(BiQuad.inlHom w₁ w₂ a * z) := by
    intro a z; rw [map_neg, neg_mul]
  have hinl_2 : BiQuad.inlHom w₁ w₂ 2 = 2 := rfl
  simp only [hneg, hsc, hinl_x, hinl_y, hinl_d, hinl_2, mul_assoc]

def fastFlowStepsBQ {w₁ w₂ : ℤ} (dsq u : ℤ) :
    ℕ → ℕ → RectFlowState (BiQuad ℤ w₁ w₂) → RectFlowState (BiQuad ℤ w₁ w₂)
  | 0, _, st => st
  | k + 1, j, st => strictStateBQK (fastFlowStepBQ dsq u st j) (fastFlowStepsBQ dsq u k (j + 1))

def fastPotScaledListBQ (w₁ w₂ dsq u : ℤ) (b c p q : BiQuad ℤ w₁ w₂) (K : ℕ) :
    List (BiQuad ℤ w₁ w₂) :=
  strictStateBQK (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q) (fun st0 =>
    strictStateBQK (fastFlowStepsBQ dsq u K 0 st0) (fun st =>
      (List.range (K + 1)).map (fun k =>
        rectGetAt (rectGetRow st.g 11) k + rectGetAt (rectGetRow st.g 12) k +
          rectGetAt (rectGetRow st.g 13) k + rectGetAt (rectGetRow st.g 14) k +
          rectGetAt (rectGetRow st.g 15) k + rectGetAt (rectGetRow st.g 16) k)))

theorem fastPotScaledListBQ_getD_eq (w₁ w₂ dsq u : ℤ) (b c p q : BiQuad ℤ w₁ w₂)
    {K k : ℕ} (hk : k ≤ K) :
    (fastPotScaledListBQ w₁ w₂ dsq u b c p q K).getD k 0 =
      rectPotScaled (BiQuad.inlHom w₁ w₂ dsq) (BiQuad.inlHom w₁ w₂ u) b c p q K k := by
  have hsteps : ∀ (n j : ℕ) (st : RectFlowState (BiQuad ℤ w₁ w₂)),
      fastFlowStepsBQ dsq u n j st =
        rectFlowSteps (BiQuad.inlHom w₁ w₂ dsq) (BiQuad.inlHom w₁ w₂ u) n j st := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro j st
      dsimp only [fastFlowStepsBQ, rectFlowSteps]
      rw [strictStateBQK_eq, fastFlowStepBQ_eq, ih]
  unfold fastPotScaledListBQ rectPotScaled rectFlowRun
  rw [strictStateBQK_eq, strictStateBQK_eq, hsteps]
  have hlt : k < K + 1 := by omega
  simp [List.getD, hlt]

/-! ### Intrinsic `L₁` Norms & Computable 4-Component `BiQuad` Majorant Tracker -/

noncomputable def poly1L1 (P : Polynomial ℤ) : ℤ :=
  ∑ i ∈ P.support, |P.coeff i|

private lemma poly1L1_nonneg (P : Polynomial ℤ) : 0 ≤ poly1L1 P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma coeff_abs_le_poly1L1 (P : Polynomial ℤ) (i : ℕ) : |P.coeff i| ≤ poly1L1 P := by
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (fun x _ => abs_nonneg (P.coeff x)) hi
  · rw [Polynomial.notMem_support_iff.mp hi, abs_zero]; exact poly1L1_nonneg P

private lemma poly1L1_zero : poly1L1 0 = 0 := by simp [poly1L1]

private lemma poly1L1_neg (P : Polynomial ℤ) : poly1L1 (-P) = poly1L1 P := by
  simp [poly1L1, Polynomial.support_neg]

private lemma poly1L1_add_le (P Q : Polynomial ℤ) : poly1L1 (P + Q) ≤ poly1L1 P + poly1L1 Q := by
  classical
  calc ∑ i ∈ (P + Q).support, |(P + Q).coeff i|
      ≤ ∑ i ∈ P.support ∪ Q.support, |(P + Q).coeff i| :=
        Finset.sum_le_sum_of_subset_of_nonneg Polynomial.support_add
          (fun x _ _ => abs_nonneg ((P + Q).coeff x))
    _ ≤ ∑ i ∈ P.support ∪ Q.support, (|P.coeff i| + |Q.coeff i|) :=
        Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact abs_add_le _ _
    _ = (∑ i ∈ P.support ∪ Q.support, |P.coeff i|) +
        (∑ i ∈ P.support ∪ Q.support, |Q.coeff i|) := Finset.sum_add_distrib
    _ = poly1L1 P + poly1L1 Q := by
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun i _ hnot => ?_).symm
          rw [Polynomial.notMem_support_iff.mp hnot, abs_zero]
        · refine (Finset.sum_subset Finset.subset_union_right fun i _ hnot => ?_).symm
          rw [Polynomial.notMem_support_iff.mp hnot, abs_zero]

private lemma poly1L1_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    poly1L1 (∑ x ∈ s, f x) ≤ ∑ x ∈ s, poly1L1 (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poly1L1_zero]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have h1 := poly1L1_add_le (f a) (∑ x ∈ s, f x)
    linarith [h1, ih]

private lemma poly1L1_monomial (n : ℕ) (c : ℤ) : poly1L1 (Polynomial.monomial n c) ≤ |c| := by
  unfold poly1L1
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Polynomial.support_monomial n hc, Finset.sum_singleton, Polynomial.coeff_monomial_same]

private lemma poly_eq_sum_support {R : Type*} [Semiring R] (P : Polynomial R) :
    P = ∑ i ∈ P.support, Polynomial.monomial i (P.coeff i) := by
  ext n
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hin; simp [Polynomial.coeff_monomial, hin]
    · intro hnot; exact absurd hn hnot
  · rw [Polynomial.notMem_support_iff.mp hn]
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    have hin : i ≠ n := fun h => hn (h ▸ hi)
    simp [Polynomial.coeff_monomial, hin]

private lemma poly1L1_mul_le (P Q : Polynomial ℤ) : poly1L1 (P * Q) ≤ poly1L1 P * poly1L1 Q := by
  have hPQ : P * Q =
      ∑ i ∈ P.support, ∑ j ∈ Q.support, Polynomial.monomial (i + j) (P.coeff i * Q.coeff j) := by
    conv_lhs => rw [poly_eq_sum_support P, poly_eq_sum_support Q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Polynomial.monomial_mul_monomial]
  rw [hPQ]
  calc poly1L1 (∑ i ∈ P.support, ∑ j ∈ Q.support, Polynomial.monomial (i + j) (P.coeff i * Q.coeff j))
      ≤ ∑ i ∈ P.support, poly1L1 (∑ j ∈ Q.support, Polynomial.monomial (i + j) (P.coeff i * Q.coeff j)) :=
        poly1L1_sum_le _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, poly1L1 (Polynomial.monomial (i + j) (P.coeff i * Q.coeff j)) :=
        Finset.sum_le_sum fun i _ => poly1L1_sum_le _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, |P.coeff i| * |Q.coeff j| :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [← abs_mul]; exact poly1L1_monomial _ _
    _ = poly1L1 P * poly1L1 Q := by
        unfold poly1L1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

def evalListAbsSum : List ℤ → ℤ
  | [] => 0
  | c :: cs => |c| + evalListAbsSum cs

lemma poly1L1_listToPolyInt_le : ∀ (as : List ℤ), poly1L1 (listToPolyInt as) ≤ evalListAbsSum as
  | [] => by simp [listToPolyInt, evalListAbsSum, poly1L1_zero]
  | c :: cs => by
    rw [listToPolyInt, evalListAbsSum]
    have hX : Polynomial.X * listToPolyInt cs =
        Polynomial.monomial 1 (1 : ℤ) * listToPolyInt cs := by
      rw [Polynomial.X, mul_comm, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, pow_one, one_mul, mul_comm]
    calc poly1L1 (Polynomial.C c + Polynomial.X * listToPolyInt cs)
        ≤ poly1L1 (Polynomial.C c) + poly1L1 (Polynomial.X * listToPolyInt cs) := poly1L1_add_le _ _
      _ ≤ |c| + 1 * poly1L1 (listToPolyInt cs) := by
          refine add_le_add ?_ ?_
          · rw [← Polynomial.monomial_zero_left]; exact poly1L1_monomial 0 c
          · rw [hX]
            exact le_trans (poly1L1_mul_le _ _)
              (mul_le_mul_of_nonneg_right (by simpa using poly1L1_monomial 1 1) (poly1L1_nonneg _))
      _ ≤ |c| + evalListAbsSum cs := by
          have hih := poly1L1_listToPolyInt_le cs
          linarith

noncomputable def poly2L1 (F : Polynomial (Polynomial ℤ)) : ℤ :=
  ∑ j ∈ F.support, poly1L1 (F.coeff j)

private lemma poly2L1_nonneg (F : Polynomial (Polynomial ℤ)) : 0 ≤ poly2L1 F :=
  Finset.sum_nonneg fun _ _ => poly1L1_nonneg _

private lemma coeff_abs_le_poly2L1 (F : Polynomial (Polynomial ℤ)) (j i : ℕ) :
    |(F.coeff j).coeff i| ≤ poly2L1 F := by
  refine le_trans (coeff_abs_le_poly1L1 (F.coeff j) i) ?_
  by_cases hj : j ∈ F.support
  · exact Finset.single_le_sum (fun x _ => poly1L1_nonneg (F.coeff x)) hj
  · rw [Polynomial.notMem_support_iff.mp hj, poly1L1_zero]; exact poly2L1_nonneg F

private lemma poly2L1_zero : poly2L1 0 = 0 := by simp [poly2L1]

private lemma poly2L1_neg (F : Polynomial (Polynomial ℤ)) : poly2L1 (-F) = poly2L1 F := by
  unfold poly2L1
  rw [Polynomial.support_neg]
  refine Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_neg, poly1L1_neg]

private lemma poly2L1_add_le (F G : Polynomial (Polynomial ℤ)) :
    poly2L1 (F + G) ≤ poly2L1 F + poly2L1 G := by
  classical
  calc ∑ j ∈ (F + G).support, poly1L1 ((F + G).coeff j)
      ≤ ∑ j ∈ F.support ∪ G.support, poly1L1 ((F + G).coeff j) :=
        Finset.sum_le_sum_of_subset_of_nonneg Polynomial.support_add
          (fun x _ _ => poly1L1_nonneg ((F + G).coeff x))
    _ ≤ ∑ j ∈ F.support ∪ G.support, (poly1L1 (F.coeff j) + poly1L1 (G.coeff j)) :=
        Finset.sum_le_sum fun j _ => by rw [Polynomial.coeff_add]; exact poly1L1_add_le _ _
    _ = (∑ j ∈ F.support ∪ G.support, poly1L1 (F.coeff j)) +
        (∑ j ∈ F.support ∪ G.support, poly1L1 (G.coeff j)) := Finset.sum_add_distrib
    _ = poly2L1 F + poly2L1 G := by
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun j _ hnot => ?_).symm
          rw [Polynomial.notMem_support_iff.mp hnot, poly1L1_zero]
        · refine (Finset.sum_subset Finset.subset_union_right fun j _ hnot => ?_).symm
          rw [Polynomial.notMem_support_iff.mp hnot, poly1L1_zero]

private lemma poly2L1_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℤ)) :
    poly2L1 (∑ x ∈ s, f x) ≤ ∑ x ∈ s, poly2L1 (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poly2L1_zero]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have h1 := poly2L1_add_le (f a) (∑ x ∈ s, f x)
    linarith [h1, ih]

private lemma poly2L1_monomial (n : ℕ) (P : Polynomial ℤ) :
    poly2L1 (Polynomial.monomial n P) ≤ poly1L1 P := by
  unfold poly2L1
  by_cases hP : P = 0
  · subst hP; simp [poly1L1_zero]
  · rw [Polynomial.support_monomial n hP, Finset.sum_singleton, Polynomial.coeff_monomial_same]

private lemma poly2L1_mul_le (F G : Polynomial (Polynomial ℤ)) :
    poly2L1 (F * G) ≤ poly2L1 F * poly2L1 G := by
  have hFG : F * G =
      ∑ j₁ ∈ F.support, ∑ j₂ ∈ G.support,
        Polynomial.monomial (j₁ + j₂) (F.coeff j₁ * G.coeff j₂) := by
    conv_lhs => rw [poly_eq_sum_support F, poly_eq_sum_support G]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => by simp [Polynomial.monomial_mul_monomial]
  rw [hFG]
  calc poly2L1 (∑ j₁ ∈ F.support, ∑ j₂ ∈ G.support,
          Polynomial.monomial (j₁ + j₂) (F.coeff j₁ * G.coeff j₂))
      ≤ ∑ j₁ ∈ F.support, poly2L1 (∑ j₂ ∈ G.support,
          Polynomial.monomial (j₁ + j₂) (F.coeff j₁ * G.coeff j₂)) := poly2L1_sum_le _ _
    _ ≤ ∑ j₁ ∈ F.support, ∑ j₂ ∈ G.support,
          poly2L1 (Polynomial.monomial (j₁ + j₂) (F.coeff j₁ * G.coeff j₂)) :=
        Finset.sum_le_sum fun j₁ _ => poly2L1_sum_le _ _
    _ ≤ ∑ j₁ ∈ F.support, ∑ j₂ ∈ G.support, poly1L1 (F.coeff j₁) * poly1L1 (G.coeff j₂) :=
        Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ =>
          le_trans (poly2L1_monomial _ _) (poly1L1_mul_le _ _)
    _ = poly2L1 F * poly2L1 G := by
        unfold poly2L1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm

def evalList2AbsSum : List (List ℤ) → ℤ
  | [] => 0
  | r :: rs => evalListAbsSum r + evalList2AbsSum rs

lemma poly2L1_listToPolyInt2_le :
    ∀ (rows : List (List ℤ)), poly2L1 (listToPolyInt2 rows) ≤ evalList2AbsSum rows
  | [] => by simp [listToPolyInt2, evalList2AbsSum, poly2L1_zero]
  | r :: rs => by
    rw [listToPolyInt2, evalList2AbsSum]
    have hX : Polynomial.X * listToPolyInt2 rs =
        Polynomial.monomial 1 (1 : Polynomial ℤ) * listToPolyInt2 rs := by
      rw [Polynomial.X, mul_comm, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, pow_one, one_mul, mul_comm]
    have h1 : poly1L1 (1 : Polynomial ℤ) ≤ 1 := by
      have : (1 : Polynomial ℤ) = Polynomial.monomial 0 (1 : ℤ) := by simp
      rw [this]; simpa using poly1L1_monomial 0 1
    calc poly2L1 (Polynomial.C (listToPolyInt r) + Polynomial.X * listToPolyInt2 rs)
        ≤ poly2L1 (Polynomial.C (listToPolyInt r)) + poly2L1 (Polynomial.X * listToPolyInt2 rs) :=
          poly2L1_add_le _ _
      _ ≤ evalListAbsSum r + 1 * poly2L1 (listToPolyInt2 rs) := by
          refine add_le_add ?_ ?_
          · rw [← Polynomial.monomial_zero_left]
            exact le_trans (poly2L1_monomial 0 _) (poly1L1_listToPolyInt_le r)
          · rw [hX]
            exact le_trans (poly2L1_mul_le _ _)
              (mul_le_mul_of_nonneg_right
                (le_trans (poly2L1_monomial 1 1) h1) (poly2L1_nonneg _))
      _ ≤ evalListAbsSum r + evalList2AbsSum rs := by
          have hih := poly2L1_listToPolyInt2_le rs
          linarith

/-- Unified `(deg_u < d, L₁ ≤ M, M = 0 → P = 0)` majorant pair `(d, M) : ℕ × ℤ`. -/
structure MajPair where
  d : ℕ
  m : ℤ
  deriving DecidableEq

def majZero : MajPair := ⟨0, 0⟩

def majAdd (a b : MajPair) : MajPair :=
  if a.m == 0 then b
  else if b.m == 0 then a
  else ⟨max a.d b.d, a.m + b.m⟩

def majMul (a b : MajPair) : MajPair :=
  if a.m == 0 || b.m == 0 then ⟨0, 0⟩
  else ⟨a.d + b.d - 1, a.m * b.m⟩

def majScaleNat (c : ℕ) (a : MajPair) : MajPair :=
  if c == 0 || a.m == 0 then ⟨0, 0⟩
  else ⟨a.d, (c : ℤ) * a.m⟩

structure BQMaj where
  p0 : MajPair
  p1 : MajPair
  p2 : MajPair
  p3 : MajPair
  deriving DecidableEq

def bqMajZero : BQMaj := ⟨majZero, majZero, majZero, majZero⟩
def bqMajInl (p : MajPair) : BQMaj := ⟨p, majZero, majZero, majZero⟩

def bqMajAdd (x y : BQMaj) : BQMaj :=
  ⟨majAdd x.p0 y.p0, majAdd x.p1 y.p1, majAdd x.p2 y.p2, majAdd x.p3 y.p3⟩

def bqMajScaleNat (c : ℕ) (x : BQMaj) : BQMaj :=
  ⟨majScaleNat c x.p0, majScaleNat c x.p1, majScaleNat c x.p2, majScaleNat c x.p3⟩

def bqMajMul (mw1 mw2 : MajPair) (x y : BQMaj) : BQMaj :=
  let mw12 := majMul mw1 mw2
  ⟨majAdd (majAdd (majMul x.p0 y.p0) (majMul mw1 (majMul x.p1 y.p1)))
          (majAdd (majMul mw2 (majMul x.p2 y.p2)) (majMul mw12 (majMul x.p3 y.p3))),
   majAdd (majAdd (majMul x.p0 y.p1) (majMul x.p1 y.p0))
          (majMul mw2 (majAdd (majMul x.p2 y.p3) (majMul x.p3 y.p2))),
   majAdd (majAdd (majMul x.p0 y.p2) (majMul x.p2 y.p0))
          (majMul mw1 (majAdd (majMul x.p1 y.p3) (majMul x.p3 y.p1))),
   majAdd (majAdd (majMul x.p0 y.p3) (majMul x.p3 y.p0))
          (majAdd (majMul x.p1 y.p2) (majMul x.p2 y.p1))⟩

/-- Typeclass capturing rings equipped with a `(deg_u < d, L₁ ≤ m)` majorant predicate. -/
class HasPolyMajorant (R : Type*) [CommRing R] where
  Valid : MajPair → R → Prop
  valid_zero : Valid majZero 0
  valid_one : Valid ⟨1, 1⟩ 1
  valid_natCast : ∀ n : ℕ, Valid (if n == 0 then majZero else ⟨1, (n : ℤ)⟩) (n : R)
  valid_neg : ∀ {p : MajPair} {x : R}, Valid p x → Valid p (-x)
  valid_add : ∀ {p q : MajPair} {x y : R}, Valid p x → Valid q y → Valid (majAdd p q) (x + y)
  valid_sub : ∀ {p q : MajPair} {x y : R}, Valid p x → Valid q y → Valid (majAdd p q) (x - y)
  valid_mul : ∀ {p q : MajPair} {x y : R}, Valid p x → Valid q y → Valid (majMul p q) (x * y)

private lemma valid_scaleNat {R : Type*} [CommRing R] [HasPolyMajorant R]
    (c : ℕ) {p : MajPair} {x : R} (hx : HasPolyMajorant.Valid p x) :
    HasPolyMajorant.Valid (majScaleNat c p) ((c : R) * x) := by
  have hc := HasPolyMajorant.valid_natCast (R := R) c
  have hm := HasPolyMajorant.valid_mul hc hx
  dsimp only [majScaleNat, majMul] at hm ⊢
  by_cases h0 : c == 0
  · have hc0 : c = 0 := beq_iff_eq.mp h0
    subst hc0
    simp only [beq_self_eq_true, ↓reduceIte, Bool.true_or, Nat.cast_zero, zero_mul]
    exact HasPolyMajorant.valid_zero (R := R)
  · have hc0_ne : c ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hm ⊢
    by_cases hpm : p.m == 0
    · have hp0 : p.m = 0 := beq_iff_eq.mp hpm
      simp [hp0] at hm ⊢
      exact hm
    · have hpne : p.m ≠ 0 := fun h => hpm (beq_iff_eq.mpr h)
      have hcne : (c : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hc0_ne
      simp [hc0_ne, hcne, hpne, Nat.add_sub_cancel_left] at hm ⊢
      exact hm

def Poly1MajValid (p : MajPair) (P : Polynomial ℤ) : Prop :=
  0 ≤ p.m ∧ (p.m = 0 → P = 0) ∧ poly1L1 P ≤ p.m

private lemma poly1MajValid_neg {p : MajPair} {x : Polynomial ℤ} (hx : Poly1MajValid p x) :
    Poly1MajValid p (-x) :=
  ⟨hx.1, fun h0 => by rw [hx.2.1 h0, neg_zero], by rw [poly1L1_neg]; exact hx.2.2⟩

private lemma poly1MajValid_add {p q : MajPair} {x y : Polynomial ℤ}
    (hx : Poly1MajValid p x) (hy : Poly1MajValid q y) :
    Poly1MajValid (majAdd p q) (x + y) := by
  unfold majAdd
  by_cases hp : p.m == 0
  · simp only [hp, ↓reduceIte]; rw [hx.2.1 (beq_iff_eq.mp hp), zero_add]; exact hy
  · by_cases hq : q.m == 0
    · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte]
      rw [hy.2.1 (beq_iff_eq.mp hq), add_zero]; exact hx
    · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte]
      have hp_pos : 0 < p.m := lt_of_le_of_ne hx.1 (Ne.symm (fun h => hp (beq_iff_eq.mpr h)))
      have hq_pos : 0 < q.m := lt_of_le_of_ne hy.1 (Ne.symm (fun h => hq (beq_iff_eq.mpr h)))
      have hsum_pos : 0 < p.m + q.m := add_pos hp_pos hq_pos
      exact ⟨hsum_pos.le, fun h0 => absurd h0 hsum_pos.ne',
        le_trans (poly1L1_add_le x y) (add_le_add hx.2.2 hy.2.2)⟩

instance : HasPolyMajorant (Polynomial ℤ) where
  Valid := Poly1MajValid
  valid_zero := by dsimp [Poly1MajValid, majZero]; exact ⟨le_rfl, fun _ => rfl, by simp [poly1L1_zero]⟩
  valid_one := ⟨by norm_num, fun h => by norm_num at h, by
    have : (1 : Polynomial ℤ) = Polynomial.monomial 0 (1 : ℤ) := by simp
    rw [this]; simpa using poly1L1_monomial 0 1⟩
  valid_natCast n := by
    by_cases hn : n = 0
    · subst hn; simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero]
      dsimp [Poly1MajValid, majZero]
      exact ⟨le_rfl, fun _ => rfl, by simp [poly1L1_zero]⟩
    · have hbeq : (n == 0) = false := beq_false_of_ne hn
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hpos : (0 : ℤ) < (n : ℤ) := by positivity
      refine ⟨hpos.le, fun h => absurd h hpos.ne', ?_⟩
      have : (n : Polynomial ℤ) = Polynomial.monomial 0 (n : ℤ) := by simp
      rw [this]
      simpa [abs_of_pos hpos] using poly1L1_monomial 0 (n : ℤ)
  valid_neg := poly1MajValid_neg
  valid_add := poly1MajValid_add
  valid_sub hx hy := by rw [sub_eq_add_neg]; exact poly1MajValid_add hx (poly1MajValid_neg hy)
  valid_mul {p q x y} hx hy := by
    unfold majMul
    by_cases hp : p.m == 0
    · simp only [hp, Bool.true_or, ↓reduceIte]
      rw [hx.2.1 (beq_iff_eq.mp hp), zero_mul]
      exact ⟨le_rfl, fun _ => rfl, by simp [poly1L1_zero]⟩
    · by_cases hq : q.m == 0
      · simp only [hp, hq, Bool.or_true, ↓reduceIte]
        rw [hy.2.1 (beq_iff_eq.mp hq), mul_zero]
        exact ⟨le_rfl, fun _ => rfl, by simp [poly1L1_zero]⟩
      · simp only [hp, hq, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        have hp_pos : 0 < p.m := lt_of_le_of_ne hx.1 (Ne.symm (fun h => hp (beq_iff_eq.mpr h)))
        have hq_pos : 0 < q.m := lt_of_le_of_ne hy.1 (Ne.symm (fun h => hq (beq_iff_eq.mpr h)))
        have hmul_pos : 0 < p.m * q.m := mul_pos hp_pos hq_pos
        exact ⟨hmul_pos.le, fun h0 => absurd h0 hmul_pos.ne',
          le_trans (poly1L1_mul_le x y) (mul_le_mul hx.2.2 hy.2.2 (poly1L1_nonneg y) hx.1)⟩

lemma poly1MajValid_to_polyCoeffBound {p : MajPair} {P : Polynomial ℤ}
    (h : Poly1MajValid p P) : PolyCoeffBound p.m P :=
  fun i => le_trans (coeff_abs_le_poly1L1 P i) h.2.2

def listPoly1Maj (as : List ℤ) : MajPair :=
  if as.isEmpty then majZero else ⟨as.length, max 1 (evalListAbsSum as)⟩

lemma poly1MajValid_listToPolyInt (as : List ℤ) :
    Poly1MajValid (listPoly1Maj as) (listToPolyInt as) := by
  unfold listPoly1Maj
  cases as with
  | nil => simp [listToPolyInt, Poly1MajValid, majZero, poly1L1_zero]
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hm_pos : (0 : ℤ) < max 1 (evalListAbsSum (c :: cs)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact ⟨hm_pos.le, fun h0 => absurd h0 hm_pos.ne',
      le_trans (poly1L1_listToPolyInt_le _) (le_max_right _ _)⟩

lemma poly1MajValid_X : Poly1MajValid ⟨2, 1⟩ (Polynomial.X : Polynomial ℤ) := by
  refine ⟨by norm_num, fun h => by norm_num at h, ?_⟩
  rw [Polynomial.X]
  simpa using poly1L1_monomial 1 (1 : ℤ)

def Poly2MajValid (p : MajPair) (F : Polynomial (Polynomial ℤ)) : Prop :=
  0 ≤ p.m ∧ (p.m = 0 → F = 0) ∧ (p.m ≠ 0 → 0 < p.d) ∧
  (∀ j : ℕ, PolyDegLt p.d (F.coeff j)) ∧ poly2L1 F ≤ p.m

private lemma poly2MajValid_neg {p : MajPair} {x : Polynomial (Polynomial ℤ)}
    (hx : Poly2MajValid p x) : Poly2MajValid p (-x) :=
  ⟨hx.1, fun h0 => by rw [hx.2.1 h0, neg_zero], hx.2.2.1,
    fun j => by rw [Polynomial.coeff_neg]; exact polyDegLt_neg (hx.2.2.2.1 j),
    by rw [poly2L1_neg]; exact hx.2.2.2.2⟩

private lemma poly2MajValid_add {p q : MajPair} {x y : Polynomial (Polynomial ℤ)}
    (hx : Poly2MajValid p x) (hy : Poly2MajValid q y) :
    Poly2MajValid (majAdd p q) (x + y) := by
  unfold majAdd
  by_cases hp : p.m == 0
  · simp only [hp, ↓reduceIte]
    rw [hx.2.1 (beq_iff_eq.mp hp), zero_add]; exact hy
  · by_cases hq : q.m == 0
    · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte]
      rw [hy.2.1 (beq_iff_eq.mp hq), add_zero]; exact hx
    · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte]
      have hp_pos : 0 < p.m := lt_of_le_of_ne hx.1 (Ne.symm (fun h => hp (beq_iff_eq.mpr h)))
      have hq_pos : 0 < q.m := lt_of_le_of_ne hy.1 (Ne.symm (fun h => hq (beq_iff_eq.mpr h)))
      have hsum_pos : 0 < p.m + q.m := add_pos hp_pos hq_pos
      refine ⟨hsum_pos.le, fun h0 => absurd h0 hsum_pos.ne',
        fun _ => lt_of_lt_of_le (hx.2.2.1 hp_pos.ne') (le_max_left _ _),
        fun j => by
          rw [Polynomial.coeff_add]
          exact polyDegLt_add
            (polyDegLt_of_le (hx.2.2.2.1 j) (le_max_left _ _))
            (polyDegLt_of_le (hy.2.2.2.1 j) (le_max_right _ _)),
        le_trans (poly2L1_add_le x y) (add_le_add hx.2.2.2.2 hy.2.2.2.2)⟩

instance : HasPolyMajorant (Polynomial (Polynomial ℤ)) where
  Valid := Poly2MajValid
  valid_zero := by
    dsimp [Poly2MajValid, majZero]
    exact ⟨le_rfl, fun _ => rfl, fun h => absurd rfl h,
      fun _ => polyDegLt_zero 0, by simp [poly2L1_zero]⟩
  valid_one := ⟨by norm_num, fun h => by norm_num at h, fun _ => Nat.zero_lt_one,
    fun j => by
      rw [← Polynomial.C_1, Polynomial.coeff_C]
      split_ifs
      · exact polyDegLt_C 1 le_rfl
      · exact polyDegLt_zero 1,
    by
      have : (1 : Polynomial (Polynomial ℤ)) = Polynomial.monomial 0 (Polynomial.monomial 0 1) := by
        simp
      rw [this]
      exact le_trans (poly2L1_monomial 0 _) (by simpa using poly1L1_monomial 0 1)⟩
  valid_natCast n := by
    by_cases hn : n = 0
    · subst hn; simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero]
      dsimp [Poly2MajValid, majZero]
      exact ⟨le_rfl, fun _ => rfl, fun h => absurd rfl h,
        fun _ => polyDegLt_zero 0, by simp [poly2L1_zero]⟩
    · have hbeq : (n == 0) = false := beq_false_of_ne hn
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hpos : (0 : ℤ) < (n : ℤ) := by positivity
      refine ⟨hpos.le, fun h => absurd h hpos.ne', fun _ => Nat.zero_lt_one, ?_, ?_⟩
      · intro j
        have hcast : (n : Polynomial (Polynomial ℤ)) = Polynomial.C (Polynomial.C (n : ℤ)) := by
          simp
        rw [hcast, Polynomial.coeff_C]
        split_ifs
        · exact polyDegLt_C (n : ℤ) le_rfl
        · exact polyDegLt_zero 1
      · have hcast : (n : Polynomial (Polynomial ℤ)) =
            Polynomial.monomial 0 (Polynomial.monomial 0 (n : ℤ)) := by simp
        rw [hcast]
        refine le_trans (poly2L1_monomial 0 _) ?_
        simpa [abs_of_pos hpos] using poly1L1_monomial 0 (n : ℤ)
  valid_neg := poly2MajValid_neg
  valid_add := poly2MajValid_add
  valid_sub hx hy := by
    rw [sub_eq_add_neg]; exact poly2MajValid_add hx (poly2MajValid_neg hy)
  valid_mul {p q x y} hx hy := by
    unfold majMul
    by_cases hp : p.m == 0
    · simp only [hp, Bool.true_or, ↓reduceIte]
      rw [hx.2.1 (beq_iff_eq.mp hp), zero_mul]
      exact ⟨le_rfl, fun _ => rfl, fun h => absurd rfl h, fun _ => polyDegLt_zero 0, by simp [poly2L1_zero]⟩
    · by_cases hq : q.m == 0
      · simp only [hp, hq, Bool.or_true, ↓reduceIte]
        rw [hy.2.1 (beq_iff_eq.mp hq), mul_zero]
        exact ⟨le_rfl, fun _ => rfl, fun h => absurd rfl h, fun _ => polyDegLt_zero 0, by simp [poly2L1_zero]⟩
      · simp only [hp, hq, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        have hp_pos : 0 < p.m := lt_of_le_of_ne hx.1 (Ne.symm (fun h => hp (beq_iff_eq.mpr h)))
        have hq_pos : 0 < q.m := lt_of_le_of_ne hy.1 (Ne.symm (fun h => hq (beq_iff_eq.mpr h)))
        have hmul_pos : 0 < p.m * q.m := mul_pos hp_pos hq_pos
        have hdp : 0 < p.d := hx.2.2.1 hp_pos.ne'
        have hdq : 0 < q.d := hy.2.2.1 hq_pos.ne'
        have hd_pos : 0 < p.d + q.d - 1 :=
          Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt hdp) (Nat.lt_add_of_pos_right hdq))
        refine ⟨hmul_pos.le, fun h0 => absurd h0 hmul_pos.ne',
          fun _ => hd_pos,
          fun j => by
            intro i hi
            rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun ab hab => ?_
            have hmul_deg : PolyDegLt (p.d + q.d - 1) (x.coeff ab.1 * y.coeff ab.2) := by
              intro n hn
              rw [Polynomial.coeff_mul]
              refine Finset.sum_eq_zero fun uv huv => ?_
              rw [Finset.mem_antidiagonal] at huv
              by_cases hu : p.d ≤ uv.1
              · rw [hx.2.2.2.1 ab.1 uv.1 hu, zero_mul]
              · have hv : q.d ≤ uv.2 := by
                  have hsum : uv.1 + uv.2 = n := huv
                  omega
                rw [hy.2.2.2.1 ab.2 uv.2 hv, mul_zero]
            exact hmul_deg i hi,
          le_trans (poly2L1_mul_le x y) (mul_le_mul hx.2.2.2.2 hy.2.2.2.2 (poly2L1_nonneg y) hx.1)⟩

lemma poly2MajValid_to_poly2CoeffBound {p : MajPair} {F : Polynomial (Polynomial ℤ)}
    (h : Poly2MajValid p F) {D : ℕ} (hD : p.d ≤ D) :
    Poly2CoeffBound D p.m F :=
  fun j => ⟨polyDegLt_of_le (h.2.2.2.1 j) hD, fun i => le_trans (coeff_abs_le_poly2L1 F j i) h.2.2.2.2⟩

def listPoly2Maj (d : ℕ) (rows : List (List ℤ)) : MajPair :=
  if rows.isEmpty then majZero else ⟨d, max 1 (evalList2AbsSum rows)⟩

lemma poly2MajValid_listToPolyInt2 (rows : List (List ℤ)) (d : ℕ)
    (hd : 0 < d)
    (hdeg : (rows.all (fun r => decide (r.length ≤ d))) = true) :
    Poly2MajValid (listPoly2Maj d rows) (listToPolyInt2 rows) := by
  unfold listPoly2Maj
  have hdeg_rows : ∀ (rs : List (List ℤ)),
      (rs.all (fun r => decide (r.length ≤ d))) = true →
      ∀ j, PolyDegLt d ((listToPolyInt2 rs).coeff j) := by
    intro rs hrs
    induction rs with
    | nil => intro j; simp [listToPolyInt2, polyDegLt_zero]
    | cons r tl ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hrs
      intro j
      cases j with
      | zero => simpa [listToPolyInt2] using polyDegLt_listToPolyInt r hrs.1
      | succ j =>
        rw [listToPolyInt2, Polynomial.coeff_add, Polynomial.coeff_C_succ,
            Polynomial.coeff_X_mul, zero_add]
        exact ih hrs.2 j
  cases rows with
  | nil =>
    dsimp [Poly2MajValid, majZero]
    exact ⟨le_rfl, fun _ => rfl, fun h => absurd rfl h,
      fun _ => polyDegLt_zero 0, by simp [listToPolyInt2, poly2L1_zero]⟩
  | cons r rs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hm_pos : (0 : ℤ) < max 1 (evalList2AbsSum (r :: rs)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact ⟨hm_pos.le, fun h0 => absurd h0 hm_pos.ne', fun _ => hd,
      hdeg_rows (r :: rs) hdeg,
      le_trans (poly2L1_listToPolyInt2_le (r :: rs)) (le_max_right _ _)⟩

lemma poly2MajValid_C_X :
    Poly2MajValid ⟨2, 1⟩ (Polynomial.C (Polynomial.X : Polynomial ℤ)) := by
  have heq : Polynomial.C (Polynomial.X : Polynomial ℤ) = listToPolyInt2 [[0, 1]] := by
    simp [listToPolyInt2, listToPolyInt]
  rw [heq]
  simpa [listPoly2Maj, evalList2AbsSum, evalListAbsSum] using
    poly2MajValid_listToPolyInt2 [[0, 1]] 2 (by omega) (by decide)

/-- Componentwise validity of a `BQMaj` majorant on `BiQuad R w₁ w₂`. -/
def BQMajValid {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    (m : BQMaj) (x : BiQuad R w₁ w₂) : Prop :=
  HasPolyMajorant.Valid m.p0 x.c0 ∧
  HasPolyMajorant.Valid m.p1 x.c1 ∧
  HasPolyMajorant.Valid m.p2 x.c2 ∧
  HasPolyMajorant.Valid m.p3 x.c3

private lemma bqMajValid_zero {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R} :
    BQMajValid bqMajZero (0 : BiQuad R w₁ w₂) :=
  ⟨HasPolyMajorant.valid_zero, HasPolyMajorant.valid_zero,
   HasPolyMajorant.valid_zero, HasPolyMajorant.valid_zero⟩

private lemma bqMajValid_inl {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    {p : MajPair} {r : R} (hr : HasPolyMajorant.Valid p r) :
    BQMajValid (bqMajInl p) (BiQuad.inlHom w₁ w₂ r) :=
  ⟨hr, HasPolyMajorant.valid_zero, HasPolyMajorant.valid_zero, HasPolyMajorant.valid_zero⟩

private lemma bqMajValid_neg {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    {m : BQMaj} {x : BiQuad R w₁ w₂} (hx : BQMajValid m x) :
    BQMajValid m (-x) :=
  ⟨HasPolyMajorant.valid_neg hx.1, HasPolyMajorant.valid_neg hx.2.1,
   HasPolyMajorant.valid_neg hx.2.2.1, HasPolyMajorant.valid_neg hx.2.2.2⟩

private lemma bqMajValid_add {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    {mx my : BQMaj} {x y : BiQuad R w₁ w₂}
    (hx : BQMajValid mx x) (hy : BQMajValid my y) :
    BQMajValid (bqMajAdd mx my) (x + y) :=
  ⟨HasPolyMajorant.valid_add hx.1 hy.1, HasPolyMajorant.valid_add hx.2.1 hy.2.1,
   HasPolyMajorant.valid_add hx.2.2.1 hy.2.2.1, HasPolyMajorant.valid_add hx.2.2.2 hy.2.2.2⟩

private lemma bqMajValid_sub {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    {mx my : BQMaj} {x y : BiQuad R w₁ w₂}
    (hx : BQMajValid mx x) (hy : BQMajValid my y) :
    BQMajValid (bqMajAdd mx my) (x - y) :=
  ⟨HasPolyMajorant.valid_sub hx.1 hy.1, HasPolyMajorant.valid_sub hx.2.1 hy.2.1,
   HasPolyMajorant.valid_sub hx.2.2.1 hy.2.2.1, HasPolyMajorant.valid_sub hx.2.2.2 hy.2.2.2⟩

private lemma bqMajValid_scaleNat {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    (c : ℕ) {m : BQMaj} {x : BiQuad R w₁ w₂} (hx : BQMajValid m x) :
    BQMajValid (bqMajScaleNat c m) ((c : BiQuad R w₁ w₂) * x) := by
  have heq : (c : BiQuad R w₁ w₂) * x =
      ⟨(c : R) * x.c0, (c : R) * x.c1, (c : R) * x.c2, (c : R) * x.c3⟩ := by
    ext <;> simp
  rw [heq]
  exact ⟨valid_scaleNat c hx.1, valid_scaleNat c hx.2.1,
         valid_scaleNat c hx.2.2.1, valid_scaleNat c hx.2.2.2⟩

private lemma bqMajValid_mul {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    {mw1 mw2 : MajPair} (hw1 : HasPolyMajorant.Valid mw1 w₁) (hw2 : HasPolyMajorant.Valid mw2 w₂)
    {mx my : BQMaj} {x y : BiQuad R w₁ w₂}
    (hx : BQMajValid mx x) (hy : BQMajValid my y) :
    BQMajValid (bqMajMul mw1 mw2 mx my) (x * y) := by
  have hw12 := HasPolyMajorant.valid_mul hw1 hw2
  have hc0 : (x * y).c0 =
      (x.c0 * y.c0 + w₁ * (x.c1 * y.c1)) + (w₂ * (x.c2 * y.c2) + (w₁ * w₂) * (x.c3 * y.c3)) := by
    rw [BiQuad.mul_c0]; ring
  have hc1 : (x * y).c1 =
      (x.c0 * y.c1 + x.c1 * y.c0) + w₂ * (x.c2 * y.c3 + x.c3 * y.c2) := by
    rw [BiQuad.mul_c1]
  have hc2 : (x * y).c2 =
      (x.c0 * y.c2 + x.c2 * y.c0) + w₁ * (x.c1 * y.c3 + x.c3 * y.c1) := by
    rw [BiQuad.mul_c2]
  have hc3 : (x * y).c3 =
      (x.c0 * y.c3 + x.c3 * y.c0) + (x.c1 * y.c2 + x.c2 * y.c1) := by
    rw [BiQuad.mul_c3]; ring
  unfold BQMajValid
  rw [hc0, hc1, hc2, hc3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact HasPolyMajorant.valid_add
      (HasPolyMajorant.valid_add
        (HasPolyMajorant.valid_mul hx.1 hy.1)
        (HasPolyMajorant.valid_mul hw1 (HasPolyMajorant.valid_mul hx.2.1 hy.2.1)))
      (HasPolyMajorant.valid_add
        (HasPolyMajorant.valid_mul hw2 (HasPolyMajorant.valid_mul hx.2.2.1 hy.2.2.1))
        (HasPolyMajorant.valid_mul hw12 (HasPolyMajorant.valid_mul hx.2.2.2 hy.2.2.2)))
  · exact HasPolyMajorant.valid_add
      (HasPolyMajorant.valid_add
        (HasPolyMajorant.valid_mul hx.1 hy.2.1)
        (HasPolyMajorant.valid_mul hx.2.1 hy.1))
      (HasPolyMajorant.valid_mul hw2
        (HasPolyMajorant.valid_add
          (HasPolyMajorant.valid_mul hx.2.2.1 hy.2.2.2)
          (HasPolyMajorant.valid_mul hx.2.2.2 hy.2.2.1)))
  · exact HasPolyMajorant.valid_add
      (HasPolyMajorant.valid_add
        (HasPolyMajorant.valid_mul hx.1 hy.2.2.1)
        (HasPolyMajorant.valid_mul hx.2.2.1 hy.1))
      (HasPolyMajorant.valid_mul hw1
        (HasPolyMajorant.valid_add
          (HasPolyMajorant.valid_mul hx.2.1 hy.2.2.2)
          (HasPolyMajorant.valid_mul hx.2.2.2 hy.2.1)))
  · exact HasPolyMajorant.valid_add
      (HasPolyMajorant.valid_add
        (HasPolyMajorant.valid_mul hx.1 hy.2.2.2)
        (HasPolyMajorant.valid_mul hx.2.2.2 hy.1))
      (HasPolyMajorant.valid_add
        (HasPolyMajorant.valid_mul hx.2.1 hy.2.2.1)
        (HasPolyMajorant.valid_mul hx.2.2.1 hy.2.1))

/-! ### Computable Majorant Mirror of `rectPotScaled` on `BiQuad R w₁ w₂` -/

def bqMajGetAt : List BQMaj → ℕ → BQMaj
  | [], _ => bqMajZero
  | x :: _, 0 => x
  | _ :: xs, i + 1 => bqMajGetAt xs i

lemma bqMajGetAt_eq_getD (xs : List BQMaj) (i : ℕ) :
    bqMajGetAt xs i = xs.getD i bqMajZero := by
  induction xs generalizing i with
  | nil => simp [bqMajGetAt, List.getD]
  | cons x xs ih =>
    cases i with
    | zero => simp [bqMajGetAt, List.getD]
    | succ j => simpa [bqMajGetAt, List.getD] using ih j

def bqMajBinomConvAux (mw1 mw2 : MajPair) (A B : List BQMaj) (k : ℕ) : ℕ → BQMaj
  | 0 => bqMajMul mw1 mw2 (bqMajGetAt A 0) (bqMajGetAt B k)
  | i + 1 =>
      bqMajAdd
        (bqMajScaleNat (Nat.choose k (i + 1))
          (bqMajMul mw1 mw2 (bqMajGetAt A (i + 1)) (bqMajGetAt B (k - (i + 1)))))
        (bqMajBinomConvAux mw1 mw2 A B k i)

def bqMajBinomConv (mw1 mw2 : MajPair) (A B : List BQMaj) (k : ℕ) : BQMaj :=
  bqMajBinomConvAux mw1 mw2 A B k k

structure RectMajState where
  g : List (List BQMaj)
  om : List BQMaj
  r2 : List (List BQMaj)
  r3 : List (List BQMaj)

def rectMajInit (mw1 mw2 mu : MajPair) (mb mc mp mq : BQMaj) : RectMajState :=
  let m1 : BQMaj := bqMajInl ⟨1, 1⟩
  let m2 : BQMaj := bqMajInl ⟨1, 2⟩
  let m4 : BQMaj := bqMajInl ⟨1, 4⟩
  let uB : BQMaj := bqMajInl mu
  let x := bqMajAdd m1 (bqMajMul mw1 mw2 uB uB)
  let y := bqMajMul mw1 mw2 m2 uB
  let d := bqMajAdd m1 (bqMajMul mw1 mw2 uB uB)
  let M0 := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 (bqMajMul mw1 mw2 m2 x) y) d
  let v0 := bqMajMul mw1 mw2 m2 mq
  let v1 := bqMajAdd (bqMajMul mw1 mw2 (bqMajMul mw1 mw2 m4 uB) mb) (bqMajMul mw1 mw2 m2 mp)
  let v2 := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 m2 x) mc
  let v3 := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 m4 uB) mb
  let v4 := bqMajMul mw1 mw2 m2 (bqMajAdd (bqMajMul mw1 mw2 x mc) mq)
  let v5 := bqMajMul mw1 mw2 m2 mp
  let xy_y := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 (bqMajMul mw1 mw2 m2 x) y) y
  let xx_y := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 (bqMajMul mw1 mw2 m2 x) x) y
  let yd_d := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 (bqMajMul mw1 mw2 m2 y) d) d
  let xd_d := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 (bqMajMul mw1 mw2 m2 x) d) d
  let g0 : List (List BQMaj) := [
    [xy_y], [xy_y], [xx_y], [bqMajZero], [xx_y],
    [bqMajMul mw1 mw2 M0 v0], [bqMajMul mw1 mw2 M0 v1], [bqMajMul mw1 mw2 M0 v2],
    [bqMajMul mw1 mw2 M0 v3], [bqMajMul mw1 mw2 M0 v4], [bqMajMul mw1 mw2 M0 v5],
    [yd_d], [M0], [xd_d], [xd_d], [M0], [yd_d]
  ]
  let om0 := [bqMajBinomConv mw1 mw2 (rectGetRow g0 13) (rectGetRow g0 6) 0]
  let r2_0 := (List.range 6).map (fun e =>
    [bqMajBinomConv mw1 mw2 (rectGetRow g0 (11 + e)) (rectGetRow g0 (11 + e)) 0])
  let r3_0 := (List.range 6).map (fun e =>
    [bqMajBinomConv mw1 mw2 (rectGetRow r2_0 e) (rectGetRow g0 (11 + e)) 0])
  RectMajState.mk g0 om0 r2_0 r3_0

def rectMajStep (mw1 mw2 : MajPair) (mdsq mu : BQMaj) (st : RectMajState) (j : ℕ) : RectMajState :=
  let m1 : BQMaj := bqMajInl ⟨1, 1⟩
  let m2 : BQMaj := bqMajInl ⟨1, 2⟩
  let x := bqMajAdd m1 (bqMajMul mw1 mw2 mu mu)
  let y := bqMajMul mw1 mw2 m2 mu
  let d := bqMajAdd m1 (bqMajMul mw1 mw2 mu mu)
  let M0 := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 (bqMajMul mw1 mw2 m2 x) y) d
  let M0_2 := bqMajMul mw1 mw2 M0 M0
  let M0_4 := bqMajMul mw1 mw2 M0_2 M0_2
  let xy := bqMajMul mw1 mw2 x y
  let xy2 := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 mdsq xy) xy
  let pos1 (i : ℕ) := if i == 0 then rectGetRow st.g 0 else if i == 1 then rectGetRow st.g 1 else if i == 2 then rectGetRow st.g 3 else []
  let pos2 (i : ℕ) := if i == 1 then rectGetRow st.g 2 else if i == 2 then rectGetRow st.g 4 else []
  let vel1 (i : ℕ) := if i == 0 then rectGetRow st.g 5 else if i == 1 then rectGetRow st.g 7 else if i == 2 then rectGetRow st.g 9 else []
  let vel2 (i : ℕ) := if i == 0 then rectGetRow st.g 6 else if i == 1 then rectGetRow st.g 8 else if i == 2 then rectGetRow st.g 10 else []
  let subL (a b : List BQMaj) := (List.range (j + 1)).map (fun k => bqMajAdd (bqMajGetAt a k) (bqMajGetAt b k))
  let acc1 (i : ℕ) :=
    ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
      if k == i then s
      else bqMajAdd s (bqMajBinomConv mw1 mw2 (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (subL (pos1 k) (pos1 i)) j)) bqMajZero
  let acc2 (i : ℕ) :=
    ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
      if k == i then s
      else bqMajAdd s (bqMajBinomConv mw1 mw2 (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (subL (pos2 k) (pos2 i)) j)) bqMajZero
  let rd (i k : ℕ) :=
    let dp1 := subL (pos1 k) (pos1 i)
    let dv1 := subL (vel1 k) (vel1 i)
    let dp2 := subL (pos2 k) (pos2 i)
    let dv2 := subL (vel2 k) (vel2 i)
    let dotL := (List.range (j + 1)).map (fun r => bqMajAdd (bqMajBinomConv mw1 mw2 dp1 dv1 r) (bqMajBinomConv mw1 mw2 dp2 dv2 r))
    bqMajMul mw1 mw2 xy (bqMajBinomConv mw1 mw2 (rectGetRow st.r3 (rectFlowEdgeIdx i k)) dotL j)
  let a13 := acc1 3
  let a23 := acc2 3
  let M4xy := bqMajMul mw1 mw2 M0_4 xy
  let M2xy := bqMajMul mw1 mw2 M0_2 xy
  let nv : List BQMaj := [
    bqMajMul mw1 mw2 M4xy (bqMajGetAt (rectGetRow st.g 5) j),
    bqMajAdd (bqMajMul mw1 mw2 M4xy (bqMajGetAt (rectGetRow st.g 7) j)) (bqMajMul mw1 mw2 M2xy (bqMajBinomConv mw1 mw2 st.om (rectGetRow st.g 2) j)),
    bqMajAdd (bqMajMul mw1 mw2 M4xy (bqMajGetAt (rectGetRow st.g 8) j)) (bqMajMul mw1 mw2 M2xy (bqMajBinomConv mw1 mw2 st.om (rectGetRow st.g 1) j)),
    bqMajAdd (bqMajMul mw1 mw2 M4xy (bqMajGetAt (rectGetRow st.g 9) j)) (bqMajMul mw1 mw2 M2xy (bqMajBinomConv mw1 mw2 st.om (rectGetRow st.g 4) j)),
    bqMajAdd (bqMajMul mw1 mw2 M4xy (bqMajGetAt (rectGetRow st.g 10) j)) (bqMajMul mw1 mw2 M2xy (bqMajBinomConv mw1 mw2 st.om (rectGetRow st.g 3) j)),
    bqMajAdd (bqMajMul mw1 mw2 xy2 (bqMajAdd (acc1 0) a13)) (bqMajMul mw1 mw2 M2xy (bqMajBinomConv mw1 mw2 st.om (rectGetRow st.g 6) j)),
    bqMajAdd (bqMajMul mw1 mw2 xy2 (bqMajAdd (acc2 0) a23)) (bqMajMul mw1 mw2 M2xy (bqMajBinomConv mw1 mw2 st.om (rectGetRow st.g 5) j)),
    bqMajAdd (bqMajMul mw1 mw2 xy2 (bqMajAdd (acc1 1) a13)) (bqMajMul mw1 mw2 M2xy (bqMajBinomConv mw1 mw2 st.om (rectGetRow st.g 8) j)),
    bqMajAdd (bqMajMul mw1 mw2 xy2 (bqMajAdd (acc2 1) a23)) (bqMajMul mw1 mw2 M2xy (bqMajBinomConv mw1 mw2 st.om (rectGetRow st.g 7) j)),
    bqMajAdd (bqMajMul mw1 mw2 xy2 (bqMajAdd (acc1 2) a13)) (bqMajMul mw1 mw2 M2xy (bqMajBinomConv mw1 mw2 st.om (rectGetRow st.g 10) j)),
    bqMajAdd (bqMajMul mw1 mw2 xy2 (bqMajAdd (acc2 2) a23)) (bqMajMul mw1 mw2 M2xy (bqMajBinomConv mw1 mw2 st.om (rectGetRow st.g 9) j)),
    rd 0 1, rd 0 2, rd 0 3, rd 1 2, rd 1 3, rd 2 3
  ]
  let gNext := (List.range 17).map (fun m => rectGetRow st.g m ++ [bqMajGetAt nv m])
  let j1 := j + 1
  let omNext := st.om ++ [bqMajBinomConv mw1 mw2 (rectGetRow gNext 13) (rectGetRow gNext 6) j1]
  let r2Next := (List.range 6).map (fun e =>
    rectGetRow st.r2 e ++ [bqMajBinomConv mw1 mw2 (rectGetRow gNext (11 + e)) (rectGetRow gNext (11 + e)) j1])
  let r3Next := (List.range 6).map (fun e =>
    rectGetRow st.r3 e ++ [bqMajBinomConv mw1 mw2 (rectGetRow r2Next e) (rectGetRow gNext (11 + e)) j1])
  RectMajState.mk gNext omNext r2Next r3Next

def rectMajSteps (mw1 mw2 : MajPair) (mdsq mu : BQMaj) : ℕ → ℕ → RectMajState → RectMajState
  | 0, _, st => st
  | k + 1, j, st => rectMajSteps mw1 mw2 mdsq mu k (j + 1) (rectMajStep mw1 mw2 mdsq mu st j)

def rectPotMaj (mw1 mw2 : MajPair) (mdsq : BQMaj) (mu : MajPair)
    (mb mc mp mq : BQMaj) (K k : ℕ) : BQMaj :=
  let st := rectMajSteps mw1 mw2 mdsq (bqMajInl mu) K 0 (rectMajInit mw1 mw2 mu mb mc mp mq)
  bqMajAdd
    (bqMajAdd
      (bqMajAdd
        (bqMajAdd
          (bqMajAdd (bqMajGetAt (rectGetRow st.g 11) k) (bqMajGetAt (rectGetRow st.g 12) k))
          (bqMajGetAt (rectGetRow st.g 13) k))
        (bqMajGetAt (rectGetRow st.g 14) k))
      (bqMajGetAt (rectGetRow st.g 15) k))
    (bqMajGetAt (rectGetRow st.g 16) k)

private def ListBQMajValid {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    (ms : List BQMaj) (xs : List (BiQuad R w₁ w₂)) : Prop :=
  ms.length = xs.length ∧ ∀ i : ℕ, BQMajValid (bqMajGetAt ms i) (rectGetAt xs i)

private def StateBQMajValid {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    (mst : RectMajState) (st : RectFlowState (BiQuad R w₁ w₂)) : Prop :=
  (∀ m : ℕ, ListBQMajValid (rectGetRow mst.g m) (rectGetRow st.g m)) ∧
  ListBQMajValid mst.om st.om ∧
  (∀ e : ℕ, ListBQMajValid (rectGetRow mst.r2 e) (rectGetRow st.r2 e)) ∧
  (∀ e : ℕ, ListBQMajValid (rectGetRow mst.r3 e) (rectGetRow st.r3 e))

private lemma listBQMajValid_nil {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R} :
    ListBQMajValid ([] : List BQMaj) ([] : List (BiQuad R w₁ w₂)) :=
  ⟨rfl, fun _ => bqMajValid_zero⟩

private lemma listBQMajValid_singleton {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    {m : BQMaj} {x : BiQuad R w₁ w₂} (hx : BQMajValid m x) :
    ListBQMajValid [m] [x] := by
  refine ⟨rfl, fun i => ?_⟩
  cases i with
  | zero => exact hx
  | succ _ => exact bqMajValid_zero

private lemma getD_eq_default_of_le {α : Type*} (xs : List α) (d : α) {i : ℕ}
    (hi : xs.length ≤ i) : xs.getD i d = d := by
  unfold List.getD
  rw [List.getElem?_eq_none hi]
  rfl

private lemma rectGetRow_eq_nil_of_le {α : Type*} (rows : List (List α)) {m : ℕ}
    (hm : rows.length ≤ m) : rectGetRow rows m = [] := by
  rw [rectGetRow_eq_getD]
  exact getD_eq_default_of_le rows [] hm

private lemma rectGetAt_eq_zero_of_le {R : Type*} [Zero R] (xs : List R) {i : ℕ}
    (hi : xs.length ≤ i) : rectGetAt xs i = 0 := by
  rw [rectGetAt_eq_getD]
  exact getD_eq_default_of_le xs 0 hi

private lemma bqMajGetAt_eq_zero_of_le (xs : List BQMaj) {i : ℕ}
    (hi : xs.length ≤ i) : bqMajGetAt xs i = bqMajZero := by
  rw [bqMajGetAt_eq_getD]
  exact getD_eq_default_of_le xs bqMajZero hi

private lemma bqMajGetAt_map_range (n : ℕ) (f : ℕ → BQMaj) {m : ℕ} (hm : m < n) :
    bqMajGetAt ((List.range n).map f) m = f m := by
  rw [bqMajGetAt_eq_getD]
  simp [List.getD, hm]

private lemma listBQMajValid_append_singleton {R : Type*} [CommRing R] [HasPolyMajorant R]
    {w₁ w₂ : R} {ms : List BQMaj} {xs : List (BiQuad R w₁ w₂)} {m : BQMaj} {x : BiQuad R w₁ w₂}
    (h : ListBQMajValid ms xs) (hx : BQMajValid m x) :
    ListBQMajValid (ms ++ [m]) (xs ++ [x]) := by
  have hlen := h.1
  refine ⟨by simp [hlen], fun i => ?_⟩
  have h1 : bqMajGetAt (ms ++ [m]) i =
      if i < xs.length then bqMajGetAt ms i else if i = xs.length then m else bqMajZero := by
    simp only [bqMajGetAt_eq_getD]
    by_cases hi : i < xs.length
    · have him : i < ms.length := by omega
      simp [List.getD, List.getElem?_append_left him, hi]
    · by_cases heq : i = xs.length
      · subst heq
        simp [List.getD, ← hlen]
      · have hnone : (ms ++ [m])[i]? = none := List.getElem?_eq_none (by simp [hlen]; omega)
        simp [List.getD, hnone, hi, heq]
  rw [h1, rectGetAt_append_singleton xs x rfl]
  split_ifs
  · exact h.2 i
  · exact hx
  · exact bqMajValid_zero

private lemma bqMajValid_binomConv {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    {mw1 mw2 : MajPair} (hw1 : HasPolyMajorant.Valid mw1 w₁) (hw2 : HasPolyMajorant.Valid mw2 w₂)
    {mA mB : List BQMaj} {A B : List (BiQuad R w₁ w₂)}
    (hA : ∀ i, BQMajValid (bqMajGetAt mA i) (rectGetAt A i))
    (hB : ∀ i, BQMajValid (bqMajGetAt mB i) (rectGetAt B i))
    (k : ℕ) :
    BQMajValid (bqMajBinomConv mw1 mw2 mA mB k) (rectBinomConv A B k) := by
  unfold bqMajBinomConv rectBinomConv
  have haux : ∀ n, BQMajValid (bqMajBinomConvAux mw1 mw2 mA mB k n) (rectBinomConvAux A B k n) := by
    intro n
    induction n with
    | zero =>
      exact bqMajValid_mul hw1 hw2 (hA 0) (hB k)
    | succ n ih =>
      dsimp only [bqMajBinomConvAux, rectBinomConvAux]
      rw [mul_assoc]
      exact bqMajValid_add
        (bqMajValid_scaleNat (Nat.choose k (n + 1))
          (bqMajValid_mul hw1 hw2 (hA (n + 1)) (hB (k - (n + 1)))))
        ih
  exact haux k

private lemma bqMajGetAt_cons_zero (x : BQMaj) (xs : List BQMaj) :
    bqMajGetAt (x :: xs) 0 = x := rfl

private lemma bqMajGetAt_cons_succ (x : BQMaj) (xs : List BQMaj) (i : ℕ) :
    bqMajGetAt (x :: xs) (i + 1) = bqMajGetAt xs i := rfl

private lemma rectGetAt_cons_zero {R : Type*} [Zero R] (x : R) (xs : List R) :
    rectGetAt (x :: xs) 0 = x := rfl

private lemma rectGetAt_cons_succ {R : Type*} [Zero R] (x : R) (xs : List R) (i : ℕ) :
    rectGetAt (x :: xs) (i + 1) = rectGetAt xs i := rfl

private lemma bqMajValid_getAt_list {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R} :
    ∀ {ms : List BQMaj} {xs : List (BiQuad R w₁ w₂)},
      List.Forall₂ BQMajValid ms xs →
      ∀ m : ℕ, BQMajValid (bqMajGetAt ms m) (rectGetAt xs m)
  | [], [], .nil, _ => bqMajValid_zero
  | _ :: _, _ :: _, .cons h _, 0 => h
  | _ :: _, _ :: _, .cons _ hs, m + 1 => bqMajValid_getAt_list hs m

private def rectStepNVBuild {S : Type*} [CommRing S]
    (st : RectFlowState S) (j : ℕ)
    (M4xy M2xy xy2 a10 a11 a12 a13 a20 a21 a22 a23
      rd01 rd02 rd03 rd12 rd13 rd23 : S) : List S :=
  [
    M4xy * rectGetAt (rectGetRow st.g 5) j,
    M4xy * rectGetAt (rectGetRow st.g 7) j + M2xy * rectBinomConv st.om (rectGetRow st.g 2) j,
    M4xy * rectGetAt (rectGetRow st.g 8) j - M2xy * rectBinomConv st.om (rectGetRow st.g 1) j,
    M4xy * rectGetAt (rectGetRow st.g 9) j + M2xy * rectBinomConv st.om (rectGetRow st.g 4) j,
    M4xy * rectGetAt (rectGetRow st.g 10) j - M2xy * rectBinomConv st.om (rectGetRow st.g 3) j,
    xy2 * (a10 - a13) + M2xy * rectBinomConv st.om (rectGetRow st.g 6) j,
    xy2 * (a20 - a23) - M2xy * rectBinomConv st.om (rectGetRow st.g 5) j,
    xy2 * (a11 - a13) + M2xy * rectBinomConv st.om (rectGetRow st.g 8) j,
    xy2 * (a21 - a23) - M2xy * rectBinomConv st.om (rectGetRow st.g 7) j,
    xy2 * (a12 - a13) + M2xy * rectBinomConv st.om (rectGetRow st.g 10) j,
    xy2 * (a22 - a23) - M2xy * rectBinomConv st.om (rectGetRow st.g 9) j,
    rd01, rd02, rd03, rd12, rd13, rd23
  ]

private def rectMajStepNVBuild (mw1 mw2 : MajPair)
    (mst : RectMajState) (j : ℕ)
    (mM4xy mM2xy mxy2 ma10 ma11 ma12 ma13 ma20 ma21 ma22 ma23
      mrd01 mrd02 mrd03 mrd12 mrd13 mrd23 : BQMaj) : List BQMaj :=
  [
    bqMajMul mw1 mw2 mM4xy (bqMajGetAt (rectGetRow mst.g 5) j),
    bqMajAdd (bqMajMul mw1 mw2 mM4xy (bqMajGetAt (rectGetRow mst.g 7) j)) (bqMajMul mw1 mw2 mM2xy (bqMajBinomConv mw1 mw2 mst.om (rectGetRow mst.g 2) j)),
    bqMajAdd (bqMajMul mw1 mw2 mM4xy (bqMajGetAt (rectGetRow mst.g 8) j)) (bqMajMul mw1 mw2 mM2xy (bqMajBinomConv mw1 mw2 mst.om (rectGetRow mst.g 1) j)),
    bqMajAdd (bqMajMul mw1 mw2 mM4xy (bqMajGetAt (rectGetRow mst.g 9) j)) (bqMajMul mw1 mw2 mM2xy (bqMajBinomConv mw1 mw2 mst.om (rectGetRow mst.g 4) j)),
    bqMajAdd (bqMajMul mw1 mw2 mM4xy (bqMajGetAt (rectGetRow mst.g 10) j)) (bqMajMul mw1 mw2 mM2xy (bqMajBinomConv mw1 mw2 mst.om (rectGetRow mst.g 3) j)),
    bqMajAdd (bqMajMul mw1 mw2 mxy2 (bqMajAdd ma10 ma13)) (bqMajMul mw1 mw2 mM2xy (bqMajBinomConv mw1 mw2 mst.om (rectGetRow mst.g 6) j)),
    bqMajAdd (bqMajMul mw1 mw2 mxy2 (bqMajAdd ma20 ma23)) (bqMajMul mw1 mw2 mM2xy (bqMajBinomConv mw1 mw2 mst.om (rectGetRow mst.g 5) j)),
    bqMajAdd (bqMajMul mw1 mw2 mxy2 (bqMajAdd ma11 ma13)) (bqMajMul mw1 mw2 mM2xy (bqMajBinomConv mw1 mw2 mst.om (rectGetRow mst.g 8) j)),
    bqMajAdd (bqMajMul mw1 mw2 mxy2 (bqMajAdd ma21 ma23)) (bqMajMul mw1 mw2 mM2xy (bqMajBinomConv mw1 mw2 mst.om (rectGetRow mst.g 7) j)),
    bqMajAdd (bqMajMul mw1 mw2 mxy2 (bqMajAdd ma12 ma13)) (bqMajMul mw1 mw2 mM2xy (bqMajBinomConv mw1 mw2 mst.om (rectGetRow mst.g 10) j)),
    bqMajAdd (bqMajMul mw1 mw2 mxy2 (bqMajAdd ma22 ma23)) (bqMajMul mw1 mw2 mM2xy (bqMajBinomConv mw1 mw2 mst.om (rectGetRow mst.g 9) j)),
    mrd01, mrd02, mrd03, mrd12, mrd13, mrd23
  ]

attribute [local irreducible] BQMajValid in
private lemma rectStepNVBuild_majValid {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    {mw1 mw2 : MajPair} (hw1 : HasPolyMajorant.Valid mw1 w₁) (hw2 : HasPolyMajorant.Valid mw2 w₂)
    {mst : RectMajState} {st : RectFlowState (BiQuad R w₁ w₂)} {j : ℕ}
    (hgV : ∀ m : ℕ, ListBQMajValid (rectGetRow mst.g m) (rectGetRow st.g m))
    (homV : ListBQMajValid mst.om st.om)
    {mM4xy mM2xy mxy2 ma10 ma11 ma12 ma13 ma20 ma21 ma22 ma23
      mrd01 mrd02 mrd03 mrd12 mrd13 mrd23 : BQMaj}
    {M4xy M2xy xy2 a10 a11 a12 a13 a20 a21 a22 a23
      rd01 rd02 rd03 rd12 rd13 rd23 : BiQuad R w₁ w₂}
    (hM4xy : BQMajValid mM4xy M4xy) (hM2xy : BQMajValid mM2xy M2xy) (hxy2 : BQMajValid mxy2 xy2)
    (ha10 : BQMajValid ma10 a10) (ha11 : BQMajValid ma11 a11) (ha12 : BQMajValid ma12 a12) (ha13 : BQMajValid ma13 a13)
    (ha20 : BQMajValid ma20 a20) (ha21 : BQMajValid ma21 a21) (ha22 : BQMajValid ma22 a22) (ha23 : BQMajValid ma23 a23)
    (hr01 : BQMajValid mrd01 rd01) (hr02 : BQMajValid mrd02 rd02) (hr03 : BQMajValid mrd03 rd03)
    (hr12 : BQMajValid mrd12 rd12) (hr13 : BQMajValid mrd13 rd13) (hr23 : BQMajValid mrd23 rd23) :
    List.Forall₂ BQMajValid
      (rectMajStepNVBuild mw1 mw2 mst j mM4xy mM2xy mxy2 ma10 ma11 ma12 ma13 ma20 ma21 ma22 ma23
        mrd01 mrd02 mrd03 mrd12 mrd13 mrd23)
      (rectStepNVBuild st j M4xy M2xy xy2 a10 a11 a12 a13 a20 a21 a22 a23
        rd01 rd02 rd03 rd12 rd13 rd23) := by
  unfold rectMajStepNVBuild rectStepNVBuild
  exact .cons (bqMajValid_mul hw1 hw2 hM4xy ((hgV 5).2 j))
    (.cons (bqMajValid_add (bqMajValid_mul hw1 hw2 hM4xy ((hgV 7).2 j)) (bqMajValid_mul hw1 hw2 hM2xy (bqMajValid_binomConv hw1 hw2 homV.2 (hgV 2).2 j)))
    (.cons (bqMajValid_sub (bqMajValid_mul hw1 hw2 hM4xy ((hgV 8).2 j)) (bqMajValid_mul hw1 hw2 hM2xy (bqMajValid_binomConv hw1 hw2 homV.2 (hgV 1).2 j)))
    (.cons (bqMajValid_add (bqMajValid_mul hw1 hw2 hM4xy ((hgV 9).2 j)) (bqMajValid_mul hw1 hw2 hM2xy (bqMajValid_binomConv hw1 hw2 homV.2 (hgV 4).2 j)))
    (.cons (bqMajValid_sub (bqMajValid_mul hw1 hw2 hM4xy ((hgV 10).2 j)) (bqMajValid_mul hw1 hw2 hM2xy (bqMajValid_binomConv hw1 hw2 homV.2 (hgV 3).2 j)))
    (.cons (bqMajValid_add (bqMajValid_mul hw1 hw2 hxy2 (bqMajValid_sub ha10 ha13)) (bqMajValid_mul hw1 hw2 hM2xy (bqMajValid_binomConv hw1 hw2 homV.2 (hgV 6).2 j)))
    (.cons (bqMajValid_sub (bqMajValid_mul hw1 hw2 hxy2 (bqMajValid_sub ha20 ha23)) (bqMajValid_mul hw1 hw2 hM2xy (bqMajValid_binomConv hw1 hw2 homV.2 (hgV 5).2 j)))
    (.cons (bqMajValid_add (bqMajValid_mul hw1 hw2 hxy2 (bqMajValid_sub ha11 ha13)) (bqMajValid_mul hw1 hw2 hM2xy (bqMajValid_binomConv hw1 hw2 homV.2 (hgV 8).2 j)))
    (.cons (bqMajValid_sub (bqMajValid_mul hw1 hw2 hxy2 (bqMajValid_sub ha21 ha23)) (bqMajValid_mul hw1 hw2 hM2xy (bqMajValid_binomConv hw1 hw2 homV.2 (hgV 7).2 j)))
    (.cons (bqMajValid_add (bqMajValid_mul hw1 hw2 hxy2 (bqMajValid_sub ha12 ha13)) (bqMajValid_mul hw1 hw2 hM2xy (bqMajValid_binomConv hw1 hw2 homV.2 (hgV 10).2 j)))
    (.cons (bqMajValid_sub (bqMajValid_mul hw1 hw2 hxy2 (bqMajValid_sub ha22 ha23)) (bqMajValid_mul hw1 hw2 hM2xy (bqMajValid_binomConv hw1 hw2 homV.2 (hgV 9).2 j)))
    (.cons hr01 (.cons hr02 (.cons hr03 (.cons hr12 (.cons hr13 (.cons hr23 .nil))))))))))))))))

private lemma rectFlowStep_g_getRow {S : Type*} [CommRing S] (dsq u : S)
    (st : RectFlowState S) (j : ℕ) {m : ℕ} (hm : m < 17) :
    let x := 1 - u * u
    let y := 2 * u
    let d := 1 + u * u
    let M0 := 2 * x * y * d
    let M0_2 := M0 * M0
    let M0_4 := M0_2 * M0_2
    let xy := x * y
    let xy2 := dsq * xy * xy
    let pos1 (i : ℕ) : List S :=
      if i == 0 then rectGetRow st.g 0 else if i == 1 then rectGetRow st.g 1 else if i == 2 then rectGetRow st.g 3 else []
    let pos2 (i : ℕ) : List S :=
      if i == 1 then rectGetRow st.g 2 else if i == 2 then rectGetRow st.g 4 else []
    let vel1 (i : ℕ) : List S :=
      if i == 0 then rectGetRow st.g 5 else if i == 1 then rectGetRow st.g 7 else if i == 2 then rectGetRow st.g 9 else []
    let vel2 (i : ℕ) : List S :=
      if i == 0 then rectGetRow st.g 6 else if i == 1 then rectGetRow st.g 8 else if i == 2 then rectGetRow st.g 10 else []
    let subL (a b : List S) : List S :=
      (List.range (j + 1)).map (fun k => rectGetAt a k - rectGetAt b k)
    let acc1 (i : ℕ) : S :=
      ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s
        else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (subL (pos1 k) (pos1 i)) j) 0
    let acc2 (i : ℕ) : S :=
      ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s
        else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (subL (pos2 k) (pos2 i)) j) 0
    let rd (i k : ℕ) : S :=
      let dp1 := subL (pos1 k) (pos1 i)
      let dv1 := subL (vel1 k) (vel1 i)
      let dp2 := subL (pos2 k) (pos2 i)
      let dv2 := subL (vel2 k) (vel2 i)
      let dotL := (List.range (j + 1)).map (fun r => rectBinomConv dp1 dv1 r + rectBinomConv dp2 dv2 r);
      -(xy * rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) dotL j)
    rectGetRow (rectFlowStep dsq u st j).g m =
      rectGetRow st.g m ++ [rectGetAt
        (rectStepNVBuild st j (M0_4 * xy) (M0_2 * xy) xy2
          (acc1 0) (acc1 1) (acc1 2) (acc1 3) (acc2 0) (acc2 1) (acc2 2) (acc2 3)
          (rd 0 1) (rd 0 2) (rd 0 3) (rd 1 2) (rd 1 3) (rd 2 3)) m] := by
  unfold rectFlowStep rectStepNVBuild
  dsimp only
  exact rectGetRow_map_range 17 _ hm

private lemma rectMajStep_g_getRow (mw1 mw2 : MajPair) (mdsq mu : BQMaj)
    (mst : RectMajState) (j : ℕ) {m : ℕ} (hm : m < 17) :
    let mm1 : BQMaj := bqMajInl ⟨1, 1⟩
    let mm2 : BQMaj := bqMajInl ⟨1, 2⟩
    let mx := bqMajAdd mm1 (bqMajMul mw1 mw2 mu mu)
    let my := bqMajMul mw1 mw2 mm2 mu
    let md := bqMajAdd mm1 (bqMajMul mw1 mw2 mu mu)
    let mM0 := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 (bqMajMul mw1 mw2 mm2 mx) my) md
    let mM0_2 := bqMajMul mw1 mw2 mM0 mM0
    let mM0_4 := bqMajMul mw1 mw2 mM0_2 mM0_2
    let mxy := bqMajMul mw1 mw2 mx my
    let mxy2 := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 mdsq mxy) mxy
    let mM4xy := bqMajMul mw1 mw2 mM0_4 mxy
    let mM2xy := bqMajMul mw1 mw2 mM0_2 mxy
    let mpos1 (i : ℕ) := if i == 0 then rectGetRow mst.g 0 else if i == 1 then rectGetRow mst.g 1 else if i == 2 then rectGetRow mst.g 3 else []
    let mpos2 (i : ℕ) := if i == 1 then rectGetRow mst.g 2 else if i == 2 then rectGetRow mst.g 4 else []
    let mvel1 (i : ℕ) := if i == 0 then rectGetRow mst.g 5 else if i == 1 then rectGetRow mst.g 7 else if i == 2 then rectGetRow mst.g 9 else []
    let mvel2 (i : ℕ) := if i == 0 then rectGetRow mst.g 6 else if i == 1 then rectGetRow mst.g 8 else if i == 2 then rectGetRow mst.g 10 else []
    let msubL (a b : List BQMaj) := (List.range (j + 1)).map (fun k => bqMajAdd (bqMajGetAt a k) (bqMajGetAt b k))
    let macc1 (i : ℕ) :=
      ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s
        else bqMajAdd s (bqMajBinomConv mw1 mw2 (rectGetRow mst.r3 (rectFlowEdgeIdx i k)) (msubL (mpos1 k) (mpos1 i)) j)) bqMajZero
    let macc2 (i : ℕ) :=
      ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s
        else bqMajAdd s (bqMajBinomConv mw1 mw2 (rectGetRow mst.r3 (rectFlowEdgeIdx i k)) (msubL (mpos2 k) (mpos2 i)) j)) bqMajZero
    let mrd (i k : ℕ) :=
      let dp1 := msubL (mpos1 k) (mpos1 i)
      let dv1 := msubL (mvel1 k) (mvel1 i)
      let dp2 := msubL (mpos2 k) (mpos2 i)
      let dv2 := msubL (mvel2 k) (mvel2 i)
      let dotL := (List.range (j + 1)).map (fun r => bqMajAdd (bqMajBinomConv mw1 mw2 dp1 dv1 r) (bqMajBinomConv mw1 mw2 dp2 dv2 r))
      bqMajMul mw1 mw2 mxy (bqMajBinomConv mw1 mw2 (rectGetRow mst.r3 (rectFlowEdgeIdx i k)) dotL j)
    rectGetRow (rectMajStep mw1 mw2 mdsq mu mst j).g m =
      rectGetRow mst.g m ++ [bqMajGetAt
        (rectMajStepNVBuild mw1 mw2 mst j mM4xy mM2xy mxy2
          (macc1 0) (macc1 1) (macc1 2) (macc1 3) (macc2 0) (macc2 1) (macc2 2) (macc2 3)
          (mrd 0 1) (mrd 0 2) (mrd 0 3) (mrd 1 2) (mrd 1 3) (mrd 2 3)) m] := by
  unfold rectMajStep rectMajStepNVBuild
  dsimp only
  exact rectGetRow_map_range 17 _ hm

private lemma rectFlowStep_g_length {S : Type*} [CommRing S] (dsq u : S)
    (st : RectFlowState S) (j : ℕ) :
    (rectFlowStep dsq u st j).g.length = 17 := by
  unfold rectFlowStep; dsimp only; rw [List.length_map, List.length_range]

private lemma rectFlowStep_r2_getRow {S : Type*} [CommRing S] (dsq u : S)
    (st : RectFlowState S) (j : ℕ) {e : ℕ} (he : e < 6) :
    rectGetRow (rectFlowStep dsq u st j).r2 e =
      rectGetRow st.r2 e ++ [rectBinomConv
        (rectGetRow (rectFlowStep dsq u st j).g (11 + e))
        (rectGetRow (rectFlowStep dsq u st j).g (11 + e)) (j + 1)] := by
  unfold rectFlowStep; dsimp only; exact rectGetRow_map_range 6 _ he

private lemma rectFlowStep_r2_length {S : Type*} [CommRing S] (dsq u : S)
    (st : RectFlowState S) (j : ℕ) :
    (rectFlowStep dsq u st j).r2.length = 6 := by
  unfold rectFlowStep; dsimp only; rw [List.length_map, List.length_range]

private lemma rectFlowStep_r3_getRow {S : Type*} [CommRing S] (dsq u : S)
    (st : RectFlowState S) (j : ℕ) {e : ℕ} (he : e < 6) :
    rectGetRow (rectFlowStep dsq u st j).r3 e =
      rectGetRow st.r3 e ++ [rectBinomConv
        (rectGetRow (rectFlowStep dsq u st j).r2 e)
        (rectGetRow (rectFlowStep dsq u st j).g (11 + e)) (j + 1)] := by
  unfold rectFlowStep; dsimp only; exact rectGetRow_map_range 6 _ he

private lemma rectFlowStep_r3_length {S : Type*} [CommRing S] (dsq u : S)
    (st : RectFlowState S) (j : ℕ) :
    (rectFlowStep dsq u st j).r3.length = 6 := by
  unfold rectFlowStep; dsimp only; rw [List.length_map, List.length_range]

private lemma rectFlowInit_r2_getRow {S : Type*} [CommRing S] (u b c p q : S)
    {e : ℕ} (he : e < 6) :
    rectGetRow (rectFlowInit u b c p q).r2 e =
      [rectBinomConv (rectGetRow (rectFlowInit u b c p q).g (11 + e))
        (rectGetRow (rectFlowInit u b c p q).g (11 + e)) 0] := by
  unfold rectFlowInit; dsimp only; exact rectGetRow_map_range 6 _ he

private lemma rectFlowInit_r3_getRow {S : Type*} [CommRing S] (u b c p q : S)
    {e : ℕ} (he : e < 6) :
    rectGetRow (rectFlowInit u b c p q).r3 e =
      [rectBinomConv (rectGetRow (rectFlowInit u b c p q).r2 e)
        (rectGetRow (rectFlowInit u b c p q).g (11 + e)) 0] := by
  unfold rectFlowInit; dsimp only; exact rectGetRow_map_range 6 _ he

attribute [local irreducible] BQMajValid BiQuad.instAdd BiQuad.instNeg BiQuad.instSub BiQuad.instMul in
set_option maxHeartbeats 400000 in
/-- **Soundness of the Computable 4-Component `BiQuad` Majorant Tracker (`0 sorry`):** -/
theorem rectPotMaj_valid {R : Type*} [CommRing R] [HasPolyMajorant R] {w₁ w₂ : R}
    {mw1 mw2 : MajPair} (hw1 : HasPolyMajorant.Valid mw1 w₁) (hw2 : HasPolyMajorant.Valid mw2 w₂)
    {mdsq : BQMaj} {dsq : BiQuad R w₁ w₂} (hdsq : BQMajValid mdsq dsq)
    {mu : MajPair} {u : R} (hu : HasPolyMajorant.Valid mu u)
    {mb mc mp mq : BQMaj} {b c p q : BiQuad R w₁ w₂}
    (hb : BQMajValid mb b) (hc : BQMajValid mc c) (hp : BQMajValid mp p) (hq : BQMajValid mq q)
    (K k : ℕ) :
    BQMajValid (rectPotMaj mw1 mw2 mdsq mu mb mc mp mq K k)
      (rectPotScaled dsq (BiQuad.inlHom w₁ w₂ u) b c p q K k) := by
  have hm1 : BQMajValid (bqMajInl ⟨1, 1⟩) (1 : BiQuad R w₁ w₂) :=
    bqMajValid_inl (w₁ := w₁) (w₂ := w₂) HasPolyMajorant.valid_one
  have hm2 : BQMajValid (bqMajInl ⟨1, 2⟩) (2 : BiQuad R w₁ w₂) :=
    bqMajValid_inl (w₁ := w₁) (w₂ := w₂) (HasPolyMajorant.valid_natCast 2)
  have hm4 : BQMajValid (bqMajInl ⟨1, 4⟩) (4 : BiQuad R w₁ w₂) :=
    bqMajValid_inl (w₁ := w₁) (w₂ := w₂) (HasPolyMajorant.valid_natCast 4)
  have huB : BQMajValid (bqMajInl mu) (BiQuad.inlHom w₁ w₂ u) := bqMajValid_inl hu
  have hinit : StateBQMajValid (rectMajInit mw1 mw2 mu mb mc mp mq)
      (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q) := by
    have hx := bqMajValid_sub hm1 (bqMajValid_mul hw1 hw2 huB huB)
    have hy := bqMajValid_mul hw1 hw2 hm2 huB
    have hd := bqMajValid_add hm1 (bqMajValid_mul hw1 hw2 huB huB)
    have hM0 := bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm2 hx) hy) hd
    have hv0 := bqMajValid_mul hw1 hw2 hm2 hq
    have hv1 := bqMajValid_neg (bqMajValid_add (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm4 huB) hb) (bqMajValid_mul hw1 hw2 hm2 hp))
    have hv2 : BQMajValid (bqMajMul mw1 mw2 (bqMajMul mw1 mw2 (bqMajInl ⟨1, 2⟩) (bqMajAdd (bqMajInl ⟨1, 1⟩) (bqMajMul mw1 mw2 (bqMajInl mu) (bqMajInl mu)))) mc)
        ((-2 * (1 - BiQuad.inlHom w₁ w₂ u * BiQuad.inlHom w₁ w₂ u)) * c) := by
      have : (-2 * (1 - BiQuad.inlHom w₁ w₂ u * BiQuad.inlHom w₁ w₂ u)) * c =
          -((2 * (1 - BiQuad.inlHom w₁ w₂ u * BiQuad.inlHom w₁ w₂ u)) * c) := by ring
      rw [this]
      exact bqMajValid_neg (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm2 hx) hc)
    have hv3 : BQMajValid (bqMajMul mw1 mw2 (bqMajMul mw1 mw2 (bqMajInl ⟨1, 4⟩) (bqMajInl mu)) mb)
        ((-4 * BiQuad.inlHom w₁ w₂ u) * b) := by
      have : (-4 * BiQuad.inlHom w₁ w₂ u) * b = -((4 * BiQuad.inlHom w₁ w₂ u) * b) := by ring
      rw [this]
      exact bqMajValid_neg (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm4 huB) hb)
    have hv4 : BQMajValid (bqMajMul mw1 mw2 (bqMajInl ⟨1, 2⟩) (bqMajAdd (bqMajMul mw1 mw2 (bqMajAdd (bqMajInl ⟨1, 1⟩) (bqMajMul mw1 mw2 (bqMajInl mu) (bqMajInl mu))) mc) mq))
        (2 * (-(1 - BiQuad.inlHom w₁ w₂ u * BiQuad.inlHom w₁ w₂ u) * c + q)) := by
      have : -(1 - BiQuad.inlHom w₁ w₂ u * BiQuad.inlHom w₁ w₂ u) * c =
          -((1 - BiQuad.inlHom w₁ w₂ u * BiQuad.inlHom w₁ w₂ u) * c) := by ring
      rw [this]
      exact bqMajValid_mul hw1 hw2 hm2 (bqMajValid_add (bqMajValid_neg (bqMajValid_mul hw1 hw2 hx hc)) hq)
    have hv5 : BQMajValid (bqMajMul mw1 mw2 (bqMajInl ⟨1, 2⟩) mp)
        (-2 * p) := by
      have : (-2 : BiQuad R w₁ w₂) * p = -(2 * p) := by ring
      rw [this]; exact bqMajValid_neg (bqMajValid_mul hw1 hw2 hm2 hp)
    have hg0 : ∀ m : ℕ, ListBQMajValid
        (rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).g m)
        (rectGetRow (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q).g m) := by
      intro m
      by_cases hm : m < 17
      · have hmc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
            m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 := by omega
        rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only [rectMajInit, rectFlowInit, rectGetRow, List.getD]
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm2 hx) hy) hy)
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm2 hx) hy) hy)
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm2 hx) hx) hy)
        · exact listBQMajValid_singleton bqMajValid_zero
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm2 hx) hx) hy)
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 hM0 hv0)
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 hM0 hv1)
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 hM0 hv2)
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 hM0 hv3)
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 hM0 hv4)
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 hM0 hv5)
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm2 hy) hd) hd)
        · exact listBQMajValid_singleton hM0
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm2 hx) hd) hd)
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm2 hx) hd) hd)
        · exact listBQMajValid_singleton hM0
        · exact listBQMajValid_singleton (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm2 hy) hd) hd)
      · have hlen1 : (rectMajInit mw1 mw2 mu mb mc mp mq).g.length = 17 := rfl
        have hlen2 : (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q).g.length = 17 := rfl
        have h1 : rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).g m = [] :=
          rectGetRow_eq_nil_of_le _ (by rw [hlen1]; omega)
        have h2 : rectGetRow (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q).g m = [] :=
          rectGetRow_eq_nil_of_le _ (by rw [hlen2]; omega)
        rw [h1, h2]; exact listBQMajValid_nil
    have hr2_0 : ∀ e : ℕ, ListBQMajValid
        (rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).r2 e)
        (rectGetRow (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q).r2 e) := by
      intro e
      by_cases he : e < 6
      · have hm_eq : rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).r2 e =
            [bqMajBinomConv mw1 mw2
              (rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).g (11 + e))
              (rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).g (11 + e)) 0] :=
          rectGetRow_map_range 6 (fun e => [bqMajBinomConv mw1 mw2
            (rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).g (11 + e))
            (rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).g (11 + e)) 0]) he
        have hs_eq := rectFlowInit_r2_getRow (BiQuad.inlHom w₁ w₂ u) b c p q he
        rw [hm_eq, hs_eq]
        exact listBQMajValid_singleton (bqMajValid_binomConv hw1 hw2 (hg0 (11 + e)).2 (hg0 (11 + e)).2 0)
      · have hlen1 : (rectMajInit mw1 mw2 mu mb mc mp mq).r2.length = 6 := by
          change ((List.range 6).map _).length = 6; rw [List.length_map, List.length_range]
        have hlen2 : (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q).r2.length = 6 := by
          change ((List.range 6).map _).length = 6; rw [List.length_map, List.length_range]
        have h1 : rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).r2 e = [] :=
          rectGetRow_eq_nil_of_le _ (by rw [hlen1]; omega)
        have h2 : rectGetRow (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q).r2 e = [] :=
          rectGetRow_eq_nil_of_le _ (by rw [hlen2]; omega)
        rw [h1, h2]; exact listBQMajValid_nil
    refine ⟨hg0, ?_, hr2_0, fun e => ?_⟩
    · have hm_om : (rectMajInit mw1 mw2 mu mb mc mp mq).om =
          [bqMajBinomConv mw1 mw2
            (rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).g 13)
            (rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).g 6) 0] := rfl
      have hs_om : (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q).om =
          [rectBinomConv
            (rectGetRow (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q).g 13)
            (rectGetRow (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q).g 6) 0] := rfl
      rw [hm_om, hs_om]
      exact listBQMajValid_singleton (bqMajValid_binomConv hw1 hw2 (hg0 13).2 (hg0 6).2 0)
    · by_cases he : e < 6
      · have hm_eq : rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).r3 e =
            [bqMajBinomConv mw1 mw2
              (rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).r2 e)
              (rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).g (11 + e)) 0] :=
          rectGetRow_map_range 6 (fun e => [bqMajBinomConv mw1 mw2
            (rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).r2 e)
            (rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).g (11 + e)) 0]) he
        have hs_eq := rectFlowInit_r3_getRow (BiQuad.inlHom w₁ w₂ u) b c p q he
        rw [hm_eq, hs_eq]
        exact listBQMajValid_singleton (bqMajValid_binomConv hw1 hw2 (hr2_0 e).2 (hg0 (11 + e)).2 0)
      · have hlen1 : (rectMajInit mw1 mw2 mu mb mc mp mq).r3.length = 6 := by
          change ((List.range 6).map _).length = 6; rw [List.length_map, List.length_range]
        have hlen2 : (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q).r3.length = 6 := by
          change ((List.range 6).map _).length = 6; rw [List.length_map, List.length_range]
        have h1 : rectGetRow (rectMajInit mw1 mw2 mu mb mc mp mq).r3 e = [] :=
          rectGetRow_eq_nil_of_le _ (by rw [hlen1]; omega)
        have h2 : rectGetRow (rectFlowInit (BiQuad.inlHom w₁ w₂ u) b c p q).r3 e = [] :=
          rectGetRow_eq_nil_of_le _ (by rw [hlen2]; omega)
        rw [h1, h2]; exact listBQMajValid_nil
  have hstep : ∀ (j : ℕ) (mst : RectMajState) (st : RectFlowState (BiQuad R w₁ w₂)),
      StateBQMajValid mst st →
      StateBQMajValid (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j)
        (rectFlowStep dsq (BiQuad.inlHom w₁ w₂ u) st j) := by
    intro j mst st hst
    rcases hst with ⟨hgV, homV, hr2V, hr3V⟩
    let muB : BQMaj := bqMajInl mu
    let uB : BiQuad R w₁ w₂ := BiQuad.inlHom w₁ w₂ u
    let mm1 : BQMaj := bqMajInl ⟨1, 1⟩
    let mm2 : BQMaj := bqMajInl ⟨1, 2⟩
    let mx := bqMajAdd mm1 (bqMajMul mw1 mw2 muB muB)
    let my := bqMajMul mw1 mw2 mm2 muB
    let md := bqMajAdd mm1 (bqMajMul mw1 mw2 muB muB)
    let mM0 := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 (bqMajMul mw1 mw2 mm2 mx) my) md
    let mM0_2 := bqMajMul mw1 mw2 mM0 mM0
    let mM0_4 := bqMajMul mw1 mw2 mM0_2 mM0_2
    let mxy := bqMajMul mw1 mw2 mx my
    let mxy2 := bqMajMul mw1 mw2 (bqMajMul mw1 mw2 mdsq mxy) mxy
    let mM4xy := bqMajMul mw1 mw2 mM0_4 mxy
    let mM2xy := bqMajMul mw1 mw2 mM0_2 mxy
    let rx := 1 - uB * uB
    let ry := 2 * uB
    let rd0 := 1 + uB * uB
    let rM0 := 2 * rx * ry * rd0
    let rM0_2 := rM0 * rM0
    let rM0_4 := rM0_2 * rM0_2
    let rxy := rx * ry
    let rxy2 := dsq * rxy * rxy
    have hx : BQMajValid mx rx := bqMajValid_sub hm1 (bqMajValid_mul hw1 hw2 huB huB)
    have hy : BQMajValid my ry := bqMajValid_mul hw1 hw2 hm2 huB
    have hd : BQMajValid md rd0 := bqMajValid_add hm1 (bqMajValid_mul hw1 hw2 huB huB)
    have hM0 : BQMajValid mM0 rM0 :=
      bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hm2 hx) hy) hd
    have hM0_2 : BQMajValid mM0_2 rM0_2 := bqMajValid_mul hw1 hw2 hM0 hM0
    have hM0_4 : BQMajValid mM0_4 rM0_4 := bqMajValid_mul hw1 hw2 hM0_2 hM0_2
    have hxy : BQMajValid mxy rxy := bqMajValid_mul hw1 hw2 hx hy
    have hxy2 : BQMajValid mxy2 rxy2 :=
      bqMajValid_mul hw1 hw2 (bqMajValid_mul hw1 hw2 hdsq hxy) hxy
    have hM4xy : BQMajValid mM4xy (rM0_4 * rxy) := bqMajValid_mul hw1 hw2 hM0_4 hxy
    have hM2xy : BQMajValid mM2xy (rM0_2 * rxy) := bqMajValid_mul hw1 hw2 hM0_2 hxy
    let mpos1 (i : ℕ) := if i == 0 then rectGetRow mst.g 0 else if i == 1 then rectGetRow mst.g 1 else if i == 2 then rectGetRow mst.g 3 else []
    let mpos2 (i : ℕ) := if i == 1 then rectGetRow mst.g 2 else if i == 2 then rectGetRow mst.g 4 else []
    let mvel1 (i : ℕ) := if i == 0 then rectGetRow mst.g 5 else if i == 1 then rectGetRow mst.g 7 else if i == 2 then rectGetRow mst.g 9 else []
    let mvel2 (i : ℕ) := if i == 0 then rectGetRow mst.g 6 else if i == 1 then rectGetRow mst.g 8 else if i == 2 then rectGetRow mst.g 10 else []
    let rpos1 (i : ℕ) : List (BiQuad R w₁ w₂) := if i == 0 then rectGetRow st.g 0 else if i == 1 then rectGetRow st.g 1 else if i == 2 then rectGetRow st.g 3 else []
    let rpos2 (i : ℕ) : List (BiQuad R w₁ w₂) := if i == 1 then rectGetRow st.g 2 else if i == 2 then rectGetRow st.g 4 else []
    let rvel1 (i : ℕ) : List (BiQuad R w₁ w₂) := if i == 0 then rectGetRow st.g 5 else if i == 1 then rectGetRow st.g 7 else if i == 2 then rectGetRow st.g 9 else []
    let rvel2 (i : ℕ) : List (BiQuad R w₁ w₂) := if i == 0 then rectGetRow st.g 6 else if i == 1 then rectGetRow st.g 8 else if i == 2 then rectGetRow st.g 10 else []
    have hpos1 : ∀ i idx, BQMajValid (bqMajGetAt (mpos1 i) idx) (rectGetAt (rpos1 i) idx) := by
      intro i idx; dsimp only [mpos1, rpos1]; split_ifs
      · exact (hgV 0).2 idx
      · exact (hgV 1).2 idx
      · exact (hgV 3).2 idx
      · exact bqMajValid_zero
    have hpos2 : ∀ i idx, BQMajValid (bqMajGetAt (mpos2 i) idx) (rectGetAt (rpos2 i) idx) := by
      intro i idx; dsimp only [mpos2, rpos2]; split_ifs
      · exact (hgV 2).2 idx
      · exact (hgV 4).2 idx
      · exact bqMajValid_zero
    have hvel1 : ∀ i idx, BQMajValid (bqMajGetAt (mvel1 i) idx) (rectGetAt (rvel1 i) idx) := by
      intro i idx; dsimp only [mvel1, rvel1]; split_ifs
      · exact (hgV 5).2 idx
      · exact (hgV 7).2 idx
      · exact (hgV 9).2 idx
      · exact bqMajValid_zero
    have hvel2 : ∀ i idx, BQMajValid (bqMajGetAt (mvel2 i) idx) (rectGetAt (rvel2 i) idx) := by
      intro i idx; dsimp only [mvel2, rvel2]; split_ifs
      · exact (hgV 6).2 idx
      · exact (hgV 8).2 idx
      · exact (hgV 10).2 idx
      · exact bqMajValid_zero
    let msubL (a b : List BQMaj) := (List.range (j + 1)).map (fun k => bqMajAdd (bqMajGetAt a k) (bqMajGetAt b k))
    let rsubL (a b : List (BiQuad R w₁ w₂)) := (List.range (j + 1)).map (fun k => rectGetAt a k - rectGetAt b k)
    have hsubL : ∀ {ma mb : List BQMaj} {a b : List (BiQuad R w₁ w₂)},
        (∀ idx, BQMajValid (bqMajGetAt ma idx) (rectGetAt a idx)) →
        (∀ idx, BQMajValid (bqMajGetAt mb idx) (rectGetAt b idx)) →
        ∀ idx, BQMajValid (bqMajGetAt (msubL ma mb) idx) (rectGetAt (rsubL a b) idx) := by
      intro ma mb a b ha hb idx
      by_cases hlt : idx < j + 1
      · rw [bqMajGetAt_map_range (j + 1) _ hlt, rectGetAt_map_range (j + 1) _ hlt]
        exact bqMajValid_sub (ha idx) (hb idx)
      · have h1 : bqMajGetAt (msubL ma mb) idx = bqMajZero :=
          bqMajGetAt_eq_zero_of_le _ (by simp [msubL]; omega)
        have h2 : rectGetAt (rsubL a b) idx = 0 :=
          rectGetAt_eq_zero_of_le _ (by simp [rsubL]; omega)
        rw [h1, h2]; exact bqMajValid_zero
    let macc1 (i : ℕ) :=
      ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s
        else bqMajAdd s (bqMajBinomConv mw1 mw2 (rectGetRow mst.r3 (rectFlowEdgeIdx i k)) (msubL (mpos1 k) (mpos1 i)) j)) bqMajZero
    let racc1 (i : ℕ) : BiQuad R w₁ w₂ :=
      ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s
        else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (rsubL (rpos1 k) (rpos1 i)) j) 0
    have hacc1 : ∀ i, BQMajValid (macc1 i) (racc1 i) := by
      intro i
      dsimp only [macc1, racc1, List.foldl]
      have step_f : ∀ {ms s} (k : ℕ), BQMajValid ms s →
          BQMajValid
            (if k == i then ms else bqMajAdd ms (bqMajBinomConv mw1 mw2 (rectGetRow mst.r3 (rectFlowEdgeIdx i k)) (msubL (mpos1 k) (mpos1 i)) j))
            (if k == i then s else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (rsubL (rpos1 k) (rpos1 i)) j) := by
        intro ms s k hs
        by_cases hki : (k == i) = true
        · simp only [hki, ↓reduceIte]; exact hs
        · simp only [hki]; exact bqMajValid_add hs (bqMajValid_binomConv hw1 hw2 (hr3V _).2 (hsubL (hpos1 k) (hpos1 i)) j)
      exact step_f 3 (step_f 2 (step_f 1 (step_f 0 bqMajValid_zero)))
    let macc2 (i : ℕ) :=
      ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s
        else bqMajAdd s (bqMajBinomConv mw1 mw2 (rectGetRow mst.r3 (rectFlowEdgeIdx i k)) (msubL (mpos2 k) (mpos2 i)) j)) bqMajZero
    let racc2 (i : ℕ) : BiQuad R w₁ w₂ :=
      ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
        if k == i then s
        else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (rsubL (rpos2 k) (rpos2 i)) j) 0
    have hacc2 : ∀ i, BQMajValid (macc2 i) (racc2 i) := by
      intro i
      dsimp only [macc2, racc2, List.foldl]
      have step_f : ∀ {ms s} (k : ℕ), BQMajValid ms s →
          BQMajValid
            (if k == i then ms else bqMajAdd ms (bqMajBinomConv mw1 mw2 (rectGetRow mst.r3 (rectFlowEdgeIdx i k)) (msubL (mpos2 k) (mpos2 i)) j))
            (if k == i then s else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (rsubL (rpos2 k) (rpos2 i)) j) := by
        intro ms s k hs
        by_cases hki : (k == i) = true
        · simp only [hki, ↓reduceIte]; exact hs
        · simp only [hki]; exact bqMajValid_add hs (bqMajValid_binomConv hw1 hw2 (hr3V _).2 (hsubL (hpos2 k) (hpos2 i)) j)
      exact step_f 3 (step_f 2 (step_f 1 (step_f 0 bqMajValid_zero)))
    let mrd (i k : ℕ) :=
      let dp1 := msubL (mpos1 k) (mpos1 i)
      let dv1 := msubL (mvel1 k) (mvel1 i)
      let dp2 := msubL (mpos2 k) (mpos2 i)
      let dv2 := msubL (mvel2 k) (mvel2 i)
      let dotL := (List.range (j + 1)).map (fun r => bqMajAdd (bqMajBinomConv mw1 mw2 dp1 dv1 r) (bqMajBinomConv mw1 mw2 dp2 dv2 r))
      bqMajMul mw1 mw2 mxy (bqMajBinomConv mw1 mw2 (rectGetRow mst.r3 (rectFlowEdgeIdx i k)) dotL j)
    let rrd (i k : ℕ) : BiQuad R w₁ w₂ :=
      let dp1 := rsubL (rpos1 k) (rpos1 i)
      let dv1 := rsubL (rvel1 k) (rvel1 i)
      let dp2 := rsubL (rpos2 k) (rpos2 i)
      let dv2 := rsubL (rvel2 k) (rvel2 i)
      let dotL := (List.range (j + 1)).map (fun r => rectBinomConv dp1 dv1 r + rectBinomConv dp2 dv2 r);
      -(rxy * rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) dotL j)
    have hrd : ∀ i k, BQMajValid (mrd i k) (rrd i k) := by
      intro i k
      apply bqMajValid_neg
      refine bqMajValid_mul hw1 hw2 hxy (bqMajValid_binomConv hw1 hw2 (hr3V _).2 ?_ j)
      intro idx
      by_cases hlt : idx < j + 1
      · rw [bqMajGetAt_map_range (j + 1) _ hlt, rectGetAt_map_range (j + 1) _ hlt]
        exact bqMajValid_add
          (bqMajValid_binomConv hw1 hw2 (hsubL (hpos1 k) (hpos1 i)) (hsubL (hvel1 k) (hvel1 i)) idx)
          (bqMajValid_binomConv hw1 hw2 (hsubL (hpos2 k) (hpos2 i)) (hsubL (hvel2 k) (hvel2 i)) idx)
      · rw [bqMajGetAt_eq_zero_of_le _ (by rw [List.length_map, List.length_range]; omega),
            rectGetAt_eq_zero_of_le _ (by rw [List.length_map, List.length_range]; omega)]
        exact bqMajValid_zero
    have hnv := rectStepNVBuild_majValid (j := j) hw1 hw2 hgV homV
      hM4xy hM2xy hxy2
      (hacc1 0) (hacc1 1) (hacc1 2) (hacc1 3)
      (hacc2 0) (hacc2 1) (hacc2 2) (hacc2 3)
      (hrd 0 1) (hrd 0 2) (hrd 0 3) (hrd 1 2) (hrd 1 3) (hrd 2 3)
    have hgNext : ∀ m : ℕ, ListBQMajValid
        (rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).g m)
        (rectGetRow (rectFlowStep dsq (BiQuad.inlHom w₁ w₂ u) st j).g m) := by
      intro m
      by_cases hm : m < 17
      · have hm_eq := rectMajStep_g_getRow mw1 mw2 mdsq muB mst j hm
        have hs_eq := rectFlowStep_g_getRow dsq uB st j hm
        dsimp only at hm_eq hs_eq
        rw [hm_eq, hs_eq]
        exact listBQMajValid_append_singleton (hgV m) (bqMajValid_getAt_list hnv m)
      · have hlen1 : (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).g.length = 17 := by
          change ((List.range 17).map _).length = 17; rw [List.length_map, List.length_range]
        have hlen2 := rectFlowStep_g_length dsq uB st j
        have h1 : rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).g m = [] :=
          rectGetRow_eq_nil_of_le _ (by rw [hlen1]; omega)
        have h2 : rectGetRow (rectFlowStep dsq (BiQuad.inlHom w₁ w₂ u) st j).g m = [] :=
          rectGetRow_eq_nil_of_le _ (by rw [hlen2]; omega)
        rw [h1, h2]; exact listBQMajValid_nil
    have hr2Next : ∀ e : ℕ, ListBQMajValid
        (rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).r2 e)
        (rectGetRow (rectFlowStep dsq (BiQuad.inlHom w₁ w₂ u) st j).r2 e) := by
      intro e
      by_cases he : e < 6
      · have hm_eq : rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).r2 e =
            rectGetRow mst.r2 e ++ [bqMajBinomConv mw1 mw2
              (rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).g (11 + e))
              (rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).g (11 + e)) (j + 1)] :=
          rectGetRow_map_range 6 (fun e => rectGetRow mst.r2 e ++ [bqMajBinomConv mw1 mw2
            (rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).g (11 + e))
            (rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).g (11 + e)) (j + 1)]) he
        have hs_eq := rectFlowStep_r2_getRow dsq uB st j he
        rw [hm_eq, hs_eq]
        exact listBQMajValid_append_singleton (hr2V e)
          (bqMajValid_binomConv hw1 hw2 (hgNext (11 + e)).2 (hgNext (11 + e)).2 (j + 1))
      · have hlen1 : (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).r2.length = 6 := by
          change ((List.range 6).map _).length = 6; rw [List.length_map, List.length_range]
        have hlen2 := rectFlowStep_r2_length dsq uB st j
        have h1 : rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).r2 e = [] :=
          rectGetRow_eq_nil_of_le _ (by rw [hlen1]; omega)
        have h2 : rectGetRow (rectFlowStep dsq (BiQuad.inlHom w₁ w₂ u) st j).r2 e = [] :=
          rectGetRow_eq_nil_of_le _ (by rw [hlen2]; omega)
        rw [h1, h2]; exact listBQMajValid_nil
    refine ⟨hgNext, ?_, hr2Next, fun e => ?_⟩
    · have hm_om : (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).om =
          mst.om ++ [bqMajBinomConv mw1 mw2
            (rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).g 13)
            (rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).g 6) (j + 1)] := rfl
      have hs_om : (rectFlowStep dsq (BiQuad.inlHom w₁ w₂ u) st j).om =
          st.om ++ [rectBinomConv
            (rectGetRow (rectFlowStep dsq (BiQuad.inlHom w₁ w₂ u) st j).g 13)
            (rectGetRow (rectFlowStep dsq (BiQuad.inlHom w₁ w₂ u) st j).g 6) (j + 1)] := rfl
      rw [hm_om, hs_om]
      exact listBQMajValid_append_singleton homV
        (bqMajValid_binomConv hw1 hw2 (hgNext 13).2 (hgNext 6).2 (j + 1))
    · by_cases he : e < 6
      · have hm_eq : rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).r3 e =
            rectGetRow mst.r3 e ++ [bqMajBinomConv mw1 mw2
              (rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).r2 e)
              (rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).g (11 + e)) (j + 1)] :=
          rectGetRow_map_range 6 (fun e => rectGetRow mst.r3 e ++ [bqMajBinomConv mw1 mw2
            (rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).r2 e)
            (rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).g (11 + e)) (j + 1)]) he
        have hs_eq := rectFlowStep_r3_getRow dsq uB st j he
        rw [hm_eq, hs_eq]
        exact listBQMajValid_append_singleton (hr3V e)
          (bqMajValid_binomConv hw1 hw2 (hr2Next e).2 (hgNext (11 + e)).2 (j + 1))
      · have hlen1 : (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).r3.length = 6 := by
          change ((List.range 6).map _).length = 6; rw [List.length_map, List.length_range]
        have hlen2 := rectFlowStep_r3_length dsq uB st j
        have h1 : rectGetRow (rectMajStep mw1 mw2 mdsq (bqMajInl mu) mst j).r3 e = [] :=
          rectGetRow_eq_nil_of_le _ (by rw [hlen1]; omega)
        have h2 : rectGetRow (rectFlowStep dsq (BiQuad.inlHom w₁ w₂ u) st j).r3 e = [] :=
          rectGetRow_eq_nil_of_le _ (by rw [hlen2]; omega)
        rw [h1, h2]; exact listBQMajValid_nil
  have hsteps : ∀ (n j : ℕ) (mst : RectMajState) (st : RectFlowState (BiQuad R w₁ w₂)),
      StateBQMajValid mst st →
      StateBQMajValid (rectMajSteps mw1 mw2 mdsq (bqMajInl mu) n j mst)
        (rectFlowSteps dsq (BiQuad.inlHom w₁ w₂ u) n j st) := by
    intro n
    induction n with
    | zero => intros _ _ _ h; exact h
    | succ n ih =>
      intro j mst st h
      exact ih (j + 1) _ _ (hstep j mst st h)
  have hK := (hsteps K 0 _ _ hinit).1
  unfold rectPotMaj rectPotScaled rectFlowRun
  exact bqMajValid_add
    (bqMajValid_add
      (bqMajValid_add
        (bqMajValid_add
          (bqMajValid_add ((hK 11).2 k) ((hK 12).2 k))
          ((hK 13).2 k))
        ((hK 14).2 k))
      ((hK 15).2 k))
    ((hK 16).2 k)

/-! ### High-Level `BiQuad` Kronecker Evaluation Wrappers (`ℤ[u]` and `ℤ[u][t]`) -/

def bqMajGen1 : BQMaj := ⟨majZero, ⟨1, 1⟩, majZero, majZero⟩
def bqMajGen2 : BQMaj := ⟨majZero, majZero, ⟨1, 1⟩, majZero⟩

lemma bqMajValid_gen1 {R : Type*} [CommRing R] [HasPolyMajorant R] (w₁ w₂ : R) :
    BQMajValid bqMajGen1 (BiQuad.gen1 w₁ w₂) :=
  ⟨HasPolyMajorant.valid_zero, HasPolyMajorant.valid_one,
   HasPolyMajorant.valid_zero, HasPolyMajorant.valid_zero⟩

lemma bqMajValid_gen2 {R : Type*} [CommRing R] [HasPolyMajorant R] (w₁ w₂ : R) :
    BQMajValid bqMajGen2 (BiQuad.gen2 w₁ w₂) :=
  ⟨HasPolyMajorant.valid_zero, HasPolyMajorant.valid_zero,
   HasPolyMajorant.valid_one, HasPolyMajorant.valid_zero⟩

lemma bqMajValid_zero_pub {R : Type*} [CommRing R] [HasPolyMajorant R] (w₁ w₂ : R) :
    BQMajValid bqMajZero (0 : BiQuad R w₁ w₂) := bqMajValid_zero

lemma bqMajValid_inl_pub {R : Type*} [CommRing R] [HasPolyMajorant R] (w₁ w₂ : R)
    {p : MajPair} {r : R} (hr : HasPolyMajorant.Valid p r) :
    BQMajValid (bqMajInl p) (BiQuad.inlHom w₁ w₂ r) := bqMajValid_inl hr

noncomputable def listBQ1 (w₁ w₂ : Polynomial ℤ) (a0 a1 a2 a3 : List ℤ) :
    BiQuad (Polynomial ℤ) w₁ w₂ :=
  ⟨listToPolyInt a0, listToPolyInt a1, listToPolyInt a2, listToPolyInt a3⟩

def evalListBQ1 (w₁ w₂ B : ℤ) (a0 a1 a2 a3 : List ℤ) : BiQuad ℤ w₁ w₂ :=
  ⟨evalListInt B a0, evalListInt B a1, evalListInt B a2, evalListInt B a3⟩

def listBQ1Maj (a0 a1 a2 a3 : List ℤ) : BQMaj :=
  ⟨listPoly1Maj a0, listPoly1Maj a1, listPoly1Maj a2, listPoly1Maj a3⟩

lemma bqMajValid_listBQ1 (w₁ w₂ : Polynomial ℤ) (a0 a1 a2 a3 : List ℤ) :
    BQMajValid (listBQ1Maj a0 a1 a2 a3) (listBQ1 w₁ w₂ a0 a1 a2 a3) :=
  ⟨poly1MajValid_listToPolyInt a0, poly1MajValid_listToPolyInt a1,
   poly1MajValid_listToPolyInt a2, poly1MajValid_listToPolyInt a3⟩

lemma mapHom_eval_listBQ1 (w₁ w₂ : Polynomial ℤ) (B : ℤ) (a0 a1 a2 a3 : List ℤ) :
    BiQuad.mapHom (Polynomial.evalRingHom B) w₁ w₂ (listBQ1 w₁ w₂ a0 a1 a2 a3) =
      evalListBQ1 ((Polynomial.evalRingHom B) w₁) ((Polynomial.evalRingHom B) w₂) B a0 a1 a2 a3 := by
  ext <;> exact eval_listToPolyInt B _

noncomputable def listBQ2 (w₁ w₂ : Polynomial (Polynomial ℤ))
    (a0 a1 a2 a3 : List (List ℤ)) : BiQuad (Polynomial (Polynomial ℤ)) w₁ w₂ :=
  ⟨listToPolyInt2 a0, listToPolyInt2 a1, listToPolyInt2 a2, listToPolyInt2 a3⟩

def evalListBQ2 (w₁ w₂ B Bt : ℤ) (a0 a1 a2 a3 : List (List ℤ)) : BiQuad ℤ w₁ w₂ :=
  ⟨evalListInt2 B Bt a0, evalListInt2 B Bt a1, evalListInt2 B Bt a2, evalListInt2 B Bt a3⟩

def listBQ2Maj (d : ℕ) (a0 a1 a2 a3 : List (List ℤ)) : BQMaj :=
  ⟨listPoly2Maj d a0, listPoly2Maj d a1, listPoly2Maj d a2, listPoly2Maj d a3⟩

lemma bqMajValid_listBQ2 (w₁ w₂ : Polynomial (Polynomial ℤ)) (d : ℕ) (hd : 0 < d)
    (a0 a1 a2 a3 : List (List ℤ))
    (h0 : (a0.all (fun r => decide (r.length ≤ d))) = true)
    (h1 : (a1.all (fun r => decide (r.length ≤ d))) = true)
    (h2 : (a2.all (fun r => decide (r.length ≤ d))) = true)
    (h3 : (a3.all (fun r => decide (r.length ≤ d))) = true) :
    BQMajValid (listBQ2Maj d a0 a1 a2 a3) (listBQ2 w₁ w₂ a0 a1 a2 a3) :=
  ⟨poly2MajValid_listToPolyInt2 a0 d hd h0,
   poly2MajValid_listToPolyInt2 a1 d hd h1,
   poly2MajValid_listToPolyInt2 a2 d hd h2,
   poly2MajValid_listToPolyInt2 a3 d hd h3⟩

lemma mapHom_eval2_listBQ2 (w₁ w₂ : Polynomial (Polynomial ℤ)) (B Bt : ℤ)
    (a0 a1 a2 a3 : List (List ℤ)) :
    BiQuad.mapHom (Polynomial.eval₂RingHom (Polynomial.evalRingHom B) Bt) w₁ w₂
      (listBQ2 w₁ w₂ a0 a1 a2 a3) =
    evalListBQ2
      ((Polynomial.eval₂RingHom (Polynomial.evalRingHom B) Bt) w₁)
      ((Polynomial.eval₂RingHom (Polynomial.evalRingHom B) Bt) w₂)
      B Bt a0 a1 a2 a3 := by
  ext <;> exact eval2_listToPolyInt2 B Bt _

def checkFastPotScaledSpecs (w₁ w₂ dsq u : ℤ) (b c p q : BiQuad ℤ w₁ w₂) (K : ℕ)
    (specs : List (ℕ × BiQuad ℤ w₁ w₂)) : Bool :=
  strictListBQK (fastPotScaledListBQ w₁ w₂ dsq u b c p q K) (fun xs =>
    specs.all (fun sp => xs.getD sp.1 0 == sp.2))

theorem checkFastPotScaledSpecs_sound {R : Type*} [CommRing R] (φ : R →+* ℤ)
    (w₁ w₂ dsq u : R) (b c p q : BiQuad R w₁ w₂) (K : ℕ)
    (specs : List (ℕ × BiQuad ℤ (φ w₁) (φ w₂)))
    (hchk : checkFastPotScaledSpecs (φ w₁) (φ w₂) (φ dsq) (φ u)
      (BiQuad.mapHom φ w₁ w₂ b) (BiQuad.mapHom φ w₁ w₂ c)
      (BiQuad.mapHom φ w₁ w₂ p) (BiQuad.mapHom φ w₁ w₂ q) K specs = true)
    {k : ℕ} {tgt : BiQuad ℤ (φ w₁) (φ w₂)}
    (hmem : (k, tgt) ∈ specs) (hk : k ≤ K) :
    BiQuad.mapHom φ w₁ w₂
      (rectPotScaled (BiQuad.inlHom w₁ w₂ dsq) (BiQuad.inlHom w₁ w₂ u) b c p q K k) = tgt := by
  unfold checkFastPotScaledSpecs at hchk
  rw [strictListBQK_eq] at hchk
  have hsp : (fastPotScaledListBQ (φ w₁) (φ w₂) (φ dsq) (φ u)
      (BiQuad.mapHom φ w₁ w₂ b) (BiQuad.mapHom φ w₁ w₂ c)
      (BiQuad.mapHom φ w₁ w₂ p) (BiQuad.mapHom φ w₁ w₂ q) K).getD k 0 = tgt :=
    beq_iff_eq.mp (List.all_eq_true.mp hchk (k, tgt) hmem)
  rw [fastPotScaledListBQ_getD_eq _ _ _ _ _ _ _ _ hk] at hsp
  have hinl : ∀ r : R, BiQuad.inlHom (φ w₁) (φ w₂) (φ r) =
      BiQuad.mapHom φ w₁ w₂ (BiQuad.inlHom w₁ w₂ r) := by
    intro r; ext <;> simp
  rw [hinl dsq, hinl u, ← map_rectPotScaled (BiQuad.mapHom φ w₁ w₂)] at hsp
  exact hsp

def bqMajBound1OK (mx my : BQMaj) (B : ℤ) : Bool :=
  decide (2 * (mx.p0.m + my.p0.m) < B) &&
  decide (2 * (mx.p1.m + my.p1.m) < B) &&
  decide (2 * (mx.p2.m + my.p2.m) < B) &&
  decide (2 * (mx.p3.m + my.p3.m) < B)

theorem bqPoly1_eq_of_eval {w₁ w₂ : Polynomial ℤ}
    {mx my : BQMaj} {x y : BiQuad (Polynomial ℤ) w₁ w₂}
    (hx : BQMajValid mx x) (hy : BQMajValid my y) {B : ℤ}
    (hbnd : bqMajBound1OK mx my B = true)
    (hev : BiQuad.mapHom (Polynomial.evalRingHom B) w₁ w₂ x =
      BiQuad.mapHom (Polynomial.evalRingHom B) w₁ w₂ y) :
    x = y := by
  unfold bqMajBound1OK at hbnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
  rcases hbnd with ⟨⟨⟨hB0, hB1⟩, hB2⟩, hB3⟩
  apply BiQuad.ext
  · exact polyInt_eq_of_kronecker hx.1.1 hy.1.1 hB0
      (poly1MajValid_to_polyCoeffBound hx.1) (poly1MajValid_to_polyCoeffBound hy.1)
      (congrArg BiQuad.c0 hev : x.c0.eval B = y.c0.eval B)
  · exact polyInt_eq_of_kronecker hx.2.1.1 hy.2.1.1 hB1
      (poly1MajValid_to_polyCoeffBound hx.2.1) (poly1MajValid_to_polyCoeffBound hy.2.1)
      (congrArg BiQuad.c1 hev : x.c1.eval B = y.c1.eval B)
  · exact polyInt_eq_of_kronecker hx.2.2.1.1 hy.2.2.1.1 hB2
      (poly1MajValid_to_polyCoeffBound hx.2.2.1) (poly1MajValid_to_polyCoeffBound hy.2.2.1)
      (congrArg BiQuad.c2 hev : x.c2.eval B = y.c2.eval B)
  · exact polyInt_eq_of_kronecker hx.2.2.2.1 hy.2.2.2.1 hB3
      (poly1MajValid_to_polyCoeffBound hx.2.2.2) (poly1MajValid_to_polyCoeffBound hy.2.2.2)
      (congrArg BiQuad.c3 hev : x.c3.eval B = y.c3.eval B)

def bqMajBound2OK (mx my : BQMaj) (D : ℕ) (B : ℤ) : Bool :=
  decide (0 < D) &&
  decide (mx.p0.d ≤ D) && decide (my.p0.d ≤ D) &&
  decide (mx.p1.d ≤ D) && decide (my.p1.d ≤ D) &&
  decide (mx.p2.d ≤ D) && decide (my.p2.d ≤ D) &&
  decide (mx.p3.d ≤ D) && decide (my.p3.d ≤ D) &&
  bqMajBound1OK mx my B

theorem bqPoly2_eq_of_eval2 {w₁ w₂ : Polynomial (Polynomial ℤ)}
    {mx my : BQMaj} {x y : BiQuad (Polynomial (Polynomial ℤ)) w₁ w₂}
    (hx : BQMajValid mx x) (hy : BQMajValid my y) {D : ℕ} {B : ℤ}
    (hbnd : bqMajBound2OK mx my D B = true)
    (hev : BiQuad.mapHom (Polynomial.eval₂RingHom (Polynomial.evalRingHom B) (B ^ D)) w₁ w₂ x =
      BiQuad.mapHom (Polynomial.eval₂RingHom (Polynomial.evalRingHom B) (B ^ D)) w₁ w₂ y) :
    x = y := by
  unfold bqMajBound2OK bqMajBound1OK at hbnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
  rcases hbnd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hd0x⟩, hd0y⟩, hd1x⟩, hd1y⟩, hd2x⟩, hd2y⟩, hd3x⟩, hd3y⟩,
    ⟨⟨⟨hB0, hB1⟩, hB2⟩, hB3⟩⟩
  apply BiQuad.ext
  · exact polyInt2_eq_of_kronecker hD hx.1.1 hy.1.1 hB0
      (poly2MajValid_to_poly2CoeffBound hx.1 hd0x)
      (poly2MajValid_to_poly2CoeffBound hy.1 hd0y)
      (congrArg BiQuad.c0 hev :
        Polynomial.eval₂ (Polynomial.evalRingHom B) (B ^ D) x.c0 =
          Polynomial.eval₂ (Polynomial.evalRingHom B) (B ^ D) y.c0)
  · exact polyInt2_eq_of_kronecker hD hx.2.1.1 hy.2.1.1 hB1
      (poly2MajValid_to_poly2CoeffBound hx.2.1 hd1x)
      (poly2MajValid_to_poly2CoeffBound hy.2.1 hd1y)
      (congrArg BiQuad.c1 hev :
        Polynomial.eval₂ (Polynomial.evalRingHom B) (B ^ D) x.c1 =
          Polynomial.eval₂ (Polynomial.evalRingHom B) (B ^ D) y.c1)
  · exact polyInt2_eq_of_kronecker hD hx.2.2.1.1 hy.2.2.1.1 hB2
      (poly2MajValid_to_poly2CoeffBound hx.2.2.1 hd2x)
      (poly2MajValid_to_poly2CoeffBound hy.2.2.1 hd2y)
      (congrArg BiQuad.c2 hev :
        Polynomial.eval₂ (Polynomial.evalRingHom B) (B ^ D) x.c2 =
          Polynomial.eval₂ (Polynomial.evalRingHom B) (B ^ D) y.c2)
  · exact polyInt2_eq_of_kronecker hD hx.2.2.2.1 hy.2.2.2.1 hB3
      (poly2MajValid_to_poly2CoeffBound hx.2.2.2 hd3x)
      (poly2MajValid_to_poly2CoeffBound hy.2.2.2 hd3y)
      (congrArg BiQuad.c3 hev :
        Polynomial.eval₂ (Polynomial.evalRingHom B) (B ^ D) x.c3 =
          Polynomial.eval₂ (Polynomial.evalRingHom B) (B ^ D) y.c3)

/-! ## 4. Exact `Saari.EqualMassJetFlow` Bridge at `unitRectConfig u` (`u ∈ Ioo 0 1`) -/

lemma jetFrameAxis_unitRectConfig {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    jetFrameAxis (unitRectConfig u) = Complex.I := by
  have hu0 : 0 < u := hu.1
  have h1pu2 : 0 < 1 + u ^ 2 := by positivity
  have hsub : unitRectConfig u 0 - unitRectConfig u 3 =
      (((2 * u) / (1 + u ^ 2) : ℝ) : ℂ) * Complex.I := by
    dsimp only [unitRectConfig]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr h1pu2.ne']
    ring
  have hpos : 0 < (2 * u) / (1 + u ^ 2) := by positivity
  have hnorm : ‖unitRectConfig u 0 - unitRectConfig u 3‖ = (2 * u) / (1 + u ^ 2) := by
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  unfold jetFrameAxis
  rw [hnorm, hsub, ← mul_assoc]
  have hinv : ((((2 * u) / (1 + u ^ 2))⁻¹ : ℝ) : ℂ) * (((2 * u) / (1 + u ^ 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  rw [hinv, one_mul]

lemma jetShapeVecC_unitRectConfig {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    jetShapeVecC (unitRectConfig u) 0 = (((2 * u) / (1 + u ^ 2) : ℝ) : ℂ) ∧
    jetShapeVecC (unitRectConfig u) 1 = (((2 * u) / (1 + u ^ 2) : ℝ) : ℂ) ∧
    jetShapeVecC (unitRectConfig u) 2 = (((1 - u ^ 2) / (1 + u ^ 2) : ℝ) : ℂ) ∧
    jetShapeVecC (unitRectConfig u) 3 = 0 ∧
    jetShapeVecC (unitRectConfig u) 4 = (((1 - u ^ 2) / (1 + u ^ 2) : ℝ) : ℂ) ∧
    jetShapeVecC (unitRectConfig u) 5 = (((1 + u ^ 2) / (1 - u ^ 2) : ℝ) : ℂ) ∧
    jetShapeVecC (unitRectConfig u) 6 = 1 ∧
    jetShapeVecC (unitRectConfig u) 7 = (((1 + u ^ 2) / (2 * u) : ℝ) : ℂ) ∧
    jetShapeVecC (unitRectConfig u) 8 = (((1 + u ^ 2) / (2 * u) : ℝ) : ℂ) ∧
    jetShapeVecC (unitRectConfig u) 9 = 1 ∧
    jetShapeVecC (unitRectConfig u) 10 = (((1 + u ^ 2) / (1 - u ^ 2) : ℝ) : ℂ) := by
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have hx : 0 < 1 - u ^ 2 := by nlinarith
  have hd : 0 < 1 + u ^ 2 := by positivity
  have hax := jetFrameAxis_unitRectConfig hu
  have hnorm_eq : ∀ (a b : ℝ), ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    rw [← dotC_self_eq_norm_sq, dotC]
    simp; ring
  have hd10 : ‖unitRectConfig u 1 - unitRectConfig u 0‖ = (1 - u ^ 2) / (1 + u ^ 2) := by
    have h1 : unitRectConfig u 1 - unitRectConfig u 0 =
        ((-(1 - u ^ 2) / (1 + u ^ 2) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
      dsimp [unitRectConfig]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hd.ne']; ring
    have hsq : ‖unitRectConfig u 1 - unitRectConfig u 0‖ ^ 2 = ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 := by
      rw [h1, hnorm_eq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hd20 : ‖unitRectConfig u 2 - unitRectConfig u 0‖ = 1 := by
    have h1 : unitRectConfig u 2 - unitRectConfig u 0 =
        ((-(1 - u ^ 2) / (1 + u ^ 2) : ℝ) : ℂ) + ((-(2 * u) / (1 + u ^ 2) : ℝ) : ℂ) * Complex.I := by
      dsimp [unitRectConfig]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hd.ne']; ring
    have hsq : ‖unitRectConfig u 2 - unitRectConfig u 0‖ ^ 2 = 1 ^ 2 := by
      rw [h1, hnorm_eq]; field_simp [hd.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hd30 : ‖unitRectConfig u 3 - unitRectConfig u 0‖ = (2 * u) / (1 + u ^ 2) := by
    have h1 : unitRectConfig u 3 - unitRectConfig u 0 =
        ((0 : ℝ) : ℂ) + ((-(2 * u) / (1 + u ^ 2) : ℝ) : ℂ) * Complex.I := by
      dsimp [unitRectConfig]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hd.ne']; ring
    have hsq : ‖unitRectConfig u 3 - unitRectConfig u 0‖ ^ 2 = ((2 * u) / (1 + u ^ 2)) ^ 2 := by
      rw [h1, hnorm_eq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hd21 : ‖unitRectConfig u 2 - unitRectConfig u 1‖ = (2 * u) / (1 + u ^ 2) := by
    have h1 : unitRectConfig u 2 - unitRectConfig u 1 =
        ((0 : ℝ) : ℂ) + ((-(2 * u) / (1 + u ^ 2) : ℝ) : ℂ) * Complex.I := by
      dsimp [unitRectConfig]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hd.ne']; ring
    have hsq : ‖unitRectConfig u 2 - unitRectConfig u 1‖ ^ 2 = ((2 * u) / (1 + u ^ 2)) ^ 2 := by
      rw [h1, hnorm_eq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hd31 : ‖unitRectConfig u 3 - unitRectConfig u 1‖ = 1 := by
    have h1 : unitRectConfig u 3 - unitRectConfig u 1 =
        (((1 - u ^ 2) / (1 + u ^ 2) : ℝ) : ℂ) + ((-(2 * u) / (1 + u ^ 2) : ℝ) : ℂ) * Complex.I := by
      dsimp [unitRectConfig]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hd.ne']; ring
    have hsq : ‖unitRectConfig u 3 - unitRectConfig u 1‖ ^ 2 = 1 ^ 2 := by
      rw [h1, hnorm_eq]; field_simp [hd.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hd32 : ‖unitRectConfig u 3 - unitRectConfig u 2‖ = (1 - u ^ 2) / (1 + u ^ 2) := by
    have h1 : unitRectConfig u 3 - unitRectConfig u 2 =
        (((1 - u ^ 2) / (1 + u ^ 2) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
      dsimp [unitRectConfig]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hd.ne']; ring
    have hsq : ‖unitRectConfig u 3 - unitRectConfig u 2‖ ^ 2 = ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 := by
      rw [h1, hnorm_eq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [jetShapeVecC]; rw [norm_sub_rev, hd30]
  · dsimp [jetShapeVecC]; rw [hax]; congr 1; dsimp [unitRectConfig, dotC]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    field_simp [hd.ne']; ring
  · dsimp [jetShapeVecC]; rw [hax]; congr 1; dsimp [unitRectConfig, wedgeC]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    field_simp [hd.ne']; ring
  · dsimp [jetShapeVecC]; rw [hax]; dsimp [unitRectConfig, dotC]; simp
  · dsimp [jetShapeVecC]; rw [hax]; congr 1; dsimp [unitRectConfig, wedgeC]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    field_simp [hd.ne']; ring
  · dsimp [jetShapeVecC]; rw [hd10, ← Complex.ofReal_inv, inv_div]
  · dsimp [jetShapeVecC]; rw [hd20, Complex.ofReal_one, inv_one]
  · dsimp [jetShapeVecC]; rw [hd30, ← Complex.ofReal_inv, inv_div]
  · dsimp [jetShapeVecC]; rw [hd21, ← Complex.ofReal_inv, inv_div]
  · dsimp [jetShapeVecC]; rw [hd31, Complex.ofReal_one, inv_one]
  · dsimp [jetShapeVecC]; rw [hd32, ← Complex.ofReal_inv, inv_div]

noncomputable def rectScaleL (u : ℝ) : ℂ :=
  ((Real.sqrt (2 * (1 + u ^ 2)) : ℝ) : ℂ)

lemma rectScaleL_ne_zero (u : ℝ) : rectScaleL u ≠ 0 := by
  unfold rectScaleL
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'

lemma rectScaleL_sq (u : ℝ) : rectScaleL u ^ 2 = ((2 * (1 + u ^ 2) : ℝ) : ℂ) := by
  unfold rectScaleL
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]

/-- Symmetry-adapted 6-parameter complex velocity vector `v : Fin 6 → ℂ` at `unitRectConfig u`. -/
noncomputable def rectVelVec (u : ℝ) (a d b c p q : ℂ) : Fin 6 → ℂ
  | 0 => rectScaleL u * (4 * (u : ℂ) * d + 2 * q)
  | 1 => rectScaleL u * (-(4 * (u : ℂ) * b + 2 * p))
  | 2 => rectScaleL u * (-2 * (1 - (u : ℂ) ^ 2) * c + 4 * (u : ℂ) * d)
  | 3 => rectScaleL u * (2 * (1 - (u : ℂ) ^ 2) * a - 4 * (u : ℂ) * b)
  | 4 => rectScaleL u * (-2 * (1 - (u : ℂ) ^ 2) * c + 2 * q)
  | 5 => rectScaleL u * (2 * (1 - (u : ℂ) ^ 2) * a - 2 * p)

lemma exists_rectVelVec_params {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (v : Fin 6 → ℂ) :
    ∃ a d b c p q : ℂ,
      v = rectVelVec u a d b c p q ∧
      (v ≠ 0 ↔ (a ≠ 0 ∨ d ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ p ≠ 0 ∨ q ≠ 0)) := by
  have hsL := rectScaleL_ne_zero u
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  have hx0 : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by
    have : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith [hu.1, hu.2]
    simpa using Complex.ofReal_ne_zero.mpr this
  let w : Fin 6 → ℂ := fun i => v i / rectScaleL u
  let q_p : ℂ := (w 0 - w 2 + w 4) / 4
  let d_p : ℂ := (w 0 - 2 * q_p) / (4 * (u : ℂ))
  let c_p : ℂ := (2 * q_p - w 4) / (2 * (1 - (u : ℂ) ^ 2))
  let p_p : ℂ := (-w 1 + w 3 - w 5) / 4
  let b_p : ℂ := (-w 1 - 2 * p_p) / (4 * (u : ℂ))
  let a_p : ℂ := (w 5 + 2 * p_p) / (2 * (1 - (u : ℂ) ^ 2))
  have hv_eq : v = rectVelVec u a_p d_p b_p c_p p_p q_p := by
    funext i
    fin_cases i <;>
      (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rectVelVec,
         a_p, d_p, b_p, c_p, p_p, q_p, w]
       field_simp [hsL, hu0, hx0]
       ring)
  refine ⟨a_p, d_p, b_p, c_p, p_p, q_p, hv_eq, ?_⟩
  constructor
  · intro hvne
    by_contra hall
    push_neg at hall
    rcases hall with ⟨ha, hd, hb, hc, hp, hq⟩
    apply hvne
    rw [hv_eq, ha, hd, hb, hc, hp, hq]
    funext i; fin_cases i <;> simp [rectVelVec]
  · intro hsome hv0
    have hve : ∀ i, rectVelVec u a_p d_p b_p c_p p_p q_p i = 0 := by
      intro i; rw [← hv_eq, hv0]; rfl
    have hw0 : ∀ i, w i = 0 := by
      intro i; dsimp [w]; rw [hv0]; simp
    have hq0 : q_p = 0 := by dsimp [q_p]; simp [hw0]
    have hd0 : d_p = 0 := by dsimp [d_p]; simp [hw0, hq0]
    have hc0 : c_p = 0 := by dsimp [c_p]; simp [hw0, hq0]
    have hp0 : p_p = 0 := by dsimp [p_p]; simp [hw0]
    have hb0 : b_p = 0 := by dsimp [b_p]; simp [hw0, hp0]
    have ha0 : a_p = 0 := by dsimp [a_p]; simp [hw0, hp0]
    rcases hsome with h | h | h | h | h | h
    · exact h ha0
    · exact h hd0
    · exact h hb0
    · exact h hc0
    · exact h hp0
    · exact h hq0

/-! ### Direct `splitJet17Hom` Evaluator via `eval₂Hom` -/

noncomputable def splitEvalVec17 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) (m : Fin 17) : ℂ :=
  if _ : m.val < 5 then s ⟨m.val, by omega⟩
  else if _ : m.val < 11 then v ⟨m.val - 5, by omega⟩
  else s ⟨m.val - 6, by omega⟩

@[simp] private lemma splitEvalVec17_0 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 0 = s 0 := rfl
@[simp] private lemma splitEvalVec17_1 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 1 = s 1 := rfl
@[simp] private lemma splitEvalVec17_2 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 2 = s 2 := rfl
@[simp] private lemma splitEvalVec17_3 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 3 = s 3 := rfl
@[simp] private lemma splitEvalVec17_4 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 4 = s 4 := rfl
@[simp] private lemma splitEvalVec17_5 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 5 = v 0 := rfl
@[simp] private lemma splitEvalVec17_6 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 6 = v 1 := rfl
@[simp] private lemma splitEvalVec17_7 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 7 = v 2 := rfl
@[simp] private lemma splitEvalVec17_8 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 8 = v 3 := rfl
@[simp] private lemma splitEvalVec17_9 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 9 = v 4 := rfl
@[simp] private lemma splitEvalVec17_10 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 10 = v 5 := rfl
@[simp] private lemma splitEvalVec17_11 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 11 = s 5 := rfl
@[simp] private lemma splitEvalVec17_12 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 12 = s 6 := rfl
@[simp] private lemma splitEvalVec17_13 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 13 = s 7 := rfl
@[simp] private lemma splitEvalVec17_14 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 14 = s 8 := rfl
@[simp] private lemma splitEvalVec17_15 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 15 = s 9 := rfl
@[simp] private lemma splitEvalVec17_16 (s : Fin 11 → ℂ) (v : Fin 6 → ℂ) : splitEvalVec17 s v 16 = s 10 := rfl

lemma aeval_map_splitJet17Hom_eq_eval₂Hom (s : Fin 11 → ℂ) (v : Fin 6 → ℂ)
    (P : MvPolynomial (Fin 17) ℝ) :
    MvPolynomial.aeval v
      (MvPolynomial.map (MvPolynomial.aeval s).toRingHom (splitJet17Hom P)) =
    MvPolynomial.eval₂Hom Complex.ofRealHom (splitEvalVec17 s v) P := by
  let lhs : MvPolynomial (Fin 17) ℝ →+* ℂ :=
    (MvPolynomial.aeval v).toRingHom.comp
      ((MvPolynomial.map (MvPolynomial.aeval s).toRingHom).comp splitJet17Hom)
  let rhs : MvPolynomial (Fin 17) ℝ →+* ℂ :=
    MvPolynomial.eval₂Hom Complex.ofRealHom (splitEvalVec17 s v)
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r
      dsimp only [lhs, rhs, RingHom.comp_apply]
      unfold splitJet17Hom
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      simp
    · intro m
      dsimp only [lhs, rhs, RingHom.comp_apply]
      unfold splitJet17Hom
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      fin_cases m <;> simp [splitJet17Var, splitEvalVec17]
  exact DFunLike.congr_fun heq P

lemma aeval_shapePotential11_unitRect {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    MvPolynomial.aeval (jetShapeVecC (unitRectConfig u)) shapePotential11 =
      (((2 * (1 + u ^ 2) / (1 - u ^ 2) + (1 + u ^ 2) / u + 2 : ℝ)) : ℂ) := by
  obtain ⟨_, _, _, _, _, h5, h6, h7, h8, h9, h10⟩ := jetShapeVecC_unitRectConfig hu
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  have hx0 : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by
    have : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith [hu.1, hu.2]
    simpa using Complex.ofReal_ne_zero.mpr this
  unfold shapePotential11
  simp only [map_add, MvPolynomial.aeval_X, h5, h6, h7, h8, h9, h10]
  push_cast
  field_simp [hu0, hx0]
  ring

lemma aeval_shapePotential11_unitRect_ne_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    MvPolynomial.aeval (jetShapeVecC (unitRectConfig u)) shapePotential11 ≠ 0 := by
  rw [aeval_shapePotential11_unitRect hu]
  have hu0 : 0 < u := hu.1
  have hx : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-! ### Order `k = 1` Linear Velocity Elimination (`a = 0 ∧ d = 0`) -/

lemma homogPotPoly_one_eq :
    homogPotPoly 1 = splitJet17Hom (jetPotDeriv 1) := by
  have hsum := splitJet17Hom_sum_homogeneousComponents (hasVelParityBound_jetPotDeriv 1)
  unfold homogPotPoly
  have hr : (1 : ℕ) / 2 = 0 := rfl
  rw [hr] at hsum ⊢
  simpa using hsum.symm

lemma homogeneousComponent_one_jetPotDeriv_one :
    MvPolynomial.homogeneousComponent 1 (splitJet17Hom (jetPotDeriv 1)) =
      splitJet17Hom (jetPotDeriv 1) := by
  have hsum := splitJet17Hom_sum_homogeneousComponents (hasVelParityBound_jetPotDeriv 1)
  have hr : (1 : ℕ) / 2 = 0 := rfl
  rw [hr] at hsum
  simpa using hsum.symm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 32000 in
private lemma fin_sum_univ_17 {M : Type*} [AddCommMonoid M] (f : Fin 17 → M) :
    (∑ m : Fin 17, f m) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
        f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

theorem rect_ad_zero_of_first_jet {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hnsq : u ^ 2 + 2 * u - 1 ≠ 0) {a d b c p q : ℂ}
    (hI1 : MvPolynomial.aeval (rectVelVec u a d b c p q)
      (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (unitRectConfig u))).toRingHom
        (splitJet17Hom (jetInertiaDeriv 1))) = 0)
    (hU1 : MvPolynomial.aeval (rectVelVec u a d b c p q)
      (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (unitRectConfig u))).toRingHom
        (splitJet17Hom (jetPotDeriv 1))) = 0) :
    a = 0 ∧ d = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := jetShapeVecC_unitRectConfig hu
  have hsL := rectScaleL_ne_zero u
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  have hx0 : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by
    have : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith [hu.1, hu.2]
    simpa using Complex.ofReal_ne_zero.mpr this
  have hd0 : (1 : ℂ) + (u : ℂ) ^ 2 ≠ 0 := by
    have : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    simpa using Complex.ofReal_ne_zero.mpr this
  rw [aeval_map_splitJet17Hom_eq_eval₂Hom] at hI1 hU1
  have hiner1 : jetInertiaDeriv 1 =
      MvPolynomial.pderiv 0 jetInertia17 * jetFlow17 0 +
      MvPolynomial.pderiv 1 jetInertia17 * jetFlow17 1 +
      MvPolynomial.pderiv 2 jetInertia17 * jetFlow17 2 +
      MvPolynomial.pderiv 3 jetInertia17 * jetFlow17 3 +
      MvPolynomial.pderiv 4 jetInertia17 * jetFlow17 4 := by
    dsimp only [jetInertiaDeriv, polyLieDeriv]
    rw [fin_sum_univ_17]
    have hp : ∀ m : Fin 17, 5 ≤ m.val → MvPolynomial.pderiv m jetInertia17 = 0 := by
      intro m hm
      unfold jetInertia17
      fin_cases m <;> first | (dsimp at hm; omega) |
        simp [Fin.sum_univ_six, sqDistPair, Matrix.cons_val, jetPos1, jetPos2,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [hp 5 (by norm_num), hp 6 (by norm_num), hp 7 (by norm_num), hp 8 (by norm_num),
        hp 9 (by norm_num), hp 10 (by norm_num), hp 11 (by norm_num), hp 12 (by norm_num),
        hp 13 (by norm_num), hp 14 (by norm_num), hp 15 (by norm_num), hp 16 (by norm_num)]
    ring
  have hI1_calc : MvPolynomial.eval₂Hom Complex.ofRealHom
      (splitEvalVec17 (jetShapeVecC (unitRectConfig u)) (rectVelVec u a d b c p q))
      (jetInertiaDeriv 1) =
      rectScaleL u * (16 / ((1 : ℂ) + (u : ℂ) ^ 2)) *
        ((((1 - u ^ 2) ^ 2 : ℝ) : ℂ) * a + (((2 * u) ^ 2 : ℝ) : ℂ) * d) := by
    rw [hiner1]
    unfold jetInertia17
    simp only [Fin.sum_univ_six, sqDistPair, Matrix.cons_val, jetPos1, jetPos2,
      map_add, map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
      map_zero, Pi.single_apply]
    simp only [jetFlow17, jetOmega,
      map_add, map_sub, map_mul, map_neg, map_pow, map_zero, map_one, map_ofNat, map_natCast,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, Complex.ofRealHom_eq_coe,
      Fin.isValue, ↓reduceIte, Fin.reduceEq,
      splitEvalVec17_0, splitEvalVec17_1, splitEvalVec17_2, splitEvalVec17_3,
      splitEvalVec17_4, splitEvalVec17_5, splitEvalVec17_6, splitEvalVec17_7, splitEvalVec17_8,
      splitEvalVec17_9, splitEvalVec17_10, splitEvalVec17_11, splitEvalVec17_12, splitEvalVec17_13,
      splitEvalVec17_14, splitEvalVec17_15, splitEvalVec17_16,
      rectVelVec, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    push_cast
    field_simp [hd0]
    ring
  rw [hI1_calc] at hI1
  have h16_ne : rectScaleL u * (16 / ((1 : ℂ) + (u : ℂ) ^ 2)) ≠ 0 :=
    mul_ne_zero hsL (div_ne_zero (by norm_num) hd0)
  have h_lin1 : (((1 - u ^ 2) ^ 2 : ℝ) : ℂ) * a + (((2 * u) ^ 2 : ℝ) : ℂ) * d = 0 :=
    (mul_eq_zero.mp hI1).resolve_left h16_ne
  -- Evaluate `jetPotDeriv 1`:
  have hpot1 : jetPotDeriv 1 =
      jetRecipDeriv 0 1 + jetRecipDeriv 0 2 + jetRecipDeriv 0 3 +
        jetRecipDeriv 1 2 + jetRecipDeriv 1 3 + jetRecipDeriv 2 3 := by
    dsimp only [jetPotDeriv, polyLieDeriv]
    rw [fin_sum_univ_17]
    unfold jetPotential6
    simp only [map_add, MvPolynomial.pderiv_X, Pi.single_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, one_mul, zero_mul, add_zero, zero_add]
    rfl
  have hU1_calc : MvPolynomial.eval₂Hom Complex.ofRealHom
      (splitEvalVec17 (jetShapeVecC (unitRectConfig u)) (rectVelVec u a d b c p q))
      (jetPotDeriv 1) =
      (-4 * rectScaleL u * ((1 : ℂ) + (u : ℂ) ^ 2) ^ 2) *
        ((((1 - u ^ 2)⁻¹ : ℝ) : ℂ) * a + (((2 * u)⁻¹ : ℝ) : ℂ) * d +
          ((((1 - u ^ 2) ^ 2 : ℝ) : ℂ) * a + (((2 * u) ^ 2 : ℝ) : ℂ) * d) /
            (((1 + u ^ 2) ^ 3 : ℝ) : ℂ)) := by
    rw [hpot1]
    simp only [jetRecipDeriv, jetRecip, jetRecipIdx,
      jetPos1, jetPos2, jetVel1, jetVel2,
      map_add, map_sub, map_mul, map_neg, map_pow, map_zero, map_one, map_ofNat,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, Complex.ofRealHom_eq_coe,
      Fin.isValue, splitEvalVec17_0, splitEvalVec17_1, splitEvalVec17_2, splitEvalVec17_3,
      splitEvalVec17_4, splitEvalVec17_5, splitEvalVec17_6, splitEvalVec17_7, splitEvalVec17_8,
      splitEvalVec17_9, splitEvalVec17_10, splitEvalVec17_11, splitEvalVec17_12, splitEvalVec17_13,
      splitEvalVec17_14, splitEvalVec17_15, splitEvalVec17_16,
      rectVelVec, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    push_cast
    field_simp [hu0, hx0, hd0]
    ring
  rw [hU1_calc] at hU1
  have h4_ne : -4 * rectScaleL u * ((1 : ℂ) + (u : ℂ) ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hsL) (pow_ne_zero 2 hd0)
  have h_lin3 := (mul_eq_zero.mp hU1).resolve_left h4_ne
  exact rect_linear_velocity_reduction hu hnsq h_lin1 h_lin3

/-! ### Kinetic Quadric & Virial Equation at `a = d = 0` -/

lemma aeval_splitKineticQuad_unitRect_ad_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (b c p q : ℂ) :
    MvPolynomial.aeval (rectVelVec u 0 0 b c p q)
      (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (unitRectConfig u))).toRingHom
        splitKineticQuad) =
      32 * (1 + (u : ℂ) ^ 2) *
        (4 * (u : ℂ) ^ 2 * b ^ 2 + (1 - (u : ℂ) ^ 2) ^ 2 * c ^ 2 + p ^ 2 + q ^ 2) := by
  have _ := hu
  unfold splitKineticQuad
  rw [aeval_map_splitJet17Hom_eq_eval₂Hom]
  unfold jetKineticSum6
  simp only [Fin.sum_univ_six, sqDistPair, Matrix.cons_val, jetVel1, jetVel2,
    map_add, map_sub, map_pow, map_zero, MvPolynomial.eval₂Hom_X',
    Fin.isValue, splitEvalVec17_5, splitEvalVec17_6, splitEvalVec17_7,
    splitEvalVec17_8, splitEvalVec17_9, splitEvalVec17_10, rectVelVec]
  trans (rectScaleL u ^ 2 *
      (16 * (4 * (u : ℂ) ^ 2 * b ^ 2 + (1 - (u : ℂ) ^ 2) ^ 2 * c ^ 2 + p ^ 2 + q ^ 2)))
  · ring
  · rw [rectScaleL_sq u]; push_cast; ring

lemma virial_eq_unitRect_ad_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {b c p q : ℂ}
    (hvir : MvPolynomial.aeval (rectVelVec u 0 0 b c p q)
      (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (unitRectConfig u))).toRingHom
        splitKineticQuad) =
      4 * MvPolynomial.aeval (jetShapeVecC (unitRectConfig u)) shapePotential11) :
    8 * (u : ℂ) * (1 - (u : ℂ) ^ 2) * (1 + (u : ℂ) ^ 2) *
      (4 * (u : ℂ) ^ 2 * b ^ 2 + (1 - (u : ℂ) ^ 2) ^ 2 * c ^ 2 + p ^ 2 + q ^ 2) =
      1 + 4 * (u : ℂ) - (u : ℂ) ^ 4 := by
  rw [aeval_splitKineticQuad_unitRect_ad_zero hu, aeval_shapePotential11_unitRect hu] at hvir
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  have hx0 : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by
    have : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith [hu.1, hu.2]
    simpa using Complex.ofReal_ne_zero.mpr this
  push_cast at hvir
  have hm := congrArg (fun z => (u : ℂ) * (1 - (u : ℂ) ^ 2) / 4 * z) hvir
  have hL : (u : ℂ) * (1 - (u : ℂ) ^ 2) / 4 *
      (32 * (1 + (u : ℂ) ^ 2) *
        (4 * (u : ℂ) ^ 2 * b ^ 2 + (1 - (u : ℂ) ^ 2) ^ 2 * c ^ 2 + p ^ 2 + q ^ 2)) =
      8 * (u : ℂ) * (1 - (u : ℂ) ^ 2) * (1 + (u : ℂ) ^ 2) *
        (4 * (u : ℂ) ^ 2 * b ^ 2 + (1 - (u : ℂ) ^ 2) ^ 2 * c ^ 2 + p ^ 2 + q ^ 2) := by
    ring
  have hR : (u : ℂ) * (1 - (u : ℂ) ^ 2) / 4 *
      (4 * (2 * (1 + (u : ℂ) ^ 2) / (1 - (u : ℂ) ^ 2) + (1 + (u : ℂ) ^ 2) / (u : ℂ) + 2)) =
      1 + 4 * (u : ℂ) - (u : ℂ) ^ 4 := by
    field_simp [hu0, hx0]; ring
  rwa [hL, hR] at hm

/-! ### Higher-Order Truncated Series Bridge (`jetPotDeriv k` -> `rectPotScaled`) -/

private lemma scaledSeries_coeff_mul
    (sL M0 : ℂ) (hsL : sL ≠ 0) (hM0 : M0 ≠ 0)
    (K e₁ e₂ w₁ w₂ : ℕ) (A B : List ℂ) {k : ℕ} (hk : k ≤ K) :
    ((∑ i ∈ Finset.range (K + 1),
        Polynomial.monomial i (sL ^ (3 * i + e₁) / ((i.factorial : ℂ) * M0 ^ (5 * i + w₁)) * rectGetAt A i)) *
     (∑ i ∈ Finset.range (K + 1),
        Polynomial.monomial i (sL ^ (3 * i + e₂) / ((i.factorial : ℂ) * M0 ^ (5 * i + w₂)) * rectGetAt B i))).coeff k =
    sL ^ (3 * k + e₁ + e₂) / ((k.factorial : ℂ) * M0 ^ (5 * k + w₁ + w₂)) * rectBinomConv A B k := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j =>
      (∑ r ∈ Finset.range (K + 1), Polynomial.monomial r
        (sL ^ (3 * r + e₁) / ((r.factorial : ℂ) * M0 ^ (5 * r + w₁)) * rectGetAt A r)).coeff i *
      (∑ r ∈ Finset.range (K + 1), Polynomial.monomial r
        (sL ^ (3 * r + e₂) / ((r.factorial : ℂ) * M0 ^ (5 * r + w₂)) * rectGetAt B r)).coeff j) k]
  rw [rectBinomConv_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hiK : i < K + 1 := by omega
  have hkiK : k - i < K + 1 := by omega
  have hcA : (∑ r ∈ Finset.range (K + 1), Polynomial.monomial r
      (sL ^ (3 * r + e₁) / ((r.factorial : ℂ) * M0 ^ (5 * r + w₁)) * rectGetAt A r)).coeff i =
      sL ^ (3 * i + e₁) / ((i.factorial : ℂ) * M0 ^ (5 * i + w₁)) * rectGetAt A i := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro r _ hri; simp [Polynomial.coeff_monomial, hri]
    · intro hnot; exact absurd (Finset.mem_range.mpr hiK) hnot
  have hcB : (∑ r ∈ Finset.range (K + 1), Polynomial.monomial r
      (sL ^ (3 * r + e₂) / ((r.factorial : ℂ) * M0 ^ (5 * r + w₂)) * rectGetAt B r)).coeff (k - i) =
      sL ^ (3 * (k - i) + e₂) / (((k - i).factorial : ℂ) * M0 ^ (5 * (k - i) + w₂)) *
        rectGetAt B (k - i) := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (k - i)]
    · simp
    · intro r _ hri; simp [Polynomial.coeff_monomial, hri]
    · intro hnot; exact absurd (Finset.mem_range.mpr hkiK) hnot
  rw [hcA, hcB]
  have hchoose_nat : k.choose i * i.factorial * (k - i).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hchoose : (Nat.choose k i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast hchoose_nat
  have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfki : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hexp_s : (3 * i + e₁) + (3 * (k - i) + e₂) = 3 * k + e₁ + e₂ := by omega
  have hexp_M : (5 * i + w₁) + (5 * (k - i) + w₂) = 5 * k + w₁ + w₂ := by omega
  have hs_pow : sL ^ (3 * i + e₁) * sL ^ (3 * (k - i) + e₂) = sL ^ (3 * k + e₁ + e₂) := by
    rw [← pow_add, hexp_s]
  have hM_pow : M0 ^ (5 * i + w₁) * M0 ^ (5 * (k - i) + w₂) = M0 ^ (5 * k + w₁ + w₂) := by
    rw [← pow_add, hexp_M]
  have hM1 : M0 ^ (5 * i + w₁) ≠ 0 := pow_ne_zero _ hM0
  have hM2 : M0 ^ (5 * (k - i) + w₂) ≠ 0 := pow_ne_zero _ hM0
  have hM3 : M0 ^ (5 * k + w₁ + w₂) ≠ 0 := pow_ne_zero _ hM0
  have hchoose_ne : (Nat.choose k i : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hchoose; exact hfk hchoose.symm
  rw [← hchoose, ← hs_pow, ← hM_pow]
  field_simp [hfi, hfki, hchoose_ne, hM1, hM2]

private def RectFlowInvariants {R : Type*} [CommRing R] (dsq u : R) (n : ℕ)
    (st : RectFlowState R) : Prop :=
  (∀ m < 17, (rectGetRow st.g m).length = n + 1) ∧
  st.om.length = n + 1 ∧
  (∀ e < 6, (rectGetRow st.r2 e).length = n + 1) ∧
  (∀ e < 6, (rectGetRow st.r3 e).length = n + 1) ∧
  (∀ i ≤ n, rectGetAt st.om i = rectBinomConv (rectGetRow st.g 13) (rectGetRow st.g 6) i) ∧
  (∀ e < 6, ∀ i ≤ n, rectGetAt (rectGetRow st.r2 e) i =
    rectBinomConv (rectGetRow st.g (11 + e)) (rectGetRow st.g (11 + e)) i) ∧
  (∀ e < 6, ∀ i ≤ n, rectGetAt (rectGetRow st.r3 e) i =
    rectBinomConv (rectGetRow st.r2 e) (rectGetRow st.g (11 + e)) i)

private lemma rectBinomConv_congr {R : Type*} [CommRing R] {A₁ A₂ B₁ B₂ : List R} {k : ℕ}
    (hA : ∀ i ≤ k, rectGetAt A₁ i = rectGetAt A₂ i)
    (hB : ∀ i ≤ k, rectGetAt B₁ i = rectGetAt B₂ i) :
    rectBinomConv A₁ B₁ k = rectBinomConv A₂ B₂ k := by
  rw [rectBinomConv_eq_sum, rectBinomConv_eq_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [hA i (by omega), hB (k - i) (by omega)]

private lemma rectFlowRun_invariants_and_step {R : Type*} [CommRing R]
    (dsq u b c p q : R) (K : ℕ) :
    RectFlowInvariants dsq u K (rectFlowRun dsq u b c p q K) ∧
    (∀ m < 17, rectGetAt (rectGetRow (rectFlowRun dsq u b c p q K).g m) 0 =
      rectGetAt (rectGetRow (rectFlowInit u b c p q).g m) 0) ∧
    ∀ j < K, ∀ m < 17,
      rectGetAt (rectGetRow (rectFlowRun dsq u b c p q K).g m) (j + 1) =
        rectGetAt (rectGetRow (rectFlowStep dsq u (rectFlowRun dsq u b c p q K) j).g m) (K + 1) := by
  -- Prove prefix stability of `rectFlowSteps`:
  have hinit : RectFlowInvariants dsq u 0 (rectFlowInit u b c p q) := by
    have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
    unfold RectFlowInvariants rectFlowInit; dsimp only
    rw [hr6]; dsimp only [List.map]
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm
      have hmc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
          m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 := by omega
      rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro e he
      have hc : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro e he
      have hc : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      rfl
    · intro e he i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have hc : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro e he i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have hc : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  -- Inductively prove `(st_{j+1} extends st_j)` and `RectFlowInvariants`:
  have hstep_inv : ∀ (j : ℕ) (st : RectFlowState R),
      RectFlowInvariants dsq u j st →
      RectFlowInvariants dsq u (j + 1) (rectFlowStep dsq u st j) ∧
      (∀ m < 17, ∀ i ≤ j, rectGetAt (rectGetRow (rectFlowStep dsq u st j).g m) i =
        rectGetAt (rectGetRow st.g m) i) ∧
      (∀ i ≤ j, rectGetAt (rectFlowStep dsq u st j).om i = rectGetAt st.om i) ∧
      (∀ e < 6, ∀ i ≤ j, rectGetAt (rectGetRow (rectFlowStep dsq u st j).r2 e) i =
        rectGetAt (rectGetRow st.r2 e) i) ∧
      (∀ e < 6, ∀ i ≤ j, rectGetAt (rectGetRow (rectFlowStep dsq u st j).r3 e) i =
        rectGetAt (rectGetRow st.r3 e) i) := by
    intro j st ⟨hgl, homl, hr2l, hr3l, homE, hr2E, hr3E⟩
    have hg_pre : ∀ m < 17, ∀ i ≤ j,
        rectGetAt (rectGetRow (rectFlowStep dsq u st j).g m) i = rectGetAt (rectGetRow st.g m) i := by
      intro m hm i hi
      unfold rectFlowStep; dsimp only
      rw [rectGetRow_map_range 17 _ hm, rectGetAt_append_singleton _ _ (hgl m hm)]
      have hlt : i < j + 1 := by omega
      simp [hlt]
    have hom_pre : ∀ i ≤ j, rectGetAt (rectFlowStep dsq u st j).om i = rectGetAt st.om i := by
      intro i hi
      have heq : (rectFlowStep dsq u st j).om = st.om ++ [rectBinomConv
          (rectGetRow (rectFlowStep dsq u st j).g 13)
          (rectGetRow (rectFlowStep dsq u st j).g 6) (j + 1)] := rfl
      rw [heq, rectGetAt_append_singleton _ _ homl]
      have hlt : i < j + 1 := by omega
      simp [hlt]
    have hr2_pre : ∀ e < 6, ∀ i ≤ j,
        rectGetAt (rectGetRow (rectFlowStep dsq u st j).r2 e) i = rectGetAt (rectGetRow st.r2 e) i := by
      intro e he i hi
      have heq : rectGetRow (rectFlowStep dsq u st j).r2 e = rectGetRow st.r2 e ++
          [rectBinomConv (rectGetRow (rectFlowStep dsq u st j).g (11 + e))
            (rectGetRow (rectFlowStep dsq u st j).g (11 + e)) (j + 1)] := by
        unfold rectFlowStep; dsimp only; exact rectGetRow_map_range 6 _ he
      rw [heq, rectGetAt_append_singleton _ _ (hr2l e he)]
      have hlt : i < j + 1 := by omega
      simp [hlt]
    have hr3_pre : ∀ e < 6, ∀ i ≤ j,
        rectGetAt (rectGetRow (rectFlowStep dsq u st j).r3 e) i = rectGetAt (rectGetRow st.r3 e) i := by
      intro e he i hi
      have heq : rectGetRow (rectFlowStep dsq u st j).r3 e = rectGetRow st.r3 e ++
          [rectBinomConv (rectGetRow (rectFlowStep dsq u st j).r2 e)
            (rectGetRow (rectFlowStep dsq u st j).g (11 + e)) (j + 1)] := by
        unfold rectFlowStep; dsimp only; exact rectGetRow_map_range 6 _ he
      rw [heq, rectGetAt_append_singleton _ _ (hr3l e he)]
      have hlt : i < j + 1 := by omega
      simp [hlt]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg_pre, hom_pre, hr2_pre, hr3_pre⟩
    · intro m hm; unfold rectFlowStep; dsimp only
      rw [rectGetRow_map_range 17 _ hm]; simp [hgl m hm]
    · have heq : (rectFlowStep dsq u st j).om = st.om ++ [rectBinomConv
          (rectGetRow (rectFlowStep dsq u st j).g 13)
          (rectGetRow (rectFlowStep dsq u st j).g 6) (j + 1)] := rfl
      rw [heq]; simp [homl]
    · intro e he; unfold rectFlowStep; dsimp only
      rw [rectGetRow_map_range 6 _ he]; simp [hr2l e he]
    · intro e he; unfold rectFlowStep; dsimp only
      rw [rectGetRow_map_range 6 _ he]; simp [hr3l e he]
    · intro i hi
      by_cases hle : i ≤ j
      · rw [hom_pre i hle, homE i hle]
        exact rectBinomConv_congr
          (fun r hr => (hg_pre 13 (by omega) r (le_trans hr hle)).symm)
          (fun r hr => (hg_pre 6 (by omega) r (le_trans hr hle)).symm)
      · have heq_i : i = j + 1 := by omega
        subst heq_i
        have heq : (rectFlowStep dsq u st j).om = st.om ++ [rectBinomConv
            (rectGetRow (rectFlowStep dsq u st j).g 13)
            (rectGetRow (rectFlowStep dsq u st j).g 6) (j + 1)] := rfl
        rw [heq, rectGetAt_append_singleton _ _ homl]
        simp
    · intro e he i hi
      by_cases hle : i ≤ j
      · rw [hr2_pre e he i hle, hr2E e he i hle]
        exact rectBinomConv_congr
          (fun r hr => (hg_pre (11 + e) (by omega) r (le_trans hr hle)).symm)
          (fun r hr => (hg_pre (11 + e) (by omega) r (le_trans hr hle)).symm)
      · have heq_i : i = j + 1 := by omega
        subst heq_i
        have heq : rectGetRow (rectFlowStep dsq u st j).r2 e = rectGetRow st.r2 e ++
            [rectBinomConv (rectGetRow (rectFlowStep dsq u st j).g (11 + e))
              (rectGetRow (rectFlowStep dsq u st j).g (11 + e)) (j + 1)] := by
          unfold rectFlowStep; dsimp only; exact rectGetRow_map_range 6 _ he
        rw [heq, rectGetAt_append_singleton _ _ (hr2l e he)]
        simp
    · intro e he i hi
      by_cases hle : i ≤ j
      · rw [hr3_pre e he i hle, hr3E e he i hle]
        exact rectBinomConv_congr
          (fun r hr => (hr2_pre e he r (le_trans hr hle)).symm)
          (fun r hr => (hg_pre (11 + e) (by omega) r (le_trans hr hle)).symm)
      · have heq_i : i = j + 1 := by omega
        subst heq_i
        have heq : rectGetRow (rectFlowStep dsq u st j).r3 e = rectGetRow st.r3 e ++
            [rectBinomConv (rectGetRow (rectFlowStep dsq u st j).r2 e)
              (rectGetRow (rectFlowStep dsq u st j).g (11 + e)) (j + 1)] := by
          unfold rectFlowStep; dsimp only; exact rectGetRow_map_range 6 _ he
        rw [heq, rectGetAt_append_singleton _ _ (hr3l e he)]
        simp
  -- Also prove that `rectFlowStep _ _ st₁ j` and `rectFlowStep _ _ st₂ j` have the same `(j+1)`-th entry
  -- whenever `st₁` and `st₂` agree on indices `≤ j` and `st₁` has length `j + 1`:
  have hstep_congr : ∀ (j : ℕ) (st₁ st₂ : RectFlowState R),
      (∀ m < 17, (rectGetRow st₁.g m).length = j + 1) →
      (∀ m < 17, (rectGetRow st₂.g m).length = K + 1) →
      (∀ m < 17, ∀ i ≤ j, rectGetAt (rectGetRow st₁.g m) i = rectGetAt (rectGetRow st₂.g m) i) →
      (∀ i ≤ j, rectGetAt st₁.om i = rectGetAt st₂.om i) →
      (∀ e < 6, ∀ i ≤ j, rectGetAt (rectGetRow st₁.r3 e) i = rectGetAt (rectGetRow st₂.r3 e) i) →
      j < K →
      ∀ m < 17, rectGetAt (rectGetRow (rectFlowStep dsq u st₁ j).g m) (j + 1) =
        rectGetAt (rectGetRow (rectFlowStep dsq u st₂ j).g m) (K + 1) := by
    intro j st₁ st₂ hlen1 hlen2 hg_eq hom_eq hr3_eq _ m hm
    unfold rectFlowStep; dsimp only
    rw [rectGetRow_map_range 17 _ hm, rectGetRow_map_range 17 _ hm,
        rectGetAt_append_singleton _ _ (hlen1 m hm),
        rectGetAt_append_singleton _ _ (hlen2 m hm)]
    simp only [lt_irrefl, ↓reduceIte]
    congr 1
    have hpos1 : ∀ idx < 4, ∀ i ≤ j,
        rectGetAt (if idx == 0 then rectGetRow st₁.g 0 else if idx == 1 then rectGetRow st₁.g 1 else if idx == 2 then rectGetRow st₁.g 3 else []) i =
        rectGetAt (if idx == 0 then rectGetRow st₂.g 0 else if idx == 1 then rectGetRow st₂.g 1 else if idx == 2 then rectGetRow st₂.g 3 else []) i := by
      intro idx hidx i hi
      have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exact hg_eq 0 (by omega) i hi
      · exact hg_eq 1 (by omega) i hi
      · exact hg_eq 3 (by omega) i hi
      · rfl
    have hpos2 : ∀ idx < 4, ∀ i ≤ j,
        rectGetAt (if idx == 1 then rectGetRow st₁.g 2 else if idx == 2 then rectGetRow st₁.g 4 else []) i =
        rectGetAt (if idx == 1 then rectGetRow st₂.g 2 else if idx == 2 then rectGetRow st₂.g 4 else []) i := by
      intro idx hidx i hi
      have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · rfl
      · exact hg_eq 2 (by omega) i hi
      · exact hg_eq 4 (by omega) i hi
      · rfl
    have hvel1 : ∀ idx < 4, ∀ i ≤ j,
        rectGetAt (if idx == 0 then rectGetRow st₁.g 5 else if idx == 1 then rectGetRow st₁.g 7 else if idx == 2 then rectGetRow st₁.g 9 else []) i =
        rectGetAt (if idx == 0 then rectGetRow st₂.g 5 else if idx == 1 then rectGetRow st₂.g 7 else if idx == 2 then rectGetRow st₂.g 9 else []) i := by
      intro idx hidx i hi
      have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exact hg_eq 5 (by omega) i hi
      · exact hg_eq 7 (by omega) i hi
      · exact hg_eq 9 (by omega) i hi
      · rfl
    have hvel2 : ∀ idx < 4, ∀ i ≤ j,
        rectGetAt (if idx == 0 then rectGetRow st₁.g 6 else if idx == 1 then rectGetRow st₁.g 8 else if idx == 2 then rectGetRow st₁.g 10 else []) i =
        rectGetAt (if idx == 0 then rectGetRow st₂.g 6 else if idx == 1 then rectGetRow st₂.g 8 else if idx == 2 then rectGetRow st₂.g 10 else []) i := by
      intro idx hidx i hi
      have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exact hg_eq 6 (by omega) i hi
      · exact hg_eq 8 (by omega) i hi
      · exact hg_eq 10 (by omega) i hi
      · rfl
    have hedge_lt : ∀ a b, rectFlowEdgeIdx a b < 6 := by
      intro a b; unfold rectFlowEdgeIdx; split_ifs <;> omega
    have hsub : ∀ {a1 b1 a2 b2 : List R},
        (∀ i ≤ j, rectGetAt a1 i = rectGetAt a2 i) →
        (∀ i ≤ j, rectGetAt b1 i = rectGetAt b2 i) →
        (List.range (j + 1)).map (fun k => rectGetAt a1 k - rectGetAt b1 k) =
        (List.range (j + 1)).map (fun k => rectGetAt a2 k - rectGetAt b2 k) := by
      intro a1 b1 a2 b2 ha hb
      refine List.map_congr_left fun k hk => ?_
      rw [List.mem_range] at hk
      rw [ha k (by omega), hb k (by omega)]
    have hacc1_eq : ∀ idx < 4,
        ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
          if k == idx then s else s + rectBinomConv (rectGetRow st₁.r3 (rectFlowEdgeIdx idx k))
            ((List.range (j + 1)).map (fun r =>
              rectGetAt (if k == 0 then rectGetRow st₁.g 0 else if k == 1 then rectGetRow st₁.g 1 else if k == 2 then rectGetRow st₁.g 3 else []) r -
              rectGetAt (if idx == 0 then rectGetRow st₁.g 0 else if idx == 1 then rectGetRow st₁.g 1 else if idx == 2 then rectGetRow st₁.g 3 else []) r)) j) 0 =
        ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
          if k == idx then s else s + rectBinomConv (rectGetRow st₂.r3 (rectFlowEdgeIdx idx k))
            ((List.range (j + 1)).map (fun r =>
              rectGetAt (if k == 0 then rectGetRow st₂.g 0 else if k == 1 then rectGetRow st₂.g 1 else if k == 2 then rectGetRow st₂.g 3 else []) r -
              rectGetAt (if idx == 0 then rectGetRow st₂.g 0 else if idx == 1 then rectGetRow st₂.g 1 else if idx == 2 then rectGetRow st₂.g 3 else []) r)) j) 0 := by
      intro idx hidx
      dsimp only [List.foldl]
      have ht : ∀ k < 4,
          rectBinomConv (rectGetRow st₁.r3 (rectFlowEdgeIdx idx k))
            ((List.range (j + 1)).map (fun r =>
              rectGetAt (if k == 0 then rectGetRow st₁.g 0 else if k == 1 then rectGetRow st₁.g 1 else if k == 2 then rectGetRow st₁.g 3 else []) r -
              rectGetAt (if idx == 0 then rectGetRow st₁.g 0 else if idx == 1 then rectGetRow st₁.g 1 else if idx == 2 then rectGetRow st₁.g 3 else []) r)) j =
          rectBinomConv (rectGetRow st₂.r3 (rectFlowEdgeIdx idx k))
            ((List.range (j + 1)).map (fun r =>
              rectGetAt (if k == 0 then rectGetRow st₂.g 0 else if k == 1 then rectGetRow st₂.g 1 else if k == 2 then rectGetRow st₂.g 3 else []) r -
              rectGetAt (if idx == 0 then rectGetRow st₂.g 0 else if idx == 1 then rectGetRow st₂.g 1 else if idx == 2 then rectGetRow st₂.g 3 else []) r)) j := by
        intro k hk
        rw [hsub (hpos1 k hk) (hpos1 idx hidx)]
        exact rectBinomConv_congr (hr3_eq _ (hedge_lt idx k)) (fun _ _ => rfl)
      rw [ht 0 (by omega), ht 1 (by omega), ht 2 (by omega), ht 3 (by omega)]
    have hacc2_eq : ∀ idx < 4,
        ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
          if k == idx then s else s + rectBinomConv (rectGetRow st₁.r3 (rectFlowEdgeIdx idx k))
            ((List.range (j + 1)).map (fun r =>
              rectGetAt (if k == 1 then rectGetRow st₁.g 2 else if k == 2 then rectGetRow st₁.g 4 else []) r -
              rectGetAt (if idx == 1 then rectGetRow st₁.g 2 else if idx == 2 then rectGetRow st₁.g 4 else []) r)) j) 0 =
        ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
          if k == idx then s else s + rectBinomConv (rectGetRow st₂.r3 (rectFlowEdgeIdx idx k))
            ((List.range (j + 1)).map (fun r =>
              rectGetAt (if k == 1 then rectGetRow st₂.g 2 else if k == 2 then rectGetRow st₂.g 4 else []) r -
              rectGetAt (if idx == 1 then rectGetRow st₂.g 2 else if idx == 2 then rectGetRow st₂.g 4 else []) r)) j) 0 := by
      intro idx hidx
      dsimp only [List.foldl]
      have ht : ∀ k < 4,
          rectBinomConv (rectGetRow st₁.r3 (rectFlowEdgeIdx idx k))
            ((List.range (j + 1)).map (fun r =>
              rectGetAt (if k == 1 then rectGetRow st₁.g 2 else if k == 2 then rectGetRow st₁.g 4 else []) r -
              rectGetAt (if idx == 1 then rectGetRow st₁.g 2 else if idx == 2 then rectGetRow st₁.g 4 else []) r)) j =
          rectBinomConv (rectGetRow st₂.r3 (rectFlowEdgeIdx idx k))
            ((List.range (j + 1)).map (fun r =>
              rectGetAt (if k == 1 then rectGetRow st₂.g 2 else if k == 2 then rectGetRow st₂.g 4 else []) r -
              rectGetAt (if idx == 1 then rectGetRow st₂.g 2 else if idx == 2 then rectGetRow st₂.g 4 else []) r)) j := by
        intro k hk
        rw [hsub (hpos2 k hk) (hpos2 idx hidx)]
        exact rectBinomConv_congr (hr3_eq _ (hedge_lt idx k)) (fun _ _ => rfl)
      rw [ht 0 (by omega), ht 1 (by omega), ht 2 (by omega), ht 3 (by omega)]
    have hrd_eq : ∀ idx < 4, ∀ k < 4,
        -((1 - u * u) * (2 * u) * rectBinomConv (rectGetRow st₁.r3 (rectFlowEdgeIdx idx k))
          ((List.range (j + 1)).map (fun r =>
            rectBinomConv
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 0 then rectGetRow st₁.g 0 else if k == 1 then rectGetRow st₁.g 1 else if k == 2 then rectGetRow st₁.g 3 else []) s -
                rectGetAt (if idx == 0 then rectGetRow st₁.g 0 else if idx == 1 then rectGetRow st₁.g 1 else if idx == 2 then rectGetRow st₁.g 3 else []) s))
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 0 then rectGetRow st₁.g 5 else if k == 1 then rectGetRow st₁.g 7 else if k == 2 then rectGetRow st₁.g 9 else []) s -
                rectGetAt (if idx == 0 then rectGetRow st₁.g 5 else if idx == 1 then rectGetRow st₁.g 7 else if idx == 2 then rectGetRow st₁.g 9 else []) s)) r +
            rectBinomConv
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 1 then rectGetRow st₁.g 2 else if k == 2 then rectGetRow st₁.g 4 else []) s -
                rectGetAt (if idx == 1 then rectGetRow st₁.g 2 else if idx == 2 then rectGetRow st₁.g 4 else []) s))
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 0 then rectGetRow st₁.g 6 else if k == 1 then rectGetRow st₁.g 8 else if k == 2 then rectGetRow st₁.g 10 else []) s -
                rectGetAt (if idx == 0 then rectGetRow st₁.g 6 else if idx == 1 then rectGetRow st₁.g 8 else if idx == 2 then rectGetRow st₁.g 10 else []) s)) r)) j) =
        -((1 - u * u) * (2 * u) * rectBinomConv (rectGetRow st₂.r3 (rectFlowEdgeIdx idx k))
          ((List.range (j + 1)).map (fun r =>
            rectBinomConv
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 0 then rectGetRow st₂.g 0 else if k == 1 then rectGetRow st₂.g 1 else if k == 2 then rectGetRow st₂.g 3 else []) s -
                rectGetAt (if idx == 0 then rectGetRow st₂.g 0 else if idx == 1 then rectGetRow st₂.g 1 else if idx == 2 then rectGetRow st₂.g 3 else []) s))
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 0 then rectGetRow st₂.g 5 else if k == 1 then rectGetRow st₂.g 7 else if k == 2 then rectGetRow st₂.g 9 else []) s -
                rectGetAt (if idx == 0 then rectGetRow st₂.g 5 else if idx == 1 then rectGetRow st₂.g 7 else if idx == 2 then rectGetRow st₂.g 9 else []) s)) r +
            rectBinomConv
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 1 then rectGetRow st₂.g 2 else if k == 2 then rectGetRow st₂.g 4 else []) s -
                rectGetAt (if idx == 1 then rectGetRow st₂.g 2 else if idx == 2 then rectGetRow st₂.g 4 else []) s))
              ((List.range (j + 1)).map (fun s =>
                rectGetAt (if k == 0 then rectGetRow st₂.g 6 else if k == 1 then rectGetRow st₂.g 8 else if k == 2 then rectGetRow st₂.g 10 else []) s -
                rectGetAt (if idx == 0 then rectGetRow st₂.g 6 else if idx == 1 then rectGetRow st₂.g 8 else if idx == 2 then rectGetRow st₂.g 10 else []) s)) r)) j) := by
      intro idx hidx k hk
      rw [hsub (hpos1 k hk) (hpos1 idx hidx), hsub (hvel1 k hk) (hvel1 idx hidx),
          hsub (hpos2 k hk) (hpos2 idx hidx), hsub (hvel2 k hk) (hvel2 idx hidx)]
      congr 2
      exact rectBinomConv_congr (hr3_eq _ (hedge_lt idx k)) (fun _ _ => rfl)
    congr 1
    · congr 1; exact hg_eq 5 (by omega) j le_rfl
    congr 1
    · congr 1
      · congr 1; exact hg_eq 7 (by omega) j le_rfl
      · congr 1; exact rectBinomConv_congr hom_eq (hg_eq 2 (by omega))
    congr 1
    · congr 1
      · congr 1; exact hg_eq 8 (by omega) j le_rfl
      · congr 1; exact rectBinomConv_congr hom_eq (hg_eq 1 (by omega))
    congr 1
    · congr 1
      · congr 1; exact hg_eq 9 (by omega) j le_rfl
      · congr 1; exact rectBinomConv_congr hom_eq (hg_eq 4 (by omega))
    congr 1
    · congr 1
      · congr 1; exact hg_eq 10 (by omega) j le_rfl
      · congr 1; exact rectBinomConv_congr hom_eq (hg_eq 3 (by omega))
    congr 1
    · congr 1
      · congr 1; rw [hacc1_eq 0 (by omega), hacc1_eq 3 (by omega)]
      · congr 1; exact rectBinomConv_congr hom_eq (hg_eq 6 (by omega))
    congr 1
    · congr 1
      · congr 1; rw [hacc2_eq 0 (by omega), hacc2_eq 3 (by omega)]
      · congr 1; exact rectBinomConv_congr hom_eq (hg_eq 5 (by omega))
    congr 1
    · congr 1
      · congr 1; rw [hacc1_eq 1 (by omega), hacc1_eq 3 (by omega)]
      · congr 1; exact rectBinomConv_congr hom_eq (hg_eq 8 (by omega))
    congr 1
    · congr 1
      · congr 1; rw [hacc2_eq 1 (by omega), hacc2_eq 3 (by omega)]
      · congr 1; exact rectBinomConv_congr hom_eq (hg_eq 7 (by omega))
    congr 1
    · congr 1
      · congr 1; rw [hacc1_eq 2 (by omega), hacc1_eq 3 (by omega)]
      · congr 1; exact rectBinomConv_congr hom_eq (hg_eq 10 (by omega))
    congr 1
    · congr 1
      · congr 1; rw [hacc2_eq 2 (by omega), hacc2_eq 3 (by omega)]
      · congr 1; exact rectBinomConv_congr hom_eq (hg_eq 9 (by omega))
    congr 1; exact hrd_eq 0 (by omega) 1 (by omega)
    congr 1; exact hrd_eq 0 (by omega) 2 (by omega)
    congr 1; exact hrd_eq 0 (by omega) 3 (by omega)
    congr 1; exact hrd_eq 1 (by omega) 2 (by omega)
    congr 1; exact hrd_eq 1 (by omega) 3 (by omega)
    congr 1; exact hrd_eq 2 (by omega) 3 (by omega)
  -- Generalize prefix property over `rectFlowSteps`:
  have hsteps : ∀ (n j : ℕ) (st : RectFlowState R),
      RectFlowInvariants dsq u j st →
      RectFlowInvariants dsq u (j + n) (rectFlowSteps dsq u n j st) ∧
      (∀ m < 17, ∀ i ≤ j, rectGetAt (rectGetRow (rectFlowSteps dsq u n j st).g m) i =
        rectGetAt (rectGetRow st.g m) i) ∧
      (∀ i ≤ j, rectGetAt (rectFlowSteps dsq u n j st).om i = rectGetAt st.om i) ∧
      (∀ e < 6, ∀ i ≤ j, rectGetAt (rectGetRow (rectFlowSteps dsq u n j st).r3 e) i =
        rectGetAt (rectGetRow st.r3 e) i) := by
    intro n
    induction n with
    | zero =>
      intro j st hinv
      dsimp only [rectFlowSteps]
      exact ⟨by simpa using hinv, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    | succ n ih =>
      intro j st hinv
      obtain ⟨hinv1, hg1, hom1, _, hr3_1⟩ := hstep_inv j st hinv
      obtain ⟨hinvN, hgN, homN, hr3N⟩ := ih (j + 1) (rectFlowStep dsq u st j) hinv1
      dsimp only [rectFlowSteps]
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 n] using hinvN,
        fun m hm i hi => (hgN m hm i (by omega)).trans (hg1 m hm i hi),
        fun i hi => (homN i (by omega)).trans (hom1 i hi),
        fun e he i hi => (hr3N e he i (by omega)).trans (hr3_1 e he i hi)⟩
  --Note: in `rectFlowStep dsq u st₂ j`, the appended entry is at index `(st₂.g m).length = K + 1`,
  --so let's also extract `rectFlowRun dsq u b c p q j` directly!
  have hsplit_run : ∀ j ≤ K,
      rectFlowRun dsq u b c p q K =
        rectFlowSteps dsq u (K - j) j (rectFlowRun dsq u b c p q j) := by
    intro j hj
    unfold rectFlowRun
    have hsplit : ∀ (a b s : ℕ) (st : RectFlowState R),
        rectFlowSteps dsq u (a + b) s st =
          rectFlowSteps dsq u b (s + a) (rectFlowSteps dsq u a s st) := by
      intro a
      induction a with
      | zero => intros; simp [rectFlowSteps]
      | succ a iha =>
        intro b s st
        rw [Nat.succ_add]
        dsimp only [rectFlowSteps]
        simpa [Nat.add_assoc, Nat.add_comm 1 a] using iha b (s + 1) (rectFlowStep dsq u st s)
    have hKj : j + (K - j) = K := by omega
    conv_lhs => rw [← hKj]
    simpa using hsplit j (K - j) 0 (rectFlowInit u b c p q)
  obtain ⟨hinvK, hg0K, _, _⟩ := hsteps K 0 _ hinit
  rw [zero_add] at hinvK
  refine ⟨hinvK, fun m hm => hg0K m hm 0 le_rfl, fun j hj m hm => ?_⟩
  have hinv_j : RectFlowInvariants dsq u j (rectFlowRun dsq u b c p q j) := by
    simpa [rectFlowRun] using (hsteps j 0 _ hinit).1
  have hKj_pos : K - j = (K - (j + 1)) + 1 := by omega
  have hrun_eq := hsplit_run j hj.le
  rw [hKj_pos] at hrun_eq
  have hrun_step : rectFlowRun dsq u b c p q K =
      rectFlowSteps dsq u (K - (j + 1)) (j + 1)
        (rectFlowStep dsq u (rectFlowRun dsq u b c p q j) j) := hrun_eq
  obtain ⟨hinv1, _, _, _, _⟩ := hstep_inv j _ hinv_j
  obtain ⟨_, hgN, _, _⟩ := hsteps (K - (j + 1)) (j + 1) _ hinv1
  have h1 : rectGetAt (rectGetRow (rectFlowRun dsq u b c p q K).g m) (j + 1) =
      rectGetAt (rectGetRow (rectFlowStep dsq u (rectFlowRun dsq u b c p q j) j).g m) (j + 1) := by
    conv_lhs => rw [hrun_step]
    exact hgN m hm (j + 1) le_rfl
  rw [h1]
  obtain ⟨_, hg_preK, hom_preK, hr3_preK⟩ := hsteps (K - j) j _ hinv_j
  rw [← hsplit_run j hj.le] at hg_preK hom_preK hr3_preK
  exact hstep_congr j (rectFlowRun dsq u b c p q j) (rectFlowRun dsq u b c p q K)
    hinv_j.1 hinvK.1
    (fun m' hm' i hi => (hg_preK m' hm' i hi).symm)
    (fun i hi => (hom_preK i hi).symm)
    (fun e he i hi => (hr3_preK e he i hi).symm)
    hj m hm

private lemma poly_coeff_mul_congr_both (f₁ f₂ g₁ g₂ : Polynomial ℂ) {j : ℕ}
    (hf : ∀ i ≤ j, f₁.coeff i = f₂.coeff i)
    (hg : ∀ i ≤ j, g₁.coeff i = g₂.coeff i) :
    (f₁ * g₁).coeff j = (f₂ * g₂).coeff j := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  rw [Finset.mem_antidiagonal] at hab
  rw [hf ab.1 (by omega), hg ab.2 (by omega)]

private lemma fin4_val_three : (3 : Fin 4).val = 3 := rfl
private lemma fin17_val_11 : (11 : Fin 17).val = 11 := rfl
private lemma fin17_val_12 : (12 : Fin 17).val = 12 := rfl
private lemma fin17_val_13 : (13 : Fin 17).val = 13 := rfl
private lemma fin17_val_14 : (14 : Fin 17).val = 14 := rfl
private lemma fin17_val_15 : (15 : Fin 17).val = 15 := rfl
private lemma fin17_val_16 : (16 : Fin 17).val = 16 := rfl

private lemma foldl4_skip_0 {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ([0, 1, 2, 3] : List ℕ).foldl (fun s k => if k == 0 then s else s + f k) 0 =
      0 + f 1 + f 2 + f 3 := by
  simp [List.foldl]

private lemma foldl4_skip_1 {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ([0, 1, 2, 3] : List ℕ).foldl (fun s k => if k == 1 then s else s + f k) 0 =
      0 + f 0 + f 2 + f 3 := by
  simp [List.foldl]

private lemma foldl4_skip_2 {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ([0, 1, 2, 3] : List ℕ).foldl (fun s k => if k == 2 then s else s + f k) 0 =
      0 + f 0 + f 1 + f 3 := by
  simp [List.foldl]

private lemma foldl4_skip_3 {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ([0, 1, 2, 3] : List ℕ).foldl (fun s k => if k == 3 then s else s + f k) 0 =
      0 + f 0 + f 1 + f 2 := by
  simp [List.foldl]

set_option maxHeartbeats 600000 in
/-- **Exact Higher-Order Lie-Derivative Identity at `unitRectConfig u` (`Case B`, `0 sorry`):** -/
theorem aeval_jetPotDeriv_unitRect_ad_zero
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (b c p q : ℂ) {K k : ℕ} (hk : k ≤ K) :
    MvPolynomial.aeval (rectVelVec u 0 0 b c p q)
      (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (unitRectConfig u))).toRingHom
        (splitJet17Hom (jetPotDeriv k))) =
      rectScaleL u ^ (3 * k) /
        ((2 * (1 - (u : ℂ) ^ 2) * (2 * (u : ℂ)) * (1 + (u : ℂ) ^ 2)) ^ (5 * k + 1)) *
        rectPotScaled 1 (u : ℂ) b c p q K k := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  have hx0 : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by
    have : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith [hu.1, hu.2]
    simpa using Complex.ofReal_ne_zero.mpr this
  have hy0 : 2 * (u : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hu0
  have hd0 : (1 : ℂ) + (u : ℂ) ^ 2 ≠ 0 := by
    have : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    simpa using Complex.ofReal_ne_zero.mpr this
  let sL : ℂ := rectScaleL u
  have hsL : sL ≠ 0 := rectScaleL_ne_zero u
  have hsL2 : sL ^ 2 = 2 * (1 + (u : ℂ) ^ 2) := by
    dsimp [sL]; rw [rectScaleL_sq u]; push_cast; ring
  let M0 : ℂ := 2 * (1 - (u : ℂ) ^ 2) * (2 * (u : ℂ)) * (1 + (u : ℂ) ^ 2)
  have hM0 : M0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx0) hy0) hd0
  obtain ⟨st, hst_eq⟩ : ∃ st, st = rectFlowRun (1 : ℂ) (u : ℂ) b c p q K := ⟨_, rfl⟩
  obtain ⟨hinv, hg0, hstep_at⟩ := rectFlowRun_invariants_and_step (1 : ℂ) (u : ℂ) b c p q K
  rw [← hst_eq] at hinv hg0 hstep_at
  rcases hinv with ⟨hgl, homl, hr2l, hr3l, homE, hr2E, hr3E⟩
  let ser (e w : ℕ) (A : List ℂ) : Polynomial ℂ :=
    ∑ i ∈ Finset.range (K + 1),
      Polynomial.monomial i
        (sL ^ (3 * i + e) / ((i.factorial : ℂ) * M0 ^ (5 * i + w)) * rectGetAt A i)
  have hser_coeff : ∀ e w A {i : ℕ}, i ≤ K →
      (ser e w A).coeff i =
        sL ^ (3 * i + e) / ((i.factorial : ℂ) * M0 ^ (5 * i + w)) * rectGetAt A i := by
    intro e w A i hi
    dsimp only [ser]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro r _ hri; simp [Polynomial.coeff_monomial, hri]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hser_zero : ∀ e w {i : ℕ}, i ≤ K → (ser e w ([] : List ℂ)).coeff i = 0 := by
    intro e w i hi; rw [hser_coeff e w [] hi]; simp [rectGetAt]
  have hser_sub : ∀ e w (A B : List ℂ) {j i : ℕ}, j ≤ K → i ≤ j →
      (ser e w A - ser e w B).coeff i =
        (ser e w ((List.range (j + 1)).map (fun r => rectGetAt A r - rectGetAt B r))).coeff i := by
    intro e w A B j i hj hij
    rw [Polynomial.coeff_sub, hser_coeff e w A (le_trans hij hj),
        hser_coeff e w B (le_trans hij hj),
        hser_coeff e w _ (le_trans hij hj),
        rectGetAt_map_range (j + 1) _ (by omega)]
    ring
  have hser_mul : ∀ e₁ e₂ w₁ w₂ (A B : List ℂ) {i : ℕ}, i ≤ K →
      (ser e₁ w₁ A * ser e₂ w₂ B).coeff i =
        sL ^ (3 * i + e₁ + e₂) / ((i.factorial : ℂ) * M0 ^ (5 * i + w₁ + w₂)) *
          rectBinomConv A B i :=
    fun e₁ e₂ w₁ w₂ A B {i} hi => scaledSeries_coeff_mul sL M0 hsL hM0 K e₁ e₂ w₁ w₂ A B hi
  let γ : Fin 17 → Polynomial ℂ := fun m => ser (rectVelShift m.val) 1 (rectGetRow st.g m.val)
  -- Initial value `(γ m).coeff 0`:
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10⟩ := jetShapeVecC_unitRectConfig hu
  have hγ0 : ∀ m : Fin 17, (γ m).coeff 0 =
      splitEvalVec17 (jetShapeVecC (unitRectConfig u)) (rectVelVec u 0 0 b c p q) m := by
    intro m
    dsimp only [γ]
    rw [hser_coeff _ 1 _ (Nat.zero_le K), hg0 m.val m.2]
    fin_cases m <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [rectVelShift_fin0, splitEvalVec17_0, hs0]; dsimp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, pow_one, rectFlowInit, rectGetRow, rectGetAt, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin1, splitEvalVec17_1, hs1]; dsimp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, pow_one, rectFlowInit, rectGetRow, rectGetAt, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin2, splitEvalVec17_2, hs2]; dsimp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, pow_one, rectFlowInit, rectGetRow, rectGetAt, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin3, splitEvalVec17_3, hs3]; dsimp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, pow_one, rectFlowInit, rectGetRow, rectGetAt, M0, sL]; simp
    · rw [rectVelShift_fin4, splitEvalVec17_4, hs4]; dsimp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, pow_one, rectFlowInit, rectGetRow, rectGetAt, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin5, splitEvalVec17_5]; dsimp only [Fin.isValue, Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_one, rectFlowInit, rectGetRow, rectGetAt, rectVelVec, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin6, splitEvalVec17_6]; dsimp only [Fin.isValue, Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_one, rectFlowInit, rectGetRow, rectGetAt, rectVelVec, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin7, splitEvalVec17_7]; dsimp only [Fin.isValue, Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_one, rectFlowInit, rectGetRow, rectGetAt, rectVelVec, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin8, splitEvalVec17_8]; dsimp only [Fin.isValue, Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_one, rectFlowInit, rectGetRow, rectGetAt, rectVelVec, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin9, splitEvalVec17_9]; dsimp only [Fin.isValue, Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_one, rectFlowInit, rectGetRow, rectGetAt, rectVelVec, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin10, splitEvalVec17_10]; dsimp only [Fin.isValue, Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_one, rectFlowInit, rectGetRow, rectGetAt, rectVelVec, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin11, splitEvalVec17_11, hs5]; dsimp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, pow_one, rectFlowInit, rectGetRow, rectGetAt, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin12, splitEvalVec17_12, hs6]; dsimp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, pow_one, rectFlowInit, rectGetRow, rectGetAt, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin13, splitEvalVec17_13, hs7]; dsimp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, pow_one, rectFlowInit, rectGetRow, rectGetAt, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin14, splitEvalVec17_14, hs8]; dsimp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, pow_one, rectFlowInit, rectGetRow, rectGetAt, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin15, splitEvalVec17_15, hs9]; dsimp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, pow_one, rectFlowInit, rectGetRow, rectGetAt, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
    · rw [rectVelShift_fin16, splitEvalVec17_16, hs10]; dsimp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, pow_one, rectFlowInit, rectGetRow, rectGetAt, M0, sL]; push_cast; field_simp [hu0, hx0, hd0, hM0]; try ring
  -- Auxiliary product series matches (`om`, `r2`, `r3`):
  have hom_ser : ∀ i ≤ K, (γ 13 * γ 6).coeff i = (ser 1 2 st.om).coeff i := by
    intro i hi
    dsimp only [γ]
    rw [hser_mul _ _ 1 1 _ _ hi, hser_coeff 1 2 _ hi, homE i hi,
        rectVelShift_fin13, rectVelShift_fin6]
    rfl
  have hr2_ser : ∀ (e : ℕ) (he : e < 6), ∀ i ≤ K,
      (γ ⟨11 + e, by omega⟩ * γ ⟨11 + e, by omega⟩).coeff i =
        (ser 0 2 (rectGetRow st.r2 e)).coeff i := by
    intro e he i hi
    dsimp only [γ]
    have hsh : rectVelShift (11 + e) = 0 := by unfold rectVelShift; split_ifs <;> omega
    rw [hsh, hser_mul 0 0 1 1 _ _ hi, hser_coeff 0 2 _ hi, hr2E e he i hi]
  have hr3_ser : ∀ (e : ℕ) (he : e < 6), ∀ i ≤ K,
      (γ ⟨11 + e, by omega⟩ ^ 3).coeff i = (ser 0 3 (rectGetRow st.r3 e)).coeff i := by
    intro e he i hi
    have hp3 : γ ⟨11 + e, by omega⟩ ^ 3 =
        (γ ⟨11 + e, by omega⟩ * γ ⟨11 + e, by omega⟩) * γ ⟨11 + e, by omega⟩ := by ring
    rw [hp3, poly_coeff_mul_congr_both _ (ser 0 2 (rectGetRow st.r2 e)) _ (γ ⟨11 + e, by omega⟩)
      (fun r hr => hr2_ser e he r (le_trans hr hi)) (fun _ _ => rfl)]
    dsimp only [γ]
    have hsh : rectVelShift (11 + e) = 0 := by unfold rectVelShift; split_ifs <;> omega
    rw [hsh, hser_mul 0 0 2 1 _ _ hi, hser_coeff 0 3 _ hi, hr3E e he i hi]
  -- Helper for `evalJetPolyCurve γ (jetPos1 i)` etc.:
  have hev_X : ∀ m : Fin 17, evalJetPolyCurve γ (MvPolynomial.X m) = γ m :=
    fun m => MvPolynomial.eval₂Hom_X' _ γ m
  let pos1L (idx : ℕ) : List ℂ :=
    if idx == 0 then rectGetRow st.g 0 else if idx == 1 then rectGetRow st.g 1 else if idx == 2 then rectGetRow st.g 3 else []
  let pos2L (idx : ℕ) : List ℂ :=
    if idx == 1 then rectGetRow st.g 2 else if idx == 2 then rectGetRow st.g 4 else []
  let vel1L (idx : ℕ) : List ℂ :=
    if idx == 0 then rectGetRow st.g 5 else if idx == 1 then rectGetRow st.g 7 else if idx == 2 then rectGetRow st.g 9 else []
  let vel2L (idx : ℕ) : List ℂ :=
    if idx == 0 then rectGetRow st.g 6 else if idx == 1 then rectGetRow st.g 8 else if idx == 2 then rectGetRow st.g 10 else []
  have hpos1_ser : ∀ (idx : Fin 4), ∀ i ≤ K,
      (evalJetPolyCurve γ (jetPos1 idx)).coeff i = (ser 0 1 (pos1L idx.val)).coeff i := by
    intro idx i hi
    rcases idx with ⟨_ | _ | _ | _ | n, hlt⟩
    · change (evalJetPolyCurve γ (jetPos1 0)).coeff i = (ser 0 1 (rectGetRow st.g 0)).coeff i
      dsimp only [jetPos1]; rw [hev_X]; dsimp only [γ]; rw [rectVelShift_eq]; rfl
    · change (evalJetPolyCurve γ (jetPos1 1)).coeff i = (ser 0 1 (rectGetRow st.g 1)).coeff i
      dsimp only [jetPos1]; rw [hev_X]; dsimp only [γ]; rw [rectVelShift_eq]; rfl
    · change (evalJetPolyCurve γ (jetPos1 2)).coeff i = (ser 0 1 (rectGetRow st.g 3)).coeff i
      dsimp only [jetPos1]; rw [hev_X]; dsimp only [γ]; rw [rectVelShift_eq]; rfl
    · change (evalJetPolyCurve γ (jetPos1 3)).coeff i = (ser 0 1 []).coeff i
      dsimp only [jetPos1]; rw [map_zero, Polynomial.coeff_zero, hser_zero 0 1 hi]
    · omega
  have hpos2_ser : ∀ (idx : Fin 4), ∀ i ≤ K,
      (evalJetPolyCurve γ (jetPos2 idx)).coeff i = (ser 0 1 (pos2L idx.val)).coeff i := by
    intro idx i hi
    rcases idx with ⟨_ | _ | _ | _ | n, hlt⟩
    · change (evalJetPolyCurve γ (jetPos2 0)).coeff i = (ser 0 1 []).coeff i
      dsimp only [jetPos2]; rw [map_zero, Polynomial.coeff_zero, hser_zero 0 1 hi]
    · change (evalJetPolyCurve γ (jetPos2 1)).coeff i = (ser 0 1 (rectGetRow st.g 2)).coeff i
      dsimp only [jetPos2]; rw [hev_X]; dsimp only [γ]; rw [rectVelShift_eq]; rfl
    · change (evalJetPolyCurve γ (jetPos2 2)).coeff i = (ser 0 1 (rectGetRow st.g 4)).coeff i
      dsimp only [jetPos2]; rw [hev_X]; dsimp only [γ]; rw [rectVelShift_eq]; rfl
    · change (evalJetPolyCurve γ (jetPos2 3)).coeff i = (ser 0 1 []).coeff i
      dsimp only [jetPos2]; rw [map_zero, Polynomial.coeff_zero, hser_zero 0 1 hi]
    · omega
  have hvel1_ser : ∀ (idx : Fin 4), ∀ i ≤ K,
      (evalJetPolyCurve γ (jetVel1 idx)).coeff i = (ser 1 1 (vel1L idx.val)).coeff i := by
    intro idx i hi
    rcases idx with ⟨_ | _ | _ | _ | n, hlt⟩
    · change (evalJetPolyCurve γ (jetVel1 0)).coeff i = (ser 1 1 (rectGetRow st.g 5)).coeff i
      dsimp only [jetVel1]; rw [hev_X]; dsimp only [γ]; rw [rectVelShift_eq]; rfl
    · change (evalJetPolyCurve γ (jetVel1 1)).coeff i = (ser 1 1 (rectGetRow st.g 7)).coeff i
      dsimp only [jetVel1]; rw [hev_X]; dsimp only [γ]; rw [rectVelShift_eq]; rfl
    · change (evalJetPolyCurve γ (jetVel1 2)).coeff i = (ser 1 1 (rectGetRow st.g 9)).coeff i
      dsimp only [jetVel1]; rw [hev_X]; dsimp only [γ]; rw [rectVelShift_eq]; rfl
    · change (evalJetPolyCurve γ (jetVel1 3)).coeff i = (ser 1 1 []).coeff i
      dsimp only [jetVel1]; rw [map_zero, Polynomial.coeff_zero, hser_zero 1 1 hi]
    · omega
  have hvel2_ser : ∀ (idx : Fin 4), ∀ i ≤ K,
      (evalJetPolyCurve γ (jetVel2 idx)).coeff i = (ser 1 1 (vel2L idx.val)).coeff i := by
    intro idx i hi
    rcases idx with ⟨_ | _ | _ | _ | n, hlt⟩
    · change (evalJetPolyCurve γ (jetVel2 0)).coeff i = (ser 1 1 (rectGetRow st.g 6)).coeff i
      dsimp only [jetVel2]; rw [hev_X]; dsimp only [γ]; rw [rectVelShift_eq]; rfl
    · change (evalJetPolyCurve γ (jetVel2 1)).coeff i = (ser 1 1 (rectGetRow st.g 8)).coeff i
      dsimp only [jetVel2]; rw [hev_X]; dsimp only [γ]; rw [rectVelShift_eq]; rfl
    · change (evalJetPolyCurve γ (jetVel2 2)).coeff i = (ser 1 1 (rectGetRow st.g 10)).coeff i
      dsimp only [jetVel2]; rw [hev_X]; dsimp only [γ]; rw [rectVelShift_eq]; rfl
    · change (evalJetPolyCurve γ (jetVel2 3)).coeff i = (ser 1 1 []).coeff i
      dsimp only [jetVel2]; rw [map_zero, Polynomial.coeff_zero, hser_zero 1 1 hi]
    · omega
  have hrec_ser : ∀ (ia ib : Fin 4), ia ≠ ib → ∀ i ≤ K,
      (evalJetPolyCurve γ (jetRecip ia ib ^ 3)).coeff i =
        (ser 0 3 (rectGetRow st.r3 (rectFlowEdgeIdx ia.val ib.val))).coeff i := by
    intro ia ib hne i hi
    rw [map_pow]
    unfold jetRecip
    rw [hev_X]
    have hidx : ∃ (e : ℕ) (he : e < 6),
        rectFlowEdgeIdx ia.val ib.val = e ∧ jetRecipIdx ia ib = ⟨11 + e, by omega⟩ := by
      fin_cases ia <;> fin_cases ib <;>
        first
        | exact absurd rfl hne
        | exact ⟨_, by decide, rfl, rfl⟩
    rcases hidx with ⟨e, he, hre, hjr⟩
    rw [hre, hjr]
    exact hr3_ser e he i hi
  have hfne : ∀ {a b : Fin 4}, a.val ≠ b.val → a ≠ b :=
    fun h heq => h (congrArg Fin.val heq)
  have hsum4_0 : ∀ (F : Fin 4 → ℂ), ∑ x ∈ Finset.univ.erase (0 : Fin 4), F x = F 1 + F 2 + F 3 := by
    intro F; rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]; ring
  have hsum4_1 : ∀ (F : Fin 4 → ℂ), ∑ x ∈ Finset.univ.erase (1 : Fin 4), F x = F 0 + F 2 + F 3 := by
    intro F; rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]; ring
  have hsum4_2 : ∀ (F : Fin 4 → ℂ), ∑ x ∈ Finset.univ.erase (2 : Fin 4), F x = F 0 + F 1 + F 3 := by
    intro F; rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]; ring
  have hsum4_3 : ∀ (F : Fin 4 → ℂ), ∑ x ∈ Finset.univ.erase (3 : Fin 4), F x = F 0 + F 1 + F 2 := by
    intro F; rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]; ring
  have hacc1_ser : ∀ (ia : Fin 4) {j : ℕ}, j < K →
      (evalJetPolyCurve γ (jetAccel1 ia)).coeff j =
        sL ^ (3 * j) / ((j.factorial : ℂ) * M0 ^ (5 * j + 4)) *
          ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
            if k == ia.val then s
            else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx ia.val k))
              ((List.range (j + 1)).map (fun r => rectGetAt (pos1L k) r - rectGetAt (pos1L ia.val) r)) j) 0 := by
    intro ia j hj
    unfold jetAccel1
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ ib : Fin 4, ib ≠ ia →
        (evalJetPolyCurve γ (jetRecip ia ib ^ 3 * (jetPos1 ib - jetPos1 ia))).coeff j =
          sL ^ (3 * j) / ((j.factorial : ℂ) * M0 ^ (5 * j + 4)) *
            rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx ia.val ib.val))
              ((List.range (j + 1)).map (fun r => rectGetAt (pos1L ib.val) r - rectGetAt (pos1L ia.val) r)) j := by
      intro ib hne
      rw [map_mul, map_sub,
          poly_coeff_mul_congr_both _ (ser 0 3 (rectGetRow st.r3 (rectFlowEdgeIdx ia.val ib.val)))
            _ (ser 0 1 ((List.range (j + 1)).map (fun r => rectGetAt (pos1L ib.val) r - rectGetAt (pos1L ia.val) r)))
            (fun r hr => hrec_ser ia ib hne.symm r (le_trans hr hj.le))
            (fun r hr => by
              rw [Polynomial.coeff_sub, hpos1_ser ib r (le_trans hr hj.le),
                  hpos1_ser ia r (le_trans hr hj.le), ← Polynomial.coeff_sub]
              exact hser_sub 0 1 _ _ hj.le hr),
          hser_mul 0 0 3 1 _ _ hj.le]
      rfl
    rcases ia with ⟨_ | _ | _ | _ | n, hlt⟩
    · change (∑ x ∈ Finset.univ.erase (0 : Fin 4), _) = _
      rw [hsum4_0, hterm 1 (hfne (by norm_num)), hterm 2 (hfne (by norm_num)), hterm 3 (hfne (by norm_num))]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Fin.reduceFinMk]
      rw [foldl4_skip_0]; ring
    · change (∑ x ∈ Finset.univ.erase (1 : Fin 4), _) = _
      rw [hsum4_1, hterm 0 (hfne (by norm_num)), hterm 2 (hfne (by norm_num)), hterm 3 (hfne (by norm_num))]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Fin.reduceFinMk]
      rw [foldl4_skip_1]; ring
    · change (∑ x ∈ Finset.univ.erase (2 : Fin 4), _) = _
      rw [hsum4_2, hterm 0 (hfne (by norm_num)), hterm 1 (hfne (by norm_num)), hterm 3 (hfne (by norm_num))]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Fin.reduceFinMk]
      rw [foldl4_skip_2]; ring
    · change (∑ x ∈ Finset.univ.erase (3 : Fin 4), _) = _
      rw [hsum4_3, hterm 0 (hfne (by norm_num)), hterm 1 (hfne (by norm_num)), hterm 2 (hfne (by norm_num))]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Fin.reduceFinMk]
      rw [foldl4_skip_3]; ring
    · omega
  have hacc2_ser : ∀ (ia : Fin 4) {j : ℕ}, j < K →
      (evalJetPolyCurve γ (jetAccel2 ia)).coeff j =
        sL ^ (3 * j) / ((j.factorial : ℂ) * M0 ^ (5 * j + 4)) *
          ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
            if k == ia.val then s
            else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx ia.val k))
              ((List.range (j + 1)).map (fun r => rectGetAt (pos2L k) r - rectGetAt (pos2L ia.val) r)) j) 0 := by
    intro ia j hj
    unfold jetAccel2
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ ib : Fin 4, ib ≠ ia →
        (evalJetPolyCurve γ (jetRecip ia ib ^ 3 * (jetPos2 ib - jetPos2 ia))).coeff j =
          sL ^ (3 * j) / ((j.factorial : ℂ) * M0 ^ (5 * j + 4)) *
            rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx ia.val ib.val))
              ((List.range (j + 1)).map (fun r => rectGetAt (pos2L ib.val) r - rectGetAt (pos2L ia.val) r)) j := by
      intro ib hne
      rw [map_mul, map_sub,
          poly_coeff_mul_congr_both _ (ser 0 3 (rectGetRow st.r3 (rectFlowEdgeIdx ia.val ib.val)))
            _ (ser 0 1 ((List.range (j + 1)).map (fun r => rectGetAt (pos2L ib.val) r - rectGetAt (pos2L ia.val) r)))
            (fun r hr => hrec_ser ia ib hne.symm r (le_trans hr hj.le))
            (fun r hr => by
              rw [Polynomial.coeff_sub, hpos2_ser ib r (le_trans hr hj.le),
                  hpos2_ser ia r (le_trans hr hj.le), ← Polynomial.coeff_sub]
              exact hser_sub 0 1 _ _ hj.le hr),
          hser_mul 0 0 3 1 _ _ hj.le]
      rfl
    rcases ia with ⟨_ | _ | _ | _ | n, hlt⟩
    · change (∑ x ∈ Finset.univ.erase (0 : Fin 4), _) = _
      rw [hsum4_0, hterm 1 (hfne (by norm_num)), hterm 2 (hfne (by norm_num)), hterm 3 (hfne (by norm_num))]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Fin.reduceFinMk]
      rw [foldl4_skip_0]; ring
    · change (∑ x ∈ Finset.univ.erase (1 : Fin 4), _) = _
      rw [hsum4_1, hterm 0 (hfne (by norm_num)), hterm 2 (hfne (by norm_num)), hterm 3 (hfne (by norm_num))]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Fin.reduceFinMk]
      rw [foldl4_skip_1]; ring
    · change (∑ x ∈ Finset.univ.erase (2 : Fin 4), _) = _
      rw [hsum4_2, hterm 0 (hfne (by norm_num)), hterm 1 (hfne (by norm_num)), hterm 3 (hfne (by norm_num))]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Fin.reduceFinMk]
      rw [foldl4_skip_2]; ring
    · change (∑ x ∈ Finset.univ.erase (3 : Fin 4), _) = _
      rw [hsum4_3, hterm 0 (hfne (by norm_num)), hterm 1 (hfne (by norm_num)), hterm 2 (hfne (by norm_num))]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Fin.reduceFinMk]
      rw [foldl4_skip_3]; ring
    · omega
  have hrd_ser : ∀ (ia ib : Fin 4), ia ≠ ib → ∀ {j : ℕ}, j < K →
      (evalJetPolyCurve γ (jetRecipDeriv ia ib)).coeff j =
        sL ^ (3 * j + 1) / ((j.factorial : ℂ) * M0 ^ (5 * j + 5)) *
          (-(rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx ia.val ib.val))
            ((List.range (j + 1)).map (fun r =>
              rectBinomConv
                ((List.range (j + 1)).map (fun s => rectGetAt (pos1L ib.val) s - rectGetAt (pos1L ia.val) s))
                ((List.range (j + 1)).map (fun s => rectGetAt (vel1L ib.val) s - rectGetAt (vel1L ia.val) s)) r +
              rectBinomConv
                ((List.range (j + 1)).map (fun s => rectGetAt (pos2L ib.val) s - rectGetAt (pos2L ia.val) s))
                ((List.range (j + 1)).map (fun s => rectGetAt (vel2L ib.val) s - rectGetAt (vel2L ia.val) s)) r)) j)) := by
    intro ia ib hne j hj
    unfold jetRecipDeriv
    rw [map_neg, Polynomial.coeff_neg, map_mul]
    let dp1 := (List.range (j + 1)).map (fun s => rectGetAt (pos1L ib.val) s - rectGetAt (pos1L ia.val) s)
    let dv1 := (List.range (j + 1)).map (fun s => rectGetAt (vel1L ib.val) s - rectGetAt (vel1L ia.val) s)
    let dp2 := (List.range (j + 1)).map (fun s => rectGetAt (pos2L ib.val) s - rectGetAt (pos2L ia.val) s)
    let dv2 := (List.range (j + 1)).map (fun s => rectGetAt (vel2L ib.val) s - rectGetAt (vel2L ia.val) s)
    let dotL := (List.range (j + 1)).map (fun r => rectBinomConv dp1 dv1 r + rectBinomConv dp2 dv2 r)
    rw [poly_coeff_mul_congr_both _ (ser 0 3 (rectGetRow st.r3 (rectFlowEdgeIdx ia.val ib.val)))
      _ (ser 1 2 dotL)
      (fun r hr => hrec_ser ia ib hne r (le_trans hr hj.le))
      (fun r hr => by
        have hmul1 : ((evalJetPolyCurve γ (jetPos1 ib) - evalJetPolyCurve γ (jetPos1 ia)) *
            (evalJetPolyCurve γ (jetVel1 ib) - evalJetPolyCurve γ (jetVel1 ia))).coeff r =
            (ser 0 1 dp1 * ser 1 1 dv1).coeff r :=
          poly_coeff_mul_congr_both _ (ser 0 1 dp1) _ (ser 1 1 dv1)
            (fun s hs => by
              rw [Polynomial.coeff_sub, hpos1_ser ib s (le_trans (le_trans hs hr) hj.le),
                  hpos1_ser ia s (le_trans (le_trans hs hr) hj.le), ← Polynomial.coeff_sub]
              exact hser_sub 0 1 _ _ hj.le (le_trans hs hr))
            (fun s hs => by
              rw [Polynomial.coeff_sub, hvel1_ser ib s (le_trans (le_trans hs hr) hj.le),
                  hvel1_ser ia s (le_trans (le_trans hs hr) hj.le), ← Polynomial.coeff_sub]
              exact hser_sub 1 1 _ _ hj.le (le_trans hs hr))
        have hmul2 : ((evalJetPolyCurve γ (jetPos2 ib) - evalJetPolyCurve γ (jetPos2 ia)) *
            (evalJetPolyCurve γ (jetVel2 ib) - evalJetPolyCurve γ (jetVel2 ia))).coeff r =
            (ser 0 1 dp2 * ser 1 1 dv2).coeff r :=
          poly_coeff_mul_congr_both _ (ser 0 1 dp2) _ (ser 1 1 dv2)
            (fun s hs => by
              rw [Polynomial.coeff_sub, hpos2_ser ib s (le_trans (le_trans hs hr) hj.le),
                  hpos2_ser ia s (le_trans (le_trans hs hr) hj.le), ← Polynomial.coeff_sub]
              exact hser_sub 0 1 _ _ hj.le (le_trans hs hr))
            (fun s hs => by
              rw [Polynomial.coeff_sub, hvel2_ser ib s (le_trans (le_trans hs hr) hj.le),
                  hvel2_ser ia s (le_trans (le_trans hs hr) hj.le), ← Polynomial.coeff_sub]
              exact hser_sub 1 1 _ _ hj.le (le_trans hs hr))
        rw [map_add, map_mul, map_mul, map_sub, map_sub, map_sub, map_sub, Polynomial.coeff_add,
            hmul1, hmul2,
            hser_mul 0 1 1 1 _ _ (le_trans hr hj.le),
            hser_mul 0 1 1 1 _ _ (le_trans hr hj.le),
            hser_coeff 1 2 dotL (le_trans hr hj.le)]
        dsimp only [dotL]
        rw [rectGetAt_map_range (j + 1) _ (by omega)]
        ring)]
    rw [hser_mul 0 1 3 2 _ _ hj.le]
    dsimp only [dotL, dp1, dv1, dp2, dv2]
    ring
  -- Verify `hODE` of `evalJetPolyCurve_coeff_eq_iterate_polyLieDeriv`:
  have hODE : ∀ (m : Fin 17) (j : ℕ), j < K →
      (Polynomial.derivative (γ m)).coeff j = (evalJetPolyCurve γ (jetFlow17 m)).coeff j := by
    intro m j hj
    rw [Polynomial.coeff_derivative]
    dsimp only [γ]
    rw [hser_coeff _ 1 _ (by omega)]
    have hfj : ((j + 1).factorial : ℂ) = ((j : ℂ) + 1) * (j.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hjp1_ne : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hM56 : M0 ^ (5 * (j + 1) + 1) = M0 ^ (5 * j + 6) := rfl
    have hM6_ne : M0 ^ (5 * j + 6) ≠ 0 := pow_ne_zero _ hM0
    have hlhs : sL ^ (3 * (j + 1) + rectVelShift m.val) /
        (((j + 1).factorial : ℂ) * M0 ^ (5 * (j + 1) + 1)) *
        rectGetAt (rectGetRow st.g m.val) (j + 1) * ((j : ℂ) + 1) =
        sL ^ (3 * j + 3 + rectVelShift m.val) / ((j.factorial : ℂ) * M0 ^ (5 * j + 6)) *
          rectGetAt (rectGetRow (rectFlowStep 1 (u : ℂ) st j).g m.val) (K + 1) := by
      rw [hstep_at j hj m.val m.2, hfj, hM56,
          show 3 * (j + 1) + rectVelShift m.val = 3 * j + 3 + rectVelShift m.val by omega]
      field_simp [hfj_ne, hjp1_ne, hM6_ne]
    rw [hlhs]
    -- Unfold `(rectFlowStep 1 (u : ℂ) st j).g` at `(K + 1)`:
    have hstep_val : rectGetAt (rectGetRow (rectFlowStep 1 (u : ℂ) st j).g m.val) (K + 1) =
        rectGetAt (let x := 1 - (u : ℂ) * (u : ℂ); let y := 2 * (u : ℂ); let d := 1 + (u : ℂ) * (u : ℂ)
          let M0' := 2 * x * y * d; let M0_2 := M0' * M0'; let M0_4 := M0_2 * M0_2
          let xy := x * y; let xy2 := (1 : ℂ) * xy * xy
          let subL (a b : List ℂ) := (List.range (j + 1)).map (fun k => rectGetAt a k - rectGetAt b k)
          let acc1 (i : ℕ) := ([0, 1, 2, 3] : List ℕ).foldl (fun s k => if k == i then s else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (subL (pos1L k) (pos1L i)) j) 0
          let acc2 (i : ℕ) := ([0, 1, 2, 3] : List ℕ).foldl (fun s k => if k == i then s else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) (subL (pos2L k) (pos2L i)) j) 0
          let rd (i k : ℕ) :=
            let dp1 := subL (pos1L k) (pos1L i); let dv1 := subL (vel1L k) (vel1L i)
            let dp2 := subL (pos2L k) (pos2L i); let dv2 := subL (vel2L k) (vel2L i)
            let dotL := (List.range (j + 1)).map (fun r => rectBinomConv dp1 dv1 r + rectBinomConv dp2 dv2 r);
            -(xy * rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) dotL j)
          [ M0_4 * xy * rectGetAt (rectGetRow st.g 5) j,
            M0_4 * xy * rectGetAt (rectGetRow st.g 7) j + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 2) j,
            M0_4 * xy * rectGetAt (rectGetRow st.g 8) j - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 1) j,
            M0_4 * xy * rectGetAt (rectGetRow st.g 9) j + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 4) j,
            M0_4 * xy * rectGetAt (rectGetRow st.g 10) j - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 3) j,
            xy2 * (acc1 0 - acc1 3) + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 6) j,
            xy2 * (acc2 0 - acc2 3) - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 5) j,
            xy2 * (acc1 1 - acc1 3) + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 8) j,
            xy2 * (acc2 1 - acc2 3) - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 7) j,
            xy2 * (acc1 2 - acc1 3) + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 10) j,
            xy2 * (acc2 2 - acc2 3) - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 9) j,
            rd 0 1, rd 0 2, rd 0 3, rd 1 2, rd 1 3, rd 2 3 ]) m.val := by
      unfold rectFlowStep; dsimp only
      rw [rectGetRow_map_range 17 _ m.2, rectGetAt_append_singleton _ _ (hgl m.val m.2)]
      simp only [lt_irrefl, eq_self, ↓reduceIte]
      dsimp only [pos1L, pos2L, vel1L, vel2L]
    rw [hstep_val]
    have hsL3 : sL ^ (3 * j + 3) = sL ^ (3 * j + 1) * sL ^ 2 := by rw [← pow_add]
    have hsL4_0 : sL ^ (3 * j + 4) = sL ^ (3 * j) * (sL ^ 2) ^ 2 := by
      rw [← pow_mul, ← pow_add]
    have hsL2_j : sL ^ (3 * j + 2) = sL ^ (3 * j) * sL ^ 2 := by rw [← pow_add]
    have hM0_def : 2 * (1 - (u : ℂ) * (u : ℂ)) * (2 * (u : ℂ)) * (1 + (u : ℂ) * (u : ℂ)) = M0 := by
      dsimp [M0]; ring
    have hom_g : ∀ (idx : Fin 17),
        (evalJetPolyCurve γ (jetOmega * MvPolynomial.X idx)).coeff j =
          sL ^ (3 * j + 1 + rectVelShift idx.val) / ((j.factorial : ℂ) * M0 ^ (5 * j + 3)) *
            rectBinomConv st.om (rectGetRow st.g idx.val) j := by
      intro idx
      unfold jetOmega
      rw [map_mul, map_mul, hev_X, hev_X, hev_X,
          poly_coeff_mul_congr_both _ (ser 1 2 st.om) _ (γ idx)
            (fun r hr => hom_ser r (le_trans hr hj.le)) (fun _ _ => rfl)]
      dsimp only [γ]
      rw [hser_mul 1 (rectVelShift idx.val) 2 1 _ _ hj.le]
    have hM1_ne : M0 ^ (5 * j + 1) ≠ 0 := pow_ne_zero _ hM0
    have hM3_ne : M0 ^ (5 * j + 3) ≠ 0 := pow_ne_zero _ hM0
    have hM5_ne : M0 ^ (5 * j + 5) ≠ 0 := pow_ne_zero _ hM0
    have hM_s1 : M0 ^ (5 * j + 6) = M0 ^ (5 * j + 1) * M0 ^ 5 := by rw [← pow_add]
    have hM_s3 : M0 ^ (5 * j + 6) = M0 ^ (5 * j + 3) * M0 ^ 3 := by rw [← pow_add]
    have hM_s5 : M0 ^ (5 * j + 6) = M0 ^ (5 * j + 5) * M0 := by rw [pow_succ]
    have h31 : M0 ^ (5 * j + 3) = M0 ^ (5 * j + 1) * M0 ^ 2 := by rw [← pow_add]
    have h43 : M0 ^ (5 * j + 4) = M0 ^ (5 * j + 3) * M0 := by rw [pow_succ]
    have hv1 : (1 : Fin 17).val = 1 := rfl
    have hv2 : (2 : Fin 17).val = 2 := rfl
    have hv3 : (3 : Fin 17).val = 3 := rfl
    have hv4 : (4 : Fin 17).val = 4 := rfl
    have hv5 : (5 : Fin 17).val = 5 := rfl
    have hv6 : (6 : Fin 17).val = 6 := rfl
    have hv7 : (7 : Fin 17).val = 7 := rfl
    have hv8 : (8 : Fin 17).val = 8 := rfl
    have hv9 : (9 : Fin 17).val = 9 := rfl
    have hv10 : (10 : Fin 17).val = 10 := rfl
    have hv3_4 : (3 : Fin 4).val = 3 := rfl
    fin_cases m <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · -- m = 0
      have hv0 : (0 : Fin 17).val = 0 := rfl
      rw [rectVelShift_fin0]; dsimp only [hv0, Fin.isValue, Nat.add_zero, jetFlow17, rectGetAt]
      rw [hev_X, hser_coeff _ 1 _ hj.le, rectVelShift_fin5, hv5, hM0_def, hsL3, hM_s1]
      field_simp [hfj_ne, hM1_ne, hM0]
      rw [hsL2]; dsimp only [M0]; ring
    · -- m = 1
      rw [rectVelShift_fin1]; dsimp only [hv1, Fin.isValue, Nat.add_zero, jetFlow17, rectGetAt]
      rw [map_add, Polynomial.coeff_add, hev_X, hom_g 2, hser_coeff _ 1 _ hj.le,
          rectVelShift_fin7, rectVelShift_fin2, hv7, hv2, hM0_def, hsL3, hM_s1, h31]
      dsimp only [Nat.add_zero]
      field_simp [hfj_ne, hM1_ne, hM0]
      rw [hsL2]; dsimp only [M0]; ring
    · -- m = 2
      rw [rectVelShift_fin2]; dsimp only [hv2, Fin.isValue, Nat.add_zero, jetFlow17, rectGetAt]
      rw [map_sub, Polynomial.coeff_sub, hev_X, hom_g 1, hser_coeff _ 1 _ hj.le,
          rectVelShift_fin8, rectVelShift_fin1, hv8, hv1, hM0_def, hsL3, hM_s1, h31]
      dsimp only [Nat.add_zero]
      field_simp [hfj_ne, hM1_ne, hM0]
      rw [hsL2]; dsimp only [M0]; ring
    · -- m = 3
      rw [rectVelShift_fin3]; dsimp only [hv3, Fin.isValue, Nat.add_zero, jetFlow17, rectGetAt]
      rw [map_add, Polynomial.coeff_add, hev_X, hom_g 4, hser_coeff _ 1 _ hj.le,
          rectVelShift_fin9, rectVelShift_fin4, hv9, hv4, hM0_def, hsL3, hM_s1, h31]
      dsimp only [Nat.add_zero]
      field_simp [hfj_ne, hM1_ne, hM0]
      rw [hsL2]; dsimp only [M0]; ring
    · -- m = 4
      rw [rectVelShift_fin4]; dsimp only [hv4, Fin.isValue, Nat.add_zero, jetFlow17, rectGetAt]
      rw [map_sub, Polynomial.coeff_sub, hev_X, hom_g 3, hser_coeff _ 1 _ hj.le,
          rectVelShift_fin10, rectVelShift_fin3, hv10, hv3, hM0_def, hsL3, hM_s1, h31]
      dsimp only [Nat.add_zero]
      field_simp [hfj_ne, hM1_ne, hM0]
      rw [hsL2]; dsimp only [M0]; ring
    · -- m = 5
      rw [rectVelShift_fin5]; dsimp only [hv5, Fin.isValue, jetFlow17, rectGetAt]
      rw [map_add, map_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
          hacc1_ser 0 hj, hacc1_ser 3 hj, hom_g 6, rectVelShift_fin6, hv6,
          hM0_def, show 3 * j + 3 + 1 = 3 * j + 4 by rfl, show 3 * j + 1 + 1 = 3 * j + 2 by rfl,
          hM_s3, h43]
      dsimp only [Fin.val_zero, fin4_val_three]
      field_simp [hfj_ne, hM3_ne, hM0]
      rw [hsL4_0, hsL2_j, hsL2]; dsimp only [M0]; ring
    · -- m = 6
      rw [rectVelShift_fin6]; dsimp only [hv6, Fin.isValue, jetFlow17, rectGetAt]
      rw [map_sub, map_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
          hacc2_ser 0 hj, hacc2_ser 3 hj, hom_g 5, rectVelShift_fin5, hv5,
          hM0_def, show 3 * j + 3 + 1 = 3 * j + 4 by rfl, show 3 * j + 1 + 1 = 3 * j + 2 by rfl,
          hM_s3, h43]
      dsimp only [Fin.val_zero, fin4_val_three]
      field_simp [hfj_ne, hM3_ne, hM0]
      rw [hsL4_0, hsL2_j, hsL2]; dsimp only [M0]; ring
    · -- m = 7
      rw [rectVelShift_fin7]; dsimp only [hv7, Fin.isValue, jetFlow17, rectGetAt]
      rw [map_add, map_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
          hacc1_ser 1 hj, hacc1_ser 3 hj, hom_g 8, rectVelShift_fin8, hv8,
          hM0_def, show 3 * j + 3 + 1 = 3 * j + 4 by rfl, show 3 * j + 1 + 1 = 3 * j + 2 by rfl,
          hM_s3, h43]
      dsimp only [Fin.val_one, fin4_val_three]
      field_simp [hfj_ne, hM3_ne, hM0]
      rw [hsL4_0, hsL2_j, hsL2]; dsimp only [M0]; ring
    · -- m = 8
      rw [rectVelShift_fin8]; dsimp only [hv8, Fin.isValue, jetFlow17, rectGetAt]
      rw [map_sub, map_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
          hacc2_ser 1 hj, hacc2_ser 3 hj, hom_g 7, rectVelShift_fin7, hv7,
          hM0_def, show 3 * j + 3 + 1 = 3 * j + 4 by rfl, show 3 * j + 1 + 1 = 3 * j + 2 by rfl,
          hM_s3, h43]
      dsimp only [Fin.val_one, fin4_val_three]
      field_simp [hfj_ne, hM3_ne, hM0]
      rw [hsL4_0, hsL2_j, hsL2]; dsimp only [M0]; ring
    · -- m = 9
      rw [rectVelShift_fin9]; dsimp only [hv9, Fin.isValue, jetFlow17, rectGetAt]
      rw [map_add, map_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
          hacc1_ser 2 hj, hacc1_ser 3 hj, hom_g 10, rectVelShift_fin10, hv10,
          hM0_def, show 3 * j + 3 + 1 = 3 * j + 4 by rfl, show 3 * j + 1 + 1 = 3 * j + 2 by rfl,
          hM_s3, h43]
      dsimp only [Fin.val_two, fin4_val_three]
      field_simp [hfj_ne, hM3_ne, hM0]
      rw [hsL4_0, hsL2_j, hsL2]; dsimp only [M0]; ring
    · -- m = 10
      rw [rectVelShift_fin10]; dsimp only [hv10, Fin.isValue, jetFlow17, rectGetAt]
      rw [map_sub, map_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
          hacc2_ser 2 hj, hacc2_ser 3 hj, hom_g 9, rectVelShift_fin9, hv9,
          hM0_def, show 3 * j + 3 + 1 = 3 * j + 4 by rfl, show 3 * j + 1 + 1 = 3 * j + 2 by rfl,
          hM_s3, h43]
      dsimp only [Fin.val_two, fin4_val_three]
      field_simp [hfj_ne, hM3_ne, hM0]
      rw [hsL4_0, hsL2_j, hsL2]; dsimp only [M0]; ring
    · -- m = 11..16
      have hv11 : (11 : Fin 17).val = 11 := rfl
      rw [rectVelShift_fin11, hv11]; dsimp only [Fin.isValue, Nat.add_zero, jetFlow17, rectGetAt]
      rw [hrd_ser 0 1 (hfne (by norm_num)) hj, hsL3, hM_s5]
      dsimp only [Fin.val_zero, Fin.val_one]
      field_simp [hfj_ne, hM5_ne, hM0]
      rw [hsL2]; dsimp only [M0]; ring
    · have hv12 : (12 : Fin 17).val = 12 := rfl
      rw [rectVelShift_fin12, hv12]; dsimp only [Fin.isValue, Nat.add_zero, jetFlow17, rectGetAt]
      rw [hrd_ser 0 2 (hfne (by norm_num)) hj, hsL3, hM_s5]
      dsimp only [Fin.val_zero, Fin.val_two]
      field_simp [hfj_ne, hM5_ne, hM0]
      rw [hsL2]; dsimp only [M0]; ring
    · have hv13 : (13 : Fin 17).val = 13 := rfl
      rw [rectVelShift_fin13, hv13]; dsimp only [Fin.isValue, Nat.add_zero, jetFlow17, rectGetAt]
      rw [hrd_ser 0 3 (hfne (by norm_num)) hj, hsL3, hM_s5]
      dsimp only [Fin.val_zero, fin4_val_three]
      field_simp [hfj_ne, hM5_ne, hM0]
      rw [hsL2]; dsimp only [M0]; ring
    · have hv14 : (14 : Fin 17).val = 14 := rfl
      rw [rectVelShift_fin14, hv14]; dsimp only [Fin.isValue, Nat.add_zero, jetFlow17, rectGetAt]
      rw [hrd_ser 1 2 (hfne (by norm_num)) hj, hsL3, hM_s5]
      dsimp only [Fin.val_one, Fin.val_two]
      field_simp [hfj_ne, hM5_ne, hM0]
      rw [hsL2]; dsimp only [M0]; ring
    · have hv15 : (15 : Fin 17).val = 15 := rfl
      rw [rectVelShift_fin15, hv15]; dsimp only [Fin.isValue, Nat.add_zero, jetFlow17, rectGetAt]
      rw [hrd_ser 1 3 (hfne (by norm_num)) hj, hsL3, hM_s5]
      dsimp only [Fin.val_one, fin4_val_three]
      field_simp [hfj_ne, hM5_ne, hM0]
      rw [hsL2]; dsimp only [M0]; ring
    · have hv16 : (16 : Fin 17).val = 16 := rfl
      rw [rectVelShift_fin16, hv16]; dsimp only [Fin.isValue, Nat.add_zero, jetFlow17, rectGetAt]
      rw [hrd_ser 2 3 (hfne (by norm_num)) hj, hsL3, hM_s5]
      dsimp only [Fin.val_two, fin4_val_three]
      field_simp [hfj_ne, hM5_ne, hM0]
      rw [hsL2]; dsimp only [M0]; ring
  -- Apply `evalJetPolyCurve_coeff_eq_iterate_polyLieDeriv` at `P = jetPotential6`!
  have hlie := evalJetPolyCurve_coeff_eq_iterate_polyLieDeriv γ K hODE hk jetPotential6
  rw [aeval_map_splitJet17Hom_eq_eval₂Hom]
  have hγ0_fun : splitEvalVec17 (jetShapeVecC (unitRectConfig u)) (rectVelVec u 0 0 b c p q) =
      (fun m => (γ m).coeff 0) := by
    funext m; exact (hγ0 m).symm
  have hpot_iter : ∀ n : ℕ, jetPotDeriv n = (polyLieDeriv jetFlow17)^[n] jetPotential6 := by
    intro n
    induction n with
    | zero => rfl
    | succ r ihr => rw [jetPotDeriv, ihr, Function.iterate_succ_apply']
  rw [hγ0_fun, hpot_iter k, ← hlie]
  unfold jetPotential6
  simp only [map_add, Polynomial.coeff_add, hev_X]
  dsimp only [γ, fin17_val_11, fin17_val_12, fin17_val_13, fin17_val_14, fin17_val_15, fin17_val_16]
  rw [hser_coeff _ 1 _ hk, hser_coeff _ 1 _ hk, hser_coeff _ 1 _ hk,
      hser_coeff _ 1 _ hk, hser_coeff _ 1 _ hk, hser_coeff _ 1 _ hk,
      rectVelShift_11, rectVelShift_12, rectVelShift_13,
      rectVelShift_14, rectVelShift_15, rectVelShift_16]
  simp only [add_zero]
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hMk : M0 ^ (5 * k + 1) ≠ 0 := pow_ne_zero _ hM0
  unfold rectPotScaled
  rw [← hst_eq]
  change (k.factorial : ℂ) * _ = sL ^ (3 * k) / M0 ^ (5 * k + 1) *
    (rectGetAt (rectGetRow st.g 11) k + rectGetAt (rectGetRow st.g 12) k +
      rectGetAt (rectGetRow st.g 13) k + rectGetAt (rectGetRow st.g 14) k +
      rectGetAt (rectGetRow st.g 15) k + rectGetAt (rectGetRow st.g 16) k)
  field_simp [hfk, hMk]

private lemma aeval_smul_of_isHomogeneous_rect {d : ℕ} {P : MvPolynomial (Fin 6) ℂ}
    (hP : P.IsHomogeneous d) (lam : ℂ) (v : Fin 6 → ℂ) :
    MvPolynomial.aeval (fun i => lam * v i) P = lam ^ d * MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hdeg : (∑ i : Fin 6, x i) = d := by
    have h := hP (MvPolynomial.mem_support_iff.mp hx)
    rw [Finsupp.weight_apply] at h
    simpa [Finsupp.sum_fintype] using h
  have hprod : (∏ i : Fin 6, (lam * v i) ^ x i) = lam ^ d * ∏ i : Fin 6, v i ^ x i := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

/-- **Exact Top-Degree Homogeneous Component Bridge (`Case A`, `dsq = 0`, `0 sorry`):** -/
theorem aeval_homogComponent_jetPotDeriv_unitRect_ad_zero
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (b c p q : ℂ) {K k : ℕ} (hk : k ≤ K) :
    MvPolynomial.aeval (rectVelVec u 0 0 b c p q)
      (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (unitRectConfig u))).toRingHom
        (MvPolynomial.homogeneousComponent k (splitJet17Hom (jetPotDeriv k)))) =
      rectScaleL u ^ (3 * k) /
        ((2 * (1 - (u : ℂ) ^ 2) * (2 * (u : ℂ)) * (1 + (u : ℂ) ^ 2)) ^ (5 * k + 1)) *
        rectPotScaled 0 (u : ℂ) b c p q K k := by
  let evS : JetShapeRing →+* ℂ := (MvPolynomial.aeval (jetShapeVecC (unitRectConfig u))).toRingHom
  let v : Fin 6 → ℂ := rectVelVec u 0 0 b c p q
  let sL : ℂ := rectScaleL u
  let M0 : ℂ := 2 * (1 - (u : ℂ) ^ 2) * (2 * (u : ℂ)) * (1 + (u : ℂ) ^ 2)
  let c_scale : ℂ := sL ^ (3 * k) / M0 ^ (5 * k + 1)
  -- Construct two polynomials `Q₁, Q₂ : Polynomial ℂ` in `ξ = λ⁻²` agreeing at `ξ = (n + 1)²` for all `n : ℕ`:
  let Q₁ : Polynomial ℂ :=
    ∑ m ∈ Finset.range (k / 2 + 1),
      Polynomial.monomial m
        (MvPolynomial.aeval v
          (MvPolynomial.map evS
            (MvPolynomial.homogeneousComponent (k - 2 * m) (splitJet17Hom (jetPotDeriv k)))))
  let Q₂ : Polynomial ℂ :=
    Polynomial.C c_scale *
      rectPotScaled Polynomial.X (Polynomial.C (u : ℂ)) (Polynomial.C b)
        (Polynomial.C c) (Polynomial.C p) (Polynomial.C q) K k
  have heval_agree : ∀ n : ℕ, Q₁.eval (((n + 1 : ℕ) : ℂ) ^ 2) = Q₂.eval (((n + 1 : ℕ) : ℂ) ^ 2) := by
    intro n
    let δ : ℂ := ((n + 1 : ℕ) : ℂ)
    have hδ_ne : δ ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    let lam : ℂ := δ⁻¹
    have hlam_ne : lam ≠ 0 := inv_ne_zero hδ_ne
    have hv_smul : rectVelVec u 0 0 (lam * b) (lam * c) (lam * p) (lam * q) =
        fun i => lam * v i := by
      funext i; fin_cases i <;> (dsimp [rectVelVec, v]; ring)
    -- Evaluate `aeval (lam • v)` using `aeval_jetPotDeriv_unitRect_ad_zero`:
    have hfull := aeval_jetPotDeriv_unitRect_ad_zero hu (lam * b) (lam * c) (lam * p) (lam * q) hk
    -- On the LHS, expand `splitJet17Hom (jetPotDeriv k)` into homogeneous components:
    have hlhs : δ ^ k *
        MvPolynomial.aeval (rectVelVec u 0 0 (lam * b) (lam * c) (lam * p) (lam * q))
          (MvPolynomial.map evS (splitJet17Hom (jetPotDeriv k))) =
        Q₁.eval (δ ^ 2) := by
      rw [hv_smul]
      conv_lhs => rw [splitJet17Hom_sum_homogeneousComponents (hasVelParityBound_jetPotDeriv k)]
      rw [map_sum, map_sum, Finset.mul_sum]
      dsimp only [Q₁]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      have hhom : (MvPolynomial.map evS
          (MvPolynomial.homogeneousComponent (k - 2 * m) (splitJet17Hom (jetPotDeriv k)))).IsHomogeneous
          (k - 2 * m) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous _ _).map _
      rw [aeval_smul_of_isHomogeneous_rect hhom lam v, Polynomial.eval_monomial, ← mul_assoc,
          mul_comm _ ((δ ^ 2) ^ m)]
      congr 1
      have hpow_k : δ ^ k = δ ^ (k - 2 * m) * δ ^ (2 * m) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_k]
      have hcancel : δ ^ (k - 2 * m) * lam ^ (k - 2 * m) = 1 := by
        dsimp [lam]; rw [← mul_pow, mul_inv_cancel₀ hδ_ne, one_pow]
      calc δ ^ (k - 2 * m) * δ ^ (2 * m) * lam ^ (k - 2 * m)
          = (δ ^ (k - 2 * m) * lam ^ (k - 2 * m)) * δ ^ (2 * m) := by ring
        _ = (δ ^ 2) ^ m := by rw [hcancel, one_mul, pow_mul]
    -- On the RHS, apply `rectPotScaled_homog` with `δ` and `lam = δ⁻¹`:
    have hrhs : δ ^ k * (c_scale * rectPotScaled 1 (u : ℂ) (lam * b) (lam * c) (lam * p) (lam * q) K k) =
        Q₂.eval (δ ^ 2) := by
      have hhom_pot := rectPotScaled_homog δ 1 (u : ℂ) (lam * b) (lam * c) (lam * p) (lam * q) K k hk
      have hdl : δ * lam = 1 := mul_inv_cancel₀ hδ_ne
      simp only [mul_one, ← mul_assoc, hdl, one_mul] at hhom_pot
      calc δ ^ k * (c_scale * rectPotScaled 1 (u : ℂ) (lam * b) (lam * c) (lam * p) (lam * q) K k)
          = c_scale * (δ ^ k * rectPotScaled 1 (u : ℂ) (lam * b) (lam * c) (lam * p) (lam * q) K k) := by ring
        _ = c_scale * rectPotScaled (δ ^ 2) (u : ℂ) b c p q K k := by rw [← hhom_pot]
        _ = Q₂.eval (δ ^ 2) := by
            dsimp only [Q₂]
            rw [Polynomial.eval_mul, Polynomial.eval_C]
            congr 1
            have hmap := map_rectPotScaled (Polynomial.evalRingHom (δ ^ 2))
              Polynomial.X (Polynomial.C (u : ℂ)) (Polynomial.C b)
              (Polynomial.C c) (Polynomial.C p) (Polynomial.C q) K k
            simpa using hmap.symm
    rw [← hlhs, ← hrhs]
    exact congrArg (fun z => δ ^ k * z) hfull
  -- Deduce `Q₁ = Q₂` from agreement at `(n + 1)²` for `0 ≤ n ≤ (Q₁ - Q₂).natDegree`:
  have hQ_eq : Q₁ = Q₂ := by
    by_contra hne
    let D := Q₁ - Q₂
    have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
    let pts : Finset ℂ := (Finset.range (D.natDegree + 1)).image (fun n : ℕ => (((n + 1 : ℕ) : ℂ) ^ 2))
    have hinj : Set.InjOn (fun n : ℕ => (((n + 1 : ℕ) : ℂ) ^ 2)) ↑(Finset.range (D.natDegree + 1)) := by
      intro n₁ _ n₂ _ heq
      have hsq_c : (((n₁ + 1) ^ 2 : ℕ) : ℂ) = (((n₂ + 1) ^ 2 : ℕ) : ℂ) := by
        simpa [Nat.cast_pow] using heq
      have hsq_n : (n₁ + 1) ^ 2 = (n₂ + 1) ^ 2 := Nat.cast_injective hsq_c
      have heq_n : n₁ + 1 = n₂ + 1 := Nat.pow_left_injective (by decide : 2 ≠ 0) hsq_n
      omega
    have hcard : pts.card = D.natDegree + 1 := by
      dsimp [pts]; rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsub : pts ⊆ D.roots.toFinset := by
      intro z hz
      dsimp [pts] at hz
      rcases Finset.mem_image.mp hz with ⟨n, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_ne, Polynomial.IsRoot.def]
      dsimp [D]
      rw [Polynomial.eval_sub, heval_agree n, sub_self]
    have hle := le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' D))
    omega
  -- Evaluate `Q₁ = Q₂` at `0`:
  have hev0 := congrArg (Polynomial.eval 0) hQ_eq
  have hQ1_0 : Q₁.eval 0 =
      MvPolynomial.aeval v
        (MvPolynomial.map evS
          (MvPolynomial.homogeneousComponent k (splitJet17Hom (jetPotDeriv k)))) := by
    dsimp only [Q₁]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0
      rw [Polynomial.eval_monomial, zero_pow hm0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot
  have hQ2_0 : Q₂.eval 0 = c_scale * rectPotScaled 0 (u : ℂ) b c p q K k := by
    dsimp only [Q₂]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    have hmap := map_rectPotScaled (Polynomial.evalRingHom (0 : ℂ))
      Polynomial.X (Polynomial.C (u : ℂ)) (Polynomial.C b)
      (Polynomial.C c) (Polynomial.C p) (Polynomial.C q) K k
    simpa using hmap
  rw [hQ1_0, hQ2_0] at hev0
  exact hev0

/-! ### Exact Closed-Form `k = 2` Linear System & `k = 3` 3-Branch Factorization (`0 sorry`) -/

def rectU2Reduced {R : Type*} [CommRing R] (dsq u b c p q : R) : R :=
  32 * u ^ 3 * (u - 1) ^ 4 * (u + 1) ^ 6 *
      (u ^ 8 - 2 * u ^ 7 + 8 * u ^ 6 - 30 * u ^ 5 + 62 * u ^ 4 - 30 * u ^ 3 + 8 * u ^ 2 - 2 * u + 1) * b ^ 2 -
    1536 * u ^ 6 * (u - 1) ^ 6 * (u + 1) ^ 6 * b * c -
    128 * u ^ 4 * (u - 1) ^ 3 * (u + 1) ^ 3 *
      (9 * u ^ 8 - 12 * u ^ 6 + 22 * u ^ 4 - 4 * u ^ 2 + 1) * c ^ 2 +
    8 * u * (u - 1) * (u + 1) * (u ^ 2 + 1) ^ 5 *
      (u ^ 6 - 3 * u ^ 4 + 16 * u ^ 3 + 3 * u ^ 2 - 1) * p ^ 2 -
    16 * u * (u - 1) * (u + 1) * (u ^ 2 + 1) ^ 5 *
      (u ^ 6 - 3 * u ^ 4 + 4 * u ^ 3 + 3 * u ^ 2 - 1) * q ^ 2 -
    (u ^ 2 + 1) *
      (u ^ 16 + 16 * u ^ 13 - 4 * u ^ 12 - 48 * u ^ 11 + 64 * u ^ 10 + 32 * u ^ 9 +
        198 * u ^ 8 + 32 * u ^ 7 - 64 * u ^ 6 - 48 * u ^ 5 + 60 * u ^ 4 + 16 * u ^ 3 + 1) * dsq

lemma rectPotScaled_K_congr {R : Type*} [CommRing R] (dsq u b c p q : R)
    {K₁ K₂ k : ℕ} (hk1 : k ≤ K₁) (hk2 : k ≤ K₂) :
    rectPotScaled dsq u b c p q K₁ k = rectPotScaled dsq u b c p q K₂ k := by
  -- Both equal `rectPotScaled dsq u b c p q k k` by prefix stability:
  suffices h : ∀ K ≥ k, rectPotScaled dsq u b c p q K k = rectPotScaled dsq u b c p q k k by
    exact (h K₁ hk1).trans (h K₂ hk2).symm
  intro K hK
  obtain ⟨m, rfl⟩ : ∃ m, K = k + m := ⟨K - k, by omega⟩
  clear hK
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [← ihm]
    have hsplit : rectFlowRun dsq u b c p q (k + (m + 1)) =
        rectFlowStep dsq u (rectFlowRun dsq u b c p q (k + m)) (k + m) := by
      unfold rectFlowRun
      have haux : ∀ (a s : ℕ) (st : RectFlowState R),
          rectFlowSteps dsq u (a + 1) s st =
            rectFlowStep dsq u (rectFlowSteps dsq u a s st) (s + a) := by
        intro a
        induction a with
        | zero => intros; simp [rectFlowSteps]
        | succ a iha =>
          intro s st
          change rectFlowSteps dsq u (a + 1) (s + 1) (rectFlowStep dsq u st s) =
            rectFlowStep dsq u (rectFlowSteps dsq u a (s + 1) (rectFlowStep dsq u st s)) (s + (a + 1))
          rw [iha (s + 1) (rectFlowStep dsq u st s)]
          congr 1; omega
      simpa [Nat.add_assoc] using haux (k + m) 0 (rectFlowInit u b c p q)
    obtain ⟨hinv, _, _⟩ := rectFlowRun_invariants_and_step dsq u b c p q (k + m)
    have hpre : ∀ idx < 17,
        rectGetAt (rectGetRow (rectFlowRun dsq u b c p q (k + (m + 1))).g idx) k =
          rectGetAt (rectGetRow (rectFlowRun dsq u b c p q (k + m)).g idx) k := by
      intro idx hidx
      rw [hsplit]
      unfold rectFlowStep; dsimp only
      rw [rectGetRow_map_range 17 _ hidx, rectGetAt_append_singleton _ _ (hinv.1 idx hidx)]
      have hlt : k < k + m + 1 := by omega
      simp [hlt]
    unfold rectPotScaled
    dsimp only
    rw [hpre 11 (by omega), hpre 12 (by omega), hpre 13 (by omega),
        hpre 14 (by omega), hpre 15 (by omega), hpre 16 (by omega)]

private def rectPotSumAt {R : Type*} [CommRing R] (k : ℕ) (st : RectFlowState R) : R :=
  rectGetAt (rectGetRow st.g 11) k + rectGetAt (rectGetRow st.g 12) k +
    rectGetAt (rectGetRow st.g 13) k + rectGetAt (rectGetRow st.g 14) k +
    rectGetAt (rectGetRow st.g 15) k + rectGetAt (rectGetRow st.g 16) k

private def rectFlowStepXYD {R : Type*} [CommRing R] (dsq x y d : R)
    (st : RectFlowState R) (j : ℕ) : RectFlowState R :=
  let M0 := 2 * x * y * d
  let M0_2 := M0 * M0
  let M0_4 := M0_2 * M0_2
  let xy := x * y
  let xy2 := dsq * xy * xy
  let pos1 (i : ℕ) : List R :=
    if i == 0 then rectGetRow st.g 0
    else if i == 1 then rectGetRow st.g 1
    else if i == 2 then rectGetRow st.g 3
    else []
  let pos2 (i : ℕ) : List R :=
    if i == 1 then rectGetRow st.g 2
    else if i == 2 then rectGetRow st.g 4
    else []
  let vel1 (i : ℕ) : List R :=
    if i == 0 then rectGetRow st.g 5
    else if i == 1 then rectGetRow st.g 7
    else if i == 2 then rectGetRow st.g 9
    else []
  let vel2 (i : ℕ) : List R :=
    if i == 0 then rectGetRow st.g 6
    else if i == 1 then rectGetRow st.g 8
    else if i == 2 then rectGetRow st.g 10
    else []
  let subL (a b : List R) : List R :=
    (List.range (j + 1)).map (fun k => rectGetAt a k - rectGetAt b k)
  let acc1 (i : ℕ) :=
    ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
      if k == i then s
      else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k))
        (subL (pos1 k) (pos1 i)) j) 0
  let acc2 (i : ℕ) :=
    ([0, 1, 2, 3] : List ℕ).foldl (fun s k =>
      if k == i then s
      else s + rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k))
        (subL (pos2 k) (pos2 i)) j) 0
  let rd (i k : ℕ) :=
    let dp1 := subL (pos1 k) (pos1 i)
    let dv1 := subL (vel1 k) (vel1 i)
    let dp2 := subL (pos2 k) (pos2 i)
    let dv2 := subL (vel2 k) (vel2 i)
    let dotL := (List.range (j + 1)).map
      (fun r => rectBinomConv dp1 dv1 r + rectBinomConv dp2 dv2 r);
    -(xy * rectBinomConv (rectGetRow st.r3 (rectFlowEdgeIdx i k)) dotL j)
  let a13 := acc1 3
  let a23 := acc2 3
  let nv : List R := [
    M0_4 * xy * rectGetAt (rectGetRow st.g 5) j,
    M0_4 * xy * rectGetAt (rectGetRow st.g 7) j + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 2) j,
    M0_4 * xy * rectGetAt (rectGetRow st.g 8) j - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 1) j,
    M0_4 * xy * rectGetAt (rectGetRow st.g 9) j + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 4) j,
    M0_4 * xy * rectGetAt (rectGetRow st.g 10) j - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 3) j,
    xy2 * (acc1 0 - a13) + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 6) j,
    xy2 * (acc2 0 - a23) - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 5) j,
    xy2 * (acc1 1 - a13) + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 8) j,
    xy2 * (acc2 1 - a23) - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 7) j,
    xy2 * (acc1 2 - a13) + M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 10) j,
    xy2 * (acc2 2 - a23) - M0_2 * xy * rectBinomConv st.om (rectGetRow st.g 9) j,
    rd 0 1, rd 0 2, rd 0 3, rd 1 2, rd 1 3, rd 2 3
  ]
  let gNext := (List.range 17).map (fun m => rectGetRow st.g m ++ [rectGetAt nv m])
  let j1 := j + 1
  let omNext := st.om ++ [rectBinomConv (rectGetRow gNext 13) (rectGetRow gNext 6) j1]
  let r2Next := (List.range 6).map (fun e =>
    rectGetRow st.r2 e ++
      [rectBinomConv (rectGetRow gNext (11 + e)) (rectGetRow gNext (11 + e)) j1])
  let r3Next := (List.range 6).map (fun e =>
    rectGetRow st.r3 e ++
      [rectBinomConv (rectGetRow r2Next e) (rectGetRow gNext (11 + e)) j1])
  RectFlowState.mk gNext omNext r2Next r3Next

private lemma rectFlowStep_eq_XYD {R : Type*} [CommRing R] (dsq u : R)
    (st : RectFlowState R) (j : ℕ) :
    rectFlowStep dsq u st j = rectFlowStepXYD dsq (1 - u * u) (2 * u) (1 + u * u) st j := rfl

private def rectFlowInitXYD {R : Type*} [CommRing R] (x y d b c p q : R) : RectFlowState R :=
  let M0 := 2 * x * y * d
  let a0 := 2 * x * y * y; let a2 := 2 * x * x * y
  let a5 := M0 * (2 * q); let a6 := M0 * (-(2 * y * b + 2 * p))
  let a7 := M0 * (-2 * x * c); let a8 := M0 * (-2 * y * b)
  let a9 := M0 * (2 * (-x * c + q)); let a10 := M0 * (-2 * p)
  let a11 := 2 * y * d * d; let a13 := 2 * x * d * d
  let q0 := a11 * a11; let q1 := M0 * M0; let q2 := a13 * a13
  let c0 := q0 * a11; let c1 := q1 * M0; let c2 := q2 * a13
  ⟨[[a0], [a0], [a2], [0], [a2], [a5], [a6], [a7], [a8], [a9], [a10],
    [a11], [M0], [a13], [a13], [M0], [a11]],
   [a13 * a6],
   [[q0], [q1], [q2], [q2], [q1], [q0]],
   [[c0], [c1], [c2], [c2], [c1], [c0]]⟩

private lemma rectFlowInit_eq_XYD {R : Type*} [CommRing R] (u b c p q : R) :
    rectFlowInit u b c p q = rectFlowInitXYD (1 - u * u) (2 * u) (1 + u * u) b c p q := by
  have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
  have hv1 : -(4 * u * b + 2 * p) = -(2 * (2 * u) * b + 2 * p) := by ring
  have hv3 : -4 * u * b = -2 * (2 * u) * b := by ring
  unfold rectFlowInit rectFlowInitXYD
  dsimp only
  rw [hr6, hv1, hv3]
  rfl

private lemma rectFlowStepXYD_zero_cps {R S : Type*} [CommRing R] (dsq x y d : R)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 om0 : R)
    (q0 q1 q2 q3 q4 q5 c0 c1 c2 c3 c4 c5 : R)
    (cont : RectFlowState R → S) :
    cont (rectFlowStepXYD dsq x y d
      ⟨[[a0], [a1], [a2], [a3], [a4], [a5], [a6], [a7], [a8], [a9], [a10],
        [a11], [a12], [a13], [a14], [a15], [a16]],
       [om0],
       [[q0], [q1], [q2], [q3], [q4], [q5]],
       [[c0], [c1], [c2], [c3], [c4], [c5]]⟩ 0) =
    let M0 := 2 * x * y * d; let M0_2 := M0 * M0; let M0_4 := M0_2 * M0_2
    let xy := x * y; let xy2 := dsq * xy * xy
    let acc1_0 := 0 + c0 * (a1 - a0) + c1 * (a3 - a0) + c2 * (0 - a0)
    let acc1_1 := 0 + c0 * (a0 - a1) + c3 * (a3 - a1) + c4 * (0 - a1)
    let acc1_2 := 0 + c1 * (a0 - a3) + c3 * (a1 - a3) + c5 * (0 - a3)
    let acc1_3 := 0 + c2 * (a0 - 0) + c4 * (a1 - 0) + c5 * (a3 - 0)
    let acc2_0 := 0 + c0 * (a2 - 0) + c1 * (a4 - 0) + c2 * (0 - 0)
    let acc2_1 := 0 + c0 * (0 - a2) + c3 * (a4 - a2) + c4 * (0 - a2)
    let acc2_2 := 0 + c1 * (0 - a4) + c3 * (a2 - a4) + c5 * (0 - a4)
    let acc2_3 := 0 + c2 * (0 - 0) + c4 * (a2 - 0) + c5 * (a4 - 0)
    let n0 := M0_4 * xy * a5
    let n1 := M0_4 * xy * a7 + M0_2 * xy * (om0 * a2)
    let n2 := M0_4 * xy * a8 - M0_2 * xy * (om0 * a1)
    let n3 := M0_4 * xy * a9 + M0_2 * xy * (om0 * a4)
    let n4 := M0_4 * xy * a10 - M0_2 * xy * (om0 * a3)
    let n5 := xy2 * (acc1_0 - acc1_3) + M0_2 * xy * (om0 * a6)
    let n6 := xy2 * (acc2_0 - acc2_3) - M0_2 * xy * (om0 * a5)
    let n7 := xy2 * (acc1_1 - acc1_3) + M0_2 * xy * (om0 * a8)
    let n8 := xy2 * (acc2_1 - acc2_3) - M0_2 * xy * (om0 * a7)
    let n9 := xy2 * (acc1_2 - acc1_3) + M0_2 * xy * (om0 * a10)
    let n10 := xy2 * (acc2_2 - acc2_3) - M0_2 * xy * (om0 * a9)
    let n11 := -(xy * (c0 * ((a1 - a0) * (a7 - a5) + (a2 - 0) * (a8 - a6))))
    let n12 := -(xy * (c1 * ((a3 - a0) * (a9 - a5) + (a4 - 0) * (a10 - a6))))
    let n13 := -(xy * (c2 * ((0 - a0) * (0 - a5) + (0 - 0) * (0 - a6))))
    let n14 := -(xy * (c3 * ((a3 - a1) * (a9 - a7) + (a4 - a2) * (a10 - a8))))
    let n15 := -(xy * (c4 * ((0 - a1) * (0 - a7) + (0 - a2) * (0 - a8))))
    let n16 := -(xy * (c5 * ((0 - a3) * (0 - a9) + (0 - a4) * (0 - a10))))
    let om1 := (1 : R) * n13 * a6 + a13 * n6
    let nq0 := (1 : R) * n11 * a11 + a11 * n11
    let nq1 := (1 : R) * n12 * a12 + a12 * n12
    let nq2 := (1 : R) * n13 * a13 + a13 * n13
    let nq3 := (1 : R) * n14 * a14 + a14 * n14
    let nq4 := (1 : R) * n15 * a15 + a15 * n15
    let nq5 := (1 : R) * n16 * a16 + a16 * n16
    let nc0 := (1 : R) * nq0 * a11 + q0 * n11
    let nc1 := (1 : R) * nq1 * a12 + q1 * n12
    let nc2 := (1 : R) * nq2 * a13 + q2 * n13
    let nc3 := (1 : R) * nq3 * a14 + q3 * n14
    let nc4 := (1 : R) * nq4 * a15 + q4 * n15
    let nc5 := (1 : R) * nq5 * a16 + q5 * n16
    cont ⟨[[a0, n0], [a1, n1], [a2, n2], [a3, n3], [a4, n4],
           [a5, n5], [a6, n6], [a7, n7], [a8, n8], [a9, n9], [a10, n10],
           [a11, n11], [a12, n12], [a13, n13], [a14, n14], [a15, n15], [a16, n16]],
          [om0, om1],
          [[q0, nq0], [q1, nq1], [q2, nq2], [q3, nq3], [q4, nq4], [q5, nq5]],
          [[c0, nc0], [c1, nc1], [c2, nc2], [c3, nc3], [c4, nc4], [c5, nc5]]⟩ := by
  have hr17 : List.range 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := rfl
  have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
  have hr1 : List.range 1 = [0] := rfl
  have h11 : (Nat.choose 1 1 : R) = 1 := by norm_num
  unfold rectFlowStepXYD
  dsimp only
  rw [hr17, hr6, hr1]
  dsimp only [List.map, List.foldl, List.cons_append, List.nil_append,
    rectGetRow, rectGetAt, rectFlowEdgeIdx, rectBinomConv, rectBinomConvAux]
  rw [h11]
  rfl

private lemma rectPotSumXYD_step_one {R : Type*} [CommRing R] (dsq x y d : R)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : R)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 : R)
    (om : List R) (r2 : List (List R))
    (c0 c1 c2 c3 c4 c5 d0 d1 d2 d3 d4 d5 : R) :
    rectPotSumAt 2 (rectFlowStepXYD dsq x y d
      ⟨[[a0, b0], [a1, b1], [a2, b2], [a3, b3], [a4, b4],
        [a5, b5], [a6, b6], [a7, b7], [a8, b8], [a9, b9], [a10, b10],
        [a11, b11], [a12, b12], [a13, b13], [a14, b14], [a15, b15], [a16, b16]],
       om, r2,
       [[c0, d0], [c1, d1], [c2, d2], [c3, d3], [c4, d4], [c5, d5]]⟩ 1) =
    let xy := x * y
    let rd0 := -(xy * ((1 : R) * d0 * ((a1 - a0) * (a7 - a5) + (a2 - 0) * (a8 - a6)) +
      c0 * (((1 : R) * (b1 - b0) * (a7 - a5) + (a1 - a0) * (b7 - b5)) +
            ((1 : R) * (b2 - 0) * (a8 - a6) + (a2 - 0) * (b8 - b6)))))
    let rd1 := -(xy * ((1 : R) * d1 * ((a3 - a0) * (a9 - a5) + (a4 - 0) * (a10 - a6)) +
      c1 * (((1 : R) * (b3 - b0) * (a9 - a5) + (a3 - a0) * (b9 - b5)) +
            ((1 : R) * (b4 - 0) * (a10 - a6) + (a4 - 0) * (b10 - b6)))))
    let rd2 := -(xy * ((1 : R) * d2 * ((0 - a0) * (0 - a5) + (0 - 0) * (0 - a6)) +
      c2 * (((1 : R) * (0 - b0) * (0 - a5) + (0 - a0) * (0 - b5)) +
            ((1 : R) * (0 - 0) * (0 - a6) + (0 - 0) * (0 - b6)))))
    let rd3 := -(xy * ((1 : R) * d3 * ((a3 - a1) * (a9 - a7) + (a4 - a2) * (a10 - a8)) +
      c3 * (((1 : R) * (b3 - b1) * (a9 - a7) + (a3 - a1) * (b9 - b7)) +
            ((1 : R) * (b4 - b2) * (a10 - a8) + (a4 - a2) * (b10 - b8)))))
    let rd4 := -(xy * ((1 : R) * d4 * ((0 - a1) * (0 - a7) + (0 - a2) * (0 - a8)) +
      c4 * (((1 : R) * (0 - b1) * (0 - a7) + (0 - a1) * (0 - b7)) +
            ((1 : R) * (0 - b2) * (0 - a8) + (0 - a2) * (0 - b8)))))
    let rd5 := -(xy * ((1 : R) * d5 * ((0 - a3) * (0 - a9) + (0 - a4) * (0 - a10)) +
      c5 * (((1 : R) * (0 - b3) * (0 - a9) + (0 - a3) * (0 - b9)) +
            ((1 : R) * (0 - b4) * (0 - a10) + (0 - a4) * (0 - b10)))))
    rd0 + rd1 + rd2 + rd3 + rd4 + rd5 := by
  have hr17 : List.range 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := rfl
  have hr2 : List.range 2 = [0, 1] := rfl
  have h11 : (Nat.choose 1 1 : R) = 1 := by norm_num
  unfold rectPotSumAt rectFlowStepXYD
  dsimp only
  rw [hr17, hr2]
  dsimp only [List.map, List.cons_append, List.nil_append,
    rectGetRow, rectGetAt, rectFlowEdgeIdx, rectBinomConv, rectBinomConvAux]
  rw [h11]
  rfl

private lemma rectFlowStepXYD_one_cps {R S : Type*} [CommRing R] (dsq x y d : R)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : R)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 : R)
    (om0 om1 : R)
    (q00 q01 q10 q11 q20 q21 q30 q31 q40 q41 q50 q51 : R)
    (c00 c01 c10 c11 c20 c21 c30 c31 c40 c41 c50 c51 : R)
    (cont : RectFlowState R → S) :
    cont (rectFlowStepXYD dsq x y d
      ⟨[[a0, b0], [a1, b1], [a2, b2], [a3, b3], [a4, b4],
        [a5, b5], [a6, b6], [a7, b7], [a8, b8], [a9, b9], [a10, b10],
        [a11, b11], [a12, b12], [a13, b13], [a14, b14], [a15, b15], [a16, b16]],
       [om0, om1],
       [[q00, q01], [q10, q11], [q20, q21], [q30, q31], [q40, q41], [q50, q51]],
       [[c00, c01], [c10, c11], [c20, c21], [c30, c31], [c40, c41], [c50, c51]]⟩ 1) =
    let M0 := 2 * x * y * d; let M0_2 := M0 * M0; let M0_4 := M0_2 * M0_2
    let xy := x * y; let xy2 := dsq * xy * xy
    let acc1_0 := 0 + ((1 : R) * c01 * (a1 - a0) + c00 * (b1 - b0)) + ((1 : R) * c11 * (a3 - a0) + c10 * (b3 - b0)) + ((1 : R) * c21 * (0 - a0) + c20 * (0 - b0))
    let acc1_1 := 0 + ((1 : R) * c01 * (a0 - a1) + c00 * (b0 - b1)) + ((1 : R) * c31 * (a3 - a1) + c30 * (b3 - b1)) + ((1 : R) * c41 * (0 - a1) + c40 * (0 - b1))
    let acc1_2 := 0 + ((1 : R) * c11 * (a0 - a3) + c10 * (b0 - b3)) + ((1 : R) * c31 * (a1 - a3) + c30 * (b1 - b3)) + ((1 : R) * c51 * (0 - a3) + c50 * (0 - b3))
    let acc1_3 := 0 + ((1 : R) * c21 * (a0 - 0) + c20 * (b0 - 0)) + ((1 : R) * c41 * (a1 - 0) + c40 * (b1 - 0)) + ((1 : R) * c51 * (a3 - 0) + c50 * (b3 - 0))
    let acc2_0 := 0 + ((1 : R) * c01 * (a2 - 0) + c00 * (b2 - 0)) + ((1 : R) * c11 * (a4 - 0) + c10 * (b4 - 0)) + ((1 : R) * c21 * (0 - 0) + c20 * (0 - 0))
    let acc2_1 := 0 + ((1 : R) * c01 * (0 - a2) + c00 * (0 - b2)) + ((1 : R) * c31 * (a4 - a2) + c30 * (b4 - b2)) + ((1 : R) * c41 * (0 - a2) + c40 * (0 - b2))
    let acc2_2 := 0 + ((1 : R) * c11 * (0 - a4) + c10 * (0 - b4)) + ((1 : R) * c31 * (a2 - a4) + c30 * (b2 - b4)) + ((1 : R) * c51 * (0 - a4) + c50 * (0 - b4))
    let acc2_3 := 0 + ((1 : R) * c21 * (0 - 0) + c20 * (0 - 0)) + ((1 : R) * c41 * (a2 - 0) + c40 * (b2 - 0)) + ((1 : R) * c51 * (a4 - 0) + c50 * (b4 - 0))
    let n0 := M0_4 * xy * b5
    let n1 := M0_4 * xy * b7 + M0_2 * xy * ((1 : R) * om1 * a2 + om0 * b2)
    let n2 := M0_4 * xy * b8 - M0_2 * xy * ((1 : R) * om1 * a1 + om0 * b1)
    let n3 := M0_4 * xy * b9 + M0_2 * xy * ((1 : R) * om1 * a4 + om0 * b4)
    let n4 := M0_4 * xy * b10 - M0_2 * xy * ((1 : R) * om1 * a3 + om0 * b3)
    let n5 := xy2 * (acc1_0 - acc1_3) + M0_2 * xy * ((1 : R) * om1 * a6 + om0 * b6)
    let n6 := xy2 * (acc2_0 - acc2_3) - M0_2 * xy * ((1 : R) * om1 * a5 + om0 * b5)
    let n7 := xy2 * (acc1_1 - acc1_3) + M0_2 * xy * ((1 : R) * om1 * a8 + om0 * b8)
    let n8 := xy2 * (acc2_1 - acc2_3) - M0_2 * xy * ((1 : R) * om1 * a7 + om0 * b7)
    let n9 := xy2 * (acc1_2 - acc1_3) + M0_2 * xy * ((1 : R) * om1 * a10 + om0 * b10)
    let n10 := xy2 * (acc2_2 - acc2_3) - M0_2 * xy * ((1 : R) * om1 * a9 + om0 * b9)
    let n11 := -(xy * ((1 : R) * c01 * ((a1 - a0) * (a7 - a5) + (a2 - 0) * (a8 - a6)) +
      c00 * (((1 : R) * (b1 - b0) * (a7 - a5) + (a1 - a0) * (b7 - b5)) + ((1 : R) * (b2 - 0) * (a8 - a6) + (a2 - 0) * (b8 - b6)))))
    let n12 := -(xy * ((1 : R) * c11 * ((a3 - a0) * (a9 - a5) + (a4 - 0) * (a10 - a6)) +
      c10 * (((1 : R) * (b3 - b0) * (a9 - a5) + (a3 - a0) * (b9 - b5)) + ((1 : R) * (b4 - 0) * (a10 - a6) + (a4 - 0) * (b10 - b6)))))
    let n13 := -(xy * ((1 : R) * c21 * ((0 - a0) * (0 - a5) + (0 - 0) * (0 - a6)) +
      c20 * (((1 : R) * (0 - b0) * (0 - a5) + (0 - a0) * (0 - b5)) + ((1 : R) * (0 - 0) * (0 - a6) + (0 - 0) * (0 - b6)))))
    let n14 := -(xy * ((1 : R) * c31 * ((a3 - a1) * (a9 - a7) + (a4 - a2) * (a10 - a8)) +
      c30 * (((1 : R) * (b3 - b1) * (a9 - a7) + (a3 - a1) * (b9 - b7)) + ((1 : R) * (b4 - b2) * (a10 - a8) + (a4 - a2) * (b10 - b8)))))
    let n15 := -(xy * ((1 : R) * c41 * ((0 - a1) * (0 - a7) + (0 - a2) * (0 - a8)) +
      c40 * (((1 : R) * (0 - b1) * (0 - a7) + (0 - a1) * (0 - b7)) + ((1 : R) * (0 - b2) * (0 - a8) + (0 - a2) * (0 - b8)))))
    let n16 := -(xy * ((1 : R) * c51 * ((0 - a3) * (0 - a9) + (0 - a4) * (0 - a10)) +
      c50 * (((1 : R) * (0 - b3) * (0 - a9) + (0 - a3) * (0 - b9)) + ((1 : R) * (0 - b4) * (0 - a10) + (0 - a4) * (0 - b10)))))
    let om2 := (1 : R) * n13 * a6 + ((2 : R) * b13 * b6 + a13 * n6)
    let nq0 := (1 : R) * n11 * a11 + ((2 : R) * b11 * b11 + a11 * n11)
    let nq1 := (1 : R) * n12 * a12 + ((2 : R) * b12 * b12 + a12 * n12)
    let nq2 := (1 : R) * n13 * a13 + ((2 : R) * b13 * b13 + a13 * n13)
    let nq3 := (1 : R) * n14 * a14 + ((2 : R) * b14 * b14 + a14 * n14)
    let nq4 := (1 : R) * n15 * a15 + ((2 : R) * b15 * b15 + a15 * n15)
    let nq5 := (1 : R) * n16 * a16 + ((2 : R) * b16 * b16 + a16 * n16)
    let nc0 := (1 : R) * nq0 * a11 + ((2 : R) * q01 * b11 + q00 * n11)
    let nc1 := (1 : R) * nq1 * a12 + ((2 : R) * q11 * b12 + q10 * n12)
    let nc2 := (1 : R) * nq2 * a13 + ((2 : R) * q21 * b13 + q20 * n13)
    let nc3 := (1 : R) * nq3 * a14 + ((2 : R) * q31 * b14 + q30 * n14)
    let nc4 := (1 : R) * nq4 * a15 + ((2 : R) * q41 * b15 + q40 * n15)
    let nc5 := (1 : R) * nq5 * a16 + ((2 : R) * q51 * b16 + q50 * n16)
    cont ⟨[[a0, b0, n0], [a1, b1, n1], [a2, b2, n2], [a3, b3, n3], [a4, b4, n4],
           [a5, b5, n5], [a6, b6, n6], [a7, b7, n7], [a8, b8, n8], [a9, b9, n9], [a10, b10, n10],
           [a11, b11, n11], [a12, b12, n12], [a13, b13, n13], [a14, b14, n14], [a15, b15, n15], [a16, b16, n16]],
          [om0, om1, om2],
          [[q00, q01, nq0], [q10, q11, nq1], [q20, q21, nq2], [q30, q31, nq3], [q40, q41, nq4], [q50, q51, nq5]],
          [[c00, c01, nc0], [c10, c11, nc1], [c20, c21, nc2], [c30, c31, nc3], [c40, c41, nc4], [c50, c51, nc5]]⟩ := by
  have hr17 : List.range 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := rfl
  have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
  have hr2 : List.range 2 = [0, 1] := rfl
  have h11 : (Nat.choose 1 1 : R) = 1 := by norm_num
  have h21 : (Nat.choose 2 1 : R) = 2 := by norm_num
  have h22 : (Nat.choose 2 2 : R) = 1 := by norm_num
  unfold rectFlowStepXYD
  dsimp only
  rw [hr17, hr6, hr2]
  dsimp only [List.map, List.foldl, List.cons_append, List.nil_append,
    rectGetRow, rectGetAt, rectFlowEdgeIdx, rectBinomConv, rectBinomConvAux]
  rw [h11, h21, h22]
  rfl

private lemma rectPotSumXYD_step_two {R : Type*} [CommRing R] (dsq x y d : R)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : R)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 : R)
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 : R)
    (om : List R) (r2 : List (List R))
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 c30 c31 c32 c40 c41 c42 c50 c51 c52 : R) :
    rectPotSumAt 3 (rectFlowStepXYD dsq x y d
      ⟨[[a0, b0, e0], [a1, b1, e1], [a2, b2, e2], [a3, b3, e3], [a4, b4, e4],
        [a5, b5, e5], [a6, b6, e6], [a7, b7, e7], [a8, b8, e8], [a9, b9, e9], [a10, b10, e10],
        [a11, b11, e11], [a12, b12, e12], [a13, b13, e13], [a14, b14, e14], [a15, b15, e15], [a16, b16, e16]],
       om, r2,
       [[c00, c01, c02], [c10, c11, c12], [c20, c21, c22], [c30, c31, c32], [c40, c41, c42], [c50, c51, c52]]⟩ 2) =
    let xy := x * y
    let dot0_0 := (a1 - a0) * (a7 - a5) + (a2 - 0) * (a8 - a6)
    let dot0_1 := ((1 : R) * (b1 - b0) * (a7 - a5) + (a1 - a0) * (b7 - b5)) + ((1 : R) * (b2 - 0) * (a8 - a6) + (a2 - 0) * (b8 - b6))
    let dot0_2 := ((1 : R) * (e1 - e0) * (a7 - a5) + ((2 : R) * (b1 - b0) * (b7 - b5) + (a1 - a0) * (e7 - e5))) +
                  ((1 : R) * (e2 - 0) * (a8 - a6) + ((2 : R) * (b2 - 0) * (b8 - b6) + (a2 - 0) * (e8 - e6)))
    let dot1_0 := (a3 - a0) * (a9 - a5) + (a4 - 0) * (a10 - a6)
    let dot1_1 := ((1 : R) * (b3 - b0) * (a9 - a5) + (a3 - a0) * (b9 - b5)) + ((1 : R) * (b4 - 0) * (a10 - a6) + (a4 - 0) * (b10 - b6))
    let dot1_2 := ((1 : R) * (e3 - e0) * (a9 - a5) + ((2 : R) * (b3 - b0) * (b9 - b5) + (a3 - a0) * (e9 - e5))) +
                  ((1 : R) * (e4 - 0) * (a10 - a6) + ((2 : R) * (b4 - 0) * (b10 - b6) + (a4 - 0) * (e10 - e6)))
    let dot2_0 := (0 - a0) * (0 - a5) + (0 - 0) * (0 - a6)
    let dot2_1 := ((1 : R) * (0 - b0) * (0 - a5) + (0 - a0) * (0 - b5)) + ((1 : R) * (0 - 0) * (0 - a6) + (0 - 0) * (0 - b6))
    let dot2_2 := ((1 : R) * (0 - e0) * (0 - a5) + ((2 : R) * (0 - b0) * (0 - b5) + (0 - a0) * (0 - e5))) +
                  ((1 : R) * (0 - 0) * (0 - a6) + ((2 : R) * (0 - 0) * (0 - b6) + (0 - 0) * (0 - e6)))
    let dot3_0 := (a3 - a1) * (a9 - a7) + (a4 - a2) * (a10 - a8)
    let dot3_1 := ((1 : R) * (b3 - b1) * (a9 - a7) + (a3 - a1) * (b9 - b7)) + ((1 : R) * (b4 - b2) * (a10 - a8) + (a4 - a2) * (b10 - b8))
    let dot3_2 := ((1 : R) * (e3 - e1) * (a9 - a7) + ((2 : R) * (b3 - b1) * (b9 - b7) + (a3 - a1) * (e9 - e7))) +
                  ((1 : R) * (e4 - e2) * (a10 - a8) + ((2 : R) * (b4 - b2) * (b10 - b8) + (a4 - a2) * (e10 - e8)))
    let dot4_0 := (0 - a1) * (0 - a7) + (0 - a2) * (0 - a8)
    let dot4_1 := ((1 : R) * (0 - b1) * (0 - a7) + (0 - a1) * (0 - b7)) + ((1 : R) * (0 - b2) * (0 - a8) + (0 - a2) * (0 - b8))
    let dot4_2 := ((1 : R) * (0 - e1) * (0 - a7) + ((2 : R) * (0 - b1) * (0 - b7) + (0 - a1) * (0 - e7))) +
                  ((1 : R) * (0 - e2) * (0 - a8) + ((2 : R) * (0 - b2) * (0 - b8) + (0 - a2) * (0 - e8)))
    let dot5_0 := (0 - a3) * (0 - a9) + (0 - a4) * (0 - a10)
    let dot5_1 := ((1 : R) * (0 - b3) * (0 - a9) + (0 - a3) * (0 - b9)) + ((1 : R) * (0 - b4) * (0 - a10) + (0 - a4) * (0 - b10))
    let dot5_2 := ((1 : R) * (0 - e3) * (0 - a9) + ((2 : R) * (0 - b3) * (0 - b9) + (0 - a3) * (0 - e9))) +
                  ((1 : R) * (0 - e4) * (0 - a10) + ((2 : R) * (0 - b4) * (0 - b10) + (0 - a4) * (0 - e10)))
    let rd0 := -(xy * ((1 : R) * c02 * dot0_0 + ((2 : R) * c01 * dot0_1 + c00 * dot0_2)))
    let rd1 := -(xy * ((1 : R) * c12 * dot1_0 + ((2 : R) * c11 * dot1_1 + c10 * dot1_2)))
    let rd2 := -(xy * ((1 : R) * c22 * dot2_0 + ((2 : R) * c21 * dot2_1 + c20 * dot2_2)))
    let rd3 := -(xy * ((1 : R) * c32 * dot3_0 + ((2 : R) * c31 * dot3_1 + c30 * dot3_2)))
    let rd4 := -(xy * ((1 : R) * c42 * dot4_0 + ((2 : R) * c41 * dot4_1 + c40 * dot4_2)))
    let rd5 := -(xy * ((1 : R) * c52 * dot5_0 + ((2 : R) * c51 * dot5_1 + c50 * dot5_2)))
    rd0 + rd1 + rd2 + rd3 + rd4 + rd5 := by
  have hr17 : List.range 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := rfl
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  have h11 : (Nat.choose 1 1 : R) = 1 := by norm_num
  have h21 : (Nat.choose 2 1 : R) = 2 := by norm_num
  have h22 : (Nat.choose 2 2 : R) = 1 := by norm_num
  unfold rectPotSumAt rectFlowStepXYD
  dsimp only
  rw [hr17, hr3]
  dsimp only [List.map, List.cons_append, List.nil_append,
    rectGetRow, rectGetAt, rectFlowEdgeIdx, rectBinomConv, rectBinomConvAux]
  rw [h11, h21, h22]
  rfl

set_option maxRecDepth 32000 in
private lemma rectPotScaledXYD_two {R : Type*} [CommRing R] (dsq X Y D b c p q : R) :
    rectPotSumAt 2
      (rectFlowStepXYD dsq X Y D
        (rectFlowStepXYD dsq X Y D (rectFlowInitXYD X Y D b c p q) 0) 1) =
    -1024 * D ^ 6 * X ^ 7 * Y ^ 7 *
      (4 * D ^ 6 * X ^ 4 * Y ^ 3 * b ^ 2 + 4 * D ^ 6 * X ^ 4 * Y * p ^ 2 -
        8 * D ^ 6 * X ^ 4 * Y * q ^ 2 - D ^ 6 * X ^ 4 * dsq +
        4 * D ^ 6 * X ^ 3 * Y ^ 4 * c ^ 2 - 8 * D ^ 6 * X * Y ^ 4 * p ^ 2 +
        4 * D ^ 6 * X * Y ^ 4 * q ^ 2 - D ^ 6 * Y ^ 4 * dsq +
        4 * D ^ 3 * X ^ 6 * Y ^ 4 * c ^ 2 + 4 * D ^ 3 * X ^ 4 * Y ^ 6 * b ^ 2 -
        2 * D ^ 3 * X ^ 4 * Y ^ 3 * dsq - 2 * D ^ 3 * X ^ 3 * Y ^ 4 * dsq -
        12 * D * X ^ 6 * Y ^ 6 * b ^ 2 - 24 * D * X ^ 6 * Y ^ 6 * b * c -
        12 * D * X ^ 6 * Y ^ 6 * c ^ 2 - X ^ 6 * Y ^ 4 * dsq - X ^ 4 * Y ^ 6 * dsq) := by
  unfold rectFlowInitXYD
  dsimp only
  rw [rectFlowStepXYD_zero_cps (cont := fun st => rectPotSumAt 2 (rectFlowStepXYD dsq X Y D st 1))]
  rw [rectPotSumXYD_step_one]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 32000 in
private lemma rectPotScaledXYD_three {R : Type*} [CommRing R] (dsq X Y D b c p q : R) :
    rectPotSumAt 3
      (rectFlowStepXYD dsq X Y D
        (rectFlowStepXYD dsq X Y D
          (rectFlowStepXYD dsq X Y D (rectFlowInitXYD X Y D b c p q) 0) 1) 2) =
    2359296 * D ^ 17 * X ^ 13 * Y ^ 13 * p * q * (X ^ 3 * b + Y ^ 3 * c) := by
  unfold rectFlowInitXYD
  dsimp only
  rw [rectFlowStepXYD_zero_cps
        (cont := fun st => rectPotSumAt 3 (rectFlowStepXYD dsq X Y D (rectFlowStepXYD dsq X Y D st 1) 2))]
  rw [rectFlowStepXYD_one_cps
        (cont := fun st => rectPotSumAt 3 (rectFlowStepXYD dsq X Y D st 2))]
  rw [rectPotSumXYD_step_two]
  ring

theorem rectPotScaled_two_eq {R : Type*} [CommRing R] (dsq u b c p q : R)
    {K : ℕ} (hK : 2 ≤ K) :
    rectPotScaled dsq u b c p q K 2 =
      131072 * u ^ 7 * (u - 1) ^ 7 * (u + 1) ^ 7 * (u ^ 2 + 1) ^ 7 *
        rectU2Reduced dsq u b c p q := by
  rw [rectPotScaled_K_congr dsq u b c p q hK le_rfl]
  change rectPotSumAt 2 (rectFlowStep dsq u (rectFlowStep dsq u (rectFlowInit u b c p q) 0) 1) = _
  rw [rectFlowInit_eq_XYD, rectFlowStep_eq_XYD, rectFlowStep_eq_XYD, rectPotScaledXYD_two]
  have hpre : -1024 * (1 + u * u) ^ 6 * (1 - u * u) ^ 7 * (2 * u) ^ 7 =
      131072 * u ^ 7 * (u - 1) ^ 7 * (u + 1) ^ 7 * (u ^ 2 + 1) ^ 6 := by
    have h1 : (1 - u * u) * (2 * u) = -(2 * u * (u - 1) * (u + 1)) := by ring
    have h2 : 1 + u * u = u ^ 2 + 1 := by ring
    calc -1024 * (1 + u * u) ^ 6 * (1 - u * u) ^ 7 * (2 * u) ^ 7
        = -1024 * (1 + u * u) ^ 6 * ((1 - u * u) * (2 * u)) ^ 7 := by ring
      _ = 131072 * u ^ 7 * (u - 1) ^ 7 * (u + 1) ^ 7 * (u ^ 2 + 1) ^ 6 := by
          rw [h1, h2]; ring
  have hinner :
      (4 * (1 + u * u) ^ 6 * (1 - u * u) ^ 4 * (2 * u) ^ 3 * b ^ 2 +
        4 * (1 + u * u) ^ 6 * (1 - u * u) ^ 4 * (2 * u) * p ^ 2 -
        8 * (1 + u * u) ^ 6 * (1 - u * u) ^ 4 * (2 * u) * q ^ 2 -
        (1 + u * u) ^ 6 * (1 - u * u) ^ 4 * dsq +
        4 * (1 + u * u) ^ 6 * (1 - u * u) ^ 3 * (2 * u) ^ 4 * c ^ 2 -
        8 * (1 + u * u) ^ 6 * (1 - u * u) * (2 * u) ^ 4 * p ^ 2 +
        4 * (1 + u * u) ^ 6 * (1 - u * u) * (2 * u) ^ 4 * q ^ 2 -
        (1 + u * u) ^ 6 * (2 * u) ^ 4 * dsq +
        4 * (1 + u * u) ^ 3 * (1 - u * u) ^ 6 * (2 * u) ^ 4 * c ^ 2 +
        4 * (1 + u * u) ^ 3 * (1 - u * u) ^ 4 * (2 * u) ^ 6 * b ^ 2 -
        2 * (1 + u * u) ^ 3 * (1 - u * u) ^ 4 * (2 * u) ^ 3 * dsq -
        2 * (1 + u * u) ^ 3 * (1 - u * u) ^ 3 * (2 * u) ^ 4 * dsq -
        12 * (1 + u * u) * (1 - u * u) ^ 6 * (2 * u) ^ 6 * b ^ 2 -
        24 * (1 + u * u) * (1 - u * u) ^ 6 * (2 * u) ^ 6 * b * c -
        12 * (1 + u * u) * (1 - u * u) ^ 6 * (2 * u) ^ 6 * c ^ 2 -
        (1 - u * u) ^ 6 * (2 * u) ^ 4 * dsq - (1 - u * u) ^ 4 * (2 * u) ^ 6 * dsq) =
      (u ^ 2 + 1) * rectU2Reduced dsq u b c p q := by
    unfold rectU2Reduced
    ring
  rw [hpre, hinner]
  ring

theorem rectPotScaled_three_eq {R : Type*} [CommRing R] (dsq u b c p q : R)
    {K : ℕ} (hK : 3 ≤ K) :
    rectPotScaled dsq u b c p q K 3 =
      -19327352832 * p * q * u ^ 13 * (u - 1) ^ 13 * (u + 1) ^ 13 * (u ^ 2 + 1) ^ 17 *
        ((1 - u ^ 2) ^ 3 * b + (2 * u) ^ 3 * c) := by
  rw [rectPotScaled_K_congr dsq u b c p q hK le_rfl]
  change rectPotSumAt 3
    (rectFlowStep dsq u (rectFlowStep dsq u (rectFlowStep dsq u (rectFlowInit u b c p q) 0) 1) 2) = _
  rw [rectFlowInit_eq_XYD, rectFlowStep_eq_XYD, rectFlowStep_eq_XYD, rectFlowStep_eq_XYD,
      rectPotScaledXYD_three]
  have hd : 1 + u * u = u ^ 2 + 1 := by ring
  have hx2 : 1 - u * u = 1 - u ^ 2 := by ring
  have hxy : (1 - u * u) * (2 * u) = -(2 * u * (u - 1) * (u + 1)) := by ring
  calc 2359296 * (1 + u * u) ^ 17 * (1 - u * u) ^ 13 * (2 * u) ^ 13 * p * q *
        ((1 - u * u) ^ 3 * b + (2 * u) ^ 3 * c)
      = 2359296 * (1 + u * u) ^ 17 * ((1 - u * u) * (2 * u)) ^ 13 * p * q *
          ((1 - u * u) ^ 3 * b + (2 * u) ^ 3 * c) := by ring
    _ = -19327352832 * p * q * u ^ 13 * (u - 1) ^ 13 * (u + 1) ^ 13 * (u ^ 2 + 1) ^ 17 *
          ((1 - u ^ 2) ^ 3 * b + (2 * u) ^ 3 * c) := by
          rw [hd, hxy, hx2]; ring

theorem rectPotScaled_three_branch_split {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {dsq b c p q : ℂ} {K : ℕ} (hK : 3 ≤ K)
    (h3 : rectPotScaled dsq (u : ℂ) b c p q K 3 = 0) :
    p = 0 ∨ q = 0 ∨ (1 - (u : ℂ) ^ 2) ^ 3 * b + (2 * (u : ℂ)) ^ 3 * c = 0 := by
  rw [rectPotScaled_three_eq dsq (u : ℂ) b c p q hK] at h3
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  have hum1 : (u : ℂ) - 1 ≠ 0 := by
    have : u - 1 ≠ 0 := by linarith [hu.2]
    simpa using Complex.ofReal_ne_zero.mpr this
  have hup1 : (u : ℂ) + 1 ≠ 0 := by
    have : u + 1 ≠ 0 := by linarith [hu.1]
    simpa using Complex.ofReal_ne_zero.mpr this
  have hd0 : (u : ℂ) ^ 2 + 1 ≠ 0 := by
    have : u ^ 2 + 1 ≠ 0 := by positivity
    simpa using Complex.ofReal_ne_zero.mpr this
  have hfac_ne : (-19327352832 : ℂ) * (u : ℂ) ^ 13 * ((u : ℂ) - 1) ^ 13 *
      ((u : ℂ) + 1) ^ 13 * ((u : ℂ) ^ 2 + 1) ^ 17 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 13 hu0)) (pow_ne_zero 13 hum1)) (pow_ne_zero 13 hup1)) (pow_ne_zero 17 hd0)
  have hrew : -19327352832 * p * q * (u : ℂ) ^ 13 * ((u : ℂ) - 1) ^ 13 * ((u : ℂ) + 1) ^ 13 *
      ((u : ℂ) ^ 2 + 1) ^ 17 * ((1 - (u : ℂ) ^ 2) ^ 3 * b + (2 * (u : ℂ)) ^ 3 * c) =
      ((-19327352832 : ℂ) * (u : ℂ) ^ 13 * ((u : ℂ) - 1) ^ 13 * ((u : ℂ) + 1) ^ 13 *
        ((u : ℂ) ^ 2 + 1) ^ 17) *
      (p * q * ((1 - (u : ℂ) ^ 2) ^ 3 * b + (2 * (u : ℂ)) ^ 3 * c)) := by ring
  rw [hrew] at h3
  have hpql := (mul_eq_zero.mp h3).resolve_left hfac_ne
  rcases mul_eq_zero.mp hpql with hpq | hlin
  · rcases mul_eq_zero.mp hpq with hp | hq
    · exact Or.inl hp
    · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr hlin)

end Saari.EqualMass
