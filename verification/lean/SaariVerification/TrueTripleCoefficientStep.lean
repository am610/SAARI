import SaariVerification.TrueTripleCoefficientAgreement

namespace SaariVerification.TrueTripleCoefficientTable

open scoped BigOperators

/-- Scalar fractions and constant squared lengths used by one recurrence. -/
@[ext] structure Scalars (R : Type*) where
  half : R
  third : R
  cube : ℕ → R
  parallel : ℕ → R
  normal : ℕ → R
  exterior : ℕ → R
  innerSquareInv : Fin 3 → R
  outerSquareInv : Fin 3 → R

/-- The two resonant position rows fix the otherwise free coefficients. -/
structure Resonance (R : Type*) where
  x₂ : Fin 3 → R
  y₂ : Fin 3 → R
  p₃ : R
  q₃ : R

def Scalars.ofField {K : Type*} [Field K] (T : TrueTripleCoefficientTable K) : Scalars K where
  half := 1 / 2
  third := 1 / 3
  cube n := (2 * ((n : K) + 1))⁻¹
  parallel n := (3 * (((n + 1 : ℕ) : K) - 2) * (((n + 1 : ℕ) : K) + 3))⁻¹
  normal n := (3 * ((n + 1 : ℕ) : K) * (((n + 1 : ℕ) : K) + 1))⁻¹
  exterior n := ((3 / 2 : K) * ((n + 1 : ℕ) : K) * (((n + 1 : ℕ) : K) - 3))⁻¹
  innerSquareInv i := (edge T.x i 0 * edge T.y i 0)⁻¹
  outerSquareInv i := (separation T.p T.x i 0 * separation T.q T.y i 0)⁻¹

variable {R : Type*} [CommRing R]

def replaceAt (f : ℕ → R) (j : ℕ) (x : R) : ℕ → R :=
  fun l => if l = j then x else f l

def edgeWith (x : Fin 3 → ℕ → R) (i : Fin 3) (j : ℕ) : R :=
  triangleCircularDifferences (fun l => x l j) i

def outsideWith (p : ℕ → R) (x : Fin 3 → ℕ → R) (i : Fin 3) (j : ℕ) : R :=
  4 * p j - if 2 ≤ j then x i (j - 2) else 0

def cubeWith (C : Scalars R) (v : R) (s b : ℕ → R) (n : ℕ) : R :=
  -(∑ i ∈ Finset.range (n + 1), (2 * ((n : R) + 1) + ((i : R) + 1)) * s (i + 1) * b (n - i)) * C.cube n * v

private def edgeLowerWith (C : Scalars R) (v : R) (X Y b : ℕ → R) (n : ℕ) : R :=
  let s := powerSeriesConvolutionCoeff X Y
  (∑ l ∈ Finset.range n, X (l + 1) * b (n - l)) +
    X 0 * (-(3 * C.half) * b 0 * (∑ l ∈ Finset.range n, X (l + 1) * Y (n - l)) * v -
      (∑ l ∈ Finset.range n, (2 * ((n : R) + 1) + ((l : R) + 1)) * s (l + 1) * b (n - l)) * C.cube n * v)

private def meanForceWith (C : Scalars R) (T : TrueTripleCoefficientTable R) (c : Fin 3 → ℕ → R) (j : ℕ) : R :=
  C.third * ∑ i, powerSeriesConvolutionCoeff (c i) (T.outerCube i) j

private def lowerForceWith (C : Scalars R) (T : TrueTripleCoefficientTable R) (p : ℕ → R)
    (x y : Fin 3 → ℕ → R) (n : ℕ) (i : Fin 3) : R :=
  let c := outsideWith p x
  let j := n + 1 - 4
  triangleForceFromOriented (fun e => edgeLowerWith C (C.innerSquareInv e) (edgeWith x e) (edgeWith y e) (T.innerCube e) n) i +
    if 4 ≤ n + 1 then powerSeriesConvolutionCoeff (c i) (T.outerCube i) j - meanForceWith C T c j else 0

private def pairedPositionsWith (C : Scalars R) (S : Resonance R) (T : TrueTripleCoefficientTable R) (n : ℕ) (i : Fin 3) : R × R :=
  if n + 1 = 2 then (S.x₂ i, S.y₂ i) else
    let f := lowerForceWith C T T.p T.x T.y n i
    let g := lowerForceWith C T T.q T.y T.x n i
    let parallel := (f + g) * C.parallel n
    let normal := (f - g) * C.normal n
    (parallel + normal, parallel - normal)

def outsidePositionWith (C : Scalars R) (T : TrueTripleCoefficientTable R)
    (p : ℕ → R) (x : Fin 3 → ℕ → R) (v : R) (n : ℕ) : R :=
  if n + 1 = 3 then v else
    if 6 ≤ n + 1 then -meanForceWith C T (outsideWith p x) (n + 1 - 6) * C.exterior n else 0

def stepPositionsWith (C : Scalars R) (S : Resonance R) (T : TrueTripleCoefficientTable R) (n : ℕ) : TrueTripleCoefficientTable R :=
  { T with
    x := fun i => replaceAt (T.x i) (n + 1) (pairedPositionsWith C S T n i).1
    y := fun i => replaceAt (T.y i) (n + 1) (pairedPositionsWith C S T n i).2
    p := replaceAt T.p (n + 1) (outsidePositionWith C T T.p T.x S.p₃ n)
    q := replaceAt T.q (n + 1) (outsidePositionWith C T T.q T.y S.q₃ n) }

/-- The contribution of one inner edge to the earlier-coefficient force. -/
def positionInnerEdgeWith (C : Scalars R) (T : TrueTripleCoefficientTable R)
    (x y : Fin 3 → ℕ → R) (n : ℕ) (e : Fin 3) : R :=
  edgeLowerWith C (C.innerSquareInv e) (edgeWith x e) (edgeWith y e) (T.innerCube e) n

/-- The exterior force contribution after removing the mean force. -/
def positionExteriorWith (C : Scalars R) (T : TrueTripleCoefficientTable R)
    (p : ℕ → R) (x : Fin 3 → ℕ → R) (n : ℕ) (i : Fin 3) : R :=
  let c := outsideWith p x
  let j := n + 1 - 4
  if 4 ≤ n + 1 then powerSeriesConvolutionCoeff (c i) (T.outerCube i) j - meanForceWith C T c j else 0

/-- A position calculation can reuse separately certified inner edge
forces instead of repeating the inverse-cube convolutions. -/
theorem stepPositionsWith_xy_of_innerEdges (C : Scalars R) (S : Resonance R)
    (T : TrueTripleCoefficientTable R) (n : ℕ) (hn : n + 1 ≠ 2)
    (Fx Fy : Fin 3 → R)
    (hx : (fun e => positionInnerEdgeWith C T T.x T.y n e) = Fx)
    (hy : (fun e => positionInnerEdgeWith C T T.y T.x n e) = Fy)
    (i : Fin 3) :
    let f := triangleForceFromOriented Fx i + positionExteriorWith C T T.p T.x n i
    let g := triangleForceFromOriented Fy i + positionExteriorWith C T T.q T.y n i
    let a := (f + g) * C.parallel n
    let b := (f - g) * C.normal n
    ((stepPositionsWith C S T n).x i (n + 1), (stepPositionsWith C S T n).y i (n + 1)) =
      (a + b, a - b) := by
  have he (p : ℕ → R) (x y : Fin 3 → ℕ → R) :
      lowerForceWith C T p x y n i =
        triangleForceFromOriented (fun e => positionInnerEdgeWith C T x y n e) i +
          positionExteriorWith C T p x n i := rfl
  simp only [stepPositionsWith, replaceAt, if_pos rfl, if_true, pairedPositionsWith, if_neg hn, he, hx, hy]

def stepCubesWith (C : Scalars R) (T V : TrueTripleCoefficientTable R) (n : ℕ) : TrueTripleCoefficientTable R :=
  { V with
    innerCube := fun i => replaceAt (T.innerCube i) (n + 1) (cubeWith C (C.innerSquareInv i)
      (powerSeriesConvolutionCoeff (edgeWith V.x i) (edgeWith V.y i)) (T.innerCube i) n)
    outerCube := fun i => replaceAt (T.outerCube i) (n + 1) (cubeWith C (C.outerSquareInv i)
      (powerSeriesConvolutionCoeff (outsideWith V.p V.x i) (outsideWith V.q V.y i)) (T.outerCube i) n) }

/-- Advance one row, computing the position coefficients before the
inverse-cube coefficients at the same degree. -/
def stepWith (C : Scalars R) (S : Resonance R) (T : TrueTripleCoefficientTable R) (n : ℕ) : TrueTripleCoefficientTable R :=
  stepCubesWith C T (stepPositionsWith C S T n) n

theorem outsidePositionWith_prefix (C : Scalars R) (T U : TrueTripleCoefficientTable R)
    (p q : ℕ → R) (x y : Fin 3 → ℕ → R) (v : R) (n : ℕ)
    (hp : ∀ j ≤ n + 1 - 6, p j = q j) (hx : ∀ i j, j ≤ n + 1 - 6 → x i j = y i j)
    (hb : ∀ i j, j ≤ n + 1 - 6 → T.outerCube i j = U.outerCube i j) :
    outsidePositionWith C T p x v n = outsidePositionWith C U q y v n := by
  have he (i : Fin 3) : powerSeriesConvolutionCoeff (outsideWith p x i) (T.outerCube i) (n + 1 - 6) =
      powerSeriesConvolutionCoeff (outsideWith q y i) (U.outerCube i) (n + 1 - 6) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [hb i _ (Nat.sub_le _ _)]
    simp only [outsideWith, hp j (by omega), hx i (j - 2) (by omega)]
  simp only [outsidePositionWith, meanForceWith, he]

def map {S : Type*} (f : R → S) (T : TrueTripleCoefficientTable R) : TrueTripleCoefficientTable S where
  x i j := f (T.x i j)
  y i j := f (T.y i j)
  p j := f (T.p j)
  q j := f (T.q j)
  innerCube i j := f (T.innerCube i j)
  outerCube i j := f (T.outerCube i j)

def Scalars.map {S : Type*} (f : R → S) (C : Scalars R) : Scalars S where
  half := f C.half
  third := f C.third
  cube := f ∘ C.cube
  parallel := f ∘ C.parallel
  normal := f ∘ C.normal
  exterior := f ∘ C.exterior
  innerSquareInv := f ∘ C.innerSquareInv
  outerSquareInv := f ∘ C.outerSquareInv

def Resonance.map {S : Type*} (f : R → S) (S₀ : Resonance R) : Resonance S where
  x₂ := f ∘ S₀.x₂
  y₂ := f ∘ S₀.y₂
  p₃ := f S₀.p₃
  q₃ := f S₀.q₃

section Map

variable {S : Type*} [CommRing S] (f : R →+* S)

private theorem map_replaceAt (a : ℕ → R) (j : ℕ) (x : R) (k : ℕ) :
    f (replaceAt a j x k) = replaceAt (f ∘ a) j (f x) k := by
  unfold replaceAt
  split_ifs <;> rfl

private theorem map_edgeWith (x : Fin 3 → ℕ → R) (i : Fin 3) :
    f ∘ edgeWith x i = edgeWith (fun e j => f (x e j)) i :=
  funext fun j => map_triangle_circular_differences f.toAddMonoidHom (fun e => x e j) i

private theorem map_outsideWith (p : ℕ → R) (x : Fin 3 → ℕ → R) (i : Fin 3) :
    f ∘ outsideWith p x i = outsideWith (f ∘ p) (fun e j => f (x e j)) i := by
  funext j
  simp only [Function.comp_apply, outsideWith, map_sub, map_mul, map_ofNat]
  split_ifs
  · rfl
  · rw [map_zero]

private theorem map_convolution (p q : ℕ → R) :
    f ∘ powerSeriesConvolutionCoeff p q = powerSeriesConvolutionCoeff (f ∘ p) (f ∘ q) := by
  funext j
  simp only [Function.comp_apply, powerSeriesConvolutionCoeff, map_sum, map_mul]

private theorem map_cubeWith (C : Scalars R) (v : R) (s b : ℕ → R) (n : ℕ) :
    f (cubeWith C v s b n) = cubeWith (C.map f) (f v) (f ∘ s) (f ∘ b) n := by
  simp only [cubeWith, Scalars.map, Function.comp_apply, map_neg, map_mul, map_sum, map_add, map_one, map_ofNat, map_natCast]

private theorem map_edgeLowerWith (C : Scalars R) (v : R) (X Y b : ℕ → R) (n : ℕ) :
    f (edgeLowerWith C v X Y b n) = edgeLowerWith (C.map f) (f v) (f ∘ X) (f ∘ Y) (f ∘ b) n := by
  have hs (j : ℕ) := congrFun (map_convolution f X Y) j
  simp only [Function.comp_apply] at hs
  simp only [edgeLowerWith, map_add, map_sub, map_mul, map_sum, map_neg, map_one, map_ofNat, map_natCast,
    Scalars.map, Function.comp_apply, hs]

private theorem map_meanForceWith (C : Scalars R) (T : TrueTripleCoefficientTable R) (c : Fin 3 → ℕ → R) (j : ℕ) :
    f (meanForceWith C T c j) = meanForceWith (C.map f) (T.map f) (fun i => f ∘ c i) j := by
  have hs (i : Fin 3) := congrFun (map_convolution f (c i) (T.outerCube i)) j
  simp only [Function.comp_apply] at hs
  simp only [meanForceWith, Scalars.map, map, map_mul, map_sum, hs]
  rfl

private theorem map_lowerForceWith (C : Scalars R) (T : TrueTripleCoefficientTable R) (p : ℕ → R)
    (x y : Fin 3 → ℕ → R) (n : ℕ) (i : Fin 3) :
    f (lowerForceWith C T p x y n i) =
      lowerForceWith (C.map f) (T.map f) (f ∘ p) (fun i j => f (x i j)) (fun i j => f (y i j)) n i := by
  let c := outsideWith p x
  let d := outsideWith (f ∘ p) (fun i j => f (x i j))
  have hc : (fun i => f ∘ c i) = d := funext (map_outsideWith f p x)
  have hF : ∀ i : Fin 3, f ∘ powerSeriesConvolutionCoeff (c i) (T.outerCube i) =
      powerSeriesConvolutionCoeff (d i) ((T.map f).outerCube i) := by
    intro i
    rw [map_convolution, congrFun hc i]
    rfl
  have hLower (i : Fin 3) := map_edgeLowerWith f C (C.innerSquareInv i) (edgeWith x i) (edgeWith y i) (T.innerCube i) n
  simp only [map_edgeWith] at hLower
  simp only [lowerForceWith, map_add]
  congr 1
  · fin_cases i <;> change f (_ - _) = _ <;> simp only [map_sub, hLower] <;> rfl
  · change f (if 4 ≤ n + 1 then powerSeriesConvolutionCoeff (c i) (T.outerCube i) _ - meanForceWith C T c _ else 0) = _
    split_ifs
    · rw [map_sub, map_meanForceWith, hc, ← congrFun (hF i)]
      rfl
    · rw [map_zero]

private theorem map_pairedPositionsWith (C : Scalars R) (S₀ : Resonance R) (T : TrueTripleCoefficientTable R) (n : ℕ) (i : Fin 3) :
    Prod.map f f (pairedPositionsWith C S₀ T n i) = pairedPositionsWith (C.map f) (S₀.map f) (T.map f) n i := by
  unfold pairedPositionsWith
  split_ifs
  · rfl
  · dsimp only [Prod.map, map, Scalars.map, Function.comp_apply]
    rw [map_add, map_sub, map_mul, map_mul, map_add, map_sub, map_lowerForceWith, map_lowerForceWith]
    rfl

private theorem map_outsidePositionWith (C : Scalars R) (T : TrueTripleCoefficientTable R)
    (p : ℕ → R) (x : Fin 3 → ℕ → R) (v : R) (n : ℕ) :
    f (outsidePositionWith C T p x v n) = outsidePositionWith (C.map f) (T.map f) (f ∘ p) (fun i j => f (x i j)) (f v) n := by
  unfold outsidePositionWith
  split_ifs
  · rfl
  · rw [map_mul, map_neg, map_meanForceWith, show (fun i => f ∘ outsideWith p x i) = _ from funext (map_outsideWith f p x)]
    rfl
  · exact map_zero f

private theorem map_stepPositionsWith (C : Scalars R) (S₀ : Resonance R) (T : TrueTripleCoefficientTable R) (n : ℕ) :
    (stepPositionsWith C S₀ T n).map f = stepPositionsWith (C.map f) (S₀.map f) (T.map f) n := by
  have hx (i : Fin 3) : f (pairedPositionsWith C S₀ T n i).1 =
      (pairedPositionsWith (C.map f) (S₀.map f) (T.map f) n i).1 :=
    congrArg Prod.fst (map_pairedPositionsWith f C S₀ T n i)
  have hy (i : Fin 3) : f (pairedPositionsWith C S₀ T n i).2 =
      (pairedPositionsWith (C.map f) (S₀.map f) (T.map f) n i).2 :=
    congrArg Prod.snd (map_pairedPositionsWith f C S₀ T n i)
  simp only [map, stepPositionsWith, map_replaceAt, hx, hy, map_outsidePositionWith]
  rfl

set_option maxHeartbeats 14000000 in
/-- The row update commutes with evaluation of its scalar ring. -/
theorem map_stepWith (C : Scalars R) (S₀ : Resonance R) (T : TrueTripleCoefficientTable R) (n : ℕ) :
    (stepWith C S₀ T n).map f = stepWith (C.map f) (S₀.map f) (T.map f) n := by
  let V := stepPositionsWith C S₀ T n
  have hV := map_stepPositionsWith f C S₀ T n
  change V.map f = _ at hV
  have hx (i : Fin 3) : f ∘ edgeWith V.x i = edgeWith (V.map f).x i := map_edgeWith f V.x i
  have hy (i : Fin 3) : f ∘ edgeWith V.y i = edgeWith (V.map f).y i := map_edgeWith f V.y i
  have hp (i : Fin 3) : f ∘ outsideWith V.p V.x i = outsideWith (V.map f).p (V.map f).x i := map_outsideWith f V.p V.x i
  have hq (i : Fin 3) : f ∘ outsideWith V.q V.y i = outsideWith (V.map f).q (V.map f).y i := map_outsideWith f V.q V.y i
  have he (i : Fin 3) : (f ∘ T.innerCube i) = (T.map f).innerCube i := rfl
  have ho (i : Fin 3) : (f ∘ T.outerCube i) = (T.map f).outerCube i := rfl
  unfold stepWith stepCubesWith
  change ({ V with innerCube := _, outerCube := _ } : TrueTripleCoefficientTable R).map f = _
  rw [← hV]
  dsimp only [V] at hx hy hp hq
  simp only [map, map_replaceAt, map_cubeWith, map_convolution, Scalars.map, Function.comp_apply]
  simp only [hx, hy, hp, hq, he, ho]
  rfl

end Map

section Field

variable {K : Type*} [Field K]

private theorem edgeLowerWith_ofField (T : TrueTripleCoefficientTable K) (X Y : Fin 3 → ℕ → K)
    (e : Fin 3) (n : ℕ) :
    let x := edge X e
    let y := edge Y e
    let b := T.innerCube e
    let s := powerSeriesConvolutionCoeff x y
    edgeLowerWith (Scalars.ofField T) ((x 0 * y 0)⁻¹) x y b n =
      (∑ l ∈ Finset.range n, x (l + 1) * b (n - l)) +
        x 0 * (-(3 / 2 : K) * b 0 * (∑ l ∈ Finset.range n, x (l + 1) * y (n - l)) / s 0 -
          (∑ l ∈ Finset.range n, (2 * ((n : K) + 1) + ((l : K) + 1)) * s (l + 1) * b (n - l)) /
            (2 * ((n : K) + 1) * s 0)) := by
  intro x y b s
  have h : s 0 = x 0 * y 0 := by simp only [s, powerSeriesConvolutionCoeff, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero]
  simp only [edgeLowerWith, Scalars.ofField, ← h, div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

private theorem meanForceWith_ofField (T : TrueTripleCoefficientTable K) (c : Fin 3 → ℕ → K) (j : ℕ) :
    meanForceWith (Scalars.ofField T) T c j = T.outerMeanForce c j := by
  simp only [meanForceWith, Scalars.ofField, outerMeanForce, outerForce, one_div]

private theorem lowerForceWith_ofField (T : TrueTripleCoefficientTable K) (p : ℕ → K)
    (X Y : Fin 3 → ℕ → K) (hXY : ∀ e, edge T.x e 0 * edge T.y e 0 = edge X e 0 * edge Y e 0)
    (n : ℕ) (i : Fin 3) : lowerForceWith (Scalars.ofField T) T p X Y n i = T.lowerForce p X Y n i := by
  have he (e : Fin 3) : (Scalars.ofField T).innerSquareInv e = (edge X e 0 * edge Y e 0)⁻¹ := by
    exact congrArg (·⁻¹) (hXY e)
  have hc : outsideWith p X = separation p X := rfl
  simp only [lowerForceWith, lowerForce, hc, meanForceWith_ofField, outerForce]
  congr 1
  unfold innerLowerForce
  congr 1
  funext e
  rw [he]
  exact edgeLowerWith_ofField T X Y e n

/-- A field step agrees with the position equations of the recurrence. -/
theorem stepPositionsWith_recurrence [CharZero K] (T : TrueTripleCoefficientTable K) (hT : T.SatisfiesRecurrence)
    (S : Resonance K) (h₂ : ∀ i, S.x₂ i = T.x i 2 ∧ S.y₂ i = T.y i 2)
    (h₃ : S.p₃ = T.p 3 ∧ S.q₃ = T.q 3) (n : ℕ) : stepPositionsWith (Scalars.ofField T) S T n = T := by
  have hPair (i : Fin 3) : pairedPositionsWith (Scalars.ofField T) S T n i = (T.x i (n + 1), T.y i (n + 1)) := by
    by_cases he : n + 1 = 2
    · rw [pairedPositionsWith, if_pos he, he, (h₂ i).1, (h₂ i).2]
    obtain ⟨hp, hq⟩ := hT.innerPosition n he i
    have hA (e : Fin 3) : edge T.x e 0 * edge T.y e 0 = edge T.y e 0 * edge T.x e 0 := mul_comm _ _
    rw [pairedPositionsWith, if_neg he]
    dsimp only
    rw [lowerForceWith_ofField T T.p T.x T.y (fun _ => rfl), lowerForceWith_ofField T T.q T.y T.x hA]
    simp only [Scalars.ofField, ← div_eq_mul_inv, ← hp, ← hq]
    apply Prod.ext <;> dsimp only <;> ring
  have hOuter (w : ℕ → K) (v : Fin 3 → ℕ → K) (r : K) (hr : r = w 3)
      (h : ∀ n : ℕ, n + 1 ≠ 3 → w (n + 1) =
        (if 6 ≤ n + 1 then -T.outerMeanForce (separation w v) (n + 1 - 6) else 0) /
          ((3 / 2 : K) * ((n + 1 : ℕ) : K) * (((n + 1 : ℕ) : K) - 3))) :
      outsidePositionWith (Scalars.ofField T) T w v r n = w (n + 1) := by
    by_cases he : n + 1 = 3
    · rw [outsidePositionWith, if_pos he, he, hr]
    have hc : outsideWith w v = separation w v := rfl
    rw [h n he]
    by_cases hn : 6 ≤ n + 1
    · rw [outsidePositionWith, if_neg he, if_pos hn, if_pos hn, hc, meanForceWith_ofField]
      simp only [Scalars.ofField, div_eq_mul_inv]
    · simp only [outsidePositionWith, if_neg he, if_neg hn, zero_div]
  have hp := hOuter T.p T.x S.p₃ h₃.1 (fun n hn => (hT.outerPosition n hn).1)
  have hq := hOuter T.q T.y S.q₃ h₃.2 (fun n hn => (hT.outerPosition n hn).2)
  have hReplace (f : ℕ → K) : replaceAt f (n + 1) (f (n + 1)) = f := by
    funext j
    unfold replaceAt
    split_ifs with h
    · rw [h]
    · rfl
  cases T with
  | mk x y p q innerCube outerCube =>
    simp only [stepPositionsWith, hPair, hp, hq, hReplace]

private theorem cubeWith_ofField (T : TrueTripleCoefficientTable K) (s b : ℕ → K) (n : ℕ) :
    cubeWith (Scalars.ofField T) (s 0)⁻¹ s b n = cubeNext s b n := by
  simp only [cubeWith, Scalars.ofField, cubeNext, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Updating one row of a table satisfying the genuine recurrence
reproduces its position and inverse-cube entries. -/
theorem stepWith_recurrence [CharZero K] (T : TrueTripleCoefficientTable K) (hT : T.SatisfiesRecurrence)
    (S : Resonance K) (h₂ : ∀ i, S.x₂ i = T.x i 2 ∧ S.y₂ i = T.y i 2)
    (h₃ : S.p₃ = T.p 3 ∧ S.q₃ = T.q 3) (n : ℕ) : stepWith (Scalars.ofField T) S T n = T := by
  unfold stepWith stepCubesWith
  rw [stepPositionsWith_recurrence T hT S h₂ h₃ n]
  have hInner (i : Fin 3) : cubeWith (Scalars.ofField T) ((Scalars.ofField T).innerSquareInv i)
      (powerSeriesConvolutionCoeff (edgeWith T.x i) (edgeWith T.y i)) (T.innerCube i) n = T.innerCube i (n + 1) := by
    have hs : powerSeriesConvolutionCoeff (edgeWith T.x i) (edgeWith T.y i) 0 = edge T.x i 0 * edge T.y i 0 := by
      change powerSeriesConvolutionCoeff (edge T.x i) (edge T.y i) 0 = _
      simp only [powerSeriesConvolutionCoeff, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero]
    rw [show (Scalars.ofField T).innerSquareInv i = _ from congrArg (·⁻¹) hs.symm, cubeWith_ofField]
    exact (hT.innerInverse n i).symm
  have hOuter (i : Fin 3) : cubeWith (Scalars.ofField T) ((Scalars.ofField T).outerSquareInv i)
      (powerSeriesConvolutionCoeff (outsideWith T.p T.x i) (outsideWith T.q T.y i)) (T.outerCube i) n = T.outerCube i (n + 1) := by
    have hs : powerSeriesConvolutionCoeff (outsideWith T.p T.x i) (outsideWith T.q T.y i) 0 =
        separation T.p T.x i 0 * separation T.q T.y i 0 := by
      change powerSeriesConvolutionCoeff (separation T.p T.x i) (separation T.q T.y i) 0 = _
      simp only [powerSeriesConvolutionCoeff, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero]
    rw [show (Scalars.ofField T).outerSquareInv i = _ from congrArg (·⁻¹) hs.symm, cubeWith_ofField]
    exact (hT.outerInverse n i).symm
  have hReplace (f : ℕ → K) : replaceAt f (n + 1) (f (n + 1)) = f := by
    funext j
    unfold replaceAt
    split_ifs with h
    · rw [h]
    · rfl
  cases T with
  | mk x y p q innerCube outerCube =>
    simp only [hInner, hOuter, hReplace]

private theorem replaceAt_congr {f g : ℕ → K} {n : ℕ} {a b : K} (h : ∀ j ≤ n, f j = g j)
    (hab : a = b) (j : ℕ) (hj : j ≤ n + 1) : replaceAt f (n + 1) a j = replaceAt g (n + 1) b j := by
  unfold replaceAt
  split_ifs with he
  · exact hab
  · exact h j (by omega)

private theorem scalars_eq_of_agree {T U : TrueTripleCoefficientTable K} {n : ℕ} (h : AgreeThrough T U n) :
    Scalars.ofField T = Scalars.ofField U := by
  have hs : 0 ≤ n := Nat.zero_le _
  have hX (i : Fin 3) := edge_congr (fun l => h.x l 0 hs) i
  have hY (i : Fin 3) := edge_congr (fun l => h.y l 0 hs) i
  have hP (i : Fin 3) := separation_congr (h.p 0 hs) (fun l => h.x l 0 hs) i
  have hQ (i : Fin 3) := separation_congr (h.q 0 hs) (fun l => h.y l 0 hs) i
  exact Scalars.ext rfl rfl rfl rfl rfl rfl (funext fun i => by simp only [Scalars.ofField, hX i, hY i])
    (funext fun i => by simp only [Scalars.ofField, hP i, hQ i])

private theorem positions_agree {T U : TrueTripleCoefficientTable K} {n : ℕ} (h : AgreeThrough T U n)
    (S : Resonance K) :
    let C := Scalars.ofField T
    let V := stepPositionsWith C S T n
    let W := stepPositionsWith C S U n
    (∀ i j, j ≤ n + 1 → V.x i j = W.x i j) ∧
    (∀ i j, j ≤ n + 1 → V.y i j = W.y i j) ∧
    (∀ j, j ≤ n + 1 → V.p j = W.p j) ∧
    (∀ j, j ≤ n + 1 → V.q j = W.q j) := by
  intro C V W
  have hPair (i : Fin 3) : pairedPositionsWith C S T n i = pairedPositionsWith C S U n i := by
    unfold pairedPositionsWith
    by_cases he : n + 1 = 2
    · rw [if_pos he, if_pos he]
    rw [if_neg he, if_neg he]
    dsimp only
    have h₀ (e : Fin 3) : edge T.x e 0 * edge T.y e 0 = edge T.y e 0 * edge T.x e 0 := mul_comm _ _
    have h₁ (e : Fin 3) : edge U.x e 0 * edge U.y e 0 = edge U.y e 0 * edge U.x e 0 := mul_comm _ _
    have htP := lowerForceWith_ofField T T.p T.x T.y (fun _ => rfl) n i
    have htQ := lowerForceWith_ofField T T.q T.y T.x h₀ n i
    have huP := lowerForceWith_ofField U U.p U.x U.y (fun _ => rfl) n i
    have huQ := lowerForceWith_ofField U U.q U.y U.x h₁ n i
    rw [← scalars_eq_of_agree h] at huP huQ
    change lowerForceWith C T T.p T.x T.y n i = _ at htP
    change lowerForceWith C T T.q T.y T.x n i = _ at htQ
    change lowerForceWith C U U.p U.x U.y n i = _ at huP
    change lowerForceWith C U U.q U.y U.x n i = _ at huQ
    rw [htP, htQ, huP, huQ, lowerForce_congr h h.p h.x h.y i, lowerForce_congr h h.q h.y h.x i]
  have hOut (p q : ℕ → K) (x y : Fin 3 → ℕ → K) (v : K)
      (hp : ∀ j ≤ n, p j = q j) (hx : ∀ i j, j ≤ n → x i j = y i j) :
      outsidePositionWith C T p x v n = outsidePositionWith C U q y v n := by
    have ht := meanForceWith_ofField T (outsideWith p x) (n + 1 - 6)
    have hu := meanForceWith_ofField U (outsideWith q y) (n + 1 - 6)
    rw [← scalars_eq_of_agree h] at hu
    change meanForceWith C T (outsideWith p x) (n + 1 - 6) = T.outerMeanForce (separation p x) (n + 1 - 6) at ht
    change meanForceWith C U (outsideWith q y) (n + 1 - 6) = U.outerMeanForce (separation q y) (n + 1 - 6) at hu
    rw [outsidePositionWith, outsidePositionWith, ht, hu, outerMeanForce_congr h hp hx]
  exact ⟨fun i => replaceAt_congr (h.x i) (congrArg Prod.fst (hPair i)),
    fun i => replaceAt_congr (h.y i) (congrArg Prod.snd (hPair i)),
    replaceAt_congr h.p (hOut T.p U.p T.x U.x S.p₃ h.p h.x),
    replaceAt_congr h.q (hOut T.q U.q T.y U.y S.q₃ h.q h.y)⟩

private theorem cubeWith_congr (C : Scalars K) (v : K) {s t b c : ℕ → K} (n : ℕ)
    (hs : ∀ j ≤ n + 1, s j = t j) (hb : ∀ j ≤ n, b j = c j) : cubeWith C v s b n = cubeWith C v t c n := by
  have h : (∑ i ∈ Finset.range (n + 1), (2 * ((n : K) + 1) + ((i : K) + 1)) * s (i + 1) * b (n - i)) =
      ∑ i ∈ Finset.range (n + 1), (2 * ((n : K) + 1) + ((i : K) + 1)) * t (i + 1) * c (n - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have he := Finset.mem_range.mp hi
    rw [hs _ (by omega), hb _ (Nat.sub_le _ _)]
  rw [cubeWith, cubeWith, h]

set_option maxHeartbeats 14500000 in
/-- A recurrence step depends only on the rows through the preceding degree. -/
theorem stepWith_congr {T U : TrueTripleCoefficientTable K} {n : ℕ} (h : AgreeThrough T U n) (S : Resonance K) :
    AgreeThrough (stepWith (Scalars.ofField T) S T n) (stepWith (Scalars.ofField T) S U n) (n + 1) := by
  obtain ⟨hx, hy, hp, hq⟩ := positions_agree h S
  refine ⟨hx, hy, hp, hq, fun i => replaceAt_congr (h.innerCube i) ?_,
    fun i => replaceAt_congr (h.outerCube i) ?_⟩
  · apply cubeWith_congr _ _ n _ (h.innerCube i)
    intro j hj
    exact convolution_congr (fun l hl => edge_congr (fun e => hx e l (hl.trans hj)) i)
      (fun l hl => edge_congr (fun e => hy e l (hl.trans hj)) i)
  · apply cubeWith_congr _ _ n _ (h.outerCube i)
    intro j hj
    exact convolution_congr (fun l hl => separation_congr (hp l (hl.trans hj))
      (fun e => hx e _ ((Nat.sub_le _ _).trans (hl.trans hj))) i)
      (fun l hl => separation_congr (hq l (hl.trans hj))
        (fun e => hy e _ ((Nat.sub_le _ _).trans (hl.trans hj))) i)

end Field

end SaariVerification.TrueTripleCoefficientTable
