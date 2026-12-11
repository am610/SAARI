import SaariVerification.FiniteTrianglePhysicalJetInterpolation

namespace SaariVerification.PhysicalJetGrid
namespace IntegerArchive

abbrev Plane := List (List ℤ)

private def merge {V : Type*} (add : V → V → V) : List V → List V → List V
  | [], ys => ys
  | frontP :: restP, [] => frontP :: restP
  | frontP :: restP, frontT :: restT => add frontP frontT :: merge add restP restT

private def plus (p v : Plane) : Plane := merge (merge (· + ·)) p v
private def scale (n : ℤ) (p : Plane) : Plane := p.map (List.map (n * ·))
private def accumulate (n : ℤ) : List Plane → Plane
  | [] => []
  | c :: cs => if n = 0 then c else plus c (scale n (accumulate n cs))

def specialize (i : Fin 4) (h w : ℤ) : Plane :=
  accumulate w ((archiveRows true i).map (accumulate h))

variable {R : Type*} [CommRing R]

private def evalShape (a : R) (zs : List ℤ) : R := evaluateCoefficients (Int.castRingHom R) a zs
def evalPlane (a q : R) (p : Plane) : R := hornerCoefficients q (p.map (evalShape a))

private theorem eval_merge {V : Type*} (add : V → V → V) (f : V → R)
    (hf : ∀ x y, f (add x y) = f x + f y) (t : R) (p v : List V) :
    hornerCoefficients t ((merge add p v).map f) =
      hornerCoefficients t (p.map f) + hornerCoefficients t (v.map f) := by
  induction p generalizing v with
  | nil => simp [merge,hornerCoefficients]
  | cons x xs ih =>
    cases v with
    | nil => simp [merge,hornerCoefficients]
    | cons y ys =>
      simp only [merge,List.map_cons,hornerCoefficients,hf,ih]
      ring

private theorem evalShape_eq (a : R) (zs : List ℤ) :
    evalShape a zs = hornerCoefficients a (zs.map (Int.castRingHom R)) := by
  induction zs with
  | nil => rfl
  | cons c cs ih => exact congrArg (fun t => (c : R) + a*t) ih

private theorem eval_plus (a q : R) (p v : Plane) :
    evalPlane a q (plus p v) = evalPlane a q p + evalPlane a q v := by
  apply eval_merge
  intro u t
  simp only [evalShape_eq]
  exact eval_merge _ _ (fun x y => Int.cast_add x y) a u t

private theorem eval_shape_scale (a : R) (n : ℤ) (zs : List ℤ) :
    evalShape a (zs.map (n * ·)) = (n : R) * evalShape a zs := by
  induction zs with
  | nil => simp [evalShape,evaluateCoefficients]
  | cons z zs ih =>
    change ((n*z : ℤ) : R) + a * evalShape a (zs.map (n * ·)) = (n : R)*((z : R)+a*evalShape a zs)
    rw [ih,Int.cast_mul]
    ring

private theorem eval_scale (a q : R) (n : ℤ) (p : Plane) :
    evalPlane a q (scale n p) = (n : R) * evalPlane a q p := by
  induction p with
  | nil => simp [scale,evalPlane,hornerCoefficients]
  | cons z zs ih =>
    change evalShape a (z.map (n * ·)) + q * evalPlane a q (scale n zs) =
      (n : R) * (evalShape a z + q * evalPlane a q zs)
    rw [ih,eval_shape_scale]
    ring

private theorem eval_accumulate (a q : R) (n : ℤ) (ps : List Plane) :
    evalPlane a q (accumulate n ps) = hornerCoefficients (n : R) (ps.map (evalPlane a q)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases hn : n = 0
    · simp [hn,accumulate,hornerCoefficients]
    · simp only [accumulate,if_neg hn,eval_plus,eval_scale,ih,List.map_cons,hornerCoefficients]

theorem eval_specialize (i : Fin 4) (a q : R) (h w : ℤ) :
    evalPlane a q (specialize i h w) = archive true i a q h w := by
  simp only [specialize,eval_accumulate,List.map_map,Function.comp_def]
  unfold archive
  rfl
end IntegerArchive
end SaariVerification.PhysicalJetGrid
