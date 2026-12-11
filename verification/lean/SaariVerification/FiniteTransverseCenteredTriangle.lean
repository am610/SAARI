import SaariVerification.FiniteLaurentNewtonianSystem
import SaariVerification.FiniteTransverseNontrueTriangleNewtonian
import SaariVerification.FiniteTransverseTriangleOuterAcceleration

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

/-- The exact centered data at an isolated transverse triangle, with the
three inner lengths and the small circular column divided by their monomials. -/
structure CenteredTriangle {k K : Type*} [Field k] [Field K] [Algebra k K]
    {D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule} {I J U : k}
    (S : FiniteLaurentNewtonianSystem k K D I J U) where
  n : ℕ
  positive_order : 0 < n
  u : Fin 3 → K⟦X⟧ˣ
  e : Fin 3 → K⟦X⟧ˣ
  x : Fin 3 → K⟦X⟧
  y : Fin 3 → K⟦X⟧
  wPlus : K⟦X⟧
  wMinus : K⟦X⟧
  centered_x : ∑ i, x i = 0
  centered_y : ∑ i, y i = 0
  position_x : S.x = Fin.cons (α := fun _ => K⟦X⟧) (3 * wPlus) (fun i => x i - wPlus)
  position_y : S.y = Fin.cons (α := fun _ => K⟦X⟧) (3 * wMinus)
    (fun i => PowerSeries.X ^ (2 * n) * y i - wMinus)
  inner_length : ∀ i : Fin 3,
    (![S.length 1 2, S.length 2 3, S.length 3 1] : Fin 3 → K⟦X⟧) i =
      PowerSeries.X ^ n * (u i : K⟦X⟧)
  outer_length : ∀ i : Fin 3, (e i : K⟦X⟧) = S.length 0 i.succ
  inner_square : ∀ i, (u i : K⟦X⟧) ^ 2 = triangleEdgeProduct x y i
  outer_square : ∀ i, (e i : K⟦X⟧) ^ 2 =
    (4 * wPlus - x i) * (4 * wMinus - PowerSeries.X ^ (2 * n) * y i)
  force_x : ∀ i, D (D (x i : K⸨X⸩)) =
    ((HahnSeries.single 1 1 : K⸨X⸩) ^ (3 * n))⁻¹ *
      (↑(triangleLiftedForce u x i) : K⸨X⸩) +
      (↑(triangleCenteredExteriorForce (k := k) e (fun j => 4 * wPlus - x j) i) : K⸨X⸩)
  force_y : ∀ i, D (D (↑((PowerSeries.X : K⟦X⟧) ^ (2 * n) * y i) : K⸨X⸩)) =
    ((HahnSeries.single 1 1 : K⸨X⸩) ^ n)⁻¹ *
      (↑(triangleLiftedForce u y i) : K⸨X⸩) +
      (↑(triangleCenteredExteriorForce (k := k) e
        (fun j => 4 * wMinus - PowerSeries.X ^ (2 * n) * y j) i) : K⸨X⸩)
  force_outer_plus : D (D (wPlus : K⸨X⸩)) =
    (↑(-(algebraMap k K⟦X⟧ (3 : k)⁻¹ * (∑ j, (4 * wPlus - x j) * (↑(e j)⁻¹ : K⟦X⟧) ^ 3))) : K⸨X⸩)
  force_outer_minus : D (D (wMinus : K⸨X⸩)) =
    (↑(-(algebraMap k K⟦X⟧ (3 : k)⁻¹ *
      (∑ j, (4 * wMinus - PowerSeries.X ^ (2 * n) * y j) * (↑(e j)⁻¹ : K⟦X⟧) ^ 3))) : K⸨X⸩)
  potential : (∑ i, (↑((PowerSeries.X : K⟦X⟧) ^ n * (u i : K⟦X⟧)) : K⸨X⸩)⁻¹) +
    (∑ i, (↑(e i : K⟦X⟧) : K⸨X⸩)⁻¹) = algebraMap k K⸨X⸩ U

set_option maxRecDepth 4200 in
set_option maxHeartbeats 11400000 in
/-- An isolated transverse triangle in the exact Newtonian system has
the centered coordinates, divided signed lengths, and regular exterior forces. -/
theorem exists_centered_triangle {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (I J U : k) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      (∀ i j : Fin 3, i ≠ j → IsUnit (S.x i.succ - S.x j.succ)) →
      (∀ i j : Fin 3, i ≠ j → ρ (S.length i.succ j.succ) = 0) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      ∃ P : CenteredTriangle S, 2 * P.n = N := by
  intro L t ρ D S hLarge hZero hExterior
  let A := K⟦X⟧
  let z := (PowerSeries.X : A)
  let f : A →+* L := HahnSeries.ofPowerSeries ℤ K
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  let r : Fin 3 → A := ![S.length 2 1, S.length 3 2, S.length 1 3]
  let e (i : Fin 3) := (hExterior i).unit
  have he (i : Fin 3) : (e i : A) = S.length 0 i.succ := (hExterior i).unit_spec
  have hr₀ : r 0 = S.length 1 2 := S.length_symm _ _
  have hr₁ : r 1 = S.length 2 3 := S.length_symm _ _
  have hr₂ : r 2 = S.length 3 1 := S.length_symm _ _
  have hrNZ (i : Fin 3) : r i ≠ 0 := by
    fin_cases i
    · exact S.length_ne_zero 2 1 (by decide)
    · exact S.length_ne_zero 3 2 (by decide)
    · exact S.length_ne_zero 1 3 (by decide)
  have hrZero (i : Fin 3) : IsLocalRing.residue A (r i) = 0 := by
    let b : IsLocalRing.ResidueField A ≃+* K := residueFieldOfPowerSeries
    apply b.injective
    rw [map_zero]
    change ρ (r i) = 0
    fin_cases i
    · exact hZero 1 0 (by decide)
    · exact hZero 2 1 (by decide)
    · exact hZero 0 2 (by decide)
  have hrSq (i : Fin 3) : r i ^ 2 = triangleEdgeProduct (S.x ∘ Fin.succ) (S.y ∘ Fin.succ) i := by
    fin_cases i
    · exact (S.length_sq 2 1).symm
    · exact (S.length_sq 3 2).symm
    · exact (S.length_sq 1 3).symm
  have hTotal : (∑ i, (f (r i))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k L U := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, he, he, he, hr₀, hr₁, hr₂, S.length_symm 3 1]
    have h := S.potential
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
    change (f (S.length 0 1))⁻¹ + ((f (S.length 0 2))⁻¹ + ((f (S.length 0 3))⁻¹ +
      ((f (S.length 1 2))⁻¹ + ((f (S.length 1 3))⁻¹ + (f (S.length 2 3))⁻¹)))) = _ at h
    change ((f (S.length 1 2))⁻¹ + (f (S.length 2 3))⁻¹ + (f (S.length 1 3))⁻¹) +
      ((f (S.length 0 1))⁻¹ + (f (S.length 0 2))⁻¹ + (f (S.length 0 3))⁻¹) = _
    linear_combination h
  have hPot : (∑ i, (f (r i))⁻¹) ∈ f.range := by
    refine ⟨algebraMap k A U - ∑ i, (↑(e i)⁻¹ : A), ?_⟩
    rw [map_sub f, map_sum f]
    simp only [map_units_inv]
    change algebraMap k L U - (∑ i, (f (e i : A))⁻¹) = _
    linear_combination -hTotal
  let c := (Units.mk0 a ha).map (PowerSeries.C K).toMonoidHom
  have hc : f (c : A) = HahnSeries.C a := HahnSeries.ofPowerSeries_C (Γ := ℤ) a
  let W (i j : Fin 4) := (f (S.length i j))⁻¹
  have hW (i j : Fin 4) : W i j = W j i := by simp only [W, S.length_symm i j]
  obtain ⟨n, u, x, y, hn, hN, hr, hCX, hCY, hXRep, hYRep, hSq, hFX, hFY⟩ :=
    finite_transverse_nontrue_triangle_centered_newtonian (k := k) N c S.x S.y r
      S.centered_x S.centered_y hrNZ hrZero hLarge hrSq e W hW hPot
      (fun i => by rw [he]) (by rw [hr₀]) (by rw [hr₁]) (by rw [hr₂])
      (by simpa only [← hc, D, t, W] using S.acceleration_x)
      (by simpa only [← hc, D, t, W] using S.acceleration_y)
  let wPlus := algebraMap k A (3 : k)⁻¹ * S.x 0
  let wMinus := algebraMap k A (3 : k)⁻¹ * S.y 0
  let cPlus (i : Fin 3) := 4 * wPlus - x i
  let cMinus (i : Fin 3) := 4 * wMinus - z ^ (2 * n) * y i
  let G (c : Fin 3 → A) := -(algebraMap k A (3 : k)⁻¹ * (∑ i, c i * (↑(e i)⁻¹ : A) ^ 3))
  have hRep (p q : Fin 3 → A) (P Q : Fin 4 → A) (w v : A) (j : Fin 3)
      (hp : P = Fin.cons (α := fun _ => A) (3 * w) (fun i => p i - w))
      (hq : Q = Fin.cons (α := fun _ => A) (3 * v) (fun i => q i - v)) :
      P 0 - P j.succ = 4 * w - p j ∧ Q 0 - Q j.succ = 4 * v - q j := by
    constructor
    · rw [hp, Fin.cons_zero, Fin.cons_succ]; ring
    · rw [hq, Fin.cons_zero, Fin.cons_succ]; ring
  have hDiff (i : Fin 3) : S.x 0 - S.x i.succ = cPlus i ∧ S.y 0 - S.y i.succ = cMinus i :=
    hRep x (fun i => z ^ (2 * n) * y i) S.x S.y wPlus wMinus i hXRep hYRep
  have heSq (i : Fin 3) : (e i : A) ^ 2 = cPlus i * cMinus i := by
    rw [he, ← S.length_sq, (hDiff i).1, (hDiff i).2]
  have hOuter (p : Fin 4 → A) (w : A) (c : Fin 3 → A) (h0 : p 0 = 3 * w)
      (hDiff : ∀ i : Fin 3, p 0 - p i.succ = c i)
      (hForce : ∀ i, D (D (f (p i))) = ∑ j, (f (p j) - f (p i)) * (f (S.length i j))⁻¹ ^ 3) :
      D (D (f w)) = f (G c) := by
    apply finite_triangle_outer_center_acceleration g D p w c e h0 hDiff
    change D (D (f (p 0))) = _
    rw [hForce, Fin.sum_univ_succ, sub_self, zero_mul, zero_add]
    simp only [he, show ∀ v, g v = f v from fun _ => rfl]
  have hWP : D (D (f wPlus)) = f (G cPlus) :=
    hOuter S.x wPlus cPlus (congrFun hXRep 0) (fun i => (hDiff i).1) S.acceleration_x
  have hWM : D (D (f wMinus)) = f (G cMinus) :=
    hOuter S.y wMinus cMinus (congrFun hYRep 0) (fun i => (hDiff i).2) S.acceleration_y

  have hInner (i : Fin 3) : (![S.length 1 2, S.length 2 3, S.length 3 1] : Fin 3 → A) i =
      z ^ n * (u i : A) := by
    fin_cases i
    · exact hr₀.symm.trans (hr 0)
    · exact hr₁.symm.trans (hr 1)
    · exact hr₂.symm.trans (hr 2)
  have hU : (∑ i, (f (z ^ n * (u i : A)))⁻¹) +
      (∑ i, (f (e i : A))⁻¹) = algebraMap k L U := by
    simp_rw [hr] at hTotal
    exact hTotal
  have hc' : HahnSeries.ofPowerSeries ℤ K (c : K⟦X⟧) = HahnSeries.C a := hc
  let P : CenteredTriangle S :=
    { n := n
      positive_order := hn
      u := u
      e := e
      x := x
      y := y
      wPlus := wPlus
      wMinus := wMinus
      centered_x := hCX
      centered_y := hCY
      position_x := hXRep
      position_y := hYRep
      inner_length := hInner
      outer_length := he
      inner_square := hSq
      outer_square := heSq
      force_x := by simpa only [hc', D, t, wPlus] using hFX
      force_y := by simpa only [hc', D, t, wMinus] using hFY
      force_outer_plus := hWP
      force_outer_minus := hWM
      potential := hU }
  exact ⟨P, hN⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
