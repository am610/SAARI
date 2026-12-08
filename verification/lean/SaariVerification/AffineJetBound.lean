import SaariVerification.AffineWronskianDerivatives
import SaariVerification.DerivationWronskian
import SaariVerification.TransverseConstants
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
At a regular affine-line branch, a linear combination of six reciprocal
square roots and a constant cannot vanish to order 58 unless it is
identically zero.
-/
namespace SaariVerification

open Polynomial
open scoped BigOperators Matrix

noncomputable section

private theorem X_pow_dvd_of_parameter_pow_dvd
    {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (ev : A →ₐ[k] k) {z : A} (hz : z ≠ 0) (hEv : ev z = 0)
    (n : ℕ) (p : k[X]) (h : z ^ n ∣ aeval z p) : (X : k[X]) ^ n ∣ p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, ha⟩ := (dvd_pow_self z (Nat.succ_ne_zero n)).trans h
    have he : p.eval 0 = 0 := by
      have hApply := congrArg ev ha
      rw [← aeval_algHom_apply ev, hEv, map_mul, hEv, zero_mul] at hApply
      exact hApply
    obtain ⟨q, rfl⟩ := X_dvd_iff.mpr (p.coeff_zero_eq_eval_zero.trans he)
    obtain ⟨b, hb⟩ := h
    rw [map_mul, aeval_X, pow_succ', mul_assoc] at hb
    obtain ⟨c, hc⟩ := ih q ⟨b, mul_left_cancel₀ hz hb⟩
    exact ⟨c, by rw [hc, pow_succ', mul_assoc]⟩

private theorem dvd_det_of_dvd_mulVec_of_unit {A : Type*} [CommRing A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (c : Fin n → A) (i : Fin n) (hi : IsUnit (c i))
    {x : A} (h : ∀ j, x ∣ (M *ᵥ c) j) : x ∣ M.det := by
  have hMat : M.adjugate *ᵥ (M *ᵥ c) = M.det • c := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  have hDiv : x ∣ (M.adjugate *ᵥ (M *ᵥ c)) i := by
    change x ∣ ∑ j, M.adjugate i j * (M *ᵥ c) j
    exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (h j) _)
  have hEq : (M.adjugate *ᵥ (M *ᵥ c)) i = M.det * c i := congrFun hMat i
  rw [hEq, ← hi.unit_spec] at hDiv
  exact Units.dvd_mul_right.mp hDiv

variable {k A K ι : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [Field K] [CharZero K] [Algebra k A] [Algebra k K]
  [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K] [Fintype ι]

omit [CharZero k] [CharZero K] in
private theorem derivation_iterate_sum_smul {n : ℕ} (D : Derivation k K K)
    (c : Fin n → k) (u : Fin n → K) (m : ℕ) :
    (D : K → K)^[m] (∑ j, c j • u j) = ∑ j, c j • (D : K → K)^[m] (u j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl (fun j _ => D.toLinearMap.map_smul (c j) _)

/-- A combination of at most six regular reciprocal square roots and a
    constant is zero if its derivatives through order 57 vanish. The
    derivative of the combination is expressed in an independent
    subfamily and the cleared Wronskian bounds its possible vanishing order. -/
theorem affineLine_observable_zero_of_jets (hCard : Fintype.card ι ≤ 6)
    (D : Derivation k K K) (ev : A →ₐ[k] k) (z : A) (hz : Irreducible z)
    (hzEv : ev z = 0) (hzD : D (algebraMap A K z) = 1)
    (hRegular : ∀ a : A, ∃ b : A, D (algebraMap A K a) = algebraMap A K b)
    (p : ι → k[X]) (hp : ∀ i, (p i).natDegree ≤ 2) (W : ι → A)
    (hRec : ∀ i, W i ^ 2 * aeval z (p i) = 1)
    (g : A)
    (hg : D (algebraMap A K g) ∈ Submodule.span k (Set.range (fun i => D (algebraMap A K (W i)))))
    (hJets : ∀ r < 58, ∃ b : A, (D : K → K)^[r] (algebraMap A K g) = algebraMap A K b ∧
      ev b = 0) : g = 0 := by
  classical
  let f : A →ₐ[k] K := IsScalarTower.toAlgHom k A K
  have hf : Function.Injective f := IsFractionRing.injective A K
  let ψ (i : ι) := D (f (W i))
  by_cases hgD : D (f g) = 0
  · obtain ⟨c, hc⟩ := transverse_derivation_constants D ev hRegular hz hzD hgD
    have hgc : g = algebraMap k A c := hf ((f.commutes c).trans hc |>.symm)
    obtain ⟨a, ha, haEv⟩ := hJets 0 (by decide)
    have hga : g = a := hf ha
    have hEv : ev g = 0 := hga ▸ haEv
    rw [hgc, ev.commutes] at hEv
    rw [hgc, show c = 0 from hEv, map_zero]
  obtain ⟨κ, a, ha, hSpan, hIndependent⟩ := exists_linearIndependent' k ψ
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  let n := Fintype.card κ
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let b : Fin n → ι := a ∘ e
  have hN : n ≤ 6 := (Fintype.card_le_of_injective a ha).trans hCard
  have hRange : Set.range (ψ ∘ b) = Set.range (ψ ∘ a) := by
    rw [show ψ ∘ b = (ψ ∘ a) ∘ e from rfl, e.surjective.range_comp]
  have hMem : D (f g) ∈ Submodule.span k (Set.range (ψ ∘ b)) := by
    rw [hRange, hSpan]
    exact hg
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hMem
  change (∑ j : Fin n, c j • ψ (b j)) = D (f g) at hc
  have hNonzero : ∃ j, c j ≠ 0 := by
    by_contra! h
    apply hgD
    rw [← hc]
    simp [h]
  obtain ⟨j₀, hj₀⟩ := hNonzero
  have hFam : LinearIndependent k (ψ ∘ b) := hIndependent.comp e e.injective
  let M := derivationWronskian D (ψ ∘ b)
  have hM : M.det ≠ 0 := derivationWronskian_det_ne_zero D
    (fun _ => transverse_derivation_constants D ev hRegular hz hzD) _ hFam
  let q (j : Fin n) := aeval z (p (b j))
  have hUnitQ (j : Fin n) : IsUnit (q j) :=
    isUnit_of_mul_eq_one (q j) (W (b j) ^ 2) (by rw [mul_comm]; exact hRec (b j))
  have hUnitW (j : Fin n) : IsUnit (W (b j)) :=
    isUnit_of_mul_eq_one (W (b j)) (W (b j) * q j)
      (by simpa only [pow_two, mul_assoc] using hRec (b j))
  let U (j : Fin n) : Aˣ := (hUnitW j).unit / (hUnitQ j).unit ^ n
  have hU (j : Fin n) : f (U j : A) = f (W (b j)) / f (q j) ^ n := by
    have hn := pow_ne_zero n ((hUnitQ j).map f).ne_zero
    apply (eq_div_iff hn).mpr
    have h := congrArg (fun u : Aˣ => f (u : A))
      (div_mul_cancel (hUnitW j).unit ((hUnitQ j).unit ^ n))
    simpa only [U, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_mul, map_pow] using h
  let P : Matrix (Fin n) (Fin n) k[X] := Matrix.of (fun i j =>
    reciprocalSqrtDerivativeNumerator (p (b j)) (i.val + 1) * p (b j) ^ (n - (i.val + 1)))
  let L : Matrix (Fin n) (Fin n) A := (aeval z).toRingHom.mapMatrix P
  have hRow (i j : Fin n) : M i j = f (U j : A) * f (L i j) := by
    change (D : K → K)^[i.val] (D (f (W (b j)))) = _
    rw [← Function.iterate_succ_apply, reciprocalSqrt_iterate_derivation D hzD (p (b j)) ?_, hU]
    · change _ = _ * f (aeval z
        (reciprocalSqrtDerivativeNumerator (p (b j)) (i.val + 1) *
          p (b j) ^ (n - (i.val + 1))))
      rw [← aeval_algHom_apply f z
        (reciprocalSqrtDerivativeNumerator (p (b j)) (i.val + 1) *
          p (b j) ^ (n - (i.val + 1)))]
      have hQ : f (q j) = aeval (f z) (p (b j)) := (aeval_algHom_apply f _ _).symm
      rw [hQ, map_mul, map_pow]
      let Q := aeval (f z) (p (b j))
      have hzQ : Q ≠ 0 := by
        change aeval (f z) (p (b j)) ≠ 0
        rw [← hQ]
        exact ((hUnitQ j).map f).ne_zero
      let v := aeval (f z) (reciprocalSqrtDerivativeNumerator (p (b j)) (i.val + 1))
      change f (W (b j)) * v / Q ^ (i.val + 1) =
        f (W (b j)) / Q ^ n * (v * Q ^ (n - (i.val + 1)))
      have hSum : n - (i.val + 1) + (i.val + 1) = n := Nat.sub_add_cancel i.isLt
      have hPow : Q ^ n = Q ^ (n - (i.val + 1)) * Q ^ (i.val + 1) := by
        rw [← pow_add, hSum]
      rw [hPow]
      field_simp [hzQ]
      ring
    · simpa only [map_mul, map_pow, map_one, ← aeval_algHom_apply f] using congrArg f (hRec (b j))
  have hP : P.det ≠ 0 := by
    intro hpZero
    apply hM
    have hMat : M = Matrix.of (fun i j => f (U j : A) * f.toRingHom.mapMatrix L i j) := by
      ext i j
      exact hRow i j
    rw [hMat, Matrix.det_mul_row, ← RingHom.map_det, show L.det = aeval z P.det from
      (RingHom.map_det _ _).symm, hpZero, map_zero, map_zero, mul_zero]
  let C (j : Fin n) := algebraMap k A (c j) * (U j : A)
  have hCV : IsUnit (C j₀) :=
    ((isUnit_iff_ne_zero.mpr hj₀).map (algebraMap k A)).mul (U j₀).isUnit
  have hApply (i : Fin n) : f ((L *ᵥ C) i) = (D : K → K)^[i.val + 1] (f g) := by
    change f (∑ j, L i j * C j) = _
    rw [Function.iterate_succ_apply, ← hc, derivation_iterate_sum_smul, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change f (L i j * (algebraMap k A (c j) * (U j : A))) = c j • M i j
    rw [map_mul, map_mul, f.commutes, hRow, Algebra.smul_def]
    ring
  have hDvd (i : Fin n) : z ^ 52 ∣ (L *ᵥ C) i := by
    apply transverse_derivation_jet_dvd D ev hRegular hz hzD
    intro r hr
    obtain ⟨d, hd, hdEv⟩ := hJets (r + (i.val + 1)) (by have := i.isLt; omega)
    refine ⟨d, ?_, hdEv⟩
    rw [show algebraMap A K ((L *ᵥ C) i) = f ((L *ᵥ C) i) from rfl,
      hApply, ← Function.iterate_add_apply]
    exact hd
  have hDet := dvd_det_of_dvd_mulVec_of_unit L C j₀ hCV hDvd
  have hEvalDet : L.det = aeval z P.det := (RingHom.map_det _ _).symm
  rw [hEvalDet] at hDet
  have hPoly := X_pow_dvd_of_parameter_pow_dvd ev hz.ne_zero hzEv 52 P.det hDet
  have hLower := natDegree_le_of_dvd hPoly hP
  rw [natDegree_X_pow] at hLower
  have hUpper : P.det.natDegree ≤ 51 :=
    affineLine_clearedWronskian_degree_le hN (p ∘ b) (fun j => hp (b j))
  omega

end

end SaariVerification
