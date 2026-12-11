import Saari.EqualMassDimTwo.TangentInertial
import Saari.EqualMassDimTwo.TangentSeriesInfiniteModel
import Saari.EqualMassDimTwo.TangentSeriesRelabel

/-!
# Equal-Mass (`no_dim_two`, D2.6): producer of `TangentPoleModel` (`0 sorry`)

* `TangentPoleModel.swap`, `TangentPoleModel.relabel`: exchange of the circular components and
  relabelling of the bodies of a pole model;
* `DimTwoInertial.exists_poleModel_of_gauge`: a `TangentPoleModel` (Laurent `p, q`, no regularity,
  with the angular-momentum integral `hL`, `Lam = -2 i L₀`) from any tangential flow box of a
  surface model, a reoriented frame `uP * uM = 1` and a rotation gauge `∂_ξ E = z^m (i ω_r) E`.
-/

namespace Saari.EqualMass

namespace DimTwoTangent

open Finset

section

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

namespace TangentPoleModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentPoleModel P m)

omit [CharZero C] in
/-- Exchange of the two circular components (`Lam ↦ -Lam`). -/
noncomputable def swap : TangentPoleModel P m where
  p := T.q
  q := T.p
  rr := T.rr
  U := T.U
  Lam := -T.Lam
  hp_sum := T.hq_sum
  hq_sum := T.hp_sum
  hinertia := by rw [← T.hinertia]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  hZr := fun e => by rw [mul_comm]; rw [mul_comm] at *; have := T.hZr e; linear_combination this
  hU := T.hU
  hNp := T.hNq
  hNq := T.hNp
  hL := by
    rw [map_neg, HahnSeries.single_neg, ← T.hL, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

omit [CharZero C] in
/-- Relabelling of the bodies by a permutation. -/
noncomputable def relabel (σ : Equiv.Perm (Fin 4)) : TangentPoleModel P m where
  p := fun i => T.p (σ i)
  q := fun i => T.q (σ i)
  rr := fun e => T.rr (edgeMap σ e)
  U := T.U
  Lam := T.Lam
  hp_sum := by rw [← T.hp_sum]; exact Equiv.sum_comp σ T.p
  hq_sum := by rw [← T.hq_sum]; exact Equiv.sum_comp σ T.q
  hinertia := by rw [← T.hinertia]; exact Equiv.sum_comp σ fun i => T.p i * T.q i
  hZr := fun e => relabel_sq σ T.rr T.p T.q T.hZr e
  hU := (relabel_sum σ T.rr).trans T.hU
  hNp := fun i => (T.hNp (σ i)).trans
    (congrArg (HahnSeries.single (2 * m) (1 : F) * ·) (relabel_force σ T.rr T.p i).symm)
  hNq := fun i => (T.hNq (σ i)).trans
    (congrArg (HahnSeries.single (2 * m) (1 : F) * ·) (relabel_force σ T.rr T.q i).symm)
  hL := by
    rw [← T.hL]
    exact Equiv.sum_comp σ fun i => T.p i * serD P.d (T.q i) - T.q i * serD P.d (T.p i)

end TangentPoleModel

end

end DimTwoTangent

namespace DimTwoInertial

open Finset DimTwoTrdeg DimTwoTangent DimTwoFlowBox

/-- **Pole model from a rotation gauge** (no regularity of the frame is needed). -/
theorem exists_poleModel_of_gauge {F : Type*} [Field F] [Algebra ℂ F] (M : DimTwoSurfaceModel)
    (FB : TangentFlowBox ℂ F M.D) {uP uM : M.L} (hu : uP * uM = 1)
    {E Ei : LaurentSeries F} (hE : E * Ei = 1)
    (hEd : serD FB.d E = HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM) * E) :
    ∃ T : TangentPoleModel FB.toFlowCoeff FB.m,
      (∀ e, T.rr e = FB.emb (M.r e)) ∧ T.U = (M.U0 : ℂ) ∧
      T.Lam = -2 * Complex.I * (M.L0 : ℂ) ∧
      (∀ i, T.p i = E * FB.emb (uM * pPlus M i)) ∧
      (∀ i, T.q i = Ei * FB.emb (uP * pMinus M i)) := by
  have hz : HahnSeries.single FB.m (1 : F) * HahnSeries.single (-FB.m) (1 : F) = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul]; rfl
  have hzz : HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) =
      HahnSeries.single (2 * FB.m) (1 : F) := by
    rw [HahnSeries.single_mul_single, one_mul, two_mul]
  have hXz : ∀ f : M.L, serD FB.d (FB.emb f) =
      HahnSeries.single FB.m (1 : F) * FB.emb (M.D f) := by
    intro f
    rw [FB.emb_X_eq]
    linear_combination (-serD FB.d (FB.emb f)) * hz
  have hEid : serD FB.d Ei =
      -(HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM)) * Ei := by
    have h0 := congrArg (serD FB.d) hE
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h0
    simp only [smul_eq_mul] at h0
    linear_combination Ei * h0 - serD FB.d Ei * hE - Ei ^ 2 * hEd -
      HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM) * Ei * hE
  have hleib : ∀ a b : LaurentSeries F,
      serD FB.d (a * b) = a * serD FB.d b + b * serD FB.d a := by
    intro a b
    rw [Derivation.leibniz]; rfl
  have hvP : ∀ i, HahnSeries.single FB.m (1 : F) * FB.emb (uM * vPlus M i) =
      serD FB.d (FB.emb (uM * pPlus M i)) +
        HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM) * FB.emb (uM * pPlus M i) := by
    intro i
    have h := congrArg FB.emb (rvelP M hu i)
    rw [map_add, map_mul (f := FB.emb) (iOm M uP uM)] at h
    rw [hXz]
    linear_combination HahnSeries.single FB.m (1 : F) * h
  have hvM : ∀ i, HahnSeries.single FB.m (1 : F) * FB.emb (uP * vMinus M i) =
      serD FB.d (FB.emb (uP * pMinus M i)) +
        -(HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM)) *
          FB.emb (uP * pMinus M i) := by
    intro i
    have h := congrArg FB.emb (rvelM M hu i)
    rw [map_sub, map_mul (f := FB.emb) (iOm M uP uM)] at h
    rw [hXz]
    linear_combination HahnSeries.single FB.m (1 : F) * h
  have dP : ∀ i, serD FB.d (E * FB.emb (uM * pPlus M i)) =
      E * (HahnSeries.single FB.m (1 : F) * FB.emb (uM * vPlus M i)) := by
    intro i
    rw [hleib, hEd, hvP]; ring
  have dM : ∀ i, serD FB.d (Ei * FB.emb (uP * pMinus M i)) =
      Ei * (HahnSeries.single FB.m (1 : F) * FB.emb (uP * vMinus M i)) := by
    intro i
    rw [hleib, hEid, hvM]; ring
  -- the two Newton equations
  have hNp : ∀ i, serD FB.d (serD FB.d (E * FB.emb (uM * pPlus M i))) =
      HahnSeries.single (2 * FB.m) (1 : F) * ∑ j ∈ univ.erase i,
        FB.emb (M.r (edgeOfPair i j)) ^ 3 *
          (E * FB.emb (uM * pPlus M j) - E * FB.emb (uM * pPlus M i)) := by
    intro i
    have ha : serD FB.d (HahnSeries.single FB.m (1 : F) * FB.emb (uM * vPlus M i)) +
        HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM) *
          (HahnSeries.single FB.m (1 : F) * FB.emb (uM * vPlus M i)) =
        HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) *
          FB.emb (uM * ∑ j ∈ univ.erase i,
            M.r (edgeOfPair i j) ^ 3 * (pPlus M j - pPlus M i)) := by
      have h := congrArg FB.emb (raccP M hu i)
      rw [map_add, map_mul (f := FB.emb) (iOm M uP uM)] at h
      rw [serD_single_mul, hXz]
      linear_combination
        HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) * h
    have hg := gauge_newton' (serD FB.d) hleib hEd (hvP i) ha
    rw [hg, hzz, emb_force]
    simp only [map_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hNq : ∀ i, serD FB.d (serD FB.d (Ei * FB.emb (uP * pMinus M i))) =
      HahnSeries.single (2 * FB.m) (1 : F) * ∑ j ∈ univ.erase i,
        FB.emb (M.r (edgeOfPair i j)) ^ 3 *
          (Ei * FB.emb (uP * pMinus M j) - Ei * FB.emb (uP * pMinus M i)) := by
    intro i
    have ha : serD FB.d (HahnSeries.single FB.m (1 : F) * FB.emb (uP * vMinus M i)) +
        -(HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM)) *
          (HahnSeries.single FB.m (1 : F) * FB.emb (uP * vMinus M i)) =
        HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) *
          FB.emb (uP * ∑ j ∈ univ.erase i,
            M.r (edgeOfPair i j) ^ 3 * (pMinus M j - pMinus M i)) := by
      have h := congrArg FB.emb (raccM M hu i)
      rw [map_sub, map_mul (f := FB.emb) (iOm M uP uM)] at h
      rw [serD_single_mul, hXz]
      linear_combination
        HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) * h
    have hg := gauge_newton' (serD FB.d) hleib hEid (hvM i) ha
    rw [hg, hzz, emb_force]
    simp only [map_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hprod' : ∀ a b : M.L, FB.emb (uM * a) * FB.emb (uP * b) = FB.emb (a * b) := by
    intro a b
    rw [← map_mul]
    congr 1
    linear_combination (a * b) * hu
  have hprod : ∀ a b : M.L, E * FB.emb (uM * a) * (Ei * FB.emb (uP * b)) = FB.emb (a * b) := by
    intro a b
    linear_combination (FB.emb (uM * a) * FB.emb (uP * b)) * hE + hprod' a b
  refine ⟨{
    p := fun i => E * FB.emb (uM * pPlus M i)
    q := fun i => Ei * FB.emb (uP * pMinus M i)
    rr := fun e => FB.emb (M.r e)
    U := (M.U0 : ℂ)
    Lam := -2 * Complex.I * (M.L0 : ℂ)
    hp_sum := by
      rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, sum_pPlus, mul_zero, map_zero, mul_zero]
    hq_sum := by
      rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, sum_pMinus, mul_zero, map_zero, mul_zero]
    hinertia := by
      simp only [hprod]
      rw [← map_sum, sum_pPlus_mul_pMinus, map_one]
    hZr := fun e => by
      have h1 : (E * FB.emb (uM * pPlus M (sqDistPair e).2) -
            E * FB.emb (uM * pPlus M (sqDistPair e).1)) *
          (Ei * FB.emb (uP * pMinus M (sqDistPair e).2) -
            Ei * FB.emb (uP * pMinus M (sqDistPair e).1)) =
          FB.emb ((pPlus M (sqDistPair e).2 - pPlus M (sqDistPair e).1) *
            (pMinus M (sqDistPair e).2 - pMinus M (sqDistPair e).1)) := by
        have h := hprod (pPlus M (sqDistPair e).2 - pPlus M (sqDistPair e).1)
          (pMinus M (sqDistPair e).2 - pMinus M (sqDistPair e).1)
        rw [mul_sub, mul_sub, map_sub, map_sub] at h
        linear_combination h
      rw [h1, ← Z_eq, ← map_pow, ← map_mul, mul_comm, M.hZr_inv, map_one]
    hU := by
      rw [← map_sum, M.hr_sum, FB.emb_const]
    hNp := hNp
    hNq := hNq
    hL := by
      have ht : ∀ i, E * FB.emb (uM * pPlus M i) * serD FB.d (Ei * FB.emb (uP * pMinus M i)) -
          Ei * FB.emb (uP * pMinus M i) * serD FB.d (E * FB.emb (uM * pPlus M i)) =
          HahnSeries.single FB.m (1 : F) *
            FB.emb (pPlus M i * vMinus M i - pMinus M i * vPlus M i) := by
        intro i
        rw [dP, dM, map_sub, ← hprod' (pPlus M i) (vMinus M i)]
        have h2 : FB.emb (uP * pMinus M i) * FB.emb (uM * vPlus M i) =
            FB.emb (pMinus M i * vPlus M i) := by
          rw [← map_mul]
          congr 1
          linear_combination (pMinus M i * vPlus M i) * hu
        rw [← h2]
        linear_combination (HahnSeries.single FB.m (1 : F) *
          (FB.emb (uM * pPlus M i) * FB.emb (uP * vMinus M i) -
            FB.emb (uP * pMinus M i) * FB.emb (uM * vPlus M i))) * hE
      simp only [ht]
      rw [← Finset.mul_sum, ← map_sum, sum_ang]
      have h3 : (-2 * iC M * algebraMap ℂ M.L (M.L0 : ℂ)) =
          algebraMap ℂ M.L (-2 * Complex.I * (M.L0 : ℂ)) := by
        unfold iC
        rw [map_mul, map_mul, map_neg, map_ofNat]
      rw [h3, FB.emb_const, HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul] },
    fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end DimTwoInertial

end Saari.EqualMass
