import SaariVerification.LaurentCoefficientMap
import SaariVerification.ScaledLogLaurentDerivation

/-!
Embed ordinary Laurent data into a ring with logarithmic antiderivatives
and then into a field where the orders of poles are preserved.
-/
namespace SaariVerification

open Polynomial
open scoped LaurentSeries PowerSeries

noncomputable section

local instance {k K : Type*} [Field k] [Field K] [Algebra k K] :
    @IsScalarTower k K (RatFunc K) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun a => by
    calc
      algebraMap k (RatFunc K) a =
          algebraMap (Polynomial K) (RatFunc K) (algebraMap k (Polynomial K) a) :=
        IsScalarTower.algebraMap_apply k (Polynomial K) (RatFunc K) a
      _ = algebraMap (Polynomial K) (RatFunc K)
          (algebraMap K (Polynomial K) (algebraMap k K a)) := by
        rw [← IsScalarTower.algebraMap_apply k K (Polynomial K)]
      _ = algebraMap K (RatFunc K) (algebraMap k K a) :=
        (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) _).symm

/-- Ordinary Laurent series embed as coefficients independent of the logarithm. -/
def ordinaryLaurentToLog {k K : Type*} [Field k] [Field K] [Algebra k K] :
    K⸨X⸩ →ₐ[k] (Polynomial K)⸨X⸩ :=
  laurentSeriesMapAlgHom (IsScalarTower.toAlgHom k K (Polynomial K))

/-- Change the logarithm coefficients from polynomials to rational functions. -/
def logLaurentToRational {k K : Type*} [Field k] [Field K] [Algebra k K] :
    (Polynomial K)⸨X⸩ →ₐ[k] (RatFunc K)⸨X⸩ :=
  laurentSeriesMapAlgHom (IsScalarTower.toAlgHom k (Polynomial K) (RatFunc K))

/-- Physical differentiation in Laurent series with polynomial logarithm coefficients. -/
def logLaurentTime {k K : Type*} [Field k] [Field K] [Algebra k K] (c : K⸨X⸩) :
    @Derivation k (Polynomial K)⸨X⸩ (Polynomial K)⸨X⸩ _ _ _ _ _ Algebra.toModule :=
  scaledLaurentEuler (ordinaryLaurentToLog (k := k) c) ((Polynomial.derivative' (R := K)).restrictScalars k)

/-- The same derivative in Laurent series with rational logarithm coefficients. -/
def rationalLogLaurentTime {k K : Type*} [Field k] [Field K] [Algebra k K] (c : K⸨X⸩) :
    @Derivation k (RatFunc K)⸨X⸩ (RatFunc K)⸨X⸩ _ _ _ _ _ Algebra.toModule :=
  scaledLaurentEuler (logLaurentToRational (k := k) (ordinaryLaurentToLog (k := k) c))
    ((fractionDerivation (F := RatFunc K) (Polynomial.derivative' (R := K))).restrictScalars k)

theorem logLaurentTime_on_ordinary {k K : Type*} [Field k] [Field K] [Algebra k K]
    (c f : K⸨X⸩) :
    logLaurentTime (k := k) c (ordinaryLaurentToLog (k := k) f) =
      ordinaryLaurentToLog (k := k) (c * laurentEulerWithCoefficients (0 : Derivation k K K) f) := by
  let i := ordinaryLaurentToLog (k := k) (K := K)
  let D := (Polynomial.derivative' (R := K)).restrictScalars k
  have hBase (a : K) : D (algebraMap K (Polynomial K) a) = algebraMap K (Polynomial K) ((0 : Derivation k K K) a) := by
    change (Polynomial.C a).derivative = algebraMap K (Polynomial K) 0
    rw [Polynomial.derivative_C, map_zero]
  have h := laurentSeriesMap_euler_compatible (algebraMap K (Polynomial K))
    (0 : Derivation k K K) D hBase f
  change laurentEulerWithCoefficients D (i f) = i (laurentEulerWithCoefficients (0 : Derivation k K K) f) at h
  change scaledLaurentEuler (i c) D (i f) = i (c * laurentEulerWithCoefficients (0 : Derivation k K K) f)
  exact (scaledLaurentEuler_apply (i c) D (i f)).trans (by rw [h, map_mul i])

theorem rationalLogLaurentTime_on_log {k K : Type*} [Field k] [Field K] [Algebra k K]
    (c : K⸨X⸩) (f : (Polynomial K)⸨X⸩) :
    rationalLogLaurentTime (k := k) c (logLaurentToRational (k := k) f) =
      logLaurentToRational (k := k) (logLaurentTime (k := k) c f) := by
  let i := ordinaryLaurentToLog (k := k) (K := K)
  let j := logLaurentToRational (k := k) (K := K)
  let D := (Polynomial.derivative' (R := K)).restrictScalars k
  let E := (fractionDerivation (F := RatFunc K) (Polynomial.derivative' (R := K))).restrictScalars k
  have hBase (a : Polynomial K) : E (algebraMap (Polynomial K) (RatFunc K) a) =
      algebraMap (Polynomial K) (RatFunc K) (D a) :=
    fractionDerivation_algebraMap (F := RatFunc K) (Polynomial.derivative' (R := K)) a
  have h := laurentSeriesMap_euler_compatible (algebraMap (Polynomial K) (RatFunc K)) D E hBase f
  change laurentEulerWithCoefficients E (j f) = j (laurentEulerWithCoefficients D f) at h
  change scaledLaurentEuler (j (i c)) E (j f) = j (scaledLaurentEuler (i c) D f)
  rw [scaledLaurentEuler_apply, scaledLaurentEuler_apply, h, map_mul j]

/-- Every Laurent right-hand side in the logarithm polynomial ring
can be integrated when the physical time factor is an ordinary Laurent unit. -/
theorem logLaurentTime_surjective {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (c : K⸨X⸩) (hc : c ≠ 0) : Function.Surjective (logLaurentTime (k := k) c) := by
  let u : (Polynomial K)⸨X⸩ˣ :=
    ((isUnit_iff_ne_zero.mpr hc).unit).map (ordinaryLaurentToLog (k := k)).toMonoidHom
  have hu : (u : (Polynomial K)⸨X⸩) = ordinaryLaurentToLog (k := k) c :=
    congrArg (ordinaryLaurentToLog (k := k)) (isUnit_iff_ne_zero.mpr hc).unit_spec
  change Function.Surjective
    (scaledLaurentEuler (ordinaryLaurentToLog (k := k) c) ((Polynomial.derivative' (R := K)).restrictScalars k))
  rw [← hu]
  apply scaledLaurentEuler_surjective_of_unit
  intro f
  obtain ⟨g, hg⟩ := logLaurentEuler_surjective f
  exact ⟨g, (laurentEuler_restrictScalars_apply (k := k) (Polynomial.derivative' (R := K)) g).trans hg⟩

/-- The rational logarithmic extension has the prescribed change of
order at every pole. -/
theorem rationalLogLaurentTime_pole_step {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (c : K⸨X⸩) (m : ℕ) (hc : c.order = -((m + 1 : ℕ) : ℤ))
    (n : ℤ) (hn : n < 0) (u : ((RatFunc K)⟦X⟧)ˣ) :
    let A := (RatFunc K)⟦X⟧
    let F := (RatFunc K)⸨X⸩
    let t := algebraMap A F (PowerSeries.X : A)
    ∃ v : Aˣ, rationalLogLaurentTime (k := k) c (t ^ n * algebraMap A F (u : A)) =
      t ^ (n - (m + 1 : ℕ)) * algebraMap A F (v : A) := by
  intro A F t
  let c₁ := ordinaryLaurentToLog (k := k) c
  let c₂ := logLaurentToRational (k := k) c₁
  have hOrder : c₂.order = -((m + 1 : ℕ) : ℤ) := by
    change (laurentSeriesMap (algebraMap (Polynomial K) (RatFunc K)) c₁).order = _
    rw [order_laurentSeriesMap _ (IsFractionRing.injective (Polynomial K) (RatFunc K))]
    change (laurentSeriesMap (algebraMap K (Polynomial K)) c).order = _
    rw [order_laurentSeriesMap _ (algebraMap K (Polynomial K)).injective, hc]
  obtain ⟨v, hv⟩ := scaled_rationalLogLaurentEuler_pole_step c₂ m hOrder n hn u
  refine ⟨v, ?_⟩
  change scaledLaurentEuler c₂
    ((fractionDerivation (F := RatFunc K) (Polynomial.derivative' (R := K))).restrictScalars k)
    (t ^ n * algebraMap A F (u : A)) = _
  rw [scaledLaurentEuler_apply, laurentEuler_restrictScalars_apply]
  exact hv

end
end SaariVerification
