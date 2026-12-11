import SaariVerification.FormalJetTarget

/-!
Changing the coefficient algebra commutes with truncation and with
coefficientwise differentiation.
-/
namespace SaariVerification
namespace FormalJet

open scoped PowerSeries

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- Apply an algebra homomorphism to the coefficients of a finite jet. -/
def map (j : R →ₐ[k] S) (n : ℕ) : FormalJet R n →ₐ[k] FormalJet S n :=
  Ideal.Quotient.liftₐ _ ((mk (k := k) n).comp (PowerSeries.mapAlgHom j)) (fun f hf => by
    rw [Ideal.mem_span_singleton] at hf
    change mk (k := k) n (PowerSeries.mapAlgHom j f) = 0
    apply (mk_eq_zero_iff _ _).mpr
    have h := map_dvd (PowerSeries.mapAlgHom j) hf
    rwa [map_pow, show PowerSeries.mapAlgHom j PowerSeries.X = PowerSeries.X from PowerSeries.map_X _] at h)

theorem map_mk (j : R →ₐ[k] S) (n : ℕ) (f : R⟦X⟧) :
    map j n (mk (k := k) n f) = mk (k := k) n (PowerSeries.mapAlgHom j f) := rfl

theorem map_uniformizer (j : R →ₐ[k] S) (n : ℕ) :
    map j n (mk (k := k) n PowerSeries.X) = mk (k := k) n PowerSeries.X := by
  exact (map_mk j n PowerSeries.X).trans (congrArg (mk (k := k) (R := S) n) (PowerSeries.map_X _))

theorem map_constant (j : R →ₐ[k] S) (n : ℕ) (a : R) :
    map j n (mk (k := k) n (PowerSeries.C R a)) = mk (k := k) n (PowerSeries.C S (j a)) := by
  exact (map_mk j n (PowerSeries.C R a)).trans
    (congrArg (mk (k := k) (R := S) n) (PowerSeries.map_C _ _))

theorem constantCoeff_map (j : R →ₐ[k] S) {n : ℕ} (hn : 0 < n) (a : FormalJet R n) :
    constantCoeff (k := k) hn (map j n a) = j (constantCoeff (k := k) hn a) := by
  obtain ⟨f, rfl⟩ := mk_surjective (k := k) n a
  have hCoe : PowerSeries.constantCoeff S (PowerSeries.mapAlgHom j f) =
      j (PowerSeries.constantCoeff R f) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.coeff_map _ _ _
  calc
    constantCoeff (k := k) hn (map j n (mk (k := k) n f)) =
        constantCoeff (k := k) hn (mk (k := k) n (PowerSeries.mapAlgHom j f)) :=
      congrArg (constantCoeff (k := k) (R := S) hn) (map_mk j n f)
    _ = PowerSeries.constantCoeff S (PowerSeries.mapAlgHom j f) :=
      constantCoeff_mk hn (PowerSeries.mapAlgHom j f)
    _ = j (PowerSeries.constantCoeff R f) := hCoe
    _ = j (constantCoeff (k := k) hn (mk (k := k) n f)) :=
      (congrArg j (constantCoeff_mk hn f)).symm

theorem derivative_map (j : R →ₐ[k] S) (D : Derivation k R R) (E : Derivation k S S)
    (h : ∀ x, E (j x) = j (D x)) (n : ℕ) (a : FormalJet R n) :
    derivative E n (map j n a) = map j n (derivative D n a) := by
  obtain ⟨f, rfl⟩ := mk_surjective (k := k) n a
  let F := PowerSeries.mapAlgHom j
  let δ := powerSeriesCoefficientDerivation D
  let ε := powerSeriesCoefficientDerivation E
  have hComm : ε (F f) = F (δ f) := by
    apply PowerSeries.ext
    intro t
    change PowerSeries.coeff S t (powerSeriesCoefficientDerivation E (f.map j.toRingHom)) =
      PowerSeries.coeff S t ((powerSeriesCoefficientDerivation D f).map j.toRingHom)
    simp only [powerSeriesCoefficientDerivation_coeff, PowerSeries.coeff_map,
      AlgHom.toRingHom_eq_coe]
    exact h _
  calc
    derivative E n (map j n (mk (k := k) n f)) = derivative E n (mk (k := k) n (F f)) :=
      congrArg (derivative E n) (map_mk j n f)
    _ = mk (k := k) n (ε (F f)) := derivative_mk E n (F f)
    _ = mk (k := k) n (F (δ f)) := congrArg (mk (k := k) (R := S) n) hComm
    _ = map j n (mk (k := k) n (δ f)) := (map_mk j n (δ f)).symm
    _ = map j n (derivative D n (mk (k := k) n f)) :=
      congrArg (map j n) (derivative_mk D n f).symm

end FormalJet
end SaariVerification
