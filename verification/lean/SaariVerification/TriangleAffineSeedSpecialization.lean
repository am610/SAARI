import SaariVerification.FiniteTriangleSecondPlusInitialization

namespace SaariVerification.TriangleJetSeed
variable {R K : Type*} [CommRing R] [CommRing K]

theorem recoverExteriorTerms_onlyInner (C : TriangleJetScalars R) (S T : TriangleJetSeed R)
    (hx : S.x₀ = T.x₀) (hy : S.y₀ = T.y₀) (hr : S.r₀ = T.r₀) (d mu : R) (v : Fin 3 → R) :
    recoverSecondPlusFromExteriorTerms C S d mu v = recoverSecondPlusFromExteriorTerms C T d mu v := by
  cases S
  cases T
  dsimp only at hx hy hr
  subst_vars
  rfl

/-- Evaluate the affine coefficients in the profile ring before substituting
the exterior forces and moment from the ring containing the slope. -/
theorem recoverExteriorTerms_affine_map (g : R →+* K) (C : TriangleJetScalars R)
    (S : TriangleJetSeed R) (d : R) (mu : K) (v : Fin 3 → K) (i : Fin 3) :
    let val := recoverSecondPlusFromExteriorTerms C S d
    let b := val 0 0 i
    recoverSecondPlusFromExteriorTerms (C.map g) (S.map g) (g d) mu v i =
      g b + mu * g (val 1 0 i-b) +
        ∑ j, v j * g (val 0 (fun k => if k=j then 1 else 0) i-b) := by
  dsimp only
  rw [recoverSecondPlusFromExteriorTerms_affine]
  have h0 : g ∘ (0 : Fin 3 → R) = 0 := funext fun _ => map_zero g
  have hb (j : Fin 3) : (g ∘ fun k : Fin 3 => if k=j then (1:R) else 0) =
      fun k => if k=j then (1:K) else 0 := by
    funext k
    by_cases h : k=j <;> simp [h,Function.comp_def]
  have h (a : R) (f : Fin 3 → R) :
      g (recoverSecondPlusFromExteriorTerms C S d a f i) =
        recoverSecondPlusFromExteriorTerms (C.map g) (S.map g) (g d) (g a) (g ∘ f) i :=
    congrFun (map_recoverSecondPlusFromExteriorTerms g C S d a f) i
  simp only [map_sub,h,map_zero,map_one,h0,hb]
end SaariVerification.TriangleJetSeed
