import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace SaariVerification

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

abbrev AxialBlocks (W : Type*) := (ℝ × W) × (ℝ × W)

def axialBase : AxialBlocks W := ((1, 0), (0, 0))

def axialHorizontal (v : W) : AxialBlocks W := ((0, v), (0, 0))

def axialTransverse (w : AxialBlocks W) : W :=
  w.1.1 • w.2.2 - w.2.1 • w.1.2

private def axialWithoutHorizontal (w : AxialBlocks W) : AxialBlocks W := ((w.1.1, 0), w.2)

private theorem axial_without_add_horizontal (w : AxialBlocks W) :
    axialWithoutHorizontal w + axialHorizontal w.1.2 = w := by
  rcases w with ⟨⟨a, u⟩, ⟨b, v⟩⟩
  simp [axialWithoutHorizontal, axialHorizontal]

private noncomputable def axialDifferential (d : AxialBlocks W →L[ℝ] ℝ) (v : W) :
    AxialBlocks W ≃L[ℝ] AxialBlocks W :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun w := ((2 * w.1.1, w.1.2 + d (axialWithoutHorizontal w) • v), w.2)
    invFun w := ((w.1.1 / 2, w.1.2 - d ((w.1.1 / 2, 0), w.2) • v), w.2)
    left_inv w := by
      have he : (2 * w.1.1) / 2 = w.1.1 := by ring
      simp [he, axialWithoutHorizontal]
    right_inv w := by
      have he : 2 * (w.1.1 / 2) = w.1.1 := by ring
      simp [he, axialWithoutHorizontal]
    map_add' w z := by
      have he : axialWithoutHorizontal (w + z) =
          axialWithoutHorizontal w + axialWithoutHorizontal z := by
        rcases w with ⟨⟨a,u⟩,⟨b,v⟩⟩
        rcases z with ⟨⟨c,r⟩,⟨s,t⟩⟩
        simp [axialWithoutHorizontal]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, he, map_add, add_smul, mul_add] <;> abel
    map_smul' r w := by
      have he : axialWithoutHorizontal (r • w) = r • axialWithoutHorizontal w := by
        rcases w with ⟨⟨a,u⟩,⟨b,v⟩⟩
        simp [axialWithoutHorizontal]
      ext <;> simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, he, map_smul,
        smul_add, smul_eq_mul, mul_smul] <;> try ring
  }

private theorem hasFDerivAt_of_lines {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X → Y) (x : X) (L : X →L[ℝ] Y)
    (hF : DifferentiableAt ℝ F x)
    (h : ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) (L v) 0) :
    HasFDerivAt F L x := by
  convert hF.hasFDerivAt using 1
  ext v
  have hLin : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hAt : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by simpa using hF.hasFDerivAt
  exact (h v).unique (hAt.comp_hasDerivAt 0 hLin)

private def axialLevelMap (I P : AxialBlocks W → ℝ) (d : AxialBlocks W →L[ℝ] ℝ) (v : W)
    (w : AxialBlocks W) : AxialBlocks W :=
  ((I w, w.1.2 + (P w - P axialBase - d (axialHorizontal w.1.2)) • v),
    (w.2.1, axialTransverse w))

/-- The inverse function theorem gives local coordinates adapted
simultaneously to inertia, the potential, and the collinear slice. -/
theorem exists_bilinear_regularLevel_chart (I P : AxialBlocks W → ℝ)
    (hI : ContDiffAt ℝ 1 I axialBase) (hP : ContDiffAt ℝ 1 P axialBase)
    (hId : ∀ w : AxialBlocks W, HasDerivAt (fun t : ℝ => I (axialBase + t • w)) (2 * w.1.1) 0)
    (v : W) (hv : fderiv ℝ P axialBase (axialHorizontal v) = 1) :
    ∃ e : PartialHomeomorph (AxialBlocks W) (AxialBlocks W),
      axialBase ∈ e.source ∧
      (e axialBase).1.1 = I axialBase ∧ (e axialBase).1.2 = 0 ∧ (e axialBase).2 = (0, 0) ∧
      ∀ w, (e w).1.1 = I w ∧
        fderiv ℝ P axialBase (axialHorizontal (e w).1.2) = P w - P axialBase ∧
        (e w).2.2 = axialTransverse w := by
  let d := fderiv ℝ P axialBase
  let G := axialLevelMap I P d v
  have hD (w : AxialBlocks W) : d w = d (axialWithoutHorizontal w) + d (axialHorizontal w.1.2) := by
    rw [← map_add, axial_without_add_horizontal]
  have hSmooth : ContDiffAt ℝ 1 G axialBase := by
    have hLeft : ContDiffAt ℝ 1 (fun w : AxialBlocks W => w.1) axialBase := contDiffAt_fst
    have hRight : ContDiffAt ℝ 1 (fun w : AxialBlocks W => w.2) axialBase := contDiffAt_snd
    have hA : ContDiffAt ℝ 1 (fun w : AxialBlocks W => w.1.1) axialBase :=
      contDiffAt_fst.comp axialBase hLeft
    have hB : ContDiffAt ℝ 1 (fun w : AxialBlocks W => w.2.1) axialBase :=
      contDiffAt_fst.comp axialBase hRight
    have hU : ContDiffAt ℝ 1 (fun w : AxialBlocks W => w.1.2) axialBase :=
      contDiffAt_snd.comp axialBase hLeft
    have hV : ContDiffAt ℝ 1 (fun w : AxialBlocks W => w.2.2) axialBase :=
      contDiffAt_snd.comp axialBase hRight
    have hHoriz : ContDiffAt ℝ 1 (fun w : AxialBlocks W => axialHorizontal w.1.2) axialBase :=
      (contDiffAt_const.prodMk hU).prodMk contDiffAt_const
    have hDL : ContDiffAt ℝ 1 (fun w : AxialBlocks W => d (axialHorizontal w.1.2)) axialBase :=
      d.contDiff.contDiffAt.comp axialBase hHoriz
    have hDiff : ContDiffAt ℝ 1 (fun w : AxialBlocks W => P w - P axialBase - d (axialHorizontal w.1.2)) axialBase :=
      (hP.sub contDiffAt_const).sub hDL
    exact (hI.prodMk (hU.add (hDiff.smul contDiffAt_const))).prodMk (hB.prodMk ((hA.smul hV).sub (hB.smul hU)))
  have hL (w : AxialBlocks W) :
      HasDerivAt (fun t : ℝ => G (axialBase + t • w)) (axialDifferential d v w) 0 := by
    have hLine : HasDerivAt (fun t : ℝ => axialBase + t • w) w 0 := by
      simpa only [one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add axialBase)
    have hPd : HasDerivAt (fun t : ℝ => P (axialBase + t • w)) (d w) 0 := by
      have hp : HasFDerivAt P d (axialBase + (0 : ℝ) • w) := by
        simpa using (hP.differentiableAt (by norm_num)).hasFDerivAt
      exact hp.comp_hasDerivAt 0 hLine
    have hAux (t : ℝ) : axialHorizontal (axialBase + t • w).1.2 = t • axialHorizontal w.1.2 := by
      simp [axialBase, axialHorizontal]
    have hPh : HasDerivAt (fun t : ℝ => P (axialBase + t • w) - P axialBase -
        d (axialHorizontal (axialBase + t • w).1.2)) (d (axialWithoutHorizontal w)) 0 := by
      simp only [hAux, map_smul, smul_eq_mul]
      convert ((hPd.sub_const (P axialBase)).sub ((hasDerivAt_id (0 : ℝ)).mul_const
        (d (axialHorizontal w.1.2)))) using 1
      rw [hD w]
      ring
    have hu : HasDerivAt (fun t : ℝ => (axialBase + t • w).1.2) w.1.2 0 := by
      simpa [axialBase] using ((hasDerivAt_id (0 : ℝ)).smul_const w.1.2)
    have hb : HasDerivAt (fun t : ℝ => (axialBase + t • w).2.1) w.2.1 0 := by
      simpa [axialBase, smul_eq_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.1)
    have ht : HasDerivAt (fun t : ℝ => axialTransverse (axialBase + t • w)) w.2.2 0 := by
      have he (t : ℝ) : axialTransverse (axialBase + t • w) =
          (1 + t * w.1.1) • (t • w.2.2) - (t * w.2.1) • (t • w.1.2) := by
        simp [axialTransverse, axialBase, smul_eq_mul]
      simp only [he]
      have h := (((hasDerivAt_id (0 : ℝ)).mul_const w.1.1).const_add 1).smul
        ((hasDerivAt_id (0 : ℝ)).smul_const w.2.2)
      have h' := ((hasDerivAt_id (0 : ℝ)).mul_const w.2.1).smul
        ((hasDerivAt_id (0 : ℝ)).smul_const w.1.2)
      simpa using h.sub h'
    exact ((hId w).prodMk (hu.add (hPh.smul_const v))).prodMk (hb.prodMk ht)
  have hG : HasFDerivAt G (axialDifferential d v : AxialBlocks W →L[ℝ] AxialBlocks W) axialBase :=
    hasFDerivAt_of_lines G axialBase _ (hSmooth.differentiableAt (by norm_num)) hL
  let e := hSmooth.toPartialHomeomorph G hG (by norm_num)
  refine ⟨e, hSmooth.mem_toPartialHomeomorph_source hG (by norm_num), rfl, ?_, ?_, ?_⟩
  · change (0 : W) + (P axialBase - P axialBase - d (axialHorizontal 0)) • v = 0
    have h0 : axialHorizontal (0 : W) = 0 := rfl
    rw [h0, map_zero, sub_self, sub_zero, zero_smul, add_zero]
  · simp [e, G, axialLevelMap, axialTransverse, axialBase]
  · intro w
    refine ⟨rfl, ?_, rfl⟩
    change d (axialHorizontal (w.1.2 + (P w - P axialBase - d (axialHorizontal w.1.2)) • v)) = _
    have hLin (a b : W) (c : ℝ) : axialHorizontal (a + c • b) = axialHorizontal a + c • axialHorizontal b := by
      simp [axialHorizontal]
    rw [hLin, map_add, map_smul, show d (axialHorizontal v) = 1 from hv, smul_eq_mul, mul_one]
    ring

end SaariVerification
