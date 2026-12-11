import Saari.EqualMassDimOne.TTBase

set_option autoImplicit true
set_option relaxedAutoImplicit true

open scoped BigOperators Polynomial PowerSeries LaurentSeries
open Finset

namespace Saari.EqualMass
namespace TrueTripleJetData

private def IsUnifQ0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) : Prop :=
  J.ε 1 = J.ε 0 ∧ J.ε 2 = J.ε 0 ∧ J.qMode = 0

section
set_option maxHeartbeats 600000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private lemma uq_hux_0_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 0 = 0 :=
  J.hux0 0

private lemma uq_huy_0_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 0 = 0 :=
  J.huy0 0

private lemma uq_hux_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 1 = 0 :=
  J.hux1 0

private lemma uq_huy_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 1 = 0 :=
  J.huy1 0

private lemma uq_huy_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 2 = 0 :=
  J.huy2 0

private lemma uq_hux_1_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 0 = 0 :=
  J.hux0 1

private lemma uq_huy_1_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 0 = 0 :=
  J.huy0 1

private lemma uq_hux_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 1 = 0 :=
  J.hux1 1

private lemma uq_huy_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 1 = 0 :=
  J.huy1 1

private lemma uq_huy_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 2 = 0 :=
  J.huy2 1

private lemma uq_hux_2_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 0 = 0 :=
  J.hux0 2

private lemma uq_huy_2_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 0 = 0 :=
  J.huy0 2

private lemma uq_hux_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 1 = 0 :=
  J.hux1 2

private lemma uq_huy_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 1 = 0 :=
  J.huy1 2

private lemma uq_huy_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 2 = 0 :=
  J.huy2 2

private lemma uq_hux_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 2 = (-((3 : κ)⁻¹)) * J.ω + (-((2 : κ) * (3 : κ)⁻¹)) :=
  J.ux2_eq_0

private lemma uq_hux_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 2 = (-((3 : κ)⁻¹)) * J.ω + ((3 : κ)⁻¹) :=
  J.ux2_eq_1

private lemma uq_hux_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 2 = ((2 : κ) * (3 : κ)⁻¹) * J.ω + ((3 : κ)⁻¹) :=
  J.ux2_eq_2

private lemma uq_hwx_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 0 = J.x :=
  J.hwx0

private lemma uq_hwy_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 0 = J.y :=
  J.hwy0

private lemma uq_hwx_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 1 = 0 :=
  J.hwx1

private lemma uq_hwy_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 1 = 0 :=
  J.hwy1

private lemma uq_hwx_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 2 = 0 :=
  J.hwx2

private lemma uq_hwy_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 2 = 0 :=
  J.hwy2

private lemma uq_hwx_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 3 = -(J.o * J.y) :=
  by rw [J.hwx3]; ring

private lemma uq_hwy_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 3 = J.o * J.x :=
  J.hwy3

private lemma uq_hsInt_0_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 0 = (1 : κ) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM]; ring

private lemma uq_hrInt_0_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 0 = (1 : κ) :=
  J.hrInt0_0

private lemma uq_hr2Int_0_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 0 = (1 : κ) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM]; ring

private lemma uq_hcInt_0_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 0 = (1 : κ) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM]; ring

private lemma uq_hsInt_1_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 0 = J.ω :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM]; linear_combination ((1 : κ)) * J.hω

private lemma uq_hrInt_1_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 0 = J.ω :=
  J.hrInt0_1

private lemma uq_hr2Int_1_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 0 = -(J.ω) + (-(1 : κ)) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM]; linear_combination ((1 : κ)) * J.hω

private lemma uq_hcInt_1_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 0 = (1 : κ) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM]; linear_combination ((-(1 : κ))) * J.hω

private lemma uq_hsInt_2_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 0 = J.ω ^ 2 :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM]; ring

private lemma uq_hrInt_2_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 0 = J.ω ^ 2 :=
  J.hrInt0_2

private lemma uq_hr2Int_2_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 0 = J.ω :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM]; linear_combination (J.ω ^ 2 + -(J.ω)) * J.hω

private lemma uq_hcInt_2_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 0 = (1 : κ) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM]; linear_combination (J.ω + (-(1 : κ))) * J.hω

private lemma uq_hsExt_0_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 0 0 = (1 : κ) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_0_0 J hM, uq_huy_0_0 J hM]; linear_combination ((1 : κ)) * J.unit_sub_one

private lemma uq_hrExt_0_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 0 0 = (J.ε 0) :=
  J.hrExt0 0

private lemma uq_hr2Ext_0_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 0 = (1 : κ) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM]; linear_combination ((1 : κ)) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_0_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 0 0 = (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_0_0 J hM, uq_hrExt_0_0 J hM]; ring

private lemma uq_hsExt_1_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 1 0 = (1 : κ) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_1_0 J hM, uq_huy_1_0 J hM]; linear_combination ((1 : κ)) * J.unit_sub_one

private lemma uq_hrExt_1_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 1 0 = (J.ε 0) :=
  by rw [J.hrExt0 1, hM.1]

private lemma uq_hr2Ext_1_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 0 = (1 : κ) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM]; linear_combination ((1 : κ)) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_1_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 1 0 = (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_1_0 J hM, uq_hrExt_1_0 J hM]; ring

private lemma uq_hsExt_2_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 2 0 = (1 : κ) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_2_0 J hM, uq_huy_2_0 J hM]; linear_combination ((1 : κ)) * J.unit_sub_one

private lemma uq_hrExt_2_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 2 0 = (J.ε 0) :=
  by rw [J.hrExt0 2, hM.2.1]

private lemma uq_hr2Ext_2_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 0 = (1 : κ) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM]; linear_combination ((1 : κ)) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_2_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 2 0 = (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_2_0 J hM, uq_hrExt_2_0 J hM]; ring

private lemma uq_hfIntY_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 1 = (J.uy 1 3) + -((J.uy 0 3)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_hcInt_0_0 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 1 = (J.uy 2 3) + -((J.uy 0 3)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_hcInt_1_0 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 1 = (J.uy 2 3) + -((J.uy 1 3)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_hcInt_2_0 J hM, sub_self, zero_mul]; ring

private lemma uq_huy_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 3 = (0 : κ) :=
  by have hN := J.newton_uy_0 3 (by omega); have hS := J.hsum_uy 3; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_1 J hM, uq_hfIntY_1_1 J hM, uq_hfIntY_2_1 J hM] at hN; linear_combination (((9 : κ) * (2 : κ)⁻¹)) * hN + (((3 : κ)⁻¹)) * hS

private lemma uq_huy_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 3 = (0 : κ) :=
  by have hN := J.newton_uy_1 3 (by omega); have hS := J.hsum_uy 3; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_1 J hM, uq_hfIntY_1_1 J hM, uq_hfIntY_2_1 J hM] at hN; linear_combination (((9 : κ) * (2 : κ)⁻¹)) * hN + (((3 : κ)⁻¹)) * hS

private lemma uq_huy_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 3 = (0 : κ) :=
  by have hN := J.newton_uy_2 3 (by omega); have hS := J.hsum_uy 3; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_1 J hM, uq_hfIntY_1_1 J hM, uq_hfIntY_2_1 J hM] at hN; linear_combination (((9 : κ) * (2 : κ)⁻¹)) * hN + (((3 : κ)⁻¹)) * hS

private lemma uq_hsInt_lin_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 1 = (-(2 : κ)) * (J.ux 0 3) + (2 : κ) * (J.ux 1 3) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM]; ring

private lemma uq_hr2Int_open_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 1 = (2 : κ) * (J.rInt 0 1) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM]; ring

private lemma uq_hrInt_lin_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 1 = (J.ux 0 3) + -((J.ux 1 3)) :=
  by have hrel := J.rInt_rel_eq 0 1 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_lin_0_1 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_open_0_1 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel

private lemma uq_hr2Int_lin_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 1 = (2 : κ) * (J.ux 0 3) + (-(2 : κ)) * (J.ux 1 3) :=
  by simp only [uq_hr2Int_open_0_1 J hM, uq_hrInt_lin_0_1 J hM]; ring

private lemma uq_hcInt_lin_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 1 = (3 : κ) * (J.ux 0 3) + (-(3 : κ)) * (J.ux 1 3) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_lin_0_1 J hM, uq_hrInt_lin_0_1 J hM]; ring

private lemma uq_hfIntX_lin_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 0 1 = (2 : κ) * (J.ux 0 3) + (-(2 : κ)) * (J.ux 1 3) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hcInt_0_0 J hM, uq_hcInt_lin_0_1 J hM]; ring

private lemma uq_hsInt_lin_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 1 = (-(2 : κ)) * J.ω * (J.ux 0 3) + (2 : κ) * J.ω * (J.ux 2 3) + (-(2 : κ)) * (J.ux 0 3) + (2 : κ) * (J.ux 2 3) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM]; ring

private lemma uq_hr2Int_open_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 1 = (2 : κ) * J.ω * (J.rInt 1 1) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM]; ring

private lemma uq_hrInt_lin_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 1 = J.ω * (J.ux 0 3) + -(J.ω * (J.ux 2 3)) + (J.ux 0 3) + -((J.ux 2 3)) :=
  by have hrel := J.rInt_rel_eq 1 1 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_lin_1_1 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_open_1_1 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + (-(J.ω * (J.ux 0 3)) + J.ω * (J.ux 2 3) + -(J.ω * (J.rInt 1 1)) + -((J.ux 0 3)) + (J.ux 2 3) + (J.rInt 1 1)) * J.hω

private lemma uq_hr2Int_lin_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 1 = (-(2 : κ)) * (J.ux 0 3) + (2 : κ) * (J.ux 2 3) :=
  by simp only [uq_hr2Int_open_1_1 J hM, uq_hrInt_lin_1_1 J hM]; linear_combination ((2 : κ) * (J.ux 0 3) + (-(2 : κ)) * (J.ux 2 3)) * J.hω

private lemma uq_hcInt_lin_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 1 = (-(3 : κ)) * J.ω * (J.ux 0 3) + (3 : κ) * J.ω * (J.ux 2 3) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_lin_1_1 J hM, uq_hrInt_lin_1_1 J hM]; linear_combination (-((J.ux 0 3)) + (J.ux 2 3)) * J.hω

private lemma uq_hfIntX_lin_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 1 1 = (2 : κ) * (J.ux 0 3) + (-(2 : κ)) * (J.ux 2 3) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hcInt_1_0 J hM, uq_hcInt_lin_1_1 J hM]; linear_combination ((-(3 : κ)) * (J.ux 0 3) + (3 : κ) * (J.ux 2 3)) * J.hω

private lemma uq_hsInt_lin_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 1 = (-(2 : κ)) * J.ω * (J.ux 1 3) + (2 : κ) * J.ω * (J.ux 2 3) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM]; ring

private lemma uq_hr2Int_open_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 1 = (-(2 : κ)) * J.ω * (J.rInt 2 1) + (-(2 : κ)) * (J.rInt 2 1) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM]; linear_combination ((2 : κ) * (J.rInt 2 1)) * J.hω

private lemma uq_hrInt_lin_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 1 = J.ω * (J.ux 1 3) + -(J.ω * (J.ux 2 3)) :=
  by have hrel := J.rInt_rel_eq 2 1 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_lin_2_1 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_open_2_1 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + (-(J.ω ^ 2 * (J.rInt 2 1)) + -(J.ω * (J.ux 1 3)) + J.ω * (J.ux 2 3) + -(J.ω * (J.rInt 2 1)) + (J.rInt 2 1)) * J.hω

private lemma uq_hr2Int_lin_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 1 = (2 : κ) * (J.ux 1 3) + (-(2 : κ)) * (J.ux 2 3) :=
  by simp only [uq_hr2Int_open_2_1 J hM, uq_hrInt_lin_2_1 J hM]; linear_combination ((-(2 : κ)) * (J.ux 1 3) + (2 : κ) * (J.ux 2 3)) * J.hω

private lemma uq_hcInt_lin_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 1 = (-(3 : κ)) * J.ω * (J.ux 1 3) + (3 : κ) * J.ω * (J.ux 2 3) + (-(3 : κ)) * (J.ux 1 3) + (3 : κ) * (J.ux 2 3) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_lin_2_1 J hM, uq_hrInt_lin_2_1 J hM]; linear_combination ((3 : κ) * (J.ux 1 3) + (-(3 : κ)) * (J.ux 2 3)) * J.hω

private lemma uq_hfIntX_lin_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 2 1 = (2 : κ) * (J.ux 1 3) + (-(2 : κ)) * (J.ux 2 3) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hcInt_2_0 J hM, uq_hcInt_lin_2_1 J hM]; linear_combination ((-(3 : κ)) * (J.ux 1 3) + (3 : κ) * (J.ux 2 3)) * J.hω

private lemma uq_hux_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 3 = (0 : κ) :=
  by have hN := J.newton_ux_0 3 (by omega); have hS := J.hsum_ux 3; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_1 J hM, uq_hfIntX_lin_1_1 J hM, uq_hfIntX_lin_2_1 J hM] at hN; linear_combination ((-((9 : κ) * (4 : κ)⁻¹))) * hN + (((3 : κ)⁻¹)) * hS

private lemma uq_hux_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 3 = (0 : κ) :=
  by have hN := J.newton_ux_1 3 (by omega); have hS := J.hsum_ux 3; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_1 J hM, uq_hfIntX_lin_1_1 J hM, uq_hfIntX_lin_2_1 J hM] at hN; linear_combination ((-((9 : κ) * (4 : κ)⁻¹))) * hN + (((3 : κ)⁻¹)) * hS

private lemma uq_hux_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 3 = (0 : κ) :=
  by have hN := J.newton_ux_2 3 (by omega); have hS := J.hsum_ux 3; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_1 J hM, uq_hfIntX_lin_1_1 J hM, uq_hfIntX_lin_2_1 J hM] at hN; linear_combination ((-((9 : κ) * (4 : κ)⁻¹))) * hN + (((3 : κ)⁻¹)) * hS

private lemma uq_hsInt_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 1 = (0 : κ) :=
  by simp only [uq_hsInt_lin_0_1 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM]; ring

private lemma uq_hrInt_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 1 = (0 : κ) :=
  by simp only [uq_hrInt_lin_0_1 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM]; ring

private lemma uq_hr2Int_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 1 = (0 : κ) :=
  by simp only [uq_hr2Int_lin_0_1 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM]; ring

private lemma uq_hcInt_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 1 = (0 : κ) :=
  by simp only [uq_hcInt_lin_0_1 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM]; ring

private lemma uq_hsInt_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 1 = (0 : κ) :=
  by simp only [uq_hsInt_lin_1_1 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM]; ring

private lemma uq_hrInt_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 1 = (0 : κ) :=
  by simp only [uq_hrInt_lin_1_1 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM]; ring

private lemma uq_hr2Int_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 1 = (0 : κ) :=
  by simp only [uq_hr2Int_lin_1_1 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM]; ring

private lemma uq_hcInt_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 1 = (0 : κ) :=
  by simp only [uq_hcInt_lin_1_1 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM]; ring

private lemma uq_hsInt_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 1 = (0 : κ) :=
  by simp only [uq_hsInt_lin_2_1 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM]; ring

private lemma uq_hrInt_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 1 = (0 : κ) :=
  by simp only [uq_hrInt_lin_2_1 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM]; ring

private lemma uq_hr2Int_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 1 = (0 : κ) :=
  by simp only [uq_hr2Int_lin_2_1 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM]; ring

private lemma uq_hcInt_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 1 = (0 : κ) :=
  by simp only [uq_hcInt_lin_2_1 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM]; ring

private lemma uq_hwx_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 4 = (0 : κ) :=
  by have hN := J.newton_wx 4 (by omega); simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.cast_ofNat] at hN; linear_combination (((9 : κ) * (4 : κ)⁻¹)) * hN

private lemma uq_hwy_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 4 = (0 : κ) :=
  by have hN := J.newton_wy 4 (by omega); simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.cast_ofNat] at hN; linear_combination (((9 : κ) * (4 : κ)⁻¹)) * hN

private lemma uq_hfIntY_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 2 = (J.uy 1 4) + -((J.uy 0 4)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 2 = (J.uy 2 4) + -((J.uy 0 4)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 2 = (J.uy 2 4) + -((J.uy 1 4)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, sub_self, zero_mul]; ring

private lemma uq_huy_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 4 = (0 : κ) :=
  by have hN := J.newton_uy_0 4 (by omega); have hS := J.hsum_uy 4; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_2 J hM, uq_hfIntY_1_2 J hM, uq_hfIntY_2_2 J hM] at hN; linear_combination (((3 : κ) * (2 : κ)⁻¹)) * hN + (((9 : κ)⁻¹)) * hS

private lemma uq_huy_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 4 = (0 : κ) :=
  by have hN := J.newton_uy_1 4 (by omega); have hS := J.hsum_uy 4; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_2 J hM, uq_hfIntY_1_2 J hM, uq_hfIntY_2_2 J hM] at hN; linear_combination (((3 : κ) * (2 : κ)⁻¹)) * hN + (((9 : κ)⁻¹)) * hS

private lemma uq_huy_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 4 = (0 : κ) :=
  by have hN := J.newton_uy_2 4 (by omega); have hS := J.hsum_uy 4; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_2 J hM, uq_hfIntY_1_2 J hM, uq_hfIntY_2_2 J hM] at hN; linear_combination (((3 : κ) * (2 : κ)⁻¹)) * hN + (((9 : κ)⁻¹)) * hS

private lemma uq_hux_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 4 = J.pMode :=
  by rw [J.ux4_eq_0, hM.2.2]; ring

private lemma uq_hux_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 4 = J.ω * J.pMode :=
  by rw [J.ux4_eq_1, hM.2.2]; ring

private lemma uq_hux_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 4 = -(J.ω * J.pMode) + -(J.pMode) :=
  by rw [J.ux4_eq_2, hM.2.2]; ring

private lemma uq_hsInt_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 2 = (2 : κ) * J.ω * J.pMode + (-(2 : κ)) * J.pMode :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM]; ring

private lemma uq_hr2Int_open_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 2 = (2 : κ) * (J.rInt 0 2) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM]; ring

private lemma uq_hrInt_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 2 = -(J.ω * J.pMode) + J.pMode :=
  by have hrel := J.rInt_rel_eq 0 2 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_0_1 J hM, uq_hsInt_0_2 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hr2Int_open_0_2 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel

private lemma uq_hr2Int_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 2 = (-(2 : κ)) * J.ω * J.pMode + (2 : κ) * J.pMode :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM, uq_hrInt_0_2 J hM]; ring

private lemma uq_hcInt_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 2 = (-(3 : κ)) * J.ω * J.pMode + (3 : κ) * J.pMode :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hrInt_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hrInt_0_2 J hM]; ring

private lemma uq_hsInt_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 2 = (-(4 : κ)) * J.ω * J.pMode + (-(2 : κ)) * J.pMode :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM]; linear_combination ((-(2 : κ)) * J.pMode) * J.hω

private lemma uq_hr2Int_open_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 2 = (2 : κ) * J.ω * (J.rInt 1 2) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM]; ring

private lemma uq_hrInt_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 2 = (2 : κ) * J.ω * J.pMode + J.pMode :=
  by have hrel := J.rInt_rel_eq 1 2 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_1_1 J hM, uq_hsInt_1_2 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hr2Int_open_1_2 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + ((-(2 : κ)) * J.ω * J.pMode + -(J.ω * (J.rInt 1 2)) + -(J.pMode) + (J.rInt 1 2)) * J.hω

private lemma uq_hr2Int_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 2 = (-(2 : κ)) * J.ω * J.pMode + (-(4 : κ)) * J.pMode :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM, uq_hrInt_1_2 J hM]; linear_combination ((4 : κ) * J.pMode) * J.hω

private lemma uq_hcInt_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 2 = (-(3 : κ)) * J.ω * J.pMode + (3 : κ) * J.pMode :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hrInt_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hrInt_1_2 J hM]; linear_combination ((-(4 : κ)) * J.pMode) * J.hω

private lemma uq_hsInt_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 2 = (2 : κ) * J.ω * J.pMode + (4 : κ) * J.pMode :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM]; linear_combination ((-(4 : κ)) * J.pMode) * J.hω

private lemma uq_hr2Int_open_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 2 = (-(2 : κ)) * J.ω * (J.rInt 2 2) + (-(2 : κ)) * (J.rInt 2 2) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM]; linear_combination ((2 : κ) * (J.rInt 2 2)) * J.hω

private lemma uq_hrInt_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 2 = -(J.ω * J.pMode) + (-(2 : κ)) * J.pMode :=
  by have hrel := J.rInt_rel_eq 2 2 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_2_1 J hM, uq_hsInt_2_2 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hr2Int_open_2_2 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + (-(J.ω ^ 2 * (J.rInt 2 2)) + J.ω * J.pMode + -(J.ω * (J.rInt 2 2)) + (2 : κ) * J.pMode + (J.rInt 2 2)) * J.hω

private lemma uq_hr2Int_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 2 = (4 : κ) * J.ω * J.pMode + (2 : κ) * J.pMode :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM, uq_hrInt_2_2 J hM]; linear_combination ((-(2 : κ)) * J.ω * J.pMode + (-(2 : κ)) * J.pMode) * J.hω

private lemma uq_hcInt_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 2 = (-(3 : κ)) * J.ω * J.pMode + (3 : κ) * J.pMode :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hrInt_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hrInt_2_2 J hM]; linear_combination ((4 : κ) * J.ω * J.pMode + (-(3 : κ)) * J.pMode) * J.hω

private lemma uq_hwx_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 5 = (0 : κ) :=
  by have hN := J.newton_wx 5 (by omega); simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.cast_ofNat] at hN; linear_combination (((9 : κ) * (10 : κ)⁻¹)) * hN

private lemma uq_hwy_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 5 = (0 : κ) :=
  by have hN := J.newton_wy 5 (by omega); simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.cast_ofNat] at hN; linear_combination (((9 : κ) * (10 : κ)⁻¹)) * hN

private lemma uq_hfIntY_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 3 = (J.uy 1 5) + -((J.uy 0 5)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 3 = (J.uy 2 5) + -((J.uy 0 5)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 3 = (J.uy 2 5) + -((J.uy 1 5)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, sub_self, zero_mul]; ring

private lemma uq_huy_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 5 = (0 : κ) :=
  by have hN := J.newton_uy_0 5 (by omega); have hS := J.hsum_uy 5; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_3 J hM, uq_hfIntY_1_3 J hM, uq_hfIntY_2_3 J hM] at hN; linear_combination (((3 : κ) * (4 : κ)⁻¹)) * hN + (((18 : κ)⁻¹)) * hS

private lemma uq_huy_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 5 = (0 : κ) :=
  by have hN := J.newton_uy_1 5 (by omega); have hS := J.hsum_uy 5; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_3 J hM, uq_hfIntY_1_3 J hM, uq_hfIntY_2_3 J hM] at hN; linear_combination (((3 : κ) * (4 : κ)⁻¹)) * hN + (((18 : κ)⁻¹)) * hS

private lemma uq_huy_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 5 = (0 : κ) :=
  by have hN := J.newton_uy_2 5 (by omega); have hS := J.hsum_uy 5; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_3 J hM, uq_hfIntY_1_3 J hM, uq_hfIntY_2_3 J hM] at hN; linear_combination (((3 : κ) * (4 : κ)⁻¹)) * hN + (((18 : κ)⁻¹)) * hS

private lemma uq_hsInt_lin_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 3 = (-(2 : κ)) * (J.ux 0 5) + (2 : κ) * (J.ux 1 5) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM]; ring

private lemma uq_hr2Int_open_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 3 = (2 : κ) * (J.rInt 0 3) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM, uq_hrInt_0_2 J hM]; ring

private lemma uq_hrInt_lin_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 3 = (J.ux 0 5) + -((J.ux 1 5)) :=
  by have hrel := J.rInt_rel_eq 0 3 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_0_1 J hM, uq_hsInt_0_2 J hM, uq_hsInt_lin_0_3 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hr2Int_open_0_3 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel

private lemma uq_hr2Int_lin_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 3 = (2 : κ) * (J.ux 0 5) + (-(2 : κ)) * (J.ux 1 5) :=
  by simp only [uq_hr2Int_open_0_3 J hM, uq_hrInt_lin_0_3 J hM]; ring

private lemma uq_hcInt_lin_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 3 = (3 : κ) * (J.ux 0 5) + (-(3 : κ)) * (J.ux 1 5) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hrInt_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hrInt_0_2 J hM, uq_hr2Int_lin_0_3 J hM, uq_hrInt_lin_0_3 J hM]; ring

private lemma uq_hfIntX_lin_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 0 3 = (2 : κ) * (J.ux 0 5) + (-(2 : κ)) * (J.ux 1 5) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_lin_0_3 J hM]; ring

private lemma uq_hsInt_lin_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 3 = (-(2 : κ)) * J.ω * (J.ux 0 5) + (2 : κ) * J.ω * (J.ux 2 5) + (-(2 : κ)) * (J.ux 0 5) + (2 : κ) * (J.ux 2 5) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM]; ring

private lemma uq_hr2Int_open_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 3 = (2 : κ) * J.ω * (J.rInt 1 3) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM, uq_hrInt_1_2 J hM]; ring

private lemma uq_hrInt_lin_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 3 = J.ω * (J.ux 0 5) + -(J.ω * (J.ux 2 5)) + (J.ux 0 5) + -((J.ux 2 5)) :=
  by have hrel := J.rInt_rel_eq 1 3 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_1_1 J hM, uq_hsInt_1_2 J hM, uq_hsInt_lin_1_3 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hr2Int_open_1_3 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + (-(J.ω * (J.ux 0 5)) + J.ω * (J.ux 2 5) + -(J.ω * (J.rInt 1 3)) + -((J.ux 0 5)) + (J.ux 2 5) + (J.rInt 1 3)) * J.hω

private lemma uq_hr2Int_lin_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 3 = (-(2 : κ)) * (J.ux 0 5) + (2 : κ) * (J.ux 2 5) :=
  by simp only [uq_hr2Int_open_1_3 J hM, uq_hrInt_lin_1_3 J hM]; linear_combination ((2 : κ) * (J.ux 0 5) + (-(2 : κ)) * (J.ux 2 5)) * J.hω

private lemma uq_hcInt_lin_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 3 = (-(3 : κ)) * J.ω * (J.ux 0 5) + (3 : κ) * J.ω * (J.ux 2 5) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hrInt_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hrInt_1_2 J hM, uq_hr2Int_lin_1_3 J hM, uq_hrInt_lin_1_3 J hM]; linear_combination (-((J.ux 0 5)) + (J.ux 2 5)) * J.hω

private lemma uq_hfIntX_lin_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 1 3 = (2 : κ) * (J.ux 0 5) + (-(2 : κ)) * (J.ux 2 5) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_lin_1_3 J hM]; linear_combination ((-(3 : κ)) * (J.ux 0 5) + (3 : κ) * (J.ux 2 5)) * J.hω

private lemma uq_hsInt_lin_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 3 = (-(2 : κ)) * J.ω * (J.ux 1 5) + (2 : κ) * J.ω * (J.ux 2 5) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM]; ring

private lemma uq_hr2Int_open_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 3 = (-(2 : κ)) * J.ω * (J.rInt 2 3) + (-(2 : κ)) * (J.rInt 2 3) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM, uq_hrInt_2_2 J hM]; linear_combination ((2 : κ) * (J.rInt 2 3)) * J.hω

private lemma uq_hrInt_lin_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 3 = J.ω * (J.ux 1 5) + -(J.ω * (J.ux 2 5)) :=
  by have hrel := J.rInt_rel_eq 2 3 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_2_1 J hM, uq_hsInt_2_2 J hM, uq_hsInt_lin_2_3 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hr2Int_open_2_3 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + (-(J.ω ^ 2 * (J.rInt 2 3)) + -(J.ω * (J.ux 1 5)) + J.ω * (J.ux 2 5) + -(J.ω * (J.rInt 2 3)) + (J.rInt 2 3)) * J.hω

private lemma uq_hr2Int_lin_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 3 = (2 : κ) * (J.ux 1 5) + (-(2 : κ)) * (J.ux 2 5) :=
  by simp only [uq_hr2Int_open_2_3 J hM, uq_hrInt_lin_2_3 J hM]; linear_combination ((-(2 : κ)) * (J.ux 1 5) + (2 : κ) * (J.ux 2 5)) * J.hω

private lemma uq_hcInt_lin_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 3 = (-(3 : κ)) * J.ω * (J.ux 1 5) + (3 : κ) * J.ω * (J.ux 2 5) + (-(3 : κ)) * (J.ux 1 5) + (3 : κ) * (J.ux 2 5) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hrInt_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hrInt_2_2 J hM, uq_hr2Int_lin_2_3 J hM, uq_hrInt_lin_2_3 J hM]; linear_combination ((3 : κ) * (J.ux 1 5) + (-(3 : κ)) * (J.ux 2 5)) * J.hω

private lemma uq_hfIntX_lin_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 2 3 = (2 : κ) * (J.ux 1 5) + (-(2 : κ)) * (J.ux 2 5) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_lin_2_3 J hM]; linear_combination ((-(3 : κ)) * (J.ux 1 5) + (3 : κ) * (J.ux 2 5)) * J.hω

private lemma uq_hux_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 5 = (0 : κ) :=
  by have hN := J.newton_ux_0 5 (by omega); have hS := J.hsum_ux 5; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_3 J hM, uq_hfIntX_lin_1_3 J hM, uq_hfIntX_lin_2_3 J hM] at hN; linear_combination (((3 : κ) * (2 : κ)⁻¹)) * hN + ((-((2 : κ) * (9 : κ)⁻¹))) * hS

private lemma uq_hux_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 5 = (0 : κ) :=
  by have hN := J.newton_ux_1 5 (by omega); have hS := J.hsum_ux 5; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_3 J hM, uq_hfIntX_lin_1_3 J hM, uq_hfIntX_lin_2_3 J hM] at hN; linear_combination (((3 : κ) * (2 : κ)⁻¹)) * hN + ((-((2 : κ) * (9 : κ)⁻¹))) * hS

private lemma uq_hux_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 5 = (0 : κ) :=
  by have hN := J.newton_ux_2 5 (by omega); have hS := J.hsum_ux 5; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_3 J hM, uq_hfIntX_lin_1_3 J hM, uq_hfIntX_lin_2_3 J hM] at hN; linear_combination (((3 : κ) * (2 : κ)⁻¹)) * hN + ((-((2 : κ) * (9 : κ)⁻¹))) * hS

private lemma uq_hsInt_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 3 = (0 : κ) :=
  by simp only [uq_hsInt_lin_0_3 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM]; ring

private lemma uq_hrInt_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 3 = (0 : κ) :=
  by simp only [uq_hrInt_lin_0_3 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM]; ring

private lemma uq_hr2Int_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 3 = (0 : κ) :=
  by simp only [uq_hr2Int_lin_0_3 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM]; ring

private lemma uq_hcInt_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 3 = (0 : κ) :=
  by simp only [uq_hcInt_lin_0_3 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM]; ring

private lemma uq_hsInt_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 3 = (0 : κ) :=
  by simp only [uq_hsInt_lin_1_3 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM]; ring

private lemma uq_hrInt_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 3 = (0 : κ) :=
  by simp only [uq_hrInt_lin_1_3 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM]; ring

private lemma uq_hr2Int_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 3 = (0 : κ) :=
  by simp only [uq_hr2Int_lin_1_3 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM]; ring

private lemma uq_hcInt_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 3 = (0 : κ) :=
  by simp only [uq_hcInt_lin_1_3 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM]; ring

private lemma uq_hsInt_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 3 = (0 : κ) :=
  by simp only [uq_hsInt_lin_2_3 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM]; ring

private lemma uq_hrInt_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 3 = (0 : κ) :=
  by simp only [uq_hrInt_lin_2_3 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM]; ring

private lemma uq_hr2Int_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 3 = (0 : κ) :=
  by simp only [uq_hr2Int_lin_2_3 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM]; ring

private lemma uq_hcInt_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 3 = (0 : κ) :=
  by simp only [uq_hcInt_lin_2_3 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM]; ring

private lemma uq_hfExtX_0_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 0 0 = J.x * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_0_0 J hM, uq_hcExt_0_0 J hM]; ring

private lemma uq_hfExtY_0_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 0 0 = J.y * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_0_0 J hM, uq_hcExt_0_0 J hM]; ring

private lemma uq_hfExtX_1_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 1 0 = J.x * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_1_0 J hM, uq_hcExt_1_0 J hM]; ring

private lemma uq_hfExtY_1_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 1 0 = J.y * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_1_0 J hM, uq_hcExt_1_0 J hM]; ring

private lemma uq_hfExtX_2_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 2 0 = J.x * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_2_0 J hM, uq_hcExt_2_0 J hM]; ring

private lemma uq_hfExtY_2_0 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 2 0 = J.y * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_2_0 J hM, uq_hcExt_2_0 J hM]; ring

private lemma uq_hwx_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 6 = (-((4 : κ) * (27 : κ)⁻¹)) * J.x * (J.ε 0) :=
  by have hN := J.newton_wx 6 (by omega); simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.cast_ofNat, uq_hfExtX_0_0 J hM, uq_hfExtX_1_0 J hM, uq_hfExtX_2_0 J hM] at hN; linear_combination (((2 : κ)⁻¹)) * hN

private lemma uq_hwy_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 6 = (-((4 : κ) * (27 : κ)⁻¹)) * J.y * (J.ε 0) :=
  by have hN := J.newton_wy 6 (by omega); simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.cast_ofNat, uq_hfExtY_0_0 J hM, uq_hfExtY_1_0 J hM, uq_hfExtY_2_0 J hM] at hN; linear_combination (((2 : κ)⁻¹)) * hN

private lemma uq_hfIntY_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 4 = (J.uy 1 6) + -((J.uy 0 6)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 4 = (J.uy 2 6) + -((J.uy 0 6)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 4 = (J.uy 2 6) + -((J.uy 1 6)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, sub_self, zero_mul]; ring

private lemma uq_huy_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 6 = (0 : κ) :=
  by have hN := J.newton_uy_0 6 (by omega); have hS := J.hsum_uy 6; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_4 J hM, uq_hfIntY_1_4 J hM, uq_hfIntY_2_4 J hM, uq_hfExtY_0_0 J hM, uq_hfExtY_1_0 J hM, uq_hfExtY_2_0 J hM] at hN; linear_combination (((9 : κ) * (20 : κ)⁻¹)) * hN + (((30 : κ)⁻¹)) * hS

private lemma uq_huy_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 6 = (0 : κ) :=
  by have hN := J.newton_uy_1 6 (by omega); have hS := J.hsum_uy 6; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_4 J hM, uq_hfIntY_1_4 J hM, uq_hfIntY_2_4 J hM, uq_hfExtY_0_0 J hM, uq_hfExtY_1_0 J hM, uq_hfExtY_2_0 J hM] at hN; linear_combination (((9 : κ) * (20 : κ)⁻¹)) * hN + (((30 : κ)⁻¹)) * hS

private lemma uq_huy_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 6 = (0 : κ) :=
  by have hN := J.newton_uy_2 6 (by omega); have hS := J.hsum_uy 6; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_4 J hM, uq_hfIntY_1_4 J hM, uq_hfIntY_2_4 J hM, uq_hfExtY_0_0 J hM, uq_hfExtY_1_0 J hM, uq_hfExtY_2_0 J hM] at hN; linear_combination (((9 : κ) * (20 : κ)⁻¹)) * hN + (((30 : κ)⁻¹)) * hS

private lemma uq_hsInt_lin_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 4 = (-(3 : κ)) * J.ω * J.pMode ^ 2 + (-(2 : κ)) * (J.ux 0 6) + (2 : κ) * (J.ux 1 6) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM]; linear_combination (J.pMode ^ 2) * J.hω

private lemma uq_hr2Int_open_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 4 = (2 : κ) * (J.rInt 0 4) + (-(3 : κ)) * J.ω * J.pMode ^ 2 :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM, uq_hrInt_0_2 J hM, uq_hrInt_0_3 J hM]; linear_combination (J.pMode ^ 2) * J.hω

private lemma uq_hrInt_lin_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 4 = (-(3 : κ)) * J.ω * J.pMode ^ 2 + (J.ux 0 6) + -((J.ux 1 6)) :=
  by have hrel := J.rInt_rel_eq 0 4 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_0_1 J hM, uq_hsInt_0_2 J hM, uq_hsInt_0_3 J hM, uq_hsInt_lin_0_4 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hr2Int_open_0_4 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel + ((2 : κ) * J.pMode ^ 2) * J.hω

private lemma uq_hr2Int_lin_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 4 = (-(9 : κ)) * J.ω * J.pMode ^ 2 + (2 : κ) * (J.ux 0 6) + (-(2 : κ)) * (J.ux 1 6) :=
  by simp only [uq_hr2Int_open_0_4 J hM, uq_hrInt_lin_0_4 J hM]; ring

private lemma uq_hcInt_lin_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 4 = (-(18 : κ)) * J.ω * J.pMode ^ 2 + (3 : κ) * (J.ux 0 6) + (-(3 : κ)) * (J.ux 1 6) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hrInt_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hrInt_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hrInt_0_3 J hM, uq_hr2Int_lin_0_4 J hM, uq_hrInt_lin_0_4 J hM]; linear_combination ((2 : κ) * J.pMode ^ 2) * J.hω

private lemma uq_hfIntX_lin_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 0 4 = (-(9 : κ)) * J.ω * J.pMode ^ 2 + (2 : κ) * (J.ux 0 6) + (-(2 : κ)) * (J.ux 1 6) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_lin_0_4 J hM]; linear_combination ((-(3 : κ)) * J.pMode ^ 2) * J.hω

private lemma uq_hsInt_lin_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 4 = (3 : κ) * J.ω * J.pMode ^ 2 + (-(2 : κ)) * J.ω * (J.ux 0 6) + (2 : κ) * J.ω * (J.ux 2 6) + (3 : κ) * J.pMode ^ 2 + (-(2 : κ)) * (J.ux 0 6) + (2 : κ) * (J.ux 2 6) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM]; linear_combination (J.pMode ^ 2) * J.hω

private lemma uq_hr2Int_open_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 4 = (2 : κ) * J.ω * (J.rInt 1 4) + (-(3 : κ)) * J.pMode ^ 2 :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM, uq_hrInt_1_2 J hM, uq_hrInt_1_3 J hM]; linear_combination ((4 : κ) * J.pMode ^ 2) * J.hω

private lemma uq_hrInt_lin_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 4 = (3 : κ) * J.ω * J.pMode ^ 2 + J.ω * (J.ux 0 6) + -(J.ω * (J.ux 2 6)) + (3 : κ) * J.pMode ^ 2 + (J.ux 0 6) + -((J.ux 2 6)) :=
  by have hrel := J.rInt_rel_eq 1 4 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_1_1 J hM, uq_hsInt_1_2 J hM, uq_hsInt_1_3 J hM, uq_hsInt_lin_1_4 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hr2Int_open_1_4 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + ((-((5 : κ) * (2 : κ)⁻¹)) * J.ω * J.pMode ^ 2 + -(J.ω * (J.ux 0 6)) + J.ω * (J.ux 2 6) + -(J.ω * (J.rInt 1 4)) + (-(3 : κ)) * J.pMode ^ 2 + -((J.ux 0 6)) + (J.ux 2 6) + (J.rInt 1 4)) * J.hω

private lemma uq_hr2Int_lin_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 4 = (-(9 : κ)) * J.pMode ^ 2 + (-(2 : κ)) * (J.ux 0 6) + (2 : κ) * (J.ux 2 6) :=
  by simp only [uq_hr2Int_open_1_4 J hM, uq_hrInt_lin_1_4 J hM]; linear_combination ((6 : κ) * J.pMode ^ 2 + (2 : κ) * (J.ux 0 6) + (-(2 : κ)) * (J.ux 2 6)) * J.hω

private lemma uq_hcInt_lin_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 4 = (-(18 : κ)) * J.ω * J.pMode ^ 2 + (-(3 : κ)) * J.ω * (J.ux 0 6) + (3 : κ) * J.ω * (J.ux 2 6) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hrInt_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hrInt_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hrInt_1_3 J hM, uq_hr2Int_lin_1_4 J hM, uq_hrInt_lin_1_4 J hM]; linear_combination ((-(7 : κ)) * J.pMode ^ 2 + -((J.ux 0 6)) + (J.ux 2 6)) * J.hω

private lemma uq_hfIntX_lin_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 1 4 = (9 : κ) * J.pMode ^ 2 + (2 : κ) * (J.ux 0 6) + (-(2 : κ)) * (J.ux 2 6) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_lin_1_4 J hM]; linear_combination ((-(15 : κ)) * J.pMode ^ 2 + (-(3 : κ)) * (J.ux 0 6) + (3 : κ) * (J.ux 2 6)) * J.hω

private lemma uq_hsInt_lin_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 4 = (-(2 : κ)) * J.ω * (J.ux 1 6) + (2 : κ) * J.ω * (J.ux 2 6) + (-(3 : κ)) * J.pMode ^ 2 :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM]; linear_combination ((4 : κ) * J.pMode ^ 2) * J.hω

private lemma uq_hr2Int_open_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 4 = (-(2 : κ)) * J.ω * (J.rInt 2 4) + (-(2 : κ)) * (J.rInt 2 4) + (3 : κ) * J.ω * J.pMode ^ 2 + (3 : κ) * J.pMode ^ 2 :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM, uq_hrInt_2_2 J hM, uq_hrInt_2_3 J hM]; linear_combination (J.pMode ^ 2 + (2 : κ) * (J.rInt 2 4)) * J.hω

private lemma uq_hrInt_lin_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 4 = J.ω * (J.ux 1 6) + -(J.ω * (J.ux 2 6)) + (-(3 : κ)) * J.pMode ^ 2 :=
  by have hrel := J.rInt_rel_eq 2 4 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_2_1 J hM, uq_hsInt_2_2 J hM, uq_hsInt_2_3 J hM, uq_hsInt_lin_2_4 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hr2Int_open_2_4 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + (((3 : κ) * (2 : κ)⁻¹) * J.ω ^ 2 * J.pMode ^ 2 + -(J.ω ^ 2 * (J.rInt 2 4)) + ((11 : κ) * (2 : κ)⁻¹) * J.ω * J.pMode ^ 2 + -(J.ω * (J.ux 1 6)) + J.ω * (J.ux 2 6) + -(J.ω * (J.rInt 2 4)) + (7 : κ) * J.pMode ^ 2 + (J.rInt 2 4)) * J.hω

private lemma uq_hr2Int_lin_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 4 = (9 : κ) * J.ω * J.pMode ^ 2 + (9 : κ) * J.pMode ^ 2 + (2 : κ) * (J.ux 1 6) + (-(2 : κ)) * (J.ux 2 6) :=
  by simp only [uq_hr2Int_open_2_4 J hM, uq_hrInt_lin_2_4 J hM]; linear_combination ((-(2 : κ)) * (J.ux 1 6) + (2 : κ) * (J.ux 2 6)) * J.hω

private lemma uq_hcInt_lin_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 4 = (-(18 : κ)) * J.ω * J.pMode ^ 2 + (-(3 : κ)) * J.ω * (J.ux 1 6) + (3 : κ) * J.ω * (J.ux 2 6) + (-(3 : κ)) * (J.ux 1 6) + (3 : κ) * (J.ux 2 6) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hrInt_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hrInt_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hrInt_2_3 J hM, uq_hr2Int_lin_2_4 J hM, uq_hrInt_lin_2_4 J hM]; linear_combination ((9 : κ) * J.ω * J.pMode ^ 2 + (-(4 : κ)) * J.pMode ^ 2 + (3 : κ) * (J.ux 1 6) + (-(3 : κ)) * (J.ux 2 6)) * J.hω

private lemma uq_hfIntX_lin_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 2 4 = (9 : κ) * J.ω * J.pMode ^ 2 + (9 : κ) * J.pMode ^ 2 + (2 : κ) * (J.ux 1 6) + (-(2 : κ)) * (J.ux 2 6) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_lin_2_4 J hM]; linear_combination ((-(12 : κ)) * J.pMode ^ 2 + (-(3 : κ)) * (J.ux 1 6) + (3 : κ) * (J.ux 2 6)) * J.hω

private lemma uq_hux_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 6 = (-((3 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 + ((3 : κ) * (7 : κ)⁻¹) * J.pMode ^ 2 :=
  by have hN := J.newton_ux_0 6 (by omega); have hS := J.hsum_ux 6; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_4 J hM, uq_hfIntX_lin_1_4 J hM, uq_hfIntX_lin_2_4 J hM, uq_hfExtX_0_0 J hM, uq_hfExtX_1_0 J hM, uq_hfExtX_2_0 J hM] at hN; linear_combination (((9 : κ) * (14 : κ)⁻¹)) * hN + ((-((2 : κ) * (21 : κ)⁻¹))) * hS

private lemma uq_hux_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 6 = ((6 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 2 + ((3 : κ) * (7 : κ)⁻¹) * J.pMode ^ 2 :=
  by have hN := J.newton_ux_1 6 (by omega); have hS := J.hsum_ux 6; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_4 J hM, uq_hfIntX_lin_1_4 J hM, uq_hfIntX_lin_2_4 J hM, uq_hfExtX_0_0 J hM, uq_hfExtX_1_0 J hM, uq_hfExtX_2_0 J hM] at hN; linear_combination (((9 : κ) * (14 : κ)⁻¹)) * hN + ((-((2 : κ) * (21 : κ)⁻¹))) * hS

private lemma uq_hux_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 6 = (-((3 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 + (-((6 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 2 :=
  by have hN := J.newton_ux_2 6 (by omega); have hS := J.hsum_ux 6; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_4 J hM, uq_hfIntX_lin_1_4 J hM, uq_hfIntX_lin_2_4 J hM, uq_hfExtX_0_0 J hM, uq_hfExtX_1_0 J hM, uq_hfExtX_2_0 J hM] at hN; linear_combination (((9 : κ) * (14 : κ)⁻¹)) * hN + ((-((2 : κ) * (21 : κ)⁻¹))) * hS

private lemma uq_hsInt_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 4 = (-((3 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 :=
  by simp only [uq_hsInt_lin_0_4 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM]; ring

private lemma uq_hrInt_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 4 = (-((30 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 :=
  by simp only [uq_hrInt_lin_0_4 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM]; ring

private lemma uq_hr2Int_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 4 = (-((81 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 :=
  by simp only [uq_hr2Int_lin_0_4 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM]; ring

private lemma uq_hcInt_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 4 = (-((153 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 :=
  by simp only [uq_hcInt_lin_0_4 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM]; ring

private lemma uq_hsInt_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 4 = ((3 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 2 + ((3 : κ) * (7 : κ)⁻¹) * J.pMode ^ 2 :=
  by simp only [uq_hsInt_lin_1_4 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM]; ring

private lemma uq_hrInt_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 4 = ((30 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 2 + ((30 : κ) * (7 : κ)⁻¹) * J.pMode ^ 2 :=
  by simp only [uq_hrInt_lin_1_4 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM]; ring

private lemma uq_hr2Int_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 4 = (-((81 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 2 :=
  by simp only [uq_hr2Int_lin_1_4 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM]; ring

private lemma uq_hcInt_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 4 = (-((153 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 :=
  by simp only [uq_hcInt_lin_1_4 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM]; ring

private lemma uq_hsInt_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 4 = (-((3 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 2 :=
  by simp only [uq_hsInt_lin_2_4 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM]; linear_combination ((-((18 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 2) * J.hω

private lemma uq_hrInt_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 4 = (-((30 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 2 :=
  by simp only [uq_hrInt_lin_2_4 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM]; linear_combination (((9 : κ) * (7 : κ)⁻¹) * J.pMode ^ 2) * J.hω

private lemma uq_hr2Int_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 4 = ((81 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 2 + ((81 : κ) * (7 : κ)⁻¹) * J.pMode ^ 2 :=
  by simp only [uq_hr2Int_lin_2_4 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM]; ring

private lemma uq_hcInt_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 4 = (-((153 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 :=
  by simp only [uq_hcInt_lin_2_4 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM]; linear_combination ((-((27 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 2) * J.hω

private lemma uq_hsExt_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 0 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_0_0 J hM, uq_huy_0_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_0_1 J hM, uq_huy_0_1 J hM]; ring

private lemma uq_hr2Ext_open_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 1 = (2 : κ) * (J.ε 0) * (J.rExt 0 1) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM]; ring

private lemma uq_hrExt_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 0 1 = (0 : κ) :=
  by have hrel := J.rExt_rel_eq 0 1 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_0_0 J hM, uq_hsExt_0_1 J hM, uq_hr2Ext_0_0 J hM, uq_hr2Ext_open_0_1 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (-((J.rExt 0 1))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM]; ring

private lemma uq_hcExt_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 0 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_0_0 J hM, uq_hrExt_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hrExt_0_1 J hM]; ring

private lemma uq_hfExtX_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 0 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwx_1 J hM, uq_hux_0_1 J hM, uq_hcExt_0_1 J hM]; ring

private lemma uq_hfExtY_0_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 0 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwy_1 J hM, uq_huy_0_1 J hM, uq_hcExt_0_1 J hM]; ring

private lemma uq_hsExt_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 1 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_1_0 J hM, uq_huy_1_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_1_1 J hM, uq_huy_1_1 J hM]; ring

private lemma uq_hr2Ext_open_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 1 = (2 : κ) * (J.ε 0) * (J.rExt 1 1) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM]; ring

private lemma uq_hrExt_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 1 1 = (0 : κ) :=
  by have hrel := J.rExt_rel_eq 1 1 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_1_0 J hM, uq_hsExt_1_1 J hM, uq_hr2Ext_1_0 J hM, uq_hr2Ext_open_1_1 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (-((J.rExt 1 1))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM]; ring

private lemma uq_hcExt_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 1 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_1_0 J hM, uq_hrExt_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hrExt_1_1 J hM]; ring

private lemma uq_hfExtX_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 1 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwx_1 J hM, uq_hux_1_1 J hM, uq_hcExt_1_1 J hM]; ring

private lemma uq_hfExtY_1_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 1 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwy_1 J hM, uq_huy_1_1 J hM, uq_hcExt_1_1 J hM]; ring

private lemma uq_hsExt_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 2 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_2_0 J hM, uq_huy_2_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_2_1 J hM, uq_huy_2_1 J hM]; ring

private lemma uq_hr2Ext_open_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 1 = (2 : κ) * (J.ε 0) * (J.rExt 2 1) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM]; ring

private lemma uq_hrExt_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 2 1 = (0 : κ) :=
  by have hrel := J.rExt_rel_eq 2 1 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_2_0 J hM, uq_hsExt_2_1 J hM, uq_hr2Ext_2_0 J hM, uq_hr2Ext_open_2_1 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (-((J.rExt 2 1))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM]; ring

private lemma uq_hcExt_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 2 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_2_0 J hM, uq_hrExt_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hrExt_2_1 J hM]; ring

private lemma uq_hfExtX_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 2 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwx_1 J hM, uq_hux_2_1 J hM, uq_hcExt_2_1 J hM]; ring

private lemma uq_hfExtY_2_1 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 2 1 = (0 : κ) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwy_1 J hM, uq_huy_2_1 J hM, uq_hcExt_2_1 J hM]; ring

private lemma uq_hwx_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 7 = (0 : κ) :=
  by have hN := J.newton_wx 7 (by omega); simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.cast_ofNat, uq_hfExtX_0_1 J hM, uq_hfExtX_1_1 J hM, uq_hfExtX_2_1 J hM] at hN; linear_combination (((9 : κ) * (28 : κ)⁻¹)) * hN

private lemma uq_hwy_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 7 = (0 : κ) :=
  by have hN := J.newton_wy 7 (by omega); simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.cast_ofNat, uq_hfExtY_0_1 J hM, uq_hfExtY_1_1 J hM, uq_hfExtY_2_1 J hM] at hN; linear_combination (((9 : κ) * (28 : κ)⁻¹)) * hN

private lemma uq_hfIntY_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 5 = (J.uy 1 7) + -((J.uy 0 7)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 5 = (J.uy 2 7) + -((J.uy 0 7)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 5 = (J.uy 2 7) + -((J.uy 1 7)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, sub_self, zero_mul]; ring

private lemma uq_huy_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 7 = (0 : κ) :=
  by have hN := J.newton_uy_0 7 (by omega); have hS := J.hsum_uy 7; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_5 J hM, uq_hfIntY_1_5 J hM, uq_hfIntY_2_5 J hM, uq_hfExtY_0_1 J hM, uq_hfExtY_1_1 J hM, uq_hfExtY_2_1 J hM] at hN; linear_combination (((3 : κ) * (10 : κ)⁻¹)) * hN + (((45 : κ)⁻¹)) * hS

private lemma uq_huy_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 7 = (0 : κ) :=
  by have hN := J.newton_uy_1 7 (by omega); have hS := J.hsum_uy 7; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_5 J hM, uq_hfIntY_1_5 J hM, uq_hfIntY_2_5 J hM, uq_hfExtY_0_1 J hM, uq_hfExtY_1_1 J hM, uq_hfExtY_2_1 J hM] at hN; linear_combination (((3 : κ) * (10 : κ)⁻¹)) * hN + (((45 : κ)⁻¹)) * hS

private lemma uq_huy_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 7 = (0 : κ) :=
  by have hN := J.newton_uy_2 7 (by omega); have hS := J.hsum_uy 7; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_5 J hM, uq_hfIntY_1_5 J hM, uq_hfIntY_2_5 J hM, uq_hfExtY_0_1 J hM, uq_hfExtY_1_1 J hM, uq_hfExtY_2_1 J hM] at hN; linear_combination (((3 : κ) * (10 : κ)⁻¹)) * hN + (((45 : κ)⁻¹)) * hS

private lemma uq_hsInt_lin_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 5 = (-(2 : κ)) * (J.ux 0 7) + (2 : κ) * (J.ux 1 7) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM]; ring

private lemma uq_hr2Int_open_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 5 = (2 : κ) * (J.rInt 0 5) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM, uq_hrInt_0_2 J hM, uq_hrInt_0_3 J hM, uq_hrInt_0_4 J hM]; ring

private lemma uq_hrInt_lin_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 5 = (J.ux 0 7) + -((J.ux 1 7)) :=
  by have hrel := J.rInt_rel_eq 0 5 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_0_1 J hM, uq_hsInt_0_2 J hM, uq_hsInt_0_3 J hM, uq_hsInt_0_4 J hM, uq_hsInt_lin_0_5 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hr2Int_open_0_5 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel

private lemma uq_hr2Int_lin_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 5 = (2 : κ) * (J.ux 0 7) + (-(2 : κ)) * (J.ux 1 7) :=
  by simp only [uq_hr2Int_open_0_5 J hM, uq_hrInt_lin_0_5 J hM]; ring

private lemma uq_hcInt_lin_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 5 = (3 : κ) * (J.ux 0 7) + (-(3 : κ)) * (J.ux 1 7) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hrInt_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hrInt_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hrInt_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hrInt_0_4 J hM, uq_hr2Int_lin_0_5 J hM, uq_hrInt_lin_0_5 J hM]; ring

private lemma uq_hfIntX_lin_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 0 5 = (2 : κ) * (J.ux 0 7) + (-(2 : κ)) * (J.ux 1 7) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_lin_0_5 J hM]; ring

private lemma uq_hsInt_lin_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 5 = (-(2 : κ)) * J.ω * (J.ux 0 7) + (2 : κ) * J.ω * (J.ux 2 7) + (-(2 : κ)) * (J.ux 0 7) + (2 : κ) * (J.ux 2 7) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM]; ring

private lemma uq_hr2Int_open_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 5 = (2 : κ) * J.ω * (J.rInt 1 5) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM, uq_hrInt_1_2 J hM, uq_hrInt_1_3 J hM, uq_hrInt_1_4 J hM]; ring

private lemma uq_hrInt_lin_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 5 = J.ω * (J.ux 0 7) + -(J.ω * (J.ux 2 7)) + (J.ux 0 7) + -((J.ux 2 7)) :=
  by have hrel := J.rInt_rel_eq 1 5 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_1_1 J hM, uq_hsInt_1_2 J hM, uq_hsInt_1_3 J hM, uq_hsInt_1_4 J hM, uq_hsInt_lin_1_5 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hr2Int_open_1_5 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + (-(J.ω * (J.ux 0 7)) + J.ω * (J.ux 2 7) + -(J.ω * (J.rInt 1 5)) + -((J.ux 0 7)) + (J.ux 2 7) + (J.rInt 1 5)) * J.hω

private lemma uq_hr2Int_lin_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 5 = (-(2 : κ)) * (J.ux 0 7) + (2 : κ) * (J.ux 2 7) :=
  by simp only [uq_hr2Int_open_1_5 J hM, uq_hrInt_lin_1_5 J hM]; linear_combination ((2 : κ) * (J.ux 0 7) + (-(2 : κ)) * (J.ux 2 7)) * J.hω

private lemma uq_hcInt_lin_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 5 = (-(3 : κ)) * J.ω * (J.ux 0 7) + (3 : κ) * J.ω * (J.ux 2 7) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hrInt_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hrInt_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hrInt_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hrInt_1_4 J hM, uq_hr2Int_lin_1_5 J hM, uq_hrInt_lin_1_5 J hM]; linear_combination (-((J.ux 0 7)) + (J.ux 2 7)) * J.hω

private lemma uq_hfIntX_lin_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 1 5 = (2 : κ) * (J.ux 0 7) + (-(2 : κ)) * (J.ux 2 7) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_lin_1_5 J hM]; linear_combination ((-(3 : κ)) * (J.ux 0 7) + (3 : κ) * (J.ux 2 7)) * J.hω

private lemma uq_hsInt_lin_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 5 = (-(2 : κ)) * J.ω * (J.ux 1 7) + (2 : κ) * J.ω * (J.ux 2 7) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM]; ring

private lemma uq_hr2Int_open_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 5 = (-(2 : κ)) * J.ω * (J.rInt 2 5) + (-(2 : κ)) * (J.rInt 2 5) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM, uq_hrInt_2_2 J hM, uq_hrInt_2_3 J hM, uq_hrInt_2_4 J hM]; linear_combination ((2 : κ) * (J.rInt 2 5)) * J.hω

private lemma uq_hrInt_lin_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 5 = J.ω * (J.ux 1 7) + -(J.ω * (J.ux 2 7)) :=
  by have hrel := J.rInt_rel_eq 2 5 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_2_1 J hM, uq_hsInt_2_2 J hM, uq_hsInt_2_3 J hM, uq_hsInt_2_4 J hM, uq_hsInt_lin_2_5 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hr2Int_open_2_5 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + (-(J.ω ^ 2 * (J.rInt 2 5)) + -(J.ω * (J.ux 1 7)) + J.ω * (J.ux 2 7) + -(J.ω * (J.rInt 2 5)) + (J.rInt 2 5)) * J.hω

private lemma uq_hr2Int_lin_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 5 = (2 : κ) * (J.ux 1 7) + (-(2 : κ)) * (J.ux 2 7) :=
  by simp only [uq_hr2Int_open_2_5 J hM, uq_hrInt_lin_2_5 J hM]; linear_combination ((-(2 : κ)) * (J.ux 1 7) + (2 : κ) * (J.ux 2 7)) * J.hω

private lemma uq_hcInt_lin_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 5 = (-(3 : κ)) * J.ω * (J.ux 1 7) + (3 : κ) * J.ω * (J.ux 2 7) + (-(3 : κ)) * (J.ux 1 7) + (3 : κ) * (J.ux 2 7) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hrInt_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hrInt_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hrInt_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hrInt_2_4 J hM, uq_hr2Int_lin_2_5 J hM, uq_hrInt_lin_2_5 J hM]; linear_combination ((3 : κ) * (J.ux 1 7) + (-(3 : κ)) * (J.ux 2 7)) * J.hω

private lemma uq_hfIntX_lin_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 2 5 = (2 : κ) * (J.ux 1 7) + (-(2 : κ)) * (J.ux 2 7) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_lin_2_5 J hM]; linear_combination ((-(3 : κ)) * (J.ux 1 7) + (3 : κ) * (J.ux 2 7)) * J.hω

private lemma uq_hux_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 7 = (0 : κ) :=
  by have hN := J.newton_ux_0 7 (by omega); have hS := J.hsum_ux 7; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_5 J hM, uq_hfIntX_lin_1_5 J hM, uq_hfIntX_lin_2_5 J hM, uq_hfExtX_0_1 J hM, uq_hfExtX_1_1 J hM, uq_hfExtX_2_1 J hM] at hN; linear_combination (((3 : κ) * (8 : κ)⁻¹)) * hN + ((-((18 : κ)⁻¹))) * hS

private lemma uq_hux_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 7 = (0 : κ) :=
  by have hN := J.newton_ux_1 7 (by omega); have hS := J.hsum_ux 7; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_5 J hM, uq_hfIntX_lin_1_5 J hM, uq_hfIntX_lin_2_5 J hM, uq_hfExtX_0_1 J hM, uq_hfExtX_1_1 J hM, uq_hfExtX_2_1 J hM] at hN; linear_combination (((3 : κ) * (8 : κ)⁻¹)) * hN + ((-((18 : κ)⁻¹))) * hS

private lemma uq_hux_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 7 = (0 : κ) :=
  by have hN := J.newton_ux_2 7 (by omega); have hS := J.hsum_ux 7; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_5 J hM, uq_hfIntX_lin_1_5 J hM, uq_hfIntX_lin_2_5 J hM, uq_hfExtX_0_1 J hM, uq_hfExtX_1_1 J hM, uq_hfExtX_2_1 J hM] at hN; linear_combination (((3 : κ) * (8 : κ)⁻¹)) * hN + ((-((18 : κ)⁻¹))) * hS

private lemma uq_hsInt_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 5 = (0 : κ) :=
  by simp only [uq_hsInt_lin_0_5 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM]; ring

private lemma uq_hrInt_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 5 = (0 : κ) :=
  by simp only [uq_hrInt_lin_0_5 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM]; ring

private lemma uq_hr2Int_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 5 = (0 : κ) :=
  by simp only [uq_hr2Int_lin_0_5 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM]; ring

private lemma uq_hcInt_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 5 = (0 : κ) :=
  by simp only [uq_hcInt_lin_0_5 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM]; ring

private lemma uq_hsInt_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 5 = (0 : κ) :=
  by simp only [uq_hsInt_lin_1_5 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM]; ring

private lemma uq_hrInt_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 5 = (0 : κ) :=
  by simp only [uq_hrInt_lin_1_5 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM]; ring

private lemma uq_hr2Int_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 5 = (0 : κ) :=
  by simp only [uq_hr2Int_lin_1_5 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM]; ring

private lemma uq_hcInt_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 5 = (0 : κ) :=
  by simp only [uq_hcInt_lin_1_5 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM]; ring

private lemma uq_hsInt_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 5 = (0 : κ) :=
  by simp only [uq_hsInt_lin_2_5 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM]; ring

private lemma uq_hrInt_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 5 = (0 : κ) :=
  by simp only [uq_hrInt_lin_2_5 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM]; ring

private lemma uq_hr2Int_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 5 = (0 : κ) :=
  by simp only [uq_hr2Int_lin_2_5 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM]; ring

private lemma uq_hcInt_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 5 = (0 : κ) :=
  by simp only [uq_hcInt_lin_2_5 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM]; ring

private lemma uq_hsExt_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 0 2 = ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.x + ((4 : κ) * (3 : κ)⁻¹) * J.x :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_0_0 J hM, uq_huy_0_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_0_1 J hM, uq_huy_0_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_0_2 J hM, uq_huy_0_2 J hM]; ring

private lemma uq_hr2Ext_open_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 2 = (2 : κ) * (J.ε 0) * (J.rExt 0 2) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM]; ring

private lemma uq_hrExt_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 0 2 = (-((3 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((2 : κ) * (3 : κ)⁻¹)) * J.x * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 0 2 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_0_0 J hM, uq_hsExt_0_1 J hM, uq_hsExt_0_2 J hM, uq_hr2Ext_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hr2Ext_open_0_2 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (-((J.rExt 0 2))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 2 = (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x + (-((4 : κ) * (3 : κ)⁻¹)) * J.x :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM]; linear_combination ((-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x + (-((4 : κ) * (3 : κ)⁻¹)) * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 0 2 = -(J.ω * J.x * (J.ε 0)) + (-(2 : κ)) * J.x * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_0_0 J hM, uq_hrExt_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hrExt_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hrExt_0_2 J hM]; ring

private lemma uq_hfExtX_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 0 2 = -(J.ω * J.x ^ 2 * (J.ε 0)) + ((3 : κ)⁻¹) * J.ω * (J.ε 0) + (-(2 : κ)) * J.x ^ 2 * (J.ε 0) + ((2 : κ) * (3 : κ)⁻¹) * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwx_1 J hM, uq_hux_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwx_2 J hM, uq_hux_0_2 J hM, uq_hcExt_0_2 J hM]; ring

private lemma uq_hfExtY_0_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 0 2 = -(J.ω * J.y * J.x * (J.ε 0)) + (-(2 : κ)) * J.y * J.x * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwy_1 J hM, uq_huy_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwy_2 J hM, uq_huy_0_2 J hM, uq_hcExt_0_2 J hM]; ring

private lemma uq_hsExt_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 1 2 = ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.x + (-((2 : κ) * (3 : κ)⁻¹)) * J.x :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_1_0 J hM, uq_huy_1_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_1_1 J hM, uq_huy_1_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_1_2 J hM, uq_huy_1_2 J hM]; ring

private lemma uq_hr2Ext_open_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 2 = (2 : κ) * (J.ε 0) * (J.rExt 1 2) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM]; ring

private lemma uq_hrExt_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 1 2 = (-((3 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + ((3 : κ)⁻¹) * J.x * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 1 2 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_1_0 J hM, uq_hsExt_1_1 J hM, uq_hsExt_1_2 J hM, uq_hr2Ext_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hr2Ext_open_1_2 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (-((J.rExt 1 2))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 2 = (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x + ((2 : κ) * (3 : κ)⁻¹) * J.x :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM]; linear_combination ((-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x + ((2 : κ) * (3 : κ)⁻¹) * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 1 2 = -(J.ω * J.x * (J.ε 0)) + J.x * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_1_0 J hM, uq_hrExt_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hrExt_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hrExt_1_2 J hM]; ring

private lemma uq_hfExtX_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 1 2 = -(J.ω * J.x ^ 2 * (J.ε 0)) + ((3 : κ)⁻¹) * J.ω * (J.ε 0) + J.x ^ 2 * (J.ε 0) + (-((3 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwx_1 J hM, uq_hux_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwx_2 J hM, uq_hux_1_2 J hM, uq_hcExt_1_2 J hM]; ring

private lemma uq_hfExtY_1_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 1 2 = -(J.ω * J.y * J.x * (J.ε 0)) + J.y * J.x * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwy_1 J hM, uq_huy_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwy_2 J hM, uq_huy_1_2 J hM, uq_hcExt_1_2 J hM]; ring

private lemma uq_hsExt_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 2 2 = (-((4 : κ) * (3 : κ)⁻¹)) * J.ω * J.x + (-((2 : κ) * (3 : κ)⁻¹)) * J.x :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_2_0 J hM, uq_huy_2_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_2_1 J hM, uq_huy_2_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_2_2 J hM, uq_huy_2_2 J hM]; ring

private lemma uq_hr2Ext_open_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 2 = (2 : κ) * (J.ε 0) * (J.rExt 2 2) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM]; ring

private lemma uq_hrExt_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 2 2 = ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((3 : κ)⁻¹) * J.x * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 2 2 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_2_0 J hM, uq_hsExt_2_1 J hM, uq_hsExt_2_2 J hM, uq_hr2Ext_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hr2Ext_open_2_2 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (-((J.rExt 2 2))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 2 = ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.x + ((2 : κ) * (3 : κ)⁻¹) * J.x :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM]; linear_combination (((4 : κ) * (3 : κ)⁻¹) * J.ω * J.x + ((2 : κ) * (3 : κ)⁻¹) * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 2 2 = (2 : κ) * J.ω * J.x * (J.ε 0) + J.x * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_2_0 J hM, uq_hrExt_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hrExt_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hrExt_2_2 J hM]; ring

private lemma uq_hfExtX_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 2 2 = (2 : κ) * J.ω * J.x ^ 2 * (J.ε 0) + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * (J.ε 0) + J.x ^ 2 * (J.ε 0) + (-((3 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwx_1 J hM, uq_hux_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwx_2 J hM, uq_hux_2_2 J hM, uq_hcExt_2_2 J hM]; ring

private lemma uq_hfExtY_2_2 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 2 2 = (2 : κ) * J.ω * J.y * J.x * (J.ε 0) + J.y * J.x * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwy_1 J hM, uq_huy_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwy_2 J hM, uq_huy_2_2 J hM, uq_hcExt_2_2 J hM]; ring

private lemma uq_hwx_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 8 = (0 : κ) :=
  by have hN := J.newton_wx 8 (by omega); simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.cast_ofNat, uq_hfExtX_0_2 J hM, uq_hfExtX_1_2 J hM, uq_hfExtX_2_2 J hM] at hN; linear_combination (((9 : κ) * (40 : κ)⁻¹)) * hN

private lemma uq_hwy_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 8 = (0 : κ) :=
  by have hN := J.newton_wy 8 (by omega); simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.cast_ofNat, uq_hfExtY_0_2 J hM, uq_hfExtY_1_2 J hM, uq_hfExtY_2_2 J hM] at hN; linear_combination (((9 : κ) * (40 : κ)⁻¹)) * hN

private lemma uq_hfIntY_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 6 = (J.uy 1 8) + -((J.uy 0 8)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 6 = (J.uy 2 8) + -((J.uy 0 8)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 6 = (J.uy 2 8) + -((J.uy 1 8)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, sub_self, zero_mul]; ring

private lemma uq_huy_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 8 = (-((63 : κ)⁻¹)) * J.ω * J.y * J.x * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.y * J.x * (J.ε 0) :=
  by have hN := J.newton_uy_0 8 (by omega); have hS := J.hsum_uy 8; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_6 J hM, uq_hfIntY_1_6 J hM, uq_hfIntY_2_6 J hM, uq_hfExtY_0_2 J hM, uq_hfExtY_1_2 J hM, uq_hfExtY_2_2 J hM] at hN; linear_combination (((3 : κ) * (14 : κ)⁻¹)) * hN + (((63 : κ)⁻¹)) * hS

private lemma uq_huy_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 8 = (-((63 : κ)⁻¹)) * J.ω * J.y * J.x * (J.ε 0) + ((63 : κ)⁻¹) * J.y * J.x * (J.ε 0) :=
  by have hN := J.newton_uy_1 8 (by omega); have hS := J.hsum_uy 8; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_6 J hM, uq_hfIntY_1_6 J hM, uq_hfIntY_2_6 J hM, uq_hfExtY_0_2 J hM, uq_hfExtY_1_2 J hM, uq_hfExtY_2_2 J hM] at hN; linear_combination (((3 : κ) * (14 : κ)⁻¹)) * hN + (((63 : κ)⁻¹)) * hS

private lemma uq_huy_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 8 = ((2 : κ) * (63 : κ)⁻¹) * J.ω * J.y * J.x * (J.ε 0) + ((63 : κ)⁻¹) * J.y * J.x * (J.ε 0) :=
  by have hN := J.newton_uy_2 8 (by omega); have hS := J.hsum_uy 8; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_6 J hM, uq_hfIntY_1_6 J hM, uq_hfIntY_2_6 J hM, uq_hfExtY_0_2 J hM, uq_hfExtY_1_2 J hM, uq_hfExtY_2_2 J hM] at hN; linear_combination (((3 : κ) * (14 : κ)⁻¹)) * hN + (((63 : κ)⁻¹)) * hS

private lemma uq_hsInt_lin_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 6 = (-((36 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-((18 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + (-(2 : κ)) * (J.ux 0 8) + (2 : κ) * (J.ux 1 8) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM]; linear_combination (((18 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3) * J.hω

private lemma uq_hr2Int_open_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 6 = (2 : κ) * (J.rInt 0 6) + (-((120 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-((60 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM, uq_hrInt_0_2 J hM, uq_hrInt_0_3 J hM, uq_hrInt_0_4 J hM, uq_hrInt_0_5 J hM]; linear_combination (((60 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3) * J.hω

private lemma uq_hrInt_lin_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 6 = (-((78 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-((39 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + (J.ux 0 8) + -((J.ux 1 8)) :=
  by have hrel := J.rInt_rel_eq 0 6 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_0_1 J hM, uq_hsInt_0_2 J hM, uq_hsInt_0_3 J hM, uq_hsInt_0_4 J hM, uq_hsInt_0_5 J hM, uq_hsInt_lin_0_6 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hr2Int_open_0_6 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel + (((78 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3) * J.hω

private lemma uq_hr2Int_lin_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 6 = (-((276 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-((138 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + (2 : κ) * (J.ux 0 8) + (-(2 : κ)) * (J.ux 1 8) :=
  by simp only [uq_hr2Int_open_0_6 J hM, uq_hrInt_lin_0_6 J hM]; ring

private lemma uq_hcInt_lin_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 6 = (-((636 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-((318 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + (3 : κ) * (J.ux 0 8) + (-(3 : κ)) * (J.ux 1 8) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hrInt_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hrInt_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hrInt_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hrInt_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hrInt_0_5 J hM, uq_hr2Int_lin_0_6 J hM, uq_hrInt_lin_0_6 J hM]; linear_combination (((141 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3) * J.hω

private lemma uq_hfIntX_lin_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 0 6 = (-((276 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-((138 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + (2 : κ) * (J.ux 0 8) + (-(2 : κ)) * (J.ux 1 8) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_lin_0_6 J hM]; linear_combination ((-((180 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3) * J.hω

private lemma uq_hsInt_lin_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 6 = ((18 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 3 + (-(2 : κ)) * J.ω * (J.ux 0 8) + (2 : κ) * J.ω * (J.ux 2 8) + ((36 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3 + (-(2 : κ)) * (J.ux 0 8) + (2 : κ) * (J.ux 2 8) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM]; ring

private lemma uq_hr2Int_open_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 6 = (2 : κ) * J.ω * (J.rInt 1 6) + ((60 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 3 + (-((60 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM, uq_hrInt_1_2 J hM, uq_hrInt_1_3 J hM, uq_hrInt_1_4 J hM, uq_hrInt_1_5 J hM]; linear_combination (((120 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3) * J.hω

private lemma uq_hrInt_lin_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 6 = ((39 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 3 + J.ω * (J.ux 0 8) + -(J.ω * (J.ux 2 8)) + ((78 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3 + (J.ux 0 8) + -((J.ux 2 8)) :=
  by have hrel := J.rInt_rel_eq 1 6 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_1_1 J hM, uq_hsInt_1_2 J hM, uq_hsInt_1_3 J hM, uq_hsInt_1_4 J hM, uq_hsInt_1_5 J hM, uq_hsInt_lin_1_6 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hr2Int_open_1_6 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + ((-((18 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + -(J.ω * (J.ux 0 8)) + J.ω * (J.ux 2 8) + -(J.ω * (J.rInt 1 6)) + (-((78 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + -((J.ux 0 8)) + (J.ux 2 8) + (J.rInt 1 6)) * J.hω

private lemma uq_hr2Int_lin_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 6 = ((138 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 3 + (-((138 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + (-(2 : κ)) * (J.ux 0 8) + (2 : κ) * (J.ux 2 8) :=
  by simp only [uq_hr2Int_open_1_6 J hM, uq_hrInt_lin_1_6 J hM]; linear_combination (((78 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3 + (2 : κ) * (J.ux 0 8) + (-(2 : κ)) * (J.ux 2 8)) * J.hω

private lemma uq_hcInt_lin_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 6 = (-((636 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-(3 : κ)) * J.ω * (J.ux 0 8) + (3 : κ) * J.ω * (J.ux 2 8) + (-((318 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hrInt_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hrInt_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hrInt_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hrInt_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hrInt_1_5 J hM, uq_hr2Int_lin_1_6 J hM, uq_hrInt_lin_1_6 J hM]; linear_combination (((39 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3 + -((J.ux 0 8)) + (J.ux 2 8)) * J.hω

private lemma uq_hfIntX_lin_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 1 6 = (-((138 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + ((138 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3 + (2 : κ) * (J.ux 0 8) + (-(2 : κ)) * (J.ux 2 8) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_lin_1_6 J hM]; linear_combination ((-(69 : κ)) * J.pMode ^ 3 + (-(3 : κ)) * (J.ux 0 8) + (3 : κ) * (J.ux 2 8)) * J.hω

private lemma uq_hsInt_lin_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 6 = ((18 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 3 + (-(2 : κ)) * J.ω * (J.ux 1 8) + (2 : κ) * J.ω * (J.ux 2 8) + (-((18 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM]; linear_combination (((36 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3) * J.hω

private lemma uq_hr2Int_open_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 6 = (-(2 : κ)) * J.ω * (J.rInt 2 6) + (-(2 : κ)) * (J.rInt 2 6) + ((60 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 3 + ((120 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3 :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM, uq_hrInt_2_2 J hM, uq_hrInt_2_3 J hM, uq_hrInt_2_4 J hM, uq_hrInt_2_5 J hM]; linear_combination ((2 : κ) * (J.rInt 2 6)) * J.hω

private lemma uq_hrInt_lin_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 6 = ((39 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 3 + J.ω * (J.ux 1 8) + -(J.ω * (J.ux 2 8)) + (-((39 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 :=
  by have hrel := J.rInt_rel_eq 2 6 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_2_1 J hM, uq_hsInt_2_2 J hM, uq_hsInt_2_3 J hM, uq_hsInt_2_4 J hM, uq_hsInt_2_5 J hM, uq_hsInt_lin_2_6 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hr2Int_open_2_6 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + (((30 : κ) * (7 : κ)⁻¹) * J.ω ^ 2 * J.pMode ^ 3 + -(J.ω ^ 2 * (J.rInt 2 6)) + ((150 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 3 + -(J.ω * (J.ux 1 8)) + J.ω * (J.ux 2 8) + -(J.ω * (J.rInt 2 6)) + ((198 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3 + (J.rInt 2 6)) * J.hω

private lemma uq_hr2Int_lin_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 6 = ((138 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 3 + ((276 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3 + (2 : κ) * (J.ux 1 8) + (-(2 : κ)) * (J.ux 2 8) :=
  by simp only [uq_hr2Int_open_2_6 J hM, uq_hrInt_lin_2_6 J hM]; linear_combination ((-((78 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + (-(2 : κ)) * (J.ux 1 8) + (2 : κ) * (J.ux 2 8)) * J.hω

private lemma uq_hcInt_lin_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 6 = (-((636 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-(3 : κ)) * J.ω * (J.ux 1 8) + (3 : κ) * J.ω * (J.ux 2 8) + (-((318 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + (-(3 : κ)) * (J.ux 1 8) + (3 : κ) * (J.ux 2 8) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hrInt_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hrInt_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hrInt_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hrInt_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hrInt_2_5 J hM, uq_hr2Int_lin_2_6 J hM, uq_hrInt_lin_2_6 J hM]; linear_combination (((138 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 3 + ((96 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3 + (3 : κ) * (J.ux 1 8) + (-(3 : κ)) * (J.ux 2 8)) * J.hω

private lemma uq_hfIntX_lin_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 2 6 = ((138 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 3 + ((276 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3 + (2 : κ) * (J.ux 1 8) + (-(2 : κ)) * (J.ux 2 8) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_lin_2_6 J hM]; linear_combination ((-((303 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + (-(3 : κ)) * (J.ux 1 8) + (3 : κ) * (J.ux 2 8)) * J.hω

private lemma uq_hux_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 8 = (-((54 : κ)⁻¹)) * J.ω * J.x ^ 2 * (J.ε 0) + (-((23 : κ) * (21 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + ((162 : κ)⁻¹) * J.ω * (J.ε 0) + (-((27 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + ((81 : κ)⁻¹) * (J.ε 0) :=
  by have hN := J.newton_ux_0 8 (by omega); have hS := J.hsum_ux 8; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_6 J hM, uq_hfIntX_lin_1_6 J hM, uq_hfIntX_lin_2_6 J hM, uq_hfExtX_0_2 J hM, uq_hfExtX_1_2 J hM, uq_hfExtX_2_2 J hM] at hN; linear_combination (((4 : κ)⁻¹)) * hN + ((-((27 : κ)⁻¹))) * hS

private lemma uq_hux_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 8 = (-((54 : κ)⁻¹)) * J.ω * J.x ^ 2 * (J.ε 0) + ((23 : κ) * (21 : κ)⁻¹) * J.ω * J.pMode ^ 3 + ((162 : κ)⁻¹) * J.ω * (J.ε 0) + ((54 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + ((23 : κ) * (21 : κ)⁻¹) * J.pMode ^ 3 + (-((162 : κ)⁻¹)) * (J.ε 0) :=
  by have hN := J.newton_ux_1 8 (by omega); have hS := J.hsum_ux 8; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_6 J hM, uq_hfIntX_lin_1_6 J hM, uq_hfIntX_lin_2_6 J hM, uq_hfExtX_0_2 J hM, uq_hfExtX_1_2 J hM, uq_hfExtX_2_2 J hM] at hN; linear_combination (((4 : κ)⁻¹)) * hN + ((-((27 : κ)⁻¹))) * hS

private lemma uq_hux_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 8 = ((27 : κ)⁻¹) * J.ω * J.x ^ 2 * (J.ε 0) + (-((81 : κ)⁻¹)) * J.ω * (J.ε 0) + ((54 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + (-((23 : κ) * (21 : κ)⁻¹)) * J.pMode ^ 3 + (-((162 : κ)⁻¹)) * (J.ε 0) :=
  by have hN := J.newton_ux_2 8 (by omega); have hS := J.hsum_ux 8; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_6 J hM, uq_hfIntX_lin_1_6 J hM, uq_hfIntX_lin_2_6 J hM, uq_hfExtX_0_2 J hM, uq_hfExtX_1_2 J hM, uq_hfExtX_2_2 J hM] at hN; linear_combination (((4 : κ)⁻¹)) * hN + ((-((27 : κ)⁻¹))) * hS

private lemma uq_hsInt_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 6 = (-((16 : κ) * (21 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + ((9 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + (-((8 : κ) * (21 : κ)⁻¹)) * J.pMode ^ 3 + (-((27 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [uq_hsInt_lin_0_6 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM]; ring

private lemma uq_hrInt_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 6 = (-((40 : κ) * (3 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-((18 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (-((20 : κ) * (3 : κ)⁻¹)) * J.pMode ^ 3 + ((54 : κ)⁻¹) * (J.ε 0) :=
  by simp only [uq_hrInt_lin_0_6 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM]; ring

private lemma uq_hr2Int_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 6 = (-((920 : κ) * (21 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-((9 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (-((460 : κ) * (21 : κ)⁻¹)) * J.pMode ^ 3 + ((27 : κ)⁻¹) * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_0_6 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM]; ring

private lemma uq_hcInt_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 6 = (-((682 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-((6 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (-((341 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + ((18 : κ)⁻¹) * (J.ε 0) :=
  by simp only [uq_hcInt_lin_0_6 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM]; ring

private lemma uq_hsInt_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 6 = ((9 : κ)⁻¹) * J.ω * J.x ^ 2 * (J.ε 0) + ((8 : κ) * (21 : κ)⁻¹) * J.ω * J.pMode ^ 3 + (-((27 : κ)⁻¹)) * J.ω * (J.ε 0) + ((16 : κ) * (21 : κ)⁻¹) * J.pMode ^ 3 :=
  by simp only [uq_hsInt_lin_1_6 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM]; linear_combination (((9 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + ((46 : κ) * (21 : κ)⁻¹) * J.pMode ^ 3 + (-((27 : κ)⁻¹)) * (J.ε 0)) * J.hω

private lemma uq_hrInt_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 6 = (-((18 : κ)⁻¹)) * J.ω * J.x ^ 2 * (J.ε 0) + ((20 : κ) * (3 : κ)⁻¹) * J.ω * J.pMode ^ 3 + ((54 : κ)⁻¹) * J.ω * (J.ε 0) + ((40 : κ) * (3 : κ)⁻¹) * J.pMode ^ 3 :=
  by simp only [uq_hrInt_lin_1_6 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM]; linear_combination ((-((18 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (-((23 : κ) * (21 : κ)⁻¹)) * J.pMode ^ 3 + ((54 : κ)⁻¹) * (J.ε 0)) * J.hω

private lemma uq_hr2Int_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 6 = ((9 : κ)⁻¹) * J.ω * J.x ^ 2 * (J.ε 0) + ((460 : κ) * (21 : κ)⁻¹) * J.ω * J.pMode ^ 3 + (-((27 : κ)⁻¹)) * J.ω * (J.ε 0) + ((9 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + (-((460 : κ) * (21 : κ)⁻¹)) * J.pMode ^ 3 + (-((27 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_1_6 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM]; ring

private lemma uq_hcInt_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 6 = (-((682 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-((6 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (-((341 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + ((18 : κ)⁻¹) * (J.ε 0) :=
  by simp only [uq_hcInt_lin_1_6 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM]; linear_combination (((6 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + ((23 : κ) * (7 : κ)⁻¹) * J.pMode ^ 3 + (-((18 : κ)⁻¹)) * (J.ε 0)) * J.hω

private lemma uq_hsInt_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 6 = (-((9 : κ)⁻¹)) * J.ω * J.x ^ 2 * (J.ε 0) + ((8 : κ) * (21 : κ)⁻¹) * J.ω * J.pMode ^ 3 + ((27 : κ)⁻¹) * J.ω * (J.ε 0) + (-((9 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (-((8 : κ) * (21 : κ)⁻¹)) * J.pMode ^ 3 + ((27 : κ)⁻¹) * (J.ε 0) :=
  by simp only [uq_hsInt_lin_2_6 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM]; linear_combination (((9 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + (-((46 : κ) * (21 : κ)⁻¹)) * J.pMode ^ 3 + (-((27 : κ)⁻¹)) * (J.ε 0)) * J.hω

private lemma uq_hrInt_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 6 = ((18 : κ)⁻¹) * J.ω * J.x ^ 2 * (J.ε 0) + ((20 : κ) * (3 : κ)⁻¹) * J.ω * J.pMode ^ 3 + (-((54 : κ)⁻¹)) * J.ω * (J.ε 0) + ((18 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + (-((20 : κ) * (3 : κ)⁻¹)) * J.pMode ^ 3 + (-((54 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [uq_hrInt_lin_2_6 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM]; linear_combination ((-((18 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + ((23 : κ) * (21 : κ)⁻¹) * J.pMode ^ 3 + ((54 : κ)⁻¹) * (J.ε 0)) * J.hω

private lemma uq_hr2Int_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 6 = (-((9 : κ)⁻¹)) * J.ω * J.x ^ 2 * (J.ε 0) + ((460 : κ) * (21 : κ)⁻¹) * J.ω * J.pMode ^ 3 + ((27 : κ)⁻¹) * J.ω * (J.ε 0) + ((920 : κ) * (21 : κ)⁻¹) * J.pMode ^ 3 :=
  by simp only [uq_hr2Int_lin_2_6 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM]; ring

private lemma uq_hcInt_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 6 = (-((682 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 3 + (-((6 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (-((341 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + ((18 : κ)⁻¹) * (J.ε 0) :=
  by simp only [uq_hcInt_lin_2_6 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM]; linear_combination (((6 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + (-((23 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 3 + (-((18 : κ)⁻¹)) * (J.ε 0)) * J.hω

private lemma uq_hsExt_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 0 3 = (0 : κ) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_0_0 J hM, uq_huy_0_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_0_1 J hM, uq_huy_0_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_0_2 J hM, uq_huy_0_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_0_3 J hM, uq_huy_0_3 J hM]; ring

private lemma uq_hr2Ext_open_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 3 = (2 : κ) * (J.ε 0) * (J.rExt 0 3) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM]; ring

private lemma uq_hrExt_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 0 3 = (0 : κ) :=
  by have hrel := J.rExt_rel_eq 0 3 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_0_0 J hM, uq_hsExt_0_1 J hM, uq_hsExt_0_2 J hM, uq_hsExt_0_3 J hM, uq_hr2Ext_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hr2Ext_open_0_3 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (-((J.rExt 0 3))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 3 = (0 : κ) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM]; ring

private lemma uq_hcExt_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 0 3 = (0 : κ) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_0_0 J hM, uq_hrExt_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hrExt_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hrExt_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hrExt_0_3 J hM]; ring

private lemma uq_hfExtX_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 0 3 = -(J.y * J.o * (J.ε 0)) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwx_1 J hM, uq_hux_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwx_2 J hM, uq_hux_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwx_3 J hM, uq_hux_0_3 J hM, uq_hcExt_0_3 J hM]; ring

private lemma uq_hfExtY_0_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 0 3 = J.x * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwy_1 J hM, uq_huy_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwy_2 J hM, uq_huy_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwy_3 J hM, uq_huy_0_3 J hM, uq_hcExt_0_3 J hM]; ring

private lemma uq_hsExt_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 1 3 = (0 : κ) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_1_0 J hM, uq_huy_1_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_1_1 J hM, uq_huy_1_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_1_2 J hM, uq_huy_1_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_1_3 J hM, uq_huy_1_3 J hM]; ring

private lemma uq_hr2Ext_open_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 3 = (2 : κ) * (J.ε 0) * (J.rExt 1 3) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM]; ring

private lemma uq_hrExt_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 1 3 = (0 : κ) :=
  by have hrel := J.rExt_rel_eq 1 3 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_1_0 J hM, uq_hsExt_1_1 J hM, uq_hsExt_1_2 J hM, uq_hsExt_1_3 J hM, uq_hr2Ext_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hr2Ext_open_1_3 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (-((J.rExt 1 3))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 3 = (0 : κ) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM]; ring

private lemma uq_hcExt_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 1 3 = (0 : κ) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_1_0 J hM, uq_hrExt_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hrExt_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hrExt_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hrExt_1_3 J hM]; ring

private lemma uq_hfExtX_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 1 3 = -(J.y * J.o * (J.ε 0)) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwx_1 J hM, uq_hux_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwx_2 J hM, uq_hux_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwx_3 J hM, uq_hux_1_3 J hM, uq_hcExt_1_3 J hM]; ring

private lemma uq_hfExtY_1_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 1 3 = J.x * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwy_1 J hM, uq_huy_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwy_2 J hM, uq_huy_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwy_3 J hM, uq_huy_1_3 J hM, uq_hcExt_1_3 J hM]; ring

private lemma uq_hsExt_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 2 3 = (0 : κ) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_2_0 J hM, uq_huy_2_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_2_1 J hM, uq_huy_2_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_2_2 J hM, uq_huy_2_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_2_3 J hM, uq_huy_2_3 J hM]; ring

private lemma uq_hr2Ext_open_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 3 = (2 : κ) * (J.ε 0) * (J.rExt 2 3) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM]; ring

private lemma uq_hrExt_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 2 3 = (0 : κ) :=
  by have hrel := J.rExt_rel_eq 2 3 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_2_0 J hM, uq_hsExt_2_1 J hM, uq_hsExt_2_2 J hM, uq_hsExt_2_3 J hM, uq_hr2Ext_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hr2Ext_open_2_3 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (-((J.rExt 2 3))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 3 = (0 : κ) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM]; ring

private lemma uq_hcExt_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 2 3 = (0 : κ) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_2_0 J hM, uq_hrExt_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hrExt_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hrExt_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hrExt_2_3 J hM]; ring

private lemma uq_hfExtX_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 2 3 = -(J.y * J.o * (J.ε 0)) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwx_1 J hM, uq_hux_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwx_2 J hM, uq_hux_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwx_3 J hM, uq_hux_2_3 J hM, uq_hcExt_2_3 J hM]; ring

private lemma uq_hfExtY_2_3 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 2 3 = J.x * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwy_1 J hM, uq_huy_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwy_2 J hM, uq_huy_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwy_3 J hM, uq_huy_2_3 J hM, uq_hcExt_2_3 J hM]; ring

private lemma uq_hwx_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 9 = ((4 : κ) * (81 : κ)⁻¹) * J.y * J.o * (J.ε 0) :=
  by have hN := J.newton_wx 9 (by omega); simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.cast_ofNat, uq_hfExtX_0_3 J hM, uq_hfExtX_1_3 J hM, uq_hfExtX_2_3 J hM] at hN; linear_combination (((6 : κ)⁻¹)) * hN

private lemma uq_hwy_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 9 = (-((4 : κ) * (81 : κ)⁻¹)) * J.x * J.o * (J.ε 0) :=
  by have hN := J.newton_wy 9 (by omega); simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.cast_ofNat, uq_hfExtY_0_3 J hM, uq_hfExtY_1_3 J hM, uq_hfExtY_2_3 J hM] at hN; linear_combination (((6 : κ)⁻¹)) * hN

private lemma uq_hfIntY_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 7 = (J.uy 1 9) + -((J.uy 0 9)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 7 = (J.uy 2 9) + -((J.uy 0 9)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 7 = (J.uy 2 9) + -((J.uy 1 9)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, sub_self, zero_mul]; ring

private lemma uq_huy_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 9 = (0 : κ) :=
  by have hN := J.newton_uy_0 9 (by omega); have hS := J.hsum_uy 9; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_7 J hM, uq_hfIntY_1_7 J hM, uq_hfIntY_2_7 J hM, uq_hfExtY_0_3 J hM, uq_hfExtY_1_3 J hM, uq_hfExtY_2_3 J hM] at hN; linear_combination (((9 : κ) * (56 : κ)⁻¹)) * hN + (((84 : κ)⁻¹)) * hS

private lemma uq_huy_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 9 = (0 : κ) :=
  by have hN := J.newton_uy_1 9 (by omega); have hS := J.hsum_uy 9; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_7 J hM, uq_hfIntY_1_7 J hM, uq_hfIntY_2_7 J hM, uq_hfExtY_0_3 J hM, uq_hfExtY_1_3 J hM, uq_hfExtY_2_3 J hM] at hN; linear_combination (((9 : κ) * (56 : κ)⁻¹)) * hN + (((84 : κ)⁻¹)) * hS

private lemma uq_huy_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 9 = (0 : κ) :=
  by have hN := J.newton_uy_2 9 (by omega); have hS := J.hsum_uy 9; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_7 J hM, uq_hfIntY_1_7 J hM, uq_hfIntY_2_7 J hM, uq_hfExtY_0_3 J hM, uq_hfExtY_1_3 J hM, uq_hfExtY_2_3 J hM] at hN; linear_combination (((9 : κ) * (56 : κ)⁻¹)) * hN + (((84 : κ)⁻¹)) * hS

private lemma uq_hsInt_lin_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 7 = (-(2 : κ)) * (J.ux 0 9) + (2 : κ) * (J.ux 1 9) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM]; ring

private lemma uq_hr2Int_open_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 7 = (2 : κ) * (J.rInt 0 7) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM, uq_hrInt_0_2 J hM, uq_hrInt_0_3 J hM, uq_hrInt_0_4 J hM, uq_hrInt_0_5 J hM, uq_hrInt_0_6 J hM]; ring

private lemma uq_hrInt_lin_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 7 = (J.ux 0 9) + -((J.ux 1 9)) :=
  by have hrel := J.rInt_rel_eq 0 7 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_0_1 J hM, uq_hsInt_0_2 J hM, uq_hsInt_0_3 J hM, uq_hsInt_0_4 J hM, uq_hsInt_0_5 J hM, uq_hsInt_0_6 J hM, uq_hsInt_lin_0_7 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hr2Int_open_0_7 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel

private lemma uq_hr2Int_lin_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 7 = (2 : κ) * (J.ux 0 9) + (-(2 : κ)) * (J.ux 1 9) :=
  by simp only [uq_hr2Int_open_0_7 J hM, uq_hrInt_lin_0_7 J hM]; ring

private lemma uq_hcInt_lin_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 7 = (3 : κ) * (J.ux 0 9) + (-(3 : κ)) * (J.ux 1 9) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hrInt_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hrInt_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hrInt_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hrInt_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hrInt_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hrInt_0_6 J hM, uq_hr2Int_lin_0_7 J hM, uq_hrInt_lin_0_7 J hM]; ring

private lemma uq_hfIntX_lin_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 0 7 = (2 : κ) * (J.ux 0 9) + (-(2 : κ)) * (J.ux 1 9) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_lin_0_7 J hM]; ring

private lemma uq_hsInt_lin_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 7 = (-(2 : κ)) * J.ω * (J.ux 0 9) + (2 : κ) * J.ω * (J.ux 2 9) + (-(2 : κ)) * (J.ux 0 9) + (2 : κ) * (J.ux 2 9) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM]; ring

private lemma uq_hr2Int_open_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 7 = (2 : κ) * J.ω * (J.rInt 1 7) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM, uq_hrInt_1_2 J hM, uq_hrInt_1_3 J hM, uq_hrInt_1_4 J hM, uq_hrInt_1_5 J hM, uq_hrInt_1_6 J hM]; ring

private lemma uq_hrInt_lin_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 7 = J.ω * (J.ux 0 9) + -(J.ω * (J.ux 2 9)) + (J.ux 0 9) + -((J.ux 2 9)) :=
  by have hrel := J.rInt_rel_eq 1 7 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_1_1 J hM, uq_hsInt_1_2 J hM, uq_hsInt_1_3 J hM, uq_hsInt_1_4 J hM, uq_hsInt_1_5 J hM, uq_hsInt_1_6 J hM, uq_hsInt_lin_1_7 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hr2Int_open_1_7 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + (-(J.ω * (J.ux 0 9)) + J.ω * (J.ux 2 9) + -(J.ω * (J.rInt 1 7)) + -((J.ux 0 9)) + (J.ux 2 9) + (J.rInt 1 7)) * J.hω

private lemma uq_hr2Int_lin_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 7 = (-(2 : κ)) * (J.ux 0 9) + (2 : κ) * (J.ux 2 9) :=
  by simp only [uq_hr2Int_open_1_7 J hM, uq_hrInt_lin_1_7 J hM]; linear_combination ((2 : κ) * (J.ux 0 9) + (-(2 : κ)) * (J.ux 2 9)) * J.hω

private lemma uq_hcInt_lin_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 7 = (-(3 : κ)) * J.ω * (J.ux 0 9) + (3 : κ) * J.ω * (J.ux 2 9) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hrInt_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hrInt_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hrInt_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hrInt_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hrInt_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hrInt_1_6 J hM, uq_hr2Int_lin_1_7 J hM, uq_hrInt_lin_1_7 J hM]; linear_combination (-((J.ux 0 9)) + (J.ux 2 9)) * J.hω

private lemma uq_hfIntX_lin_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 1 7 = (2 : κ) * (J.ux 0 9) + (-(2 : κ)) * (J.ux 2 9) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_lin_1_7 J hM]; linear_combination ((-(3 : κ)) * (J.ux 0 9) + (3 : κ) * (J.ux 2 9)) * J.hω

private lemma uq_hsInt_lin_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 7 = (-(2 : κ)) * J.ω * (J.ux 1 9) + (2 : κ) * J.ω * (J.ux 2 9) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM]; ring

private lemma uq_hr2Int_open_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 7 = (-(2 : κ)) * J.ω * (J.rInt 2 7) + (-(2 : κ)) * (J.rInt 2 7) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM, uq_hrInt_2_2 J hM, uq_hrInt_2_3 J hM, uq_hrInt_2_4 J hM, uq_hrInt_2_5 J hM, uq_hrInt_2_6 J hM]; linear_combination ((2 : κ) * (J.rInt 2 7)) * J.hω

private lemma uq_hrInt_lin_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 7 = J.ω * (J.ux 1 9) + -(J.ω * (J.ux 2 9)) :=
  by have hrel := J.rInt_rel_eq 2 7 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_2_1 J hM, uq_hsInt_2_2 J hM, uq_hsInt_2_3 J hM, uq_hsInt_2_4 J hM, uq_hsInt_2_5 J hM, uq_hsInt_2_6 J hM, uq_hsInt_lin_2_7 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hr2Int_open_2_7 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + (-(J.ω ^ 2 * (J.rInt 2 7)) + -(J.ω * (J.ux 1 9)) + J.ω * (J.ux 2 9) + -(J.ω * (J.rInt 2 7)) + (J.rInt 2 7)) * J.hω

private lemma uq_hr2Int_lin_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 7 = (2 : κ) * (J.ux 1 9) + (-(2 : κ)) * (J.ux 2 9) :=
  by simp only [uq_hr2Int_open_2_7 J hM, uq_hrInt_lin_2_7 J hM]; linear_combination ((-(2 : κ)) * (J.ux 1 9) + (2 : κ) * (J.ux 2 9)) * J.hω

private lemma uq_hcInt_lin_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 7 = (-(3 : κ)) * J.ω * (J.ux 1 9) + (3 : κ) * J.ω * (J.ux 2 9) + (-(3 : κ)) * (J.ux 1 9) + (3 : κ) * (J.ux 2 9) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hrInt_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hrInt_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hrInt_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hrInt_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hrInt_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hrInt_2_6 J hM, uq_hr2Int_lin_2_7 J hM, uq_hrInt_lin_2_7 J hM]; linear_combination ((3 : κ) * (J.ux 1 9) + (-(3 : κ)) * (J.ux 2 9)) * J.hω

private lemma uq_hfIntX_lin_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 2 7 = (2 : κ) * (J.ux 1 9) + (-(2 : κ)) * (J.ux 2 9) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_lin_2_7 J hM]; linear_combination ((-(3 : κ)) * (J.ux 1 9) + (3 : κ) * (J.ux 2 9)) * J.hω

private lemma uq_hux_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 9 = (0 : κ) :=
  by have hN := J.newton_ux_0 9 (by omega); have hS := J.hsum_ux 9; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_7 J hM, uq_hfIntX_lin_1_7 J hM, uq_hfIntX_lin_2_7 J hM, uq_hfExtX_0_3 J hM, uq_hfExtX_1_3 J hM, uq_hfExtX_2_3 J hM] at hN; linear_combination (((9 : κ) * (50 : κ)⁻¹)) * hN + ((-((2 : κ) * (75 : κ)⁻¹))) * hS

private lemma uq_hux_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 9 = (0 : κ) :=
  by have hN := J.newton_ux_1 9 (by omega); have hS := J.hsum_ux 9; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_7 J hM, uq_hfIntX_lin_1_7 J hM, uq_hfIntX_lin_2_7 J hM, uq_hfExtX_0_3 J hM, uq_hfExtX_1_3 J hM, uq_hfExtX_2_3 J hM] at hN; linear_combination (((9 : κ) * (50 : κ)⁻¹)) * hN + ((-((2 : κ) * (75 : κ)⁻¹))) * hS

private lemma uq_hux_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 9 = (0 : κ) :=
  by have hN := J.newton_ux_2 9 (by omega); have hS := J.hsum_ux 9; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_7 J hM, uq_hfIntX_lin_1_7 J hM, uq_hfIntX_lin_2_7 J hM, uq_hfExtX_0_3 J hM, uq_hfExtX_1_3 J hM, uq_hfExtX_2_3 J hM] at hN; linear_combination (((9 : κ) * (50 : κ)⁻¹)) * hN + ((-((2 : κ) * (75 : κ)⁻¹))) * hS

private lemma uq_hsInt_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 7 = (0 : κ) :=
  by simp only [uq_hsInt_lin_0_7 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM]; ring

private lemma uq_hrInt_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 7 = (0 : κ) :=
  by simp only [uq_hrInt_lin_0_7 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM]; ring

private lemma uq_hr2Int_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 7 = (0 : κ) :=
  by simp only [uq_hr2Int_lin_0_7 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM]; ring

private lemma uq_hcInt_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 7 = (0 : κ) :=
  by simp only [uq_hcInt_lin_0_7 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM]; ring

private lemma uq_hsInt_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 7 = (0 : κ) :=
  by simp only [uq_hsInt_lin_1_7 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM]; ring

private lemma uq_hrInt_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 7 = (0 : κ) :=
  by simp only [uq_hrInt_lin_1_7 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM]; ring

private lemma uq_hr2Int_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 7 = (0 : κ) :=
  by simp only [uq_hr2Int_lin_1_7 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM]; ring

private lemma uq_hcInt_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 7 = (0 : κ) :=
  by simp only [uq_hcInt_lin_1_7 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM]; ring

private lemma uq_hsInt_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 7 = (0 : κ) :=
  by simp only [uq_hsInt_lin_2_7 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM]; ring

private lemma uq_hrInt_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 7 = (0 : κ) :=
  by simp only [uq_hrInt_lin_2_7 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM]; ring

private lemma uq_hr2Int_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 7 = (0 : κ) :=
  by simp only [uq_hr2Int_lin_2_7 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM]; ring

private lemma uq_hcInt_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 7 = (0 : κ) :=
  by simp only [uq_hcInt_lin_2_7 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM]; ring

private lemma uq_hsExt_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 0 4 = ((3 : κ)⁻¹) * J.ω + (-(2 : κ)) * J.x * J.pMode + ((3 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_0_0 J hM, uq_huy_0_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_0_1 J hM, uq_huy_0_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_0_2 J hM, uq_huy_0_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_0_3 J hM, uq_huy_0_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_0_4 J hM, uq_huy_0_4 J hM]; linear_combination (((9 : κ)⁻¹)) * J.hω

private lemma uq_hr2Ext_open_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 4 = (2 : κ) * (J.ε 0) * (J.rExt 0 4) + ((3 : κ)⁻¹) * J.ω * J.x ^ 2 + ((3 : κ)⁻¹) * J.x ^ 2 :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM]; linear_combination (((9 : κ)⁻¹) * J.x ^ 2 * ((J.ε 0)) ^ 2) * J.hω + (((3 : κ)⁻¹) * J.ω * J.x ^ 2 + ((3 : κ)⁻¹) * J.x ^ 2) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 0 4 = ((2 : κ)⁻¹) * J.ω * J.x ^ 2 * (J.ε 0) + (-((6 : κ)⁻¹)) * J.ω * (J.ε 0) + ((2 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + J.x * J.pMode * (J.ε 0) + (-((6 : κ)⁻¹)) * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 0 4 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_0_0 J hM, uq_hsExt_0_1 J hM, uq_hsExt_0_2 J hM, uq_hsExt_0_3 J hM, uq_hsExt_0_4 J hM, uq_hr2Ext_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hr2Ext_open_0_4 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (((2 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * (J.ε 0)) * J.hω + (-((J.rExt 0 4))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 4 = ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((3 : κ)⁻¹)) * J.ω + ((4 : κ) * (3 : κ)⁻¹) * J.x ^ 2 + (2 : κ) * J.x * J.pMode + (-((3 : κ)⁻¹)) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM, uq_hrExt_0_4 J hM]; linear_combination (((9 : κ)⁻¹) * J.x ^ 2 * ((J.ε 0)) ^ 2) * J.hω + (((4 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((3 : κ)⁻¹)) * J.ω + ((4 : κ) * (3 : κ)⁻¹) * J.x ^ 2 + (2 : κ) * J.x * J.pMode + (-((3 : κ)⁻¹))) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 0 4 = ((5 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 2 * (J.ε 0) + (-((2 : κ)⁻¹)) * J.ω * (J.ε 0) + ((5 : κ) * (2 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + (3 : κ) * J.x * J.pMode * (J.ε 0) + (-((2 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_0_0 J hM, uq_hrExt_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hrExt_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hrExt_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hrExt_0_3 J hM, uq_hr2Ext_0_4 J hM, uq_hrExt_0_4 J hM]; linear_combination (((2 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hfExtX_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 0 4 = ((5 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + ((5 : κ) * (2 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (3 : κ) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.x * (J.ε 0) + -(J.pMode * (J.ε 0)) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwx_1 J hM, uq_hux_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwx_2 J hM, uq_hux_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwx_3 J hM, uq_hux_0_3 J hM, uq_hcExt_0_3 J hM, uq_hwx_4 J hM, uq_hux_0_4 J hM, uq_hcExt_0_4 J hM]; linear_combination ((-((3 : κ)⁻¹)) * J.x * (J.ε 0)) * J.hω

private lemma uq_hfExtY_0_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 0 4 = ((5 : κ) * (2 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * (J.ε 0) + (-((2 : κ)⁻¹)) * J.ω * J.y * (J.ε 0) + ((5 : κ) * (2 : κ)⁻¹) * J.y * J.x ^ 2 * (J.ε 0) + (3 : κ) * J.y * J.x * J.pMode * (J.ε 0) + (-((2 : κ)⁻¹)) * J.y * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwy_1 J hM, uq_huy_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwy_2 J hM, uq_huy_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwy_3 J hM, uq_huy_0_3 J hM, uq_hcExt_0_3 J hM, uq_hwy_4 J hM, uq_huy_0_4 J hM, uq_hcExt_0_4 J hM]; ring

private lemma uq_hsExt_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 1 4 = (-(2 : κ)) * J.ω * J.x * J.pMode + (-((3 : κ)⁻¹)) * J.ω :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_1_0 J hM, uq_huy_1_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_1_1 J hM, uq_huy_1_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_1_2 J hM, uq_huy_1_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_1_3 J hM, uq_huy_1_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_1_4 J hM, uq_huy_1_4 J hM]; linear_combination (((9 : κ)⁻¹)) * J.hω

private lemma uq_hr2Ext_open_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 4 = (2 : κ) * (J.ε 0) * (J.rExt 1 4) + (-((3 : κ)⁻¹)) * J.ω * J.x ^ 2 :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM]; linear_combination (((9 : κ)⁻¹) * J.x ^ 2 * ((J.ε 0)) ^ 2) * J.hω + ((-((3 : κ)⁻¹)) * J.ω * J.x ^ 2) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 1 4 = (-((2 : κ)⁻¹)) * J.ω * J.x ^ 2 * (J.ε 0) + J.ω * J.x * J.pMode * (J.ε 0) + ((6 : κ)⁻¹) * J.ω * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 1 4 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_1_0 J hM, uq_hsExt_1_1 J hM, uq_hsExt_1_2 J hM, uq_hsExt_1_3 J hM, uq_hsExt_1_4 J hM, uq_hr2Ext_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hr2Ext_open_1_4 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (((2 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * (J.ε 0)) * J.hω + (-((J.rExt 1 4))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 4 = (-((4 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 + (2 : κ) * J.ω * J.x * J.pMode + ((3 : κ)⁻¹) * J.ω :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM, uq_hrExt_1_4 J hM]; linear_combination (((9 : κ)⁻¹) * J.x ^ 2 * ((J.ε 0)) ^ 2) * J.hω + ((-((4 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 + (2 : κ) * J.ω * J.x * J.pMode + ((3 : κ)⁻¹) * J.ω) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 1 4 = (-((5 : κ) * (2 : κ)⁻¹)) * J.ω * J.x ^ 2 * (J.ε 0) + (3 : κ) * J.ω * J.x * J.pMode * (J.ε 0) + ((2 : κ)⁻¹) * J.ω * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_1_0 J hM, uq_hrExt_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hrExt_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hrExt_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hrExt_1_3 J hM, uq_hr2Ext_1_4 J hM, uq_hrExt_1_4 J hM]; linear_combination (((2 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hfExtX_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 1 4 = (-((5 : κ) * (2 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + (3 : κ) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + -(J.ω * J.pMode * (J.ε 0)) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwx_1 J hM, uq_hux_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwx_2 J hM, uq_hux_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwx_3 J hM, uq_hux_1_3 J hM, uq_hcExt_1_3 J hM, uq_hwx_4 J hM, uq_hux_1_4 J hM, uq_hcExt_1_4 J hM]; linear_combination ((-((3 : κ)⁻¹)) * J.x * (J.ε 0)) * J.hω

private lemma uq_hfExtY_1_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 1 4 = (-((5 : κ) * (2 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * (J.ε 0) + (3 : κ) * J.ω * J.y * J.x * J.pMode * (J.ε 0) + ((2 : κ)⁻¹) * J.ω * J.y * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwy_1 J hM, uq_huy_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwy_2 J hM, uq_huy_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwy_3 J hM, uq_huy_1_3 J hM, uq_hcExt_1_3 J hM, uq_hwy_4 J hM, uq_huy_1_4 J hM, uq_hcExt_1_4 J hM]; ring

private lemma uq_hsExt_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 2 4 = (2 : κ) * J.ω * J.x * J.pMode + (2 : κ) * J.x * J.pMode + (-((3 : κ)⁻¹)) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_2_0 J hM, uq_huy_2_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_2_1 J hM, uq_huy_2_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_2_2 J hM, uq_huy_2_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_2_3 J hM, uq_huy_2_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_2_4 J hM, uq_huy_2_4 J hM]; linear_combination (((4 : κ) * (9 : κ)⁻¹)) * J.hω

private lemma uq_hr2Ext_open_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 4 = (2 : κ) * (J.ε 0) * (J.rExt 2 4) + (-((3 : κ)⁻¹)) * J.x ^ 2 :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM]; linear_combination (((4 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * ((J.ε 0)) ^ 2) * J.hω + ((-((3 : κ)⁻¹)) * J.x ^ 2) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 2 4 = -(J.ω * J.x * J.pMode * (J.ε 0)) + (-((2 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + -(J.x * J.pMode * (J.ε 0)) + ((6 : κ)⁻¹) * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 2 4 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_2_0 J hM, uq_hsExt_2_1 J hM, uq_hsExt_2_2 J hM, uq_hsExt_2_3 J hM, uq_hsExt_2_4 J hM, uq_hr2Ext_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hr2Ext_open_2_4 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (((8 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * (J.ε 0)) * J.hω + (-((J.rExt 2 4))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 4 = (-(2 : κ)) * J.ω * J.x * J.pMode + (-((4 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 + (-(2 : κ)) * J.x * J.pMode + ((3 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM, uq_hrExt_2_4 J hM]; linear_combination (((4 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * ((J.ε 0)) ^ 2) * J.hω + ((-(2 : κ)) * J.ω * J.x * J.pMode + (-((4 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 + (-(2 : κ)) * J.x * J.pMode + ((3 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 2 4 = (-(3 : κ)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((5 : κ) * (2 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (-(3 : κ)) * J.x * J.pMode * (J.ε 0) + ((2 : κ)⁻¹) * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_2_0 J hM, uq_hrExt_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hrExt_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hrExt_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hrExt_2_3 J hM, uq_hr2Ext_2_4 J hM, uq_hrExt_2_4 J hM]; linear_combination (((8 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hfExtX_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 2 4 = (-(3 : κ)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + J.ω * J.pMode * (J.ε 0) + (-((5 : κ) * (2 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-(3 : κ)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.x * (J.ε 0) + J.pMode * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwx_1 J hM, uq_hux_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwx_2 J hM, uq_hux_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwx_3 J hM, uq_hux_2_3 J hM, uq_hcExt_2_3 J hM, uq_hwx_4 J hM, uq_hux_2_4 J hM, uq_hcExt_2_4 J hM]; linear_combination ((-((4 : κ) * (3 : κ)⁻¹)) * J.x * (J.ε 0)) * J.hω

private lemma uq_hfExtY_2_4 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 2 4 = (-(3 : κ)) * J.ω * J.y * J.x * J.pMode * (J.ε 0) + (-((5 : κ) * (2 : κ)⁻¹)) * J.y * J.x ^ 2 * (J.ε 0) + (-(3 : κ)) * J.y * J.x * J.pMode * (J.ε 0) + ((2 : κ)⁻¹) * J.y * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwy_1 J hM, uq_huy_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwy_2 J hM, uq_huy_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwy_3 J hM, uq_huy_2_3 J hM, uq_hcExt_2_3 J hM, uq_hwy_4 J hM, uq_huy_2_4 J hM, uq_hcExt_2_4 J hM]; ring

private lemma uq_hwx_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 10 = (0 : κ) :=
  by have hN := J.newton_wx 10 (by omega); simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.cast_ofNat, uq_hfExtX_0_4 J hM, uq_hfExtX_1_4 J hM, uq_hfExtX_2_4 J hM] at hN; linear_combination (((9 : κ) * (70 : κ)⁻¹)) * hN

private lemma uq_hwy_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 10 = (0 : κ) :=
  by have hN := J.newton_wy 10 (by omega); simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.cast_ofNat, uq_hfExtY_0_4 J hM, uq_hfExtY_1_4 J hM, uq_hfExtY_2_4 J hM] at hN; linear_combination (((9 : κ) * (70 : κ)⁻¹)) * hN

private lemma uq_hfIntY_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 8 = (J.uy 1 10) + -((J.uy 0 10)) + (-((7 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * (J.ε 0) + ((7 : κ)⁻¹) * J.y * J.x * J.pMode * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_0_7 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 8 = (J.uy 2 10) + -((J.uy 0 10)) + ((7 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * (J.ε 0) + ((2 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_1_7 J hM, sub_self, zero_mul]; linear_combination ((-((7 : κ)⁻¹)) * J.y * J.x * J.pMode * (J.ε 0)) * J.hω

private lemma uq_hfIntY_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 8 = (J.uy 2 10) + -((J.uy 1 10)) + ((2 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * (J.ε 0) + ((7 : κ)⁻¹) * J.y * J.x * J.pMode * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_2_7 J hM, sub_self, zero_mul]; linear_combination ((-((7 : κ)⁻¹)) * J.y * J.x * J.pMode * (J.ε 0)) * J.hω

private lemma uq_huy_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 10 = ((5 : κ) * (216 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * (J.ε 0) + (-((216 : κ)⁻¹)) * J.ω * J.y * (J.ε 0) + ((5 : κ) * (216 : κ)⁻¹) * J.y * J.x ^ 2 * (J.ε 0) + ((2 : κ) * (63 : κ)⁻¹) * J.y * J.x * J.pMode * (J.ε 0) + (-((216 : κ)⁻¹)) * J.y * (J.ε 0) :=
  by have hN := J.newton_uy_0 10 (by omega); have hS := J.hsum_uy 10; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_8 J hM, uq_hfIntY_1_8 J hM, uq_hfIntY_2_8 J hM, uq_hfExtY_0_4 J hM, uq_hfExtY_1_4 J hM, uq_hfExtY_2_4 J hM] at hN; linear_combination (((8 : κ)⁻¹)) * hN + (((108 : κ)⁻¹)) * hS

private lemma uq_huy_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 10 = (-((5 : κ) * (216 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * (J.ε 0) + ((2 : κ) * (63 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * (J.ε 0) + ((216 : κ)⁻¹) * J.ω * J.y * (J.ε 0) :=
  by have hN := J.newton_uy_1 10 (by omega); have hS := J.hsum_uy 10; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_8 J hM, uq_hfIntY_1_8 J hM, uq_hfIntY_2_8 J hM, uq_hfExtY_0_4 J hM, uq_hfExtY_1_4 J hM, uq_hfExtY_2_4 J hM] at hN; linear_combination (((8 : κ)⁻¹)) * hN + (((108 : κ)⁻¹)) * hS

private lemma uq_huy_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 10 = (-((2 : κ) * (63 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * (J.ε 0) + (-((5 : κ) * (216 : κ)⁻¹)) * J.y * J.x ^ 2 * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.y * J.x * J.pMode * (J.ε 0) + ((216 : κ)⁻¹) * J.y * (J.ε 0) :=
  by have hN := J.newton_uy_2 10 (by omega); have hS := J.hsum_uy 10; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_8 J hM, uq_hfIntY_1_8 J hM, uq_hfIntY_2_8 J hM, uq_hfExtY_0_4 J hM, uq_hfExtY_1_4 J hM, uq_hfExtY_2_4 J hM] at hN; linear_combination (((8 : κ)⁻¹)) * hN + (((108 : κ)⁻¹)) * hS

private lemma uq_hsInt_lin_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 8 = ((9 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((403 : κ) * (49 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((27 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-((9 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((403 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4 + ((27 : κ)⁻¹) * J.pMode * (J.ε 0) + (-(2 : κ)) * (J.ux 0 10) + (2 : κ) * (J.ux 1 10) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM, uq_huy_0_10 J hM, uq_huy_1_10 J hM]; linear_combination (((887 : κ) * (147 : κ)⁻¹) * J.pMode ^ 4) * J.hω

private lemma uq_hr2Int_open_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 8 = (2 : κ) * (J.rInt 0 8) + ((9 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2860 : κ) * (49 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((27 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-((9 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2860 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4 + ((27 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM, uq_hrInt_0_2 J hM, uq_hrInt_0_3 J hM, uq_hrInt_0_4 J hM, uq_hrInt_0_5 J hM, uq_hrInt_0_6 J hM, uq_hrInt_0_7 J hM]; linear_combination (((6620 : κ) * (147 : κ)⁻¹) * J.pMode ^ 4) * J.hω

private lemma uq_hrInt_lin_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 8 = ((9 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((1411 : κ) * (49 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((27 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-((9 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((1411 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4 + ((27 : κ)⁻¹) * J.pMode * (J.ε 0) + (J.ux 0 10) + -((J.ux 1 10)) :=
  by have hrel := J.rInt_rel_eq 0 8 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_0_1 J hM, uq_hsInt_0_2 J hM, uq_hsInt_0_3 J hM, uq_hsInt_0_4 J hM, uq_hsInt_0_5 J hM, uq_hsInt_0_6 J hM, uq_hsInt_0_7 J hM, uq_hsInt_lin_0_8 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hr2Int_0_7 J hM, uq_hr2Int_open_0_8 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel + (((11927 : κ) * (294 : κ)⁻¹) * J.pMode ^ 4) * J.hω

private lemma uq_hr2Int_lin_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 8 = ((3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((5682 : κ) * (49 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((9 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-((3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((5682 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4 + ((9 : κ)⁻¹) * J.pMode * (J.ε 0) + (2 : κ) * (J.ux 0 10) + (-(2 : κ)) * (J.ux 1 10) :=
  by simp only [uq_hr2Int_open_0_8 J hM, uq_hrInt_lin_0_8 J hM]; ring

private lemma uq_hcInt_lin_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 8 = ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((14703 : κ) * (49 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-((2 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((14703 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4 + ((2 : κ) * (9 : κ)⁻¹) * J.pMode * (J.ε 0) + (3 : κ) * (J.ux 0 10) + (-(3 : κ)) * (J.ux 1 10) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hrInt_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hrInt_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hrInt_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hrInt_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hrInt_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hrInt_0_6 J hM, uq_hr2Int_0_7 J hM, uq_hrInt_0_7 J hM, uq_hr2Int_lin_0_8 J hM, uq_hrInt_lin_0_8 J hM]; linear_combination (((17650 : κ) * (147 : κ)⁻¹) * J.pMode ^ 4) * J.hω

private lemma uq_hfIntX_lin_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 0 8 = ((3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((5682 : κ) * (49 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((9 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-((3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((5682 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4 + ((9 : κ)⁻¹) * J.pMode * (J.ε 0) + (2 : κ) * (J.ux 0 10) + (-(2 : κ)) * (J.ux 1 10) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_0_7 J hM, uq_hcInt_lin_0_8 J hM]; linear_combination ((-((6473 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4) * J.hω

private lemma uq_hsInt_lin_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 8 = (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((2 : κ) * (27 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + (-(2 : κ)) * J.ω * (J.ux 0 10) + (2 : κ) * J.ω * (J.ux 2 10) + (-((9 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((403 : κ) * (49 : κ)⁻¹) * J.pMode ^ 4 + ((27 : κ)⁻¹) * J.pMode * (J.ε 0) + (-(2 : κ)) * (J.ux 0 10) + (2 : κ) * (J.ux 2 10) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hux_0_9 J hM, uq_hux_2_9 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM, uq_huy_0_10 J hM, uq_huy_2_10 J hM]; linear_combination ((-((9 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((46 : κ) * (21 : κ)⁻¹)) * J.pMode ^ 4 + ((27 : κ)⁻¹) * J.pMode * (J.ε 0)) * J.hω

private lemma uq_hr2Int_open_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 8 = (2 : κ) * J.ω * (J.rInt 1 8) + ((9 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((2860 : κ) * (49 : κ)⁻¹) * J.ω * J.pMode ^ 4 + (-((27 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + ((2 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2 : κ) * (27 : κ)⁻¹)) * J.pMode * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM, uq_hrInt_1_2 J hM, uq_hrInt_1_3 J hM, uq_hrInt_1_4 J hM, uq_hrInt_1_5 J hM, uq_hrInt_1_6 J hM, uq_hrInt_1_7 J hM]; linear_combination ((-((2 : κ) * (9 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((6620 : κ) * (147 : κ)⁻¹) * J.pMode ^ 4 + ((2 : κ) * (27 : κ)⁻¹) * J.pMode * (J.ε 0)) * J.hω

private lemma uq_hrInt_lin_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 8 = (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((2 : κ) * (27 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + J.ω * (J.ux 0 10) + -(J.ω * (J.ux 2 10)) + (-((9 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((1411 : κ) * (49 : κ)⁻¹) * J.pMode ^ 4 + ((27 : κ)⁻¹) * J.pMode * (J.ε 0) + (J.ux 0 10) + -((J.ux 2 10)) :=
  by have hrel := J.rInt_rel_eq 1 8 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_1_1 J hM, uq_hsInt_1_2 J hM, uq_hsInt_1_3 J hM, uq_hsInt_1_4 J hM, uq_hsInt_1_5 J hM, uq_hsInt_1_6 J hM, uq_hsInt_1_7 J hM, uq_hsInt_lin_1_8 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hr2Int_1_7 J hM, uq_hr2Int_open_1_8 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + (((6 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((2206 : κ) * (147 : κ)⁻¹) * J.ω * J.pMode ^ 4 + (-((18 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + -(J.ω * (J.ux 0 10)) + J.ω * (J.ux 2 10) + -(J.ω * (J.rInt 1 8)) + ((9 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((1411 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4 + (-((27 : κ)⁻¹)) * J.pMode * (J.ε 0) + -((J.ux 0 10)) + (J.ux 2 10) + (J.rInt 1 8)) * J.hω

private lemma uq_hr2Int_lin_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 8 = ((3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((5682 : κ) * (49 : κ)⁻¹) * J.ω * J.pMode ^ 4 + (-((9 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + ((2 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2 : κ) * (9 : κ)⁻¹)) * J.pMode * (J.ε 0) + (-(2 : κ)) * (J.ux 0 10) + (2 : κ) * (J.ux 2 10) :=
  by simp only [uq_hr2Int_open_1_8 J hM, uq_hrInt_lin_1_8 J hM]; linear_combination ((-((4 : κ) * (9 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((4 : κ) * (27 : κ)⁻¹) * J.pMode * (J.ε 0) + (2 : κ) * (J.ux 0 10) + (-(2 : κ)) * (J.ux 2 10)) * J.hω

private lemma uq_hcInt_lin_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 8 = ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((14703 : κ) * (49 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-(3 : κ)) * J.ω * (J.ux 0 10) + (3 : κ) * J.ω * (J.ux 2 10) + (-((2 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((14703 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4 + ((2 : κ) * (9 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hrInt_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hrInt_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hrInt_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hrInt_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hrInt_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hrInt_1_6 J hM, uq_hr2Int_1_7 J hM, uq_hrInt_1_7 J hM, uq_hr2Int_lin_1_8 J hM, uq_hrInt_lin_1_8 J hM]; linear_combination (((8 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + ((21526 : κ) * (147 : κ)⁻¹) * J.pMode ^ 4 + (-((8 : κ) * (27 : κ)⁻¹)) * J.pMode * (J.ε 0) + -((J.ux 0 10)) + (J.ux 2 10)) * J.hω

private lemma uq_hfIntX_lin_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 1 8 = (-((3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((5682 : κ) * (49 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + ((9 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + (-((2 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((2 : κ) * (9 : κ)⁻¹) * J.pMode * (J.ε 0) + (2 : κ) * (J.ux 0 10) + (-(2 : κ)) * (J.ux 2 10) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hux_0_9 J hM, uq_hux_2_9 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_1_7 J hM, uq_hcInt_lin_1_8 J hM]; linear_combination (((2 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((10090 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4 + (-((6 : κ)⁻¹)) * J.pMode * (J.ε 0) + (-(3 : κ)) * (J.ux 0 10) + (3 : κ) * (J.ux 2 10)) * J.hω

private lemma uq_hsInt_lin_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 8 = ((9 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((403 : κ) * (49 : κ)⁻¹) * J.ω * J.pMode ^ 4 + (-((27 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-(2 : κ)) * J.ω * (J.ux 1 10) + (2 : κ) * J.ω * (J.ux 2 10) + ((2 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2 : κ) * (27 : κ)⁻¹)) * J.pMode * (J.ε 0) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM, uq_huy_1_10 J hM, uq_huy_2_10 J hM]; linear_combination ((-((2 : κ) * (9 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((887 : κ) * (147 : κ)⁻¹) * J.pMode ^ 4 + ((2 : κ) * (27 : κ)⁻¹) * J.pMode * (J.ε 0)) * J.hω

private lemma uq_hr2Int_open_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 8 = (-(2 : κ)) * J.ω * (J.rInt 2 8) + (-(2 : κ)) * (J.rInt 2 8) + (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((2 : κ) * (27 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + (-((9 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((2860 : κ) * (49 : κ)⁻¹) * J.pMode ^ 4 + ((27 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM, uq_hrInt_2_2 J hM, uq_hrInt_2_3 J hM, uq_hrInt_2_4 J hM, uq_hrInt_2_5 J hM, uq_hrInt_2_6 J hM, uq_hrInt_2_7 J hM]; linear_combination ((-((9 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((40 : κ) * (3 : κ)⁻¹)) * J.pMode ^ 4 + ((27 : κ)⁻¹) * J.pMode * (J.ε 0) + (2 : κ) * (J.rInt 2 8)) * J.hω

private lemma uq_hrInt_lin_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 8 = ((9 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((1411 : κ) * (49 : κ)⁻¹) * J.ω * J.pMode ^ 4 + (-((27 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + J.ω * (J.ux 1 10) + -(J.ω * (J.ux 2 10)) + ((2 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2 : κ) * (27 : κ)⁻¹)) * J.pMode * (J.ε 0) :=
  by have hrel := J.rInt_rel_eq 2 8 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_2_1 J hM, uq_hsInt_2_2 J hM, uq_hsInt_2_3 J hM, uq_hsInt_2_4 J hM, uq_hsInt_2_5 J hM, uq_hsInt_2_6 J hM, uq_hsInt_2_7 J hM, uq_hsInt_lin_2_8 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hr2Int_2_7 J hM, uq_hr2Int_open_2_8 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + ((-((9 : κ)⁻¹)) * J.ω ^ 2 * J.x ^ 2 * J.pMode * (J.ε 0) + ((27 : κ)⁻¹) * J.ω ^ 2 * J.pMode * (J.ε 0) + -(J.ω ^ 2 * (J.rInt 2 8)) + (-((3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((16453 : κ) * (294 : κ)⁻¹) * J.ω * J.pMode ^ 4 + ((9 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + -(J.ω * (J.ux 1 10)) + J.ω * (J.ux 2 10) + -(J.ω * (J.rInt 2 8)) + (-((3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((24919 : κ) * (294 : κ)⁻¹) * J.pMode ^ 4 + ((9 : κ)⁻¹) * J.pMode * (J.ε 0) + (J.rInt 2 8)) * J.hω

private lemma uq_hr2Int_lin_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 8 = (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((2 : κ) * (9 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + (-((3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((5682 : κ) * (49 : κ)⁻¹) * J.pMode ^ 4 + ((9 : κ)⁻¹) * J.pMode * (J.ε 0) + (2 : κ) * (J.ux 1 10) + (-(2 : κ)) * (J.ux 2 10) :=
  by simp only [uq_hr2Int_open_2_8 J hM, uq_hrInt_lin_2_8 J hM]; linear_combination ((-((2 : κ) * (9 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2822 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4 + ((2 : κ) * (27 : κ)⁻¹) * J.pMode * (J.ε 0) + (-(2 : κ)) * (J.ux 1 10) + (2 : κ) * (J.ux 2 10)) * J.hω

private lemma uq_hcInt_lin_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 8 = ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((14703 : κ) * (49 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-(3 : κ)) * J.ω * (J.ux 1 10) + (3 : κ) * J.ω * (J.ux 2 10) + (-((2 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((14703 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4 + ((2 : κ) * (9 : κ)⁻¹) * J.pMode * (J.ε 0) + (-(3 : κ)) * (J.ux 1 10) + (3 : κ) * (J.ux 2 10) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hrInt_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hrInt_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hrInt_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hrInt_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hrInt_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hrInt_2_6 J hM, uq_hr2Int_2_7 J hM, uq_hrInt_2_7 J hM, uq_hr2Int_lin_2_8 J hM, uq_hrInt_lin_2_8 J hM]; linear_combination ((-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((2 : κ) * (9 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + ((7 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + ((21979 : κ) * (147 : κ)⁻¹) * J.pMode ^ 4 + (-((7 : κ) * (27 : κ)⁻¹)) * J.pMode * (J.ε 0) + (3 : κ) * (J.ux 1 10) + (-(3 : κ)) * (J.ux 2 10)) * J.hω

private lemma uq_hfIntX_lin_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 2 8 = (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((2 : κ) * (9 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + (-((3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((5682 : κ) * (49 : κ)⁻¹) * J.pMode ^ 4 + ((9 : κ)⁻¹) * J.pMode * (J.ε 0) + (2 : κ) * (J.ux 1 10) + (-(2 : κ)) * (J.ux 2 10) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_2_7 J hM, uq_hcInt_lin_2_8 J hM]; linear_combination (((2 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((3617 : κ) * (49 : κ)⁻¹)) * J.pMode ^ 4 + (-((6 : κ)⁻¹)) * J.pMode * (J.ε 0) + (-(3 : κ)) * (J.ux 1 10) + (3 : κ) * (J.ux 2 10)) * J.hω

private lemma uq_hux_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 10 = ((5 : κ) * (198 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + (-((66 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((3788 : κ) * (1617 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + ((5 : κ) * (198 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + ((2 : κ) * (99 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((66 : κ)⁻¹)) * J.x * (J.ε 0) + (-((1894 : κ) * (1617 : κ)⁻¹)) * J.pMode ^ 4 + (-((2 : κ) * (297 : κ)⁻¹)) * J.pMode * (J.ε 0) :=
  by have hN := J.newton_ux_0 10 (by omega); have hS := J.hsum_ux 10; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_8 J hM, uq_hfIntX_lin_1_8 J hM, uq_hfIntX_lin_2_8 J hM, uq_hfExtX_0_4 J hM, uq_hfExtX_1_4 J hM, uq_hfExtX_2_4 J hM] at hN; linear_combination (((3 : κ) * (22 : κ)⁻¹)) * hN + ((-((2 : κ) * (99 : κ)⁻¹))) * hS

private lemma uq_hux_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 10 = (-((5 : κ) * (198 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((2 : κ) * (99 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((66 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((1894 : κ) * (1617 : κ)⁻¹) * J.ω * J.pMode ^ 4 + (-((2 : κ) * (297 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + ((3788 : κ) * (1617 : κ)⁻¹) * J.pMode ^ 4 :=
  by have hN := J.newton_ux_1 10 (by omega); have hS := J.hsum_ux 10; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_8 J hM, uq_hfIntX_lin_1_8 J hM, uq_hfIntX_lin_2_8 J hM, uq_hfExtX_0_4 J hM, uq_hfExtX_1_4 J hM, uq_hfExtX_2_4 J hM] at hN; linear_combination (((3 : κ) * (22 : κ)⁻¹)) * hN + ((-((2 : κ) * (99 : κ)⁻¹))) * hS

private lemma uq_hux_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 10 = (-((2 : κ) * (99 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((1894 : κ) * (1617 : κ)⁻¹) * J.ω * J.pMode ^ 4 + ((2 : κ) * (297 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + (-((5 : κ) * (198 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-((2 : κ) * (99 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((66 : κ)⁻¹) * J.x * (J.ε 0) + (-((1894 : κ) * (1617 : κ)⁻¹)) * J.pMode ^ 4 + ((2 : κ) * (297 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by have hN := J.newton_ux_2 10 (by omega); have hS := J.hsum_ux 10; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_8 J hM, uq_hfIntX_lin_1_8 J hM, uq_hfIntX_lin_2_8 J hM, uq_hfExtX_0_4 J hM, uq_hfExtX_1_4 J hM, uq_hfExtX_2_4 J hM] at hN; linear_combination (((3 : κ) * (22 : κ)⁻¹)) * hN + ((-((2 : κ) * (99 : κ)⁻¹))) * hS

private lemma uq_hsInt_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 8 = (-((10 : κ) * (99 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((5 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((2 : κ) * (33 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((645 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((5 : κ) * (99 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-((5 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-((5 : κ) * (33 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((33 : κ)⁻¹) * J.x * (J.ε 0) + (-((645 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 4 + ((5 : κ) * (99 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by simp only [uq_hsInt_lin_0_8 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM]; ring

private lemma uq_hrInt_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 8 = ((5 : κ) * (99 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + ((11 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((33 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((17415 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((33 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + ((5 : κ) * (198 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((11 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((66 : κ)⁻¹)) * J.x * (J.ε 0) + (-((17415 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 4 + ((33 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by simp only [uq_hrInt_lin_0_8 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM]; ring

private lemma uq_hr2Int_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 8 = ((10 : κ) * (99 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + ((29 : κ) * (99 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2 : κ) * (33 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((9470 : κ) * (77 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((29 : κ) * (297 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + ((5 : κ) * (99 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((29 : κ) * (99 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((33 : κ)⁻¹)) * J.x * (J.ε 0) + (-((9470 : κ) * (77 : κ)⁻¹)) * J.pMode ^ 4 + ((29 : κ) * (297 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_0_8 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM]; ring

private lemma uq_hcInt_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 8 = ((5 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + ((20 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((11 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((167415 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((20 : κ) * (99 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + ((5 : κ) * (66 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((20 : κ) * (33 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((22 : κ)⁻¹)) * J.x * (J.ε 0) + (-((167415 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 4 + ((20 : κ) * (99 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by simp only [uq_hcInt_lin_0_8 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM]; ring

private lemma uq_hsInt_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 8 = (-((10 : κ) * (99 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + (-((10 : κ) * (33 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((2 : κ) * (33 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((10 : κ) * (99 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + (-((5 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-((5 : κ) * (33 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((33 : κ)⁻¹) * J.x * (J.ε 0) + ((645 : κ) * (539 : κ)⁻¹) * J.pMode ^ 4 + ((5 : κ) * (99 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by simp only [uq_hsInt_lin_1_8 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM]; linear_combination ((-((5 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-((4 : κ) * (99 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((33 : κ)⁻¹) * J.x * (J.ε 0) + ((3788 : κ) * (539 : κ)⁻¹) * J.pMode ^ 4 + ((4 : κ) * (297 : κ)⁻¹) * J.pMode * (J.ε 0)) * J.hω

private lemma uq_hrInt_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 8 = ((5 : κ) * (99 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + (-((2 : κ) * (11 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((33 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + ((2 : κ) * (33 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + ((5 : κ) * (198 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((11 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((66 : κ)⁻¹)) * J.x * (J.ε 0) + ((17415 : κ) * (539 : κ)⁻¹) * J.pMode ^ 4 + ((33 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by simp only [uq_hrInt_lin_1_8 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM]; linear_combination (((5 : κ) * (198 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + ((2 : κ) * (99 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((66 : κ)⁻¹)) * J.x * (J.ε 0) + (-((1894 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 4 + (-((2 : κ) * (297 : κ)⁻¹)) * J.pMode * (J.ε 0)) * J.hω

private lemma uq_hr2Int_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 8 = (-((5 : κ) * (99 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((29 : κ) * (99 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((33 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((9470 : κ) * (77 : κ)⁻¹) * J.ω * J.pMode ^ 4 + (-((29 : κ) * (297 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-((10 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((58 : κ) * (99 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + ((2 : κ) * (33 : κ)⁻¹) * J.x * (J.ε 0) + (-((58 : κ) * (297 : κ)⁻¹)) * J.pMode * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_1_8 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM]; ring

private lemma uq_hcInt_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 8 = (-((5 : κ) * (66 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((20 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((22 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((167415 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((20 : κ) * (99 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + ((5 : κ) * (66 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((20 : κ) * (33 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((22 : κ)⁻¹)) * J.x * (J.ε 0) + (-((167415 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 4 + ((20 : κ) * (99 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by simp only [uq_hcInt_lin_1_8 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM]; linear_combination ((-((5 : κ) * (66 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-((2 : κ) * (33 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((22 : κ)⁻¹) * J.x * (J.ε 0) + ((5682 : κ) * (539 : κ)⁻¹) * J.pMode ^ 4 + ((2 : κ) * (99 : κ)⁻¹) * J.pMode * (J.ε 0)) * J.hω

private lemma uq_hsInt_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 8 = (-((10 : κ) * (99 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((5 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((2 : κ) * (33 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((645 : κ) * (539 : κ)⁻¹) * J.ω * J.pMode ^ 4 + (-((5 : κ) * (99 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-((5 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((10 : κ) * (33 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + ((33 : κ)⁻¹) * J.x * (J.ε 0) + (-((10 : κ) * (99 : κ)⁻¹)) * J.pMode * (J.ε 0) :=
  by simp only [uq_hsInt_lin_2_8 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM]; linear_combination (((5 : κ) * (99 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((8 : κ) * (99 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((33 : κ)⁻¹)) * J.x * (J.ε 0) + ((8 : κ) * (297 : κ)⁻¹) * J.pMode * (J.ε 0)) * J.hω

private lemma uq_hrInt_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 8 = ((5 : κ) * (99 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + ((11 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((33 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + ((17415 : κ) * (539 : κ)⁻¹) * J.ω * J.pMode ^ 4 + (-((33 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + ((5 : κ) * (198 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + ((2 : κ) * (11 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((66 : κ)⁻¹)) * J.x * (J.ε 0) + (-((2 : κ) * (33 : κ)⁻¹)) * J.pMode * (J.ε 0) :=
  by simp only [uq_hrInt_lin_2_8 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM]; linear_combination ((-((5 : κ) * (198 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((4 : κ) * (99 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + ((66 : κ)⁻¹) * J.x * (J.ε 0) + (-((4 : κ) * (297 : κ)⁻¹)) * J.pMode * (J.ε 0)) * J.hω

private lemma uq_hr2Int_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 8 = (-((5 : κ) * (99 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + (-((58 : κ) * (99 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((33 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((58 : κ) * (297 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + ((5 : κ) * (99 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((29 : κ) * (99 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((33 : κ)⁻¹)) * J.x * (J.ε 0) + ((9470 : κ) * (77 : κ)⁻¹) * J.pMode ^ 4 + ((29 : κ) * (297 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_2_8 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM]; ring

private lemma uq_hcInt_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 8 = (-((5 : κ) * (66 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((20 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((22 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((167415 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 4 + (-((20 : κ) * (99 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-((5 : κ) * (33 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-((20 : κ) * (33 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((11 : κ)⁻¹) * J.x * (J.ε 0) + (-((167415 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 4 + ((20 : κ) * (99 : κ)⁻¹) * J.pMode * (J.ε 0) :=
  by simp only [uq_hcInt_lin_2_8 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM]; linear_combination (((5 : κ) * (66 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((4 : κ) * (33 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((22 : κ)⁻¹)) * J.x * (J.ε 0) + ((4 : κ) * (99 : κ)⁻¹) * J.pMode * (J.ε 0)) * J.hω

private lemma uq_hsExt_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 0 5 = (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.o + (-((4 : κ) * (3 : κ)⁻¹)) * J.y * J.o :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_0_0 J hM, uq_huy_0_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_0_1 J hM, uq_huy_0_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_0_2 J hM, uq_huy_0_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_0_3 J hM, uq_huy_0_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_0_4 J hM, uq_huy_0_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_0_5 J hM, uq_huy_0_5 J hM]; ring

private lemma uq_hr2Ext_open_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 5 = (2 : κ) * (J.ε 0) * (J.rExt 0 5) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM, uq_hrExt_0_4 J hM]; ring

private lemma uq_hrExt_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 0 5 = ((3 : κ)⁻¹) * J.ω * J.y * J.o * (J.ε 0) + ((2 : κ) * (3 : κ)⁻¹) * J.y * J.o * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 0 5 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_0_0 J hM, uq_hsExt_0_1 J hM, uq_hsExt_0_2 J hM, uq_hsExt_0_3 J hM, uq_hsExt_0_4 J hM, uq_hsExt_0_5 J hM, uq_hr2Ext_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hr2Ext_0_4 J hM, uq_hr2Ext_open_0_5 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (-((J.rExt 0 5))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 5 = ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.o + ((4 : κ) * (3 : κ)⁻¹) * J.y * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM, uq_hrExt_0_4 J hM, uq_hrExt_0_5 J hM]; linear_combination (((2 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.o + ((4 : κ) * (3 : κ)⁻¹) * J.y * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 0 5 = J.ω * J.y * J.o * (J.ε 0) + (2 : κ) * J.y * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_0_0 J hM, uq_hrExt_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hrExt_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hrExt_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hrExt_0_3 J hM, uq_hr2Ext_0_4 J hM, uq_hrExt_0_4 J hM, uq_hr2Ext_0_5 J hM, uq_hrExt_0_5 J hM]; ring

private lemma uq_hfExtX_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 0 5 = (2 : κ) * J.ω * J.y * J.x * J.o * (J.ε 0) + (4 : κ) * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwx_1 J hM, uq_hux_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwx_2 J hM, uq_hux_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwx_3 J hM, uq_hux_0_3 J hM, uq_hcExt_0_3 J hM, uq_hwx_4 J hM, uq_hux_0_4 J hM, uq_hcExt_0_4 J hM, uq_hwx_5 J hM, uq_hux_0_5 J hM, uq_hcExt_0_5 J hM]; ring

private lemma uq_hfExtY_0_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 0 5 = (-(2 : κ)) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + J.ω * J.o * (J.ε 0) + (-(4 : κ)) * J.x ^ 2 * J.o * (J.ε 0) + (2 : κ) * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwy_1 J hM, uq_huy_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwy_2 J hM, uq_huy_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwy_3 J hM, uq_huy_0_3 J hM, uq_hcExt_0_3 J hM, uq_hwy_4 J hM, uq_huy_0_4 J hM, uq_hcExt_0_4 J hM, uq_hwy_5 J hM, uq_huy_0_5 J hM, uq_hcExt_0_5 J hM]; linear_combination (J.ω * J.o * (J.ε 0) + (2 : κ) * J.o * (J.ε 0)) * J.unit_sub_one

private lemma uq_hsExt_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 1 5 = (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.o + ((2 : κ) * (3 : κ)⁻¹) * J.y * J.o :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_1_0 J hM, uq_huy_1_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_1_1 J hM, uq_huy_1_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_1_2 J hM, uq_huy_1_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_1_3 J hM, uq_huy_1_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_1_4 J hM, uq_huy_1_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_1_5 J hM, uq_huy_1_5 J hM]; ring

private lemma uq_hr2Ext_open_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 5 = (2 : κ) * (J.ε 0) * (J.rExt 1 5) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM, uq_hrExt_1_4 J hM]; ring

private lemma uq_hrExt_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 1 5 = ((3 : κ)⁻¹) * J.ω * J.y * J.o * (J.ε 0) + (-((3 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 1 5 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_1_0 J hM, uq_hsExt_1_1 J hM, uq_hsExt_1_2 J hM, uq_hsExt_1_3 J hM, uq_hsExt_1_4 J hM, uq_hsExt_1_5 J hM, uq_hr2Ext_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hr2Ext_1_4 J hM, uq_hr2Ext_open_1_5 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (-((J.rExt 1 5))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 5 = ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.o + (-((2 : κ) * (3 : κ)⁻¹)) * J.y * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM, uq_hrExt_1_4 J hM, uq_hrExt_1_5 J hM]; linear_combination (((2 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.o + (-((2 : κ) * (3 : κ)⁻¹)) * J.y * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 1 5 = J.ω * J.y * J.o * (J.ε 0) + -(J.y * J.o * (J.ε 0)) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_1_0 J hM, uq_hrExt_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hrExt_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hrExt_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hrExt_1_3 J hM, uq_hr2Ext_1_4 J hM, uq_hrExt_1_4 J hM, uq_hr2Ext_1_5 J hM, uq_hrExt_1_5 J hM]; ring

private lemma uq_hfExtX_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 1 5 = (2 : κ) * J.ω * J.y * J.x * J.o * (J.ε 0) + (-(2 : κ)) * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwx_1 J hM, uq_hux_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwx_2 J hM, uq_hux_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwx_3 J hM, uq_hux_1_3 J hM, uq_hcExt_1_3 J hM, uq_hwx_4 J hM, uq_hux_1_4 J hM, uq_hcExt_1_4 J hM, uq_hwx_5 J hM, uq_hux_1_5 J hM, uq_hcExt_1_5 J hM]; ring

private lemma uq_hfExtY_1_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 1 5 = (-(2 : κ)) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + J.ω * J.o * (J.ε 0) + (2 : κ) * J.x ^ 2 * J.o * (J.ε 0) + -(J.o * (J.ε 0)) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwy_1 J hM, uq_huy_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwy_2 J hM, uq_huy_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwy_3 J hM, uq_huy_1_3 J hM, uq_hcExt_1_3 J hM, uq_hwy_4 J hM, uq_huy_1_4 J hM, uq_hcExt_1_4 J hM, uq_hwy_5 J hM, uq_huy_1_5 J hM, uq_hcExt_1_5 J hM]; linear_combination (J.ω * J.o * (J.ε 0) + -(J.o * (J.ε 0))) * J.unit_sub_one

private lemma uq_hsExt_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 2 5 = ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.o + ((2 : κ) * (3 : κ)⁻¹) * J.y * J.o :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_2_0 J hM, uq_huy_2_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_2_1 J hM, uq_huy_2_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_2_2 J hM, uq_huy_2_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_2_3 J hM, uq_huy_2_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_2_4 J hM, uq_huy_2_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_2_5 J hM, uq_huy_2_5 J hM]; ring

private lemma uq_hr2Ext_open_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 5 = (2 : κ) * (J.ε 0) * (J.rExt 2 5) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM, uq_hrExt_2_4 J hM]; ring

private lemma uq_hrExt_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 2 5 = (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + (-((3 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 2 5 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_2_0 J hM, uq_hsExt_2_1 J hM, uq_hsExt_2_2 J hM, uq_hsExt_2_3 J hM, uq_hsExt_2_4 J hM, uq_hsExt_2_5 J hM, uq_hr2Ext_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hr2Ext_2_4 J hM, uq_hr2Ext_open_2_5 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (-((J.rExt 2 5))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 5 = (-((4 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.o + (-((2 : κ) * (3 : κ)⁻¹)) * J.y * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM, uq_hrExt_2_4 J hM, uq_hrExt_2_5 J hM]; linear_combination ((-((4 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.o + (-((2 : κ) * (3 : κ)⁻¹)) * J.y * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 2 5 = (-(2 : κ)) * J.ω * J.y * J.o * (J.ε 0) + -(J.y * J.o * (J.ε 0)) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_2_0 J hM, uq_hrExt_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hrExt_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hrExt_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hrExt_2_3 J hM, uq_hr2Ext_2_4 J hM, uq_hrExt_2_4 J hM, uq_hr2Ext_2_5 J hM, uq_hrExt_2_5 J hM]; ring

private lemma uq_hfExtX_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 2 5 = (-(4 : κ)) * J.ω * J.y * J.x * J.o * (J.ε 0) + (-(2 : κ)) * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwx_1 J hM, uq_hux_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwx_2 J hM, uq_hux_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwx_3 J hM, uq_hux_2_3 J hM, uq_hcExt_2_3 J hM, uq_hwx_4 J hM, uq_hux_2_4 J hM, uq_hcExt_2_4 J hM, uq_hwx_5 J hM, uq_hux_2_5 J hM, uq_hcExt_2_5 J hM]; ring

private lemma uq_hfExtY_2_5 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 2 5 = (4 : κ) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + (-(2 : κ)) * J.ω * J.o * (J.ε 0) + (2 : κ) * J.x ^ 2 * J.o * (J.ε 0) + -(J.o * (J.ε 0)) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwy_1 J hM, uq_huy_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwy_2 J hM, uq_huy_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwy_3 J hM, uq_huy_2_3 J hM, uq_hcExt_2_3 J hM, uq_hwy_4 J hM, uq_huy_2_4 J hM, uq_hcExt_2_4 J hM, uq_hwy_5 J hM, uq_huy_2_5 J hM, uq_hcExt_2_5 J hM]; linear_combination ((-(2 : κ)) * J.ω * J.o * (J.ε 0) + -(J.o * (J.ε 0))) * J.unit_sub_one

private lemma uq_hwx_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 11 = (0 : κ) :=
  by have hN := J.newton_wx 11 (by omega); simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.cast_ofNat, uq_hfExtX_0_5 J hM, uq_hfExtX_1_5 J hM, uq_hfExtX_2_5 J hM] at hN; linear_combination (((9 : κ) * (88 : κ)⁻¹)) * hN

private lemma uq_hwy_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 11 = (0 : κ) :=
  by have hN := J.newton_wy 11 (by omega); simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.cast_ofNat, uq_hfExtY_0_5 J hM, uq_hfExtY_1_5 J hM, uq_hfExtY_2_5 J hM] at hN; linear_combination (((9 : κ) * (88 : κ)⁻¹)) * hN

private lemma uq_hfIntY_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 9 = (J.uy 1 11) + -((J.uy 0 11)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM, uq_huy_0_10 J hM, uq_huy_1_10 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_0_7 J hM, uq_hcInt_0_8 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 9 = (J.uy 2 11) + -((J.uy 0 11)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM, uq_huy_0_10 J hM, uq_huy_2_10 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_1_7 J hM, uq_hcInt_1_8 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 9 = (J.uy 2 11) + -((J.uy 1 11)) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM, uq_huy_1_10 J hM, uq_huy_2_10 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_2_7 J hM, uq_hcInt_2_8 J hM, sub_self, zero_mul]; ring

private lemma uq_huy_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 11 = (-((2 : κ) * (135 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + ((135 : κ)⁻¹) * J.ω * J.o * (J.ε 0) + (-((4 : κ) * (135 : κ)⁻¹)) * J.x ^ 2 * J.o * (J.ε 0) + ((2 : κ) * (135 : κ)⁻¹) * J.o * (J.ε 0) :=
  by have hN := J.newton_uy_0 11 (by omega); have hS := J.hsum_uy 11; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_9 J hM, uq_hfIntY_1_9 J hM, uq_hfIntY_2_9 J hM, uq_hfExtY_0_5 J hM, uq_hfExtY_1_5 J hM, uq_hfExtY_2_5 J hM] at hN; linear_combination (((10 : κ)⁻¹)) * hN + (((135 : κ)⁻¹)) * hS

private lemma uq_huy_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 11 = (-((2 : κ) * (135 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + ((135 : κ)⁻¹) * J.ω * J.o * (J.ε 0) + ((2 : κ) * (135 : κ)⁻¹) * J.x ^ 2 * J.o * (J.ε 0) + (-((135 : κ)⁻¹)) * J.o * (J.ε 0) :=
  by have hN := J.newton_uy_1 11 (by omega); have hS := J.hsum_uy 11; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_9 J hM, uq_hfIntY_1_9 J hM, uq_hfIntY_2_9 J hM, uq_hfExtY_0_5 J hM, uq_hfExtY_1_5 J hM, uq_hfExtY_2_5 J hM] at hN; linear_combination (((10 : κ)⁻¹)) * hN + (((135 : κ)⁻¹)) * hS

private lemma uq_huy_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 11 = ((4 : κ) * (135 : κ)⁻¹) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + (-((2 : κ) * (135 : κ)⁻¹)) * J.ω * J.o * (J.ε 0) + ((2 : κ) * (135 : κ)⁻¹) * J.x ^ 2 * J.o * (J.ε 0) + (-((135 : κ)⁻¹)) * J.o * (J.ε 0) :=
  by have hN := J.newton_uy_2 11 (by omega); have hS := J.hsum_uy 11; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_9 J hM, uq_hfIntY_1_9 J hM, uq_hfIntY_2_9 J hM, uq_hfExtY_0_5 J hM, uq_hfExtY_1_5 J hM, uq_hfExtY_2_5 J hM] at hN; linear_combination (((10 : κ)⁻¹)) * hN + (((135 : κ)⁻¹)) * hS

private lemma uq_hsInt_lin_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 9 = (-(2 : κ)) * (J.ux 0 11) + (2 : κ) * (J.ux 1 11) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM, uq_huy_0_10 J hM, uq_huy_1_10 J hM, uq_huy_0_11 J hM, uq_huy_1_11 J hM]; ring

private lemma uq_hr2Int_open_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 9 = (2 : κ) * (J.rInt 0 9) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM, uq_hrInt_0_2 J hM, uq_hrInt_0_3 J hM, uq_hrInt_0_4 J hM, uq_hrInt_0_5 J hM, uq_hrInt_0_6 J hM, uq_hrInt_0_7 J hM, uq_hrInt_0_8 J hM]; ring

private lemma uq_hrInt_lin_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 9 = (J.ux 0 11) + -((J.ux 1 11)) :=
  by have hrel := J.rInt_rel_eq 0 9 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_0_1 J hM, uq_hsInt_0_2 J hM, uq_hsInt_0_3 J hM, uq_hsInt_0_4 J hM, uq_hsInt_0_5 J hM, uq_hsInt_0_6 J hM, uq_hsInt_0_7 J hM, uq_hsInt_0_8 J hM, uq_hsInt_lin_0_9 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hr2Int_0_7 J hM, uq_hr2Int_0_8 J hM, uq_hr2Int_open_0_9 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel

private lemma uq_hr2Int_lin_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 9 = (2 : κ) * (J.ux 0 11) + (-(2 : κ)) * (J.ux 1 11) :=
  by simp only [uq_hr2Int_open_0_9 J hM, uq_hrInt_lin_0_9 J hM]; ring

private lemma uq_hcInt_lin_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 9 = (3 : κ) * (J.ux 0 11) + (-(3 : κ)) * (J.ux 1 11) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hrInt_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hrInt_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hrInt_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hrInt_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hrInt_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hrInt_0_6 J hM, uq_hr2Int_0_7 J hM, uq_hrInt_0_7 J hM, uq_hr2Int_0_8 J hM, uq_hrInt_0_8 J hM, uq_hr2Int_lin_0_9 J hM, uq_hrInt_lin_0_9 J hM]; ring

private lemma uq_hfIntX_lin_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 0 9 = (2 : κ) * (J.ux 0 11) + (-(2 : κ)) * (J.ux 1 11) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_0_7 J hM, uq_hcInt_0_8 J hM, uq_hcInt_lin_0_9 J hM]; ring

private lemma uq_hsInt_lin_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 9 = (-(2 : κ)) * J.ω * (J.ux 0 11) + (2 : κ) * J.ω * (J.ux 2 11) + (-(2 : κ)) * (J.ux 0 11) + (2 : κ) * (J.ux 2 11) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hux_0_9 J hM, uq_hux_2_9 J hM, uq_hux_0_10 J hM, uq_hux_2_10 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM, uq_huy_0_10 J hM, uq_huy_2_10 J hM, uq_huy_0_11 J hM, uq_huy_2_11 J hM]; ring

private lemma uq_hr2Int_open_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 9 = (2 : κ) * J.ω * (J.rInt 1 9) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM, uq_hrInt_1_2 J hM, uq_hrInt_1_3 J hM, uq_hrInt_1_4 J hM, uq_hrInt_1_5 J hM, uq_hrInt_1_6 J hM, uq_hrInt_1_7 J hM, uq_hrInt_1_8 J hM]; ring

private lemma uq_hrInt_lin_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 9 = J.ω * (J.ux 0 11) + -(J.ω * (J.ux 2 11)) + (J.ux 0 11) + -((J.ux 2 11)) :=
  by have hrel := J.rInt_rel_eq 1 9 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_1_1 J hM, uq_hsInt_1_2 J hM, uq_hsInt_1_3 J hM, uq_hsInt_1_4 J hM, uq_hsInt_1_5 J hM, uq_hsInt_1_6 J hM, uq_hsInt_1_7 J hM, uq_hsInt_1_8 J hM, uq_hsInt_lin_1_9 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hr2Int_1_7 J hM, uq_hr2Int_1_8 J hM, uq_hr2Int_open_1_9 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + (-(J.ω * (J.ux 0 11)) + J.ω * (J.ux 2 11) + -(J.ω * (J.rInt 1 9)) + -((J.ux 0 11)) + (J.ux 2 11) + (J.rInt 1 9)) * J.hω

private lemma uq_hr2Int_lin_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 9 = (-(2 : κ)) * (J.ux 0 11) + (2 : κ) * (J.ux 2 11) :=
  by simp only [uq_hr2Int_open_1_9 J hM, uq_hrInt_lin_1_9 J hM]; linear_combination ((2 : κ) * (J.ux 0 11) + (-(2 : κ)) * (J.ux 2 11)) * J.hω

private lemma uq_hcInt_lin_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 9 = (-(3 : κ)) * J.ω * (J.ux 0 11) + (3 : κ) * J.ω * (J.ux 2 11) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hrInt_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hrInt_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hrInt_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hrInt_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hrInt_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hrInt_1_6 J hM, uq_hr2Int_1_7 J hM, uq_hrInt_1_7 J hM, uq_hr2Int_1_8 J hM, uq_hrInt_1_8 J hM, uq_hr2Int_lin_1_9 J hM, uq_hrInt_lin_1_9 J hM]; linear_combination (-((J.ux 0 11)) + (J.ux 2 11)) * J.hω

private lemma uq_hfIntX_lin_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 1 9 = (2 : κ) * (J.ux 0 11) + (-(2 : κ)) * (J.ux 2 11) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hux_0_9 J hM, uq_hux_2_9 J hM, uq_hux_0_10 J hM, uq_hux_2_10 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_1_7 J hM, uq_hcInt_1_8 J hM, uq_hcInt_lin_1_9 J hM]; linear_combination ((-(3 : κ)) * (J.ux 0 11) + (3 : κ) * (J.ux 2 11)) * J.hω

private lemma uq_hsInt_lin_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 9 = (-(2 : κ)) * J.ω * (J.ux 1 11) + (2 : κ) * J.ω * (J.ux 2 11) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM, uq_huy_1_10 J hM, uq_huy_2_10 J hM, uq_huy_1_11 J hM, uq_huy_2_11 J hM]; ring

private lemma uq_hr2Int_open_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 9 = (-(2 : κ)) * J.ω * (J.rInt 2 9) + (-(2 : κ)) * (J.rInt 2 9) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM, uq_hrInt_2_2 J hM, uq_hrInt_2_3 J hM, uq_hrInt_2_4 J hM, uq_hrInt_2_5 J hM, uq_hrInt_2_6 J hM, uq_hrInt_2_7 J hM, uq_hrInt_2_8 J hM]; linear_combination ((2 : κ) * (J.rInt 2 9)) * J.hω

private lemma uq_hrInt_lin_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 9 = J.ω * (J.ux 1 11) + -(J.ω * (J.ux 2 11)) :=
  by have hrel := J.rInt_rel_eq 2 9 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_2_1 J hM, uq_hsInt_2_2 J hM, uq_hsInt_2_3 J hM, uq_hsInt_2_4 J hM, uq_hsInt_2_5 J hM, uq_hsInt_2_6 J hM, uq_hsInt_2_7 J hM, uq_hsInt_2_8 J hM, uq_hsInt_lin_2_9 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hr2Int_2_7 J hM, uq_hr2Int_2_8 J hM, uq_hr2Int_open_2_9 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + (-(J.ω ^ 2 * (J.rInt 2 9)) + -(J.ω * (J.ux 1 11)) + J.ω * (J.ux 2 11) + -(J.ω * (J.rInt 2 9)) + (J.rInt 2 9)) * J.hω

private lemma uq_hr2Int_lin_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 9 = (2 : κ) * (J.ux 1 11) + (-(2 : κ)) * (J.ux 2 11) :=
  by simp only [uq_hr2Int_open_2_9 J hM, uq_hrInt_lin_2_9 J hM]; linear_combination ((-(2 : κ)) * (J.ux 1 11) + (2 : κ) * (J.ux 2 11)) * J.hω

private lemma uq_hcInt_lin_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 9 = (-(3 : κ)) * J.ω * (J.ux 1 11) + (3 : κ) * J.ω * (J.ux 2 11) + (-(3 : κ)) * (J.ux 1 11) + (3 : κ) * (J.ux 2 11) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hrInt_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hrInt_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hrInt_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hrInt_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hrInt_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hrInt_2_6 J hM, uq_hr2Int_2_7 J hM, uq_hrInt_2_7 J hM, uq_hr2Int_2_8 J hM, uq_hrInt_2_8 J hM, uq_hr2Int_lin_2_9 J hM, uq_hrInt_lin_2_9 J hM]; linear_combination ((3 : κ) * (J.ux 1 11) + (-(3 : κ)) * (J.ux 2 11)) * J.hω

private lemma uq_hfIntX_lin_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 2 9 = (2 : κ) * (J.ux 1 11) + (-(2 : κ)) * (J.ux 2 11) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_2_7 J hM, uq_hcInt_2_8 J hM, uq_hcInt_lin_2_9 J hM]; linear_combination ((-(3 : κ)) * (J.ux 1 11) + (3 : κ) * (J.ux 2 11)) * J.hω

private lemma uq_hux_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 11 = ((63 : κ)⁻¹) * J.ω * J.y * J.x * J.o * (J.ε 0) + ((2 : κ) * (63 : κ)⁻¹) * J.y * J.x * J.o * (J.ε 0) :=
  by have hN := J.newton_ux_0 11 (by omega); have hS := J.hsum_ux 11; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_9 J hM, uq_hfIntX_lin_1_9 J hM, uq_hfIntX_lin_2_9 J hM, uq_hfExtX_0_5 J hM, uq_hfExtX_1_5 J hM, uq_hfExtX_2_5 J hM] at hN; linear_combination (((3 : κ) * (28 : κ)⁻¹)) * hN + ((-((63 : κ)⁻¹))) * hS

private lemma uq_hux_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 11 = ((63 : κ)⁻¹) * J.ω * J.y * J.x * J.o * (J.ε 0) + (-((63 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0) :=
  by have hN := J.newton_ux_1 11 (by omega); have hS := J.hsum_ux 11; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_9 J hM, uq_hfIntX_lin_1_9 J hM, uq_hfIntX_lin_2_9 J hM, uq_hfExtX_0_5 J hM, uq_hfExtX_1_5 J hM, uq_hfExtX_2_5 J hM] at hN; linear_combination (((3 : κ) * (28 : κ)⁻¹)) * hN + ((-((63 : κ)⁻¹))) * hS

private lemma uq_hux_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 11 = (-((2 : κ) * (63 : κ)⁻¹)) * J.ω * J.y * J.x * J.o * (J.ε 0) + (-((63 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0) :=
  by have hN := J.newton_ux_2 11 (by omega); have hS := J.hsum_ux 11; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_9 J hM, uq_hfIntX_lin_1_9 J hM, uq_hfIntX_lin_2_9 J hM, uq_hfExtX_0_5 J hM, uq_hfExtX_1_5 J hM, uq_hfExtX_2_5 J hM] at hN; linear_combination (((3 : κ) * (28 : κ)⁻¹)) * hN + ((-((63 : κ)⁻¹))) * hS

private lemma uq_hsInt_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 9 = (-((2 : κ) * (21 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [uq_hsInt_lin_0_9 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM]; ring

private lemma uq_hrInt_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 9 = ((21 : κ)⁻¹) * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [uq_hrInt_lin_0_9 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM]; ring

private lemma uq_hr2Int_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 9 = ((2 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_0_9 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM]; ring

private lemma uq_hcInt_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 9 = ((7 : κ)⁻¹) * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [uq_hcInt_lin_0_9 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM]; ring

private lemma uq_hsInt_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 9 = (-((2 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [uq_hsInt_lin_1_9 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM]; linear_combination ((-((2 : κ) * (21 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0)) * J.hω

private lemma uq_hrInt_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 9 = ((21 : κ)⁻¹) * J.ω * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [uq_hrInt_lin_1_9 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM]; linear_combination (((21 : κ)⁻¹) * J.y * J.x * J.o * (J.ε 0)) * J.hω

private lemma uq_hr2Int_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 9 = (-((2 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x * J.o * (J.ε 0) + (-((2 : κ) * (21 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_1_9 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM]; ring

private lemma uq_hcInt_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 9 = ((7 : κ)⁻¹) * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [uq_hcInt_lin_1_9 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM]; linear_combination ((-((7 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0)) * J.hω

private lemma uq_hsInt_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 9 = ((2 : κ) * (21 : κ)⁻¹) * J.ω * J.y * J.x * J.o * (J.ε 0) + ((2 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [uq_hsInt_lin_2_9 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM]; linear_combination ((-((2 : κ) * (21 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0)) * J.hω

private lemma uq_hrInt_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 9 = (-((21 : κ)⁻¹)) * J.ω * J.y * J.x * J.o * (J.ε 0) + (-((21 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [uq_hrInt_lin_2_9 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM]; linear_combination (((21 : κ)⁻¹) * J.y * J.x * J.o * (J.ε 0)) * J.hω

private lemma uq_hr2Int_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 9 = ((2 : κ) * (21 : κ)⁻¹) * J.ω * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_2_9 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM]; ring

private lemma uq_hcInt_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 9 = ((7 : κ)⁻¹) * J.y * J.x * J.o * (J.ε 0) :=
  by simp only [uq_hcInt_lin_2_9 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM]; linear_combination ((-((7 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0)) * J.hω

private lemma uq_hsExt_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 0 6 = ((6 : κ) * (7 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.pMode + (-((6 : κ) * (7 : κ)⁻¹)) * J.x * J.pMode ^ 2 + (-((4 : κ) * (3 : κ)⁻¹)) * J.pMode + J.o ^ 2 + (-((8 : κ) * (27 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_0_0 J hM, uq_huy_0_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_0_1 J hM, uq_huy_0_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_0_2 J hM, uq_huy_0_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_0_3 J hM, uq_huy_0_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_0_4 J hM, uq_huy_0_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_0_5 J hM, uq_huy_0_5 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_0_6 J hM, uq_huy_0_6 J hM]; linear_combination (J.o ^ 2 + (-((8 : κ) * (27 : κ)⁻¹)) * (J.ε 0)) * J.unit_sub_one

private lemma uq_hr2Ext_open_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 6 = (2 : κ) * (J.ε 0) * (J.rExt 0 6) + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode + ((2 : κ) * (9 : κ)⁻¹) * J.ω * J.x + (-((3 : κ)⁻¹)) * J.x ^ 3 + (-((4 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode + ((9 : κ)⁻¹) * J.x :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM, uq_hrExt_0_4 J hM, uq_hrExt_0_5 J hM]; linear_combination ((-((3 : κ)⁻¹)) * J.x ^ 3 * ((J.ε 0)) ^ 2 + ((9 : κ)⁻¹) * J.x * ((J.ε 0)) ^ 2) * J.hω + ((-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode + ((2 : κ) * (9 : κ)⁻¹) * J.ω * J.x + (-((3 : κ)⁻¹)) * J.x ^ 3 + (-((4 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode + ((9 : κ)⁻¹) * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 0 6 = (-((5 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + -(J.ω * J.x ^ 2 * J.pMode * (J.ε 0)) + (-((3 : κ) * (7 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((3 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((3 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + (-((5 : κ) * (18 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-(2 : κ)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((3 : κ) * (7 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((6 : κ)⁻¹) * J.x * (J.ε 0) + ((2 : κ) * (3 : κ)⁻¹) * J.pMode * (J.ε 0) + (-((2 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((4 : κ) * (27 : κ)⁻¹) :=
  by have hrel := J.rExt_rel_eq 0 6 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_0_0 J hM, uq_hsExt_0_1 J hM, uq_hsExt_0_2 J hM, uq_hsExt_0_3 J hM, uq_hsExt_0_4 J hM, uq_hsExt_0_5 J hM, uq_hsExt_0_6 J hM, uq_hr2Ext_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hr2Ext_0_4 J hM, uq_hr2Ext_0_5 J hM, uq_hr2Ext_open_0_6 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + ((-((4 : κ) * (9 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((2 : κ) * (9 : κ)⁻¹) * J.x * (J.ε 0)) * J.hω + (-((J.rExt 0 6)) + ((4 : κ) * (27 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 6 = (-((16 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((8 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode + (-((6 : κ) * (7 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 + ((8 : κ) * (9 : κ)⁻¹) * J.ω * J.x + ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.pMode + (-((8 : κ) * (9 : κ)⁻¹)) * J.x ^ 3 + (-((16 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode + ((6 : κ) * (7 : κ)⁻¹) * J.x * J.pMode ^ 2 + ((4 : κ) * (9 : κ)⁻¹) * J.x + ((4 : κ) * (3 : κ)⁻¹) * J.pMode + -(J.o ^ 2) + ((8 : κ) * (27 : κ)⁻¹) * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM, uq_hrExt_0_4 J hM, uq_hrExt_0_5 J hM, uq_hrExt_0_6 J hM]; linear_combination ((-((3 : κ)⁻¹)) * J.x ^ 3 * ((J.ε 0)) ^ 2 + ((9 : κ)⁻¹) * J.x * ((J.ε 0)) ^ 2) * J.hω + ((-((16 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((8 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode + (-((6 : κ) * (7 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 + ((8 : κ) * (9 : κ)⁻¹) * J.ω * J.x + ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.pMode + (-((8 : κ) * (9 : κ)⁻¹)) * J.x ^ 3 + (-((16 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode + ((6 : κ) * (7 : κ)⁻¹) * J.x * J.pMode ^ 2 + ((4 : κ) * (9 : κ)⁻¹) * J.x + ((4 : κ) * (3 : κ)⁻¹) * J.pMode + -(J.o ^ 2)) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 0 6 = (-((35 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + (-(5 : κ)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (3 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + J.ω * J.pMode * (J.ε 0) + (-((35 : κ) * (18 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-(10 : κ)) * J.x ^ 2 * J.pMode * (J.ε 0) + ((9 : κ) * (7 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (6 : κ)⁻¹) * J.x * (J.ε 0) + (2 : κ) * J.pMode * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((4 : κ) * (9 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_0_0 J hM, uq_hrExt_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hrExt_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hrExt_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hrExt_0_3 J hM, uq_hr2Ext_0_4 J hM, uq_hrExt_0_4 J hM, uq_hr2Ext_0_5 J hM, uq_hrExt_0_5 J hM, uq_hr2Ext_0_6 J hM, uq_hrExt_0_6 J hM]; linear_combination ((-((7 : κ) * (9 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((2 : κ) * (9 : κ)⁻¹) * J.x * (J.ε 0)) * J.hω + (((8 : κ) * (27 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtX_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 0 6 = (-((35 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 4 * (J.ε 0) + (-(5 : κ)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((10 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * (J.ε 0) + (3 : κ) * J.ω * J.x * J.pMode * (J.ε 0) + ((3 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-((3 : κ)⁻¹)) * J.ω * (J.ε 0) + (-((35 : κ) * (18 : κ)⁻¹)) * J.x ^ 4 * (J.ε 0) + (-(10 : κ)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((9 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + (6 : κ) * J.x * J.pMode * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.x * J.o ^ 2 * (J.ε 0) + ((8 : κ) * (27 : κ)⁻¹) * J.x + (-((3 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) + (-((6 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwx_1 J hM, uq_hux_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwx_2 J hM, uq_hux_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwx_3 J hM, uq_hux_0_3 J hM, uq_hcExt_0_3 J hM, uq_hwx_4 J hM, uq_hux_0_4 J hM, uq_hcExt_0_4 J hM, uq_hwx_5 J hM, uq_hux_0_5 J hM, uq_hcExt_0_5 J hM, uq_hwx_6 J hM, uq_hux_0_6 J hM, uq_hcExt_0_6 J hM]; linear_combination (((5 : κ) * (6 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + (-((6 : κ)⁻¹)) * (J.ε 0)) * J.hω + ((-((4 : κ) * (27 : κ)⁻¹)) * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtY_0_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 0 6 = (-((35 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 * (J.ε 0) + (-(5 : κ)) * J.ω * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * (J.ε 0) + J.ω * J.y * J.pMode * (J.ε 0) + (-((35 : κ) * (18 : κ)⁻¹)) * J.y * J.x ^ 3 * (J.ε 0) + (-(10 : κ)) * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + ((9 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (6 : κ)⁻¹) * J.y * J.x * (J.ε 0) + (2 : κ) * J.y * J.pMode * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.y * J.o ^ 2 * (J.ε 0) + ((8 : κ) * (27 : κ)⁻¹) * J.y :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwy_1 J hM, uq_huy_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwy_2 J hM, uq_huy_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwy_3 J hM, uq_huy_0_3 J hM, uq_hcExt_0_3 J hM, uq_hwy_4 J hM, uq_huy_0_4 J hM, uq_hcExt_0_4 J hM, uq_hwy_5 J hM, uq_huy_0_5 J hM, uq_hcExt_0_5 J hM, uq_hwy_6 J hM, uq_huy_0_6 J hM, uq_hcExt_0_6 J hM]; linear_combination ((-((4 : κ) * (27 : κ)⁻¹)) * J.y) * (J.eps_sq_sub_one 0)

private lemma uq_hsExt_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 1 6 = (-((12 : κ) * (7 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.pMode + (-((6 : κ) * (7 : κ)⁻¹)) * J.x * J.pMode ^ 2 + ((2 : κ) * (3 : κ)⁻¹) * J.pMode + J.o ^ 2 + (-((8 : κ) * (27 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_1_0 J hM, uq_huy_1_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_1_1 J hM, uq_huy_1_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_1_2 J hM, uq_huy_1_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_1_3 J hM, uq_huy_1_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_1_4 J hM, uq_huy_1_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_1_5 J hM, uq_huy_1_5 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_1_6 J hM, uq_huy_1_6 J hM]; linear_combination ((-((2 : κ) * (3 : κ)⁻¹)) * J.pMode) * J.hω + (J.o ^ 2 + (-((8 : κ) * (27 : κ)⁻¹)) * (J.ε 0)) * J.unit_sub_one

private lemma uq_hr2Ext_open_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 6 = (2 : κ) * (J.ε 0) * (J.rExt 1 6) + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 3 + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode + ((2 : κ) * (9 : κ)⁻¹) * J.ω * J.x + (-((3 : κ)⁻¹)) * J.x ^ 3 + ((2 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * J.pMode + ((9 : κ)⁻¹) * J.x :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM, uq_hrExt_1_4 J hM, uq_hrExt_1_5 J hM]; linear_combination (((3 : κ)⁻¹) * J.x ^ 3 * ((J.ε 0)) ^ 2 + (-((2 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * ((J.ε 0)) ^ 2 + (-((9 : κ)⁻¹)) * J.x * ((J.ε 0)) ^ 2) * J.hω + ((-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 3 + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode + ((2 : κ) * (9 : κ)⁻¹) * J.ω * J.x + (-((3 : κ)⁻¹)) * J.x ^ 3 + ((2 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * J.pMode + ((9 : κ)⁻¹) * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 1 6 = (-((5 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + (2 : κ) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((6 : κ) * (7 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((3 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-((5 : κ) * (18 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + J.x ^ 2 * J.pMode * (J.ε 0) + ((3 : κ) * (7 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((6 : κ)⁻¹) * J.x * (J.ε 0) + (-((3 : κ)⁻¹)) * J.pMode * (J.ε 0) + (-((2 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((4 : κ) * (27 : κ)⁻¹) :=
  by have hrel := J.rExt_rel_eq 1 6 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_1_0 J hM, uq_hsExt_1_1 J hM, uq_hsExt_1_2 J hM, uq_hsExt_1_3 J hM, uq_hsExt_1_4 J hM, uq_hsExt_1_5 J hM, uq_hsExt_1_6 J hM, uq_hr2Ext_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hr2Ext_1_4 J hM, uq_hr2Ext_1_5 J hM, uq_hr2Ext_open_1_6 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (((4 : κ) * (9 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((4 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2 : κ) * (9 : κ)⁻¹)) * J.x * (J.ε 0)) * J.hω + (-((J.rExt 1 6)) + ((4 : κ) * (27 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 6 = (-((16 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 3 + ((16 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode + ((12 : κ) * (7 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 + ((8 : κ) * (9 : κ)⁻¹) * J.ω * J.x + (-((4 : κ) * (3 : κ)⁻¹)) * J.ω * J.pMode + (-((8 : κ) * (9 : κ)⁻¹)) * J.x ^ 3 + ((8 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * J.pMode + ((6 : κ) * (7 : κ)⁻¹) * J.x * J.pMode ^ 2 + ((4 : κ) * (9 : κ)⁻¹) * J.x + (-((2 : κ) * (3 : κ)⁻¹)) * J.pMode + -(J.o ^ 2) + ((8 : κ) * (27 : κ)⁻¹) * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM, uq_hrExt_1_4 J hM, uq_hrExt_1_5 J hM, uq_hrExt_1_6 J hM]; linear_combination (((3 : κ)⁻¹) * J.x ^ 3 * ((J.ε 0)) ^ 2 + (-((2 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * ((J.ε 0)) ^ 2 + (-((9 : κ)⁻¹)) * J.x * ((J.ε 0)) ^ 2) * J.hω + ((-((16 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 3 + ((16 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode + ((12 : κ) * (7 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 + ((8 : κ) * (9 : κ)⁻¹) * J.ω * J.x + (-((4 : κ) * (3 : κ)⁻¹)) * J.ω * J.pMode + (-((8 : κ) * (9 : κ)⁻¹)) * J.x ^ 3 + ((8 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * J.pMode + ((6 : κ) * (7 : κ)⁻¹) * J.x * J.pMode ^ 2 + ((4 : κ) * (9 : κ)⁻¹) * J.x + (-((2 : κ) * (3 : κ)⁻¹)) * J.pMode + -(J.o ^ 2)) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 1 6 = (-((35 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + (10 : κ) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((18 : κ) * (7 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (3 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-(2 : κ)) * J.ω * J.pMode * (J.ε 0) + (-((35 : κ) * (18 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (5 : κ) * J.x ^ 2 * J.pMode * (J.ε 0) + ((9 : κ) * (7 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (6 : κ)⁻¹) * J.x * (J.ε 0) + -(J.pMode * (J.ε 0)) + (-((3 : κ) * (2 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((4 : κ) * (9 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_1_0 J hM, uq_hrExt_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hrExt_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hrExt_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hrExt_1_3 J hM, uq_hr2Ext_1_4 J hM, uq_hrExt_1_4 J hM, uq_hr2Ext_1_5 J hM, uq_hrExt_1_5 J hM, uq_hr2Ext_1_6 J hM, uq_hrExt_1_6 J hM]; linear_combination (((7 : κ) * (9 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((4 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2 : κ) * (9 : κ)⁻¹)) * J.x * (J.ε 0)) * J.hω + (((8 : κ) * (27 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtX_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 1 6 = (-((35 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 4 * (J.ε 0) + (10 : κ) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((18 : κ) * (7 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((10 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * (J.ε 0) + (-(6 : κ)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((6 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-((3 : κ)⁻¹)) * J.ω * (J.ε 0) + (-((35 : κ) * (18 : κ)⁻¹)) * J.x ^ 4 * (J.ε 0) + (5 : κ) * J.x ^ 3 * J.pMode * (J.ε 0) + ((9 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + (-(3 : κ)) * J.x * J.pMode * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.x * J.o ^ 2 * (J.ε 0) + ((8 : κ) * (27 : κ)⁻¹) * J.x + (-((3 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) + (-((6 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwx_1 J hM, uq_hux_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwx_2 J hM, uq_hux_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwx_3 J hM, uq_hux_1_3 J hM, uq_hcExt_1_3 J hM, uq_hwx_4 J hM, uq_hux_1_4 J hM, uq_hcExt_1_4 J hM, uq_hwx_5 J hM, uq_hux_1_5 J hM, uq_hcExt_1_5 J hM, uq_hwx_6 J hM, uq_hux_1_6 J hM, uq_hcExt_1_6 J hM]; linear_combination ((-((5 : κ) * (6 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (2 : κ) * J.x * J.pMode * (J.ε 0) + ((6 : κ)⁻¹) * (J.ε 0)) * J.hω + ((-((4 : κ) * (27 : κ)⁻¹)) * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtY_1_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 1 6 = (-((35 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 * (J.ε 0) + (10 : κ) * J.ω * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + ((18 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * (J.ε 0) + (-(2 : κ)) * J.ω * J.y * J.pMode * (J.ε 0) + (-((35 : κ) * (18 : κ)⁻¹)) * J.y * J.x ^ 3 * (J.ε 0) + (5 : κ) * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + ((9 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (6 : κ)⁻¹) * J.y * J.x * (J.ε 0) + -(J.y * J.pMode * (J.ε 0)) + (-((3 : κ) * (2 : κ)⁻¹)) * J.y * J.o ^ 2 * (J.ε 0) + ((8 : κ) * (27 : κ)⁻¹) * J.y :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwy_1 J hM, uq_huy_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwy_2 J hM, uq_huy_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwy_3 J hM, uq_huy_1_3 J hM, uq_hcExt_1_3 J hM, uq_hwy_4 J hM, uq_huy_1_4 J hM, uq_hcExt_1_4 J hM, uq_hwy_5 J hM, uq_huy_1_5 J hM, uq_hcExt_1_5 J hM, uq_hwy_6 J hM, uq_huy_1_6 J hM, uq_hcExt_1_6 J hM]; linear_combination ((-((4 : κ) * (27 : κ)⁻¹)) * J.y) * (J.eps_sq_sub_one 0)

private lemma uq_hsExt_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 2 6 = ((6 : κ) * (7 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.pMode + ((12 : κ) * (7 : κ)⁻¹) * J.x * J.pMode ^ 2 + ((2 : κ) * (3 : κ)⁻¹) * J.pMode + J.o ^ 2 + (-((8 : κ) * (27 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_2_0 J hM, uq_huy_2_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_2_1 J hM, uq_huy_2_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_2_2 J hM, uq_huy_2_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_2_3 J hM, uq_huy_2_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_2_4 J hM, uq_huy_2_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_2_5 J hM, uq_huy_2_5 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_2_6 J hM, uq_huy_2_6 J hM]; linear_combination ((-((4 : κ) * (3 : κ)⁻¹)) * J.pMode) * J.hω + (J.o ^ 2 + (-((8 : κ) * (27 : κ)⁻¹)) * (J.ε 0)) * J.unit_sub_one

private lemma uq_hr2Ext_open_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 6 = (2 : κ) * (J.ε 0) * (J.rExt 2 6) + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode + ((2 : κ) * (9 : κ)⁻¹) * J.ω * J.x + (-((3 : κ)⁻¹)) * J.x ^ 3 + ((2 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * J.pMode + ((9 : κ)⁻¹) * J.x :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM, uq_hrExt_2_4 J hM, uq_hrExt_2_5 J hM]; linear_combination ((-((4 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * ((J.ε 0)) ^ 2) * J.hω + ((-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode + ((2 : κ) * (9 : κ)⁻¹) * J.ω * J.x + (-((3 : κ)⁻¹)) * J.x ^ 3 + ((2 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * J.pMode + ((9 : κ)⁻¹) * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 2 6 = (-((5 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + -(J.ω * J.x ^ 2 * J.pMode * (J.ε 0)) + (-((3 : κ) * (7 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((3 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((3 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + (-((5 : κ) * (18 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + J.x ^ 2 * J.pMode * (J.ε 0) + (-((6 : κ) * (7 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((6 : κ)⁻¹) * J.x * (J.ε 0) + (-((3 : κ)⁻¹)) * J.pMode * (J.ε 0) + (-((2 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((4 : κ) * (27 : κ)⁻¹) :=
  by have hrel := J.rExt_rel_eq 2 6 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_2_0 J hM, uq_hsExt_2_1 J hM, uq_hsExt_2_2 J hM, uq_hsExt_2_3 J hM, uq_hsExt_2_4 J hM, uq_hsExt_2_5 J hM, uq_hsExt_2_6 J hM, uq_hr2Ext_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hr2Ext_2_4 J hM, uq_hr2Ext_2_5 J hM, uq_hr2Ext_open_2_6 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + ((-((8 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0)) * J.hω + (-((J.rExt 2 6)) + ((4 : κ) * (27 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 6 = (-((16 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((8 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode + (-((6 : κ) * (7 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 + ((8 : κ) * (9 : κ)⁻¹) * J.ω * J.x + ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.pMode + (-((8 : κ) * (9 : κ)⁻¹)) * J.x ^ 3 + ((8 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * J.pMode + (-((12 : κ) * (7 : κ)⁻¹)) * J.x * J.pMode ^ 2 + ((4 : κ) * (9 : κ)⁻¹) * J.x + (-((2 : κ) * (3 : κ)⁻¹)) * J.pMode + -(J.o ^ 2) + ((8 : κ) * (27 : κ)⁻¹) * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM, uq_hrExt_2_4 J hM, uq_hrExt_2_5 J hM, uq_hrExt_2_6 J hM]; linear_combination ((-((4 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * ((J.ε 0)) ^ 2) * J.hω + ((-((16 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((8 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode + (-((6 : κ) * (7 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 + ((8 : κ) * (9 : κ)⁻¹) * J.ω * J.x + ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.pMode + (-((8 : κ) * (9 : κ)⁻¹)) * J.x ^ 3 + ((8 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * J.pMode + (-((12 : κ) * (7 : κ)⁻¹)) * J.x * J.pMode ^ 2 + ((4 : κ) * (9 : κ)⁻¹) * J.x + (-((2 : κ) * (3 : κ)⁻¹)) * J.pMode + -(J.o ^ 2)) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 2 6 = (-((35 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + (-(5 : κ)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (3 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + J.ω * J.pMode * (J.ε 0) + (-((35 : κ) * (18 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (5 : κ) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((18 : κ) * (7 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (6 : κ)⁻¹) * J.x * (J.ε 0) + -(J.pMode * (J.ε 0)) + (-((3 : κ) * (2 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((4 : κ) * (9 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_2_0 J hM, uq_hrExt_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hrExt_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hrExt_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hrExt_2_3 J hM, uq_hr2Ext_2_4 J hM, uq_hrExt_2_4 J hM, uq_hr2Ext_2_5 J hM, uq_hrExt_2_5 J hM, uq_hr2Ext_2_6 J hM, uq_hrExt_2_6 J hM]; linear_combination ((-((8 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0)) * J.hω + (((8 : κ) * (27 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtX_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 2 6 = (-((35 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 4 * (J.ε 0) + (-(5 : κ)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((10 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * (J.ε 0) + (3 : κ) * J.ω * J.x * J.pMode * (J.ε 0) + ((3 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-((3 : κ)⁻¹)) * J.ω * (J.ε 0) + (-((35 : κ) * (18 : κ)⁻¹)) * J.x ^ 4 * (J.ε 0) + (5 : κ) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((18 : κ) * (7 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + (-(3 : κ)) * J.x * J.pMode * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.x * J.o ^ 2 * (J.ε 0) + ((8 : κ) * (27 : κ)⁻¹) * J.x + ((6 : κ) * (7 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) + (-((6 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwx_1 J hM, uq_hux_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwx_2 J hM, uq_hux_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwx_3 J hM, uq_hux_2_3 J hM, uq_hcExt_2_3 J hM, uq_hwx_4 J hM, uq_hux_2_4 J hM, uq_hcExt_2_4 J hM, uq_hwx_5 J hM, uq_hux_2_5 J hM, uq_hcExt_2_5 J hM, uq_hwx_6 J hM, uq_hux_2_6 J hM, uq_hcExt_2_6 J hM]; linear_combination ((4 : κ) * J.x * J.pMode * (J.ε 0)) * J.hω + ((-((4 : κ) * (27 : κ)⁻¹)) * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtY_2_6 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 2 6 = (-((35 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 * (J.ε 0) + (-(5 : κ)) * J.ω * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * (J.ε 0) + J.ω * J.y * J.pMode * (J.ε 0) + (-((35 : κ) * (18 : κ)⁻¹)) * J.y * J.x ^ 3 * (J.ε 0) + (5 : κ) * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + (-((18 : κ) * (7 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (6 : κ)⁻¹) * J.y * J.x * (J.ε 0) + -(J.y * J.pMode * (J.ε 0)) + (-((3 : κ) * (2 : κ)⁻¹)) * J.y * J.o ^ 2 * (J.ε 0) + ((8 : κ) * (27 : κ)⁻¹) * J.y :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwy_1 J hM, uq_huy_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwy_2 J hM, uq_huy_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwy_3 J hM, uq_huy_2_3 J hM, uq_hcExt_2_3 J hM, uq_hwy_4 J hM, uq_huy_2_4 J hM, uq_hcExt_2_4 J hM, uq_hwy_5 J hM, uq_huy_2_5 J hM, uq_hcExt_2_5 J hM, uq_hwy_6 J hM, uq_huy_2_6 J hM, uq_hcExt_2_6 J hM]; linear_combination ((-((4 : κ) * (27 : κ)⁻¹)) * J.y) * (J.eps_sq_sub_one 0)

private lemma uq_hwx_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 12 = ((70 : κ) * (729 : κ)⁻¹) * J.ω * J.x ^ 4 * (J.ε 0) + (-((20 : κ) * (243 : κ)⁻¹)) * J.ω * J.x ^ 2 * (J.ε 0) + ((2 : κ) * (243 : κ)⁻¹) * J.ω * (J.ε 0) + ((35 : κ) * (729 : κ)⁻¹) * J.x ^ 4 * (J.ε 0) + (-((10 : κ) * (243 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + ((27 : κ)⁻¹) * J.x * J.o ^ 2 * (J.ε 0) + (-((16 : κ) * (2187 : κ)⁻¹)) * J.x + ((243 : κ)⁻¹) * (J.ε 0) :=
  by have hN := J.newton_wx 12 (by omega); simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.cast_ofNat, uq_hfExtX_0_6 J hM, uq_hfExtX_1_6 J hM, uq_hfExtX_2_6 J hM] at hN; linear_combination (((12 : κ)⁻¹)) * hN

private lemma uq_hwy_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 12 = ((70 : κ) * (729 : κ)⁻¹) * J.ω * J.y * J.x ^ 3 * (J.ε 0) + (-((10 : κ) * (243 : κ)⁻¹)) * J.ω * J.y * J.x * (J.ε 0) + ((35 : κ) * (729 : κ)⁻¹) * J.y * J.x ^ 3 * (J.ε 0) + (-((5 : κ) * (243 : κ)⁻¹)) * J.y * J.x * (J.ε 0) + ((27 : κ)⁻¹) * J.y * J.o ^ 2 * (J.ε 0) + (-((16 : κ) * (2187 : κ)⁻¹)) * J.y :=
  by have hN := J.newton_wy 12 (by omega); simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.cast_ofNat, uq_hfExtY_0_6 J hM, uq_hfExtY_1_6 J hM, uq_hfExtY_2_6 J hM] at hN; linear_combination (((12 : κ)⁻¹)) * hN

private lemma uq_hfIntY_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 10 = (J.uy 1 12) + -((J.uy 0 12)) + (-((5 : κ) * (24 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + (-((37 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + ((24 : κ)⁻¹) * J.ω * J.y * J.pMode * (J.ε 0) + (-((5 : κ) * (24 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + ((24 : κ)⁻¹) * J.y * J.pMode * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM, uq_huy_0_10 J hM, uq_huy_1_10 J hM, uq_huy_0_11 J hM, uq_huy_1_11 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_0_7 J hM, uq_hcInt_0_8 J hM, uq_hcInt_0_9 J hM, sub_self, zero_mul]; linear_combination (((5 : κ) * (36 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2 : κ) * (21 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + (-((36 : κ)⁻¹)) * J.y * J.pMode * (J.ε 0)) * J.hω

private lemma uq_hfIntY_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 10 = (J.uy 2 12) + -((J.uy 0 12)) + (-((5 : κ) * (24 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + ((37 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + ((24 : κ)⁻¹) * J.y * J.pMode * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM, uq_huy_0_10 J hM, uq_huy_2_10 J hM, uq_huy_0_11 J hM, uq_huy_2_11 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_1_7 J hM, uq_hcInt_1_8 J hM, uq_hcInt_1_9 J hM, sub_self, zero_mul]; linear_combination (((5 : κ) * (72 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + (-((139 : κ) * (147 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + (-((72 : κ)⁻¹)) * J.y * J.pMode * (J.ε 0)) * J.hω

private lemma uq_hfIntY_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 10 = (J.uy 2 12) + -((J.uy 1 12)) + ((5 : κ) * (24 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + ((37 : κ) * (49 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + (-((24 : κ)⁻¹)) * J.ω * J.y * J.pMode * (J.ε 0) + ((37 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM, uq_huy_1_10 J hM, uq_huy_2_10 J hM, uq_huy_1_11 J hM, uq_huy_2_11 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_2_7 J hM, uq_hcInt_2_8 J hM, uq_hcInt_2_9 J hM, sub_self, zero_mul]; linear_combination ((-((5 : κ) * (72 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + (-((125 : κ) * (147 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + ((72 : κ)⁻¹) * J.y * J.pMode * (J.ε 0)) * J.hω

private lemma uq_huy_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 12 = (-((25 : κ) * (792 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + (-((20 : κ) * (1617 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (792 : κ)⁻¹) * J.ω * J.y * J.pMode * (J.ε 0) + (-((25 : κ) * (396 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + ((20 : κ) * (1617 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (396 : κ)⁻¹) * J.y * J.pMode * (J.ε 0) :=
  by have hN := J.newton_uy_0 12 (by omega); have hS := J.hsum_uy 12; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_10 J hM, uq_hfIntY_1_10 J hM, uq_hfIntY_2_10 J hM, uq_hfExtY_0_6 J hM, uq_hfExtY_1_6 J hM, uq_hfExtY_2_6 J hM] at hN; linear_combination (((9 : κ) * (110 : κ)⁻¹)) * hN + (((165 : κ)⁻¹)) * hS

private lemma uq_huy_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 12 = ((25 : κ) * (396 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + ((40 : κ) * (1617 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + (-((5 : κ) * (396 : κ)⁻¹)) * J.ω * J.y * J.pMode * (J.ε 0) + ((25 : κ) * (792 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + ((20 : κ) * (1617 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + (-((5 : κ) * (792 : κ)⁻¹)) * J.y * J.pMode * (J.ε 0) :=
  by have hN := J.newton_uy_1 12 (by omega); have hS := J.hsum_uy 12; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_10 J hM, uq_hfIntY_1_10 J hM, uq_hfIntY_2_10 J hM, uq_hfExtY_0_6 J hM, uq_hfExtY_1_6 J hM, uq_hfExtY_2_6 J hM] at hN; linear_combination (((9 : κ) * (110 : κ)⁻¹)) * hN + (((165 : κ)⁻¹)) * hS

private lemma uq_huy_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 12 = (-((25 : κ) * (792 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + (-((20 : κ) * (1617 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (792 : κ)⁻¹) * J.ω * J.y * J.pMode * (J.ε 0) + ((25 : κ) * (792 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * (J.ε 0) + (-((40 : κ) * (1617 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * (J.ε 0) + (-((5 : κ) * (792 : κ)⁻¹)) * J.y * J.pMode * (J.ε 0) :=
  by have hN := J.newton_uy_2 12 (by omega); have hS := J.hsum_uy 12; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_10 J hM, uq_hfIntY_1_10 J hM, uq_hfIntY_2_10 J hM, uq_hfExtY_0_6 J hM, uq_hfExtY_1_6 J hM, uq_hfExtY_2_6 J hM] at hN; linear_combination (((9 : κ) * (110 : κ)⁻¹)) * hN + (((165 : κ)⁻¹)) * hS

private lemma uq_hsInt_lin_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 10 = ((5 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((5 : κ) * (231 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((11 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((758 : κ) * (77 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((5 : κ) * (693 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (33 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((1516 : κ) * (77 : κ)⁻¹)) * J.pMode ^ 5 + (-(2 : κ)) * (J.ux 0 12) + (2 : κ) * (J.ux 1 12) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM, uq_huy_0_10 J hM, uq_huy_1_10 J hM, uq_huy_0_11 J hM, uq_huy_1_11 J hM, uq_huy_0_12 J hM, uq_huy_1_12 J hM]; linear_combination ((-((10 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((4 : κ) * (99 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((2 : κ) * (33 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((6824 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + (-((4 : κ) * (297 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hr2Int_open_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 10 = (2 : κ) * (J.rInt 0 10) + ((5 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((236 : κ) * (231 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((11 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((65630 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((236 : κ) * (693 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (33 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((131260 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM, uq_hrInt_0_2 J hM, uq_hrInt_0_3 J hM, uq_hrInt_0_4 J hM, uq_hrInt_0_5 J hM, uq_hrInt_0_6 J hM, uq_hrInt_0_7 J hM, uq_hrInt_0_8 J hM, uq_hrInt_0_9 J hM]; linear_combination ((-((10 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((2 : κ) * (11 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((2 : κ) * (33 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((96430 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + ((2 : κ) * (33 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hrInt_lin_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 10 = ((5 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((241 : κ) * (462 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((11 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((26459 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((241 : κ) * (1386 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (33 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((52918 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + (J.ux 0 12) + -((J.ux 1 12)) :=
  by have hrel := J.rInt_rel_eq 0 10 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_0_1 J hM, uq_hsInt_0_2 J hM, uq_hsInt_0_3 J hM, uq_hsInt_0_4 J hM, uq_hsInt_0_5 J hM, uq_hsInt_0_6 J hM, uq_hsInt_0_7 J hM, uq_hsInt_0_8 J hM, uq_hsInt_0_9 J hM, uq_hsInt_lin_0_10 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hr2Int_0_7 J hM, uq_hr2Int_0_8 J hM, uq_hr2Int_0_9 J hM, uq_hr2Int_open_0_10 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel + ((-((20 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((14 : κ) * (99 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((4 : κ) * (33 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((58209 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + ((14 : κ) * (297 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hr2Int_lin_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 10 = ((5 : κ) * (11 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((159 : κ) * (77 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((3 : κ) * (11 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((118548 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((53 : κ) * (77 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (11 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((3 : κ) * (11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((237096 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + (2 : κ) * (J.ux 0 12) + (-(2 : κ)) * (J.ux 1 12) :=
  by simp only [uq_hr2Int_open_0_10 J hM, uq_hrInt_lin_0_10 J hM]; ring

private lemma uq_hcInt_lin_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 10 = ((10 : κ) * (11 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((395 : κ) * (77 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((6 : κ) * (11 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((338307 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((395 : κ) * (231 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((10 : κ) * (11 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((6 : κ) * (11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((676614 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + (3 : κ) * (J.ux 0 12) + (-(3 : κ)) * (J.ux 1 12) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hrInt_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hrInt_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hrInt_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hrInt_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hrInt_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hrInt_0_6 J hM, uq_hr2Int_0_7 J hM, uq_hrInt_0_7 J hM, uq_hr2Int_0_8 J hM, uq_hrInt_0_8 J hM, uq_hr2Int_0_9 J hM, uq_hrInt_0_9 J hM, uq_hr2Int_lin_0_10 J hM, uq_hrInt_lin_0_10 J hM]; linear_combination ((-((20 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((47 : κ) * (99 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((4 : κ) * (33 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((285480 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + ((47 : κ) * (297 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hfIntX_lin_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 0 10 = ((5 : κ) * (11 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((159 : κ) * (77 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((3 : κ) * (11 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((118548 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((53 : κ) * (77 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (11 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((3 : κ) * (11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((237096 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + (2 : κ) * (J.ux 0 12) + (-(2 : κ)) * (J.ux 1 12) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_0_7 J hM, uq_hcInt_0_8 J hM, uq_hcInt_0_9 J hM, uq_hcInt_lin_0_10 J hM]; linear_combination (((10 : κ) * (33 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((6 : κ) * (11 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((2 : κ) * (11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((266421 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + (-((2 : κ) * (11 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hsInt_lin_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 10 = ((5 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((5 : κ) * (231 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((11 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((758 : κ) * (77 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + ((5 : κ) * (693 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-(2 : κ)) * J.ω * (J.ux 0 12) + (2 : κ) * J.ω * (J.ux 2 12) + ((5 : κ) * (33 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((5 : κ) * (231 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((758 : κ) * (77 : κ)⁻¹) * J.pMode ^ 5 + ((5 : κ) * (693 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) + (-(2 : κ)) * (J.ux 0 12) + (2 : κ) * (J.ux 2 12) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hux_0_9 J hM, uq_hux_2_9 J hM, uq_hux_0_10 J hM, uq_hux_2_10 J hM, uq_hux_0_11 J hM, uq_hux_2_11 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM, uq_huy_0_10 J hM, uq_huy_2_10 J hM, uq_huy_0_11 J hM, uq_huy_2_11 J hM, uq_huy_0_12 J hM, uq_huy_2_12 J hM]; linear_combination (((5 : κ) * (99 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((4 : κ) * (99 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((33 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((3788 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + (-((4 : κ) * (297 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hr2Int_open_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 10 = (2 : κ) * J.ω * (J.rInt 1 10) + ((131260 : κ) * (539 : κ)⁻¹) * J.ω * J.pMode ^ 5 + (-((5 : κ) * (33 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((236 : κ) * (231 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((11 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((65630 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + (-((236 : κ) * (693 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM, uq_hrInt_1_2 J hM, uq_hrInt_1_3 J hM, uq_hrInt_1_4 J hM, uq_hrInt_1_5 J hM, uq_hrInt_1_6 J hM, uq_hrInt_1_7 J hM, uq_hrInt_1_8 J hM, uq_hrInt_1_9 J hM]; linear_combination (((20 : κ) * (99 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((278 : κ) * (231 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((4 : κ) * (33 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((400 : κ) * (7 : κ)⁻¹) * J.pMode ^ 5 + ((278 : κ) * (693 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hrInt_lin_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 10 = ((5 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((241 : κ) * (462 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((11 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((26459 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + ((241 : κ) * (1386 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + J.ω * (J.ux 0 12) + -(J.ω * (J.ux 2 12)) + ((5 : κ) * (33 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((241 : κ) * (462 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((26459 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + ((241 : κ) * (1386 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) + (J.ux 0 12) + -((J.ux 2 12)) :=
  by have hrel := J.rInt_rel_eq 1 10 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_1_1 J hM, uq_hsInt_1_2 J hM, uq_hsInt_1_3 J hM, uq_hsInt_1_4 J hM, uq_hsInt_1_5 J hM, uq_hsInt_1_6 J hM, uq_hsInt_1_7 J hM, uq_hsInt_1_8 J hM, uq_hsInt_1_9 J hM, uq_hsInt_lin_1_10 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hr2Int_1_7 J hM, uq_hr2Int_1_8 J hM, uq_hr2Int_1_9 J hM, uq_hr2Int_open_1_10 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + ((-((25 : κ) * (198 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((172 : κ) * (693 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (66 : κ)⁻¹) * J.ω * J.x * J.pMode * (J.ε 0) + ((61767 : κ) * (539 : κ)⁻¹) * J.ω * J.pMode ^ 5 + (-((172 : κ) * (2079 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + -(J.ω * (J.ux 0 12)) + J.ω * (J.ux 2 12) + -(J.ω * (J.rInt 1 10)) + (-((5 : κ) * (33 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((241 : κ) * (462 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((11 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + (-((26459 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + (-((241 : κ) * (1386 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) + -((J.ux 0 12)) + (J.ux 2 12) + (J.rInt 1 10)) * J.hω

private lemma uq_hr2Int_lin_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 10 = ((237096 : κ) * (539 : κ)⁻¹) * J.ω * J.pMode ^ 5 + (-((5 : κ) * (11 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((159 : κ) * (77 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((3 : κ) * (11 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((118548 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + (-((53 : κ) * (77 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) + (-(2 : κ)) * (J.ux 0 12) + (2 : κ) * (J.ux 2 12) :=
  by simp only [uq_hr2Int_open_1_10 J hM, uq_hrInt_lin_1_10 J hM]; linear_combination (((10 : κ) * (33 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((241 : κ) * (231 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((2 : κ) * (11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((52918 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + ((241 : κ) * (693 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) + (2 : κ) * (J.ux 0 12) + (-(2 : κ)) * (J.ux 2 12)) * J.hω

private lemma uq_hcInt_lin_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 10 = (-((10 : κ) * (11 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((395 : κ) * (77 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((6 : κ) * (11 : κ)⁻¹) * J.ω * J.x * J.pMode * (J.ε 0) + (-((338307 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((395 : κ) * (231 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-(3 : κ)) * J.ω * (J.ux 0 12) + (3 : κ) * J.ω * (J.ux 2 12) + (-((676614 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hrInt_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hrInt_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hrInt_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hrInt_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hrInt_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hrInt_1_6 J hM, uq_hr2Int_1_7 J hM, uq_hrInt_1_7 J hM, uq_hr2Int_1_8 J hM, uq_hrInt_1_8 J hM, uq_hr2Int_1_9 J hM, uq_hrInt_1_9 J hM, uq_hr2Int_lin_1_10 J hM, uq_hrInt_lin_1_10 J hM]; linear_combination ((-((35 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((2699 : κ) * (1386 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (33 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((446735 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + (-((2699 : κ) * (4158 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) + -((J.ux 0 12)) + (J.ux 2 12)) * J.hω

private lemma uq_hfIntX_lin_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 1 10 = (-((237096 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + ((5 : κ) * (11 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((159 : κ) * (77 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((3 : κ) * (11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((118548 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + ((53 : κ) * (77 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) + (2 : κ) * (J.ux 0 12) + (-(2 : κ)) * (J.ux 2 12) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hux_0_9 J hM, uq_hux_2_9 J hM, uq_hux_0_10 J hM, uq_hux_2_10 J hM, uq_hux_0_11 J hM, uq_hux_2_11 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_1_7 J hM, uq_hcInt_1_8 J hM, uq_hcInt_1_9 J hM, uq_hcInt_lin_1_10 J hM]; linear_combination ((-((25 : κ) * (33 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((519 : κ) * (154 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (11 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + (-((189477 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + (-((173 : κ) * (154 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) + (-(3 : κ)) * (J.ux 0 12) + (3 : κ) * (J.ux 2 12)) * J.hω

private lemma uq_hsInt_lin_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 10 = ((5 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((11 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + ((1516 : κ) * (77 : κ)⁻¹) * J.ω * J.pMode ^ 5 + (-(2 : κ)) * J.ω * (J.ux 1 12) + (2 : κ) * J.ω * (J.ux 2 12) + ((5 : κ) * (33 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((5 : κ) * (231 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((758 : κ) * (77 : κ)⁻¹) * J.pMode ^ 5 + (-((5 : κ) * (693 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM, uq_huy_1_10 J hM, uq_huy_2_10 J hM, uq_huy_1_11 J hM, uq_huy_2_11 J hM, uq_huy_1_12 J hM, uq_huy_2_12 J hM]; linear_combination ((-((10 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((13 : κ) * (693 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((2 : κ) * (33 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((138 : κ) * (49 : κ)⁻¹) * J.pMode ^ 5 + (-((13 : κ) * (2079 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hr2Int_open_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 10 = (-(2 : κ)) * J.ω * (J.rInt 2 10) + (-(2 : κ)) * (J.rInt 2 10) + (-((5 : κ) * (33 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((236 : κ) * (231 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((11 : κ)⁻¹) * J.ω * J.x * J.pMode * (J.ε 0) + (-((65630 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + ((236 : κ) * (693 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-((236 : κ) * (231 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((65630 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + ((236 : κ) * (693 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM, uq_hrInt_2_2 J hM, uq_hrInt_2_3 J hM, uq_hrInt_2_4 J hM, uq_hrInt_2_5 J hM, uq_hrInt_2_6 J hM, uq_hrInt_2_7 J hM, uq_hrInt_2_8 J hM, uq_hrInt_2_9 J hM]; linear_combination ((-((10 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((2 : κ) * (11 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((2 : κ) * (33 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + (-((34830 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + ((2 : κ) * (33 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) + (2 : κ) * (J.rInt 2 10)) * J.hω

private lemma uq_hrInt_lin_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 10 = ((5 : κ) * (33 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((11 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + ((52918 : κ) * (539 : κ)⁻¹) * J.ω * J.pMode ^ 5 + J.ω * (J.ux 1 12) + -(J.ω * (J.ux 2 12)) + ((5 : κ) * (33 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((241 : κ) * (462 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((11 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((26459 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + (-((241 : κ) * (1386 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) :=
  by have hrel := J.rInt_rel_eq 2 10 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_2_1 J hM, uq_hsInt_2_2 J hM, uq_hsInt_2_3 J hM, uq_hsInt_2_4 J hM, uq_hsInt_2_5 J hM, uq_hsInt_2_6 J hM, uq_hsInt_2_7 J hM, uq_hsInt_2_8 J hM, uq_hsInt_2_9 J hM, uq_hsInt_lin_2_10 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hr2Int_2_7 J hM, uq_hr2Int_2_8 J hM, uq_hr2Int_2_9 J hM, uq_hr2Int_open_2_10 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + ((-((5 : κ) * (66 : κ)⁻¹)) * J.ω ^ 2 * J.x ^ 3 * J.pMode * (J.ε 0) + (-((118 : κ) * (231 : κ)⁻¹)) * J.ω ^ 2 * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((22 : κ)⁻¹) * J.ω ^ 2 * J.x * J.pMode * (J.ε 0) + (-((32815 : κ) * (539 : κ)⁻¹)) * J.ω ^ 2 * J.pMode ^ 5 + ((118 : κ) * (693 : κ)⁻¹) * J.ω ^ 2 * J.pMode ^ 2 * (J.ε 0) + -(J.ω ^ 2 * (J.rInt 2 10)) + (-((35 : κ) * (198 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((181 : κ) * (126 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (66 : κ)⁻¹) * J.ω * J.x * J.pMode * (J.ε 0) + ((40599 : κ) * (539 : κ)⁻¹) * J.ω * J.pMode ^ 5 + ((181 : κ) * (378 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + -(J.ω * (J.ux 1 12)) + J.ω * (J.ux 2 12) + -(J.ω * (J.rInt 2 10)) + (-((10 : κ) * (99 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((1003 : κ) * (693 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((2 : κ) * (33 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((99873 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + ((1003 : κ) * (2079 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) + (J.rInt 2 10)) * J.hω

private lemma uq_hr2Int_lin_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 10 = (-((5 : κ) * (11 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((159 : κ) * (77 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((3 : κ) * (11 : κ)⁻¹) * J.ω * J.x * J.pMode * (J.ε 0) + (-((118548 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + ((53 : κ) * (77 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-((159 : κ) * (77 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((118548 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + ((53 : κ) * (77 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) + (2 : κ) * (J.ux 1 12) + (-(2 : κ)) * (J.ux 2 12) :=
  by simp only [uq_hr2Int_open_2_10 J hM, uq_hrInt_lin_2_10 J hM]; linear_combination ((-((10 : κ) * (33 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((2 : κ) * (11 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + (-((105836 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + (-(2 : κ)) * (J.ux 1 12) + (2 : κ) * (J.ux 2 12)) * J.hω

private lemma uq_hcInt_lin_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 10 = ((395 : κ) * (77 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((338307 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((395 : κ) * (231 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-(3 : κ)) * J.ω * (J.ux 1 12) + (3 : κ) * J.ω * (J.ux 2 12) + (-((10 : κ) * (11 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((6 : κ) * (11 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + (-((676614 : κ) * (539 : κ)⁻¹)) * J.pMode ^ 5 + (-(3 : κ)) * (J.ux 1 12) + (3 : κ) * (J.ux 2 12) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hrInt_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hrInt_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hrInt_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hrInt_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hrInt_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hrInt_2_6 J hM, uq_hr2Int_2_7 J hM, uq_hrInt_2_7 J hM, uq_hr2Int_2_8 J hM, uq_hrInt_2_8 J hM, uq_hr2Int_2_9 J hM, uq_hrInt_2_9 J hM, uq_hr2Int_lin_2_10 J hM, uq_hrInt_lin_2_10 J hM]; linear_combination ((-((5 : κ) * (11 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((159 : κ) * (77 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((3 : κ) * (11 : κ)⁻¹) * J.ω * J.x * J.pMode * (J.ε 0) + (-((118548 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + ((53 : κ) * (77 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((85 : κ) * (99 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((2207 : κ) * (1386 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((17 : κ) * (33 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((57322 : κ) * (77 : κ)⁻¹) * J.pMode ^ 5 + (-((2207 : κ) * (4158 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) + (3 : κ) * (J.ux 1 12) + (-(3 : κ)) * (J.ux 2 12)) * J.hω

private lemma uq_hfIntX_lin_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 2 10 = (-((5 : κ) * (11 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((159 : κ) * (77 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((3 : κ) * (11 : κ)⁻¹) * J.ω * J.x * J.pMode * (J.ε 0) + (-((118548 : κ) * (539 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + ((53 : κ) * (77 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-((159 : κ) * (77 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((118548 : κ) * (539 : κ)⁻¹) * J.pMode ^ 5 + ((53 : κ) * (77 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) + (2 : κ) * (J.ux 1 12) + (-(2 : κ)) * (J.ux 2 12) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_2_7 J hM, uq_hcInt_2_8 J hM, uq_hcInt_2_9 J hM, uq_hcInt_lin_2_10 J hM]; linear_combination (((5 : κ) * (66 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((435 : κ) * (154 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((22 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((10992 : κ) * (77 : κ)⁻¹) * J.pMode ^ 5 + (-((145 : κ) * (154 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) + (-(3 : κ)) * (J.ux 1 12) + (3 : κ) * (J.ux 2 12)) * J.hω

private lemma uq_hux_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 12 = (-((25 : κ) * (858 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((5 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (286 : κ)⁻¹) * J.ω * J.x * J.pMode * (J.ε 0) + (-((29637 : κ) * (7007 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((5 : κ) * (3003 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-((25 : κ) * (429 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((5 : κ) * (1001 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (143 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + (-((29637 : κ) * (7007 : κ)⁻¹)) * J.pMode ^ 5 + ((5 : κ) * (3003 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) :=
  by have hN := J.newton_ux_0 12 (by omega); have hS := J.hsum_ux 12; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_10 J hM, uq_hfIntX_lin_1_10 J hM, uq_hfIntX_lin_2_10 J hM, uq_hfExtX_0_6 J hM, uq_hfExtX_1_6 J hM, uq_hfExtX_2_6 J hM] at hN; linear_combination (((9 : κ) * (104 : κ)⁻¹)) * hN + ((-((78 : κ)⁻¹))) * hS

private lemma uq_hux_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 12 = ((25 : κ) * (429 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((10 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((5 : κ) * (143 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + ((10 : κ) * (3003 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((25 : κ) * (858 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((5 : κ) * (1001 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((5 : κ) * (286 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((29637 : κ) * (7007 : κ)⁻¹) * J.pMode ^ 5 + ((5 : κ) * (3003 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) :=
  by have hN := J.newton_ux_1 12 (by omega); have hS := J.hsum_ux 12; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_10 J hM, uq_hfIntX_lin_1_10 J hM, uq_hfIntX_lin_2_10 J hM, uq_hfExtX_0_6 J hM, uq_hfExtX_1_6 J hM, uq_hfExtX_2_6 J hM] at hN; linear_combination (((9 : κ) * (104 : κ)⁻¹)) * hN + ((-((78 : κ)⁻¹))) * hS

private lemma uq_hux_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 12 = (-((25 : κ) * (858 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((5 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (286 : κ)⁻¹) * J.ω * J.x * J.pMode * (J.ε 0) + ((29637 : κ) * (7007 : κ)⁻¹) * J.ω * J.pMode ^ 5 + (-((5 : κ) * (3003 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((25 : κ) * (858 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((10 : κ) * (1001 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((5 : κ) * (286 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((10 : κ) * (3003 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) :=
  by have hN := J.newton_ux_2 12 (by omega); have hS := J.hsum_ux 12; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_10 J hM, uq_hfIntX_lin_1_10 J hM, uq_hfIntX_lin_2_10 J hM, uq_hfExtX_0_6 J hM, uq_hfExtX_1_6 J hM, uq_hfExtX_2_6 J hM] at hN; linear_combination (((9 : κ) * (104 : κ)⁻¹)) * hN + ((-((78 : κ)⁻¹))) * hS

private lemma uq_hsInt_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 10 = ((140 : κ) * (429 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((25 : κ) * (3003 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((28 : κ) * (143 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((9704 : κ) * (7007 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + ((25 : κ) * (9009 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((140 : κ) * (429 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((28 : κ) * (143 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((19408 : κ) * (7007 : κ)⁻¹)) * J.pMode ^ 5 :=
  by simp only [uq_hsInt_lin_0_10 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM]; ring

private lemma uq_hrInt_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 10 = ((5 : κ) * (78 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((293 : κ) * (546 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((26 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((4852 : κ) * (91 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((293 : κ) * (1638 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (78 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((26 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((9704 : κ) * (91 : κ)⁻¹)) * J.pMode ^ 5 :=
  by simp only [uq_hrInt_lin_0_10 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM]; ring

private lemma uq_hr2Int_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 10 = ((40 : κ) * (143 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((2097 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((24 : κ) * (143 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((1600398 : κ) * (7007 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((699 : κ) * (1001 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((40 : κ) * (143 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((24 : κ) * (143 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((3200796 : κ) * (7007 : κ)⁻¹)) * J.pMode ^ 5 :=
  by simp only [uq_hr2Int_lin_0_10 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM]; ring

private lemma uq_hcInt_0_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 10 = ((185 : κ) * (286 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((740 : κ) * (143 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((111 : κ) * (286 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((640986 : κ) * (1001 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((740 : κ) * (429 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((185 : κ) * (286 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((111 : κ) * (286 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((1281972 : κ) * (1001 : κ)⁻¹)) * J.pMode ^ 5 :=
  by simp only [uq_hcInt_lin_0_10 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM]; ring

private lemma uq_hsInt_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 10 = ((140 : κ) * (429 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((25 : κ) * (3003 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((28 : κ) * (143 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((9704 : κ) * (7007 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((25 : κ) * (9009 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((140 : κ) * (429 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((25 : κ) * (3003 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((28 : κ) * (143 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((9704 : κ) * (7007 : κ)⁻¹) * J.pMode ^ 5 + (-((25 : κ) * (9009 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [uq_hsInt_lin_1_10 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM]; linear_combination (((118548 : κ) * (7007 : κ)⁻¹) * J.pMode ^ 5) * J.hω

private lemma uq_hrInt_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 10 = ((5 : κ) * (78 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((293 : κ) * (546 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((26 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-((4852 : κ) * (91 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + ((293 : κ) * (1638 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (78 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((293 : κ) * (546 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((26 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((4852 : κ) * (91 : κ)⁻¹) * J.pMode ^ 5 + ((293 : κ) * (1638 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [uq_hrInt_lin_1_10 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM]; linear_combination ((-((59274 : κ) * (7007 : κ)⁻¹)) * J.pMode ^ 5) * J.hω

private lemma uq_hr2Int_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 10 = ((3200796 : κ) * (7007 : κ)⁻¹) * J.ω * J.pMode ^ 5 + (-((40 : κ) * (143 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((2097 : κ) * (1001 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((24 : κ) * (143 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((1600398 : κ) * (7007 : κ)⁻¹) * J.pMode ^ 5 + (-((699 : κ) * (1001 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_1_10 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM]; ring

private lemma uq_hcInt_1_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 10 = (-((185 : κ) * (286 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((740 : κ) * (143 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((111 : κ) * (286 : κ)⁻¹) * J.ω * J.x * J.pMode * (J.ε 0) + (-((640986 : κ) * (1001 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((740 : κ) * (429 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-((1281972 : κ) * (1001 : κ)⁻¹)) * J.pMode ^ 5 :=
  by simp only [uq_hcInt_lin_1_10 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM]; linear_combination (((177822 : κ) * (7007 : κ)⁻¹) * J.pMode ^ 5) * J.hω

private lemma uq_hsInt_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 10 = ((140 : κ) * (429 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((28 : κ) * (143 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + ((19408 : κ) * (7007 : κ)⁻¹) * J.ω * J.pMode ^ 5 + ((140 : κ) * (429 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((25 : κ) * (3003 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((28 : κ) * (143 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((9704 : κ) * (7007 : κ)⁻¹) * J.pMode ^ 5 + ((25 : κ) * (9009 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [uq_hsInt_lin_2_10 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM]; linear_combination ((-((25 : κ) * (143 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((30 : κ) * (1001 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((15 : κ) * (143 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((59274 : κ) * (7007 : κ)⁻¹) * J.pMode ^ 5 + (-((10 : κ) * (1001 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hrInt_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 10 = ((5 : κ) * (78 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((26 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + ((9704 : κ) * (91 : κ)⁻¹) * J.ω * J.pMode ^ 5 + ((5 : κ) * (78 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((293 : κ) * (546 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((26 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((4852 : κ) * (91 : κ)⁻¹) * J.pMode ^ 5 + (-((293 : κ) * (1638 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [uq_hrInt_lin_2_10 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM]; linear_combination (((25 : κ) * (286 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((15 : κ) * (1001 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((15 : κ) * (286 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((29637 : κ) * (7007 : κ)⁻¹)) * J.pMode ^ 5 + ((5 : κ) * (1001 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hr2Int_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 10 = (-((40 : κ) * (143 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((2097 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((24 : κ) * (143 : κ)⁻¹) * J.ω * J.x * J.pMode * (J.ε 0) + (-((1600398 : κ) * (7007 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + ((699 : κ) * (1001 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-((2097 : κ) * (1001 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((1600398 : κ) * (7007 : κ)⁻¹) * J.pMode ^ 5 + ((699 : κ) * (1001 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_2_10 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM]; ring

private lemma uq_hcInt_2_10 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 10 = ((740 : κ) * (143 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((640986 : κ) * (1001 : κ)⁻¹)) * J.ω * J.pMode ^ 5 + (-((740 : κ) * (429 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-((185 : κ) * (286 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((111 : κ) * (286 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + (-((1281972 : κ) * (1001 : κ)⁻¹)) * J.pMode ^ 5 :=
  by simp only [uq_hcInt_lin_2_10 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM]; linear_combination ((-((75 : κ) * (286 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((45 : κ) * (1001 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((45 : κ) * (286 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((88911 : κ) * (7007 : κ)⁻¹) * J.pMode ^ 5 + (-((15 : κ) * (1001 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0)) * J.hω

private lemma uq_hI_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    (-((50 : κ) * (2673 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((10 : κ) * (891 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((25 : κ) * (2673 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((5 : κ) * (891 : κ)⁻¹) * J.x * (J.ε 0) + (-((54 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((4 : κ) * (729 : κ)⁻¹) = 0 :=
  by have h := J.hinertia 12 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hux_0_0 J hM, uq_huy_0_0 J hM, uq_hux_1_0 J hM, uq_huy_1_0 J hM, uq_hux_2_0 J hM, uq_huy_2_0 J hM, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_0_1 J hM, uq_huy_0_1 J hM, uq_hux_1_1 J hM, uq_huy_1_1 J hM, uq_hux_2_1 J hM, uq_huy_2_1 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_0_2 J hM, uq_huy_0_2 J hM, uq_hux_1_2 J hM, uq_huy_1_2 J hM, uq_hux_2_2 J hM, uq_huy_2_2 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_0_3 J hM, uq_huy_0_3 J hM, uq_hux_1_3 J hM, uq_huy_1_3 J hM, uq_hux_2_3 J hM, uq_huy_2_3 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_0_4 J hM, uq_huy_0_4 J hM, uq_hux_1_4 J hM, uq_huy_1_4 J hM, uq_hux_2_4 J hM, uq_huy_2_4 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_0_5 J hM, uq_huy_0_5 J hM, uq_hux_1_5 J hM, uq_huy_1_5 J hM, uq_hux_2_5 J hM, uq_huy_2_5 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_0_6 J hM, uq_huy_0_6 J hM, uq_hux_1_6 J hM, uq_huy_1_6 J hM, uq_hux_2_6 J hM, uq_huy_2_6 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_0_7 J hM, uq_huy_0_7 J hM, uq_hux_1_7 J hM, uq_huy_1_7 J hM, uq_hux_2_7 J hM, uq_huy_2_7 J hM, uq_hwx_7 J hM, uq_hwy_7 J hM, uq_hux_0_8 J hM, uq_huy_0_8 J hM, uq_hux_1_8 J hM, uq_huy_1_8 J hM, uq_hux_2_8 J hM, uq_huy_2_8 J hM, uq_hwx_8 J hM, uq_hwy_8 J hM, uq_hux_0_9 J hM, uq_huy_0_9 J hM, uq_hux_1_9 J hM, uq_huy_1_9 J hM, uq_hux_2_9 J hM, uq_huy_2_9 J hM, uq_hwx_9 J hM, uq_hwy_9 J hM, uq_hux_0_10 J hM, uq_huy_0_10 J hM, uq_hux_1_10 J hM, uq_huy_1_10 J hM, uq_hux_2_10 J hM, uq_huy_2_10 J hM, uq_hwx_10 J hM, uq_hwy_10 J hM, uq_hux_0_11 J hM, uq_huy_0_11 J hM, uq_hux_1_11 J hM, uq_huy_1_11 J hM, uq_hux_2_11 J hM, uq_huy_2_11 J hM, uq_hwx_11 J hM, uq_hwy_11 J hM, uq_hux_0_12 J hM, uq_huy_0_12 J hM, uq_hux_1_12 J hM, uq_huy_1_12 J hM, uq_hux_2_12 J hM, uq_huy_2_12 J hM, uq_hwx_12 J hM, uq_hwy_12 J hM] at h; linear_combination ((1 : κ)) * h + (((5 : κ) * (33 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((9112 : κ) * (1617 : κ)⁻¹)) * J.pMode ^ 4 + (-((5 : κ) * (99 : κ)⁻¹)) * J.pMode * (J.ε 0)) * J.hω + ((-((35 : κ) * (243 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((5 : κ) * (81 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((35 : κ) * (486 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((5 : κ) * (162 : κ)⁻¹) * J.x * (J.ε 0) + ((54 : κ)⁻¹) * J.o ^ 2 * (J.ε 0) + (-((4 : κ) * (243 : κ)⁻¹)) * ((J.ε 0)) ^ 2 + ((8 : κ) * (729 : κ)⁻¹)) * J.unit_sub_one + ((-((4 : κ) * (243 : κ)⁻¹))) * (J.eps_sq_sub_one 0)

private lemma uq_hsExt_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 0 7 = (2 : κ) * J.y * J.pMode * J.o :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_0_0 J hM, uq_huy_0_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_0_1 J hM, uq_huy_0_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_0_2 J hM, uq_huy_0_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_0_3 J hM, uq_huy_0_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_0_4 J hM, uq_huy_0_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_0_5 J hM, uq_huy_0_5 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_0_6 J hM, uq_huy_0_6 J hM, uq_hwx_7 J hM, uq_hwy_7 J hM, uq_hux_0_7 J hM, uq_huy_0_7 J hM]; ring

private lemma uq_hr2Ext_open_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 7 = (2 : κ) * (J.ε 0) * (J.rExt 0 7) + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.x * J.o + (-((2 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM, uq_hrExt_0_4 J hM, uq_hrExt_0_5 J hM, uq_hrExt_0_6 J hM]; linear_combination ((-((2 : κ) * (9 : κ)⁻¹)) * J.y * J.x * J.o * ((J.ε 0)) ^ 2) * J.hω + ((-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.x * J.o + (-((2 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 0 7 = -(J.ω * J.y * J.x * J.o * (J.ε 0)) + -(J.y * J.x * J.o * (J.ε 0)) + -(J.y * J.pMode * J.o * (J.ε 0)) :=
  by have hrel := J.rExt_rel_eq 0 7 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_0_0 J hM, uq_hsExt_0_1 J hM, uq_hsExt_0_2 J hM, uq_hsExt_0_3 J hM, uq_hsExt_0_4 J hM, uq_hsExt_0_5 J hM, uq_hsExt_0_6 J hM, uq_hsExt_0_7 J hM, uq_hr2Ext_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hr2Ext_0_4 J hM, uq_hr2Ext_0_5 J hM, uq_hr2Ext_0_6 J hM, uq_hr2Ext_open_0_7 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + ((-((4 : κ) * (9 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0)) * J.hω + (-((J.rExt 0 7))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 7 = (-((8 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.x * J.o + (-((8 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.o + (-(2 : κ)) * J.y * J.pMode * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM, uq_hrExt_0_4 J hM, uq_hrExt_0_5 J hM, uq_hrExt_0_6 J hM, uq_hrExt_0_7 J hM]; linear_combination ((-((2 : κ) * (9 : κ)⁻¹)) * J.y * J.x * J.o * ((J.ε 0)) ^ 2) * J.hω + ((-((8 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.x * J.o + (-((8 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.o + (-(2 : κ)) * J.y * J.pMode * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 0 7 = (-(5 : κ)) * J.ω * J.y * J.x * J.o * (J.ε 0) + (-(5 : κ)) * J.y * J.x * J.o * (J.ε 0) + (-(3 : κ)) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_0_0 J hM, uq_hrExt_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hrExt_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hrExt_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hrExt_0_3 J hM, uq_hr2Ext_0_4 J hM, uq_hrExt_0_4 J hM, uq_hr2Ext_0_5 J hM, uq_hrExt_0_5 J hM, uq_hr2Ext_0_6 J hM, uq_hrExt_0_6 J hM, uq_hr2Ext_0_7 J hM, uq_hrExt_0_7 J hM]; linear_combination ((-((4 : κ) * (9 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0)) * J.hω

private lemma uq_hfExtX_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 0 7 = (-((15 : κ) * (2 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.ω * J.y * J.o * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-(6 : κ)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.y * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwx_1 J hM, uq_hux_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwx_2 J hM, uq_hux_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwx_3 J hM, uq_hux_0_3 J hM, uq_hcExt_0_3 J hM, uq_hwx_4 J hM, uq_hux_0_4 J hM, uq_hcExt_0_4 J hM, uq_hwx_5 J hM, uq_hux_0_5 J hM, uq_hcExt_0_5 J hM, uq_hwx_6 J hM, uq_hux_0_6 J hM, uq_hcExt_0_6 J hM, uq_hwx_7 J hM, uq_hux_0_7 J hM, uq_hcExt_0_7 J hM]; linear_combination (((3 : κ)⁻¹) * J.y * J.o * (J.ε 0)) * J.hω

private lemma uq_hfExtY_0_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 0 7 = ((15 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 3 * J.o * (J.ε 0) + (-((11 : κ) * (2 : κ)⁻¹)) * J.ω * J.x * J.o * (J.ε 0) + ((15 : κ) * (2 : κ)⁻¹) * J.x ^ 3 * J.o * (J.ε 0) + (6 : κ) * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((11 : κ) * (2 : κ)⁻¹)) * J.x * J.o * (J.ε 0) + (-(3 : κ)) * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwy_1 J hM, uq_huy_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwy_2 J hM, uq_huy_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwy_3 J hM, uq_huy_0_3 J hM, uq_hcExt_0_3 J hM, uq_hwy_4 J hM, uq_huy_0_4 J hM, uq_hcExt_0_4 J hM, uq_hwy_5 J hM, uq_huy_0_5 J hM, uq_hcExt_0_5 J hM, uq_hwy_6 J hM, uq_huy_0_6 J hM, uq_hcExt_0_6 J hM, uq_hwy_7 J hM, uq_huy_0_7 J hM, uq_hcExt_0_7 J hM]; linear_combination ((-(5 : κ)) * J.ω * J.x * J.o * (J.ε 0) + (-(5 : κ)) * J.x * J.o * (J.ε 0) + (-(3 : κ)) * J.pMode * J.o * (J.ε 0)) * J.unit_sub_one

private lemma uq_hsExt_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 1 7 = (2 : κ) * J.ω * J.y * J.pMode * J.o :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_1_0 J hM, uq_huy_1_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_1_1 J hM, uq_huy_1_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_1_2 J hM, uq_huy_1_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_1_3 J hM, uq_huy_1_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_1_4 J hM, uq_huy_1_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_1_5 J hM, uq_huy_1_5 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_1_6 J hM, uq_huy_1_6 J hM, uq_hwx_7 J hM, uq_hwy_7 J hM, uq_hux_1_7 J hM, uq_huy_1_7 J hM]; ring

private lemma uq_hr2Ext_open_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 7 = (2 : κ) * (J.ε 0) * (J.rExt 1 7) + ((2 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM, uq_hrExt_1_4 J hM, uq_hrExt_1_5 J hM, uq_hrExt_1_6 J hM]; linear_combination ((-((2 : κ) * (9 : κ)⁻¹)) * J.y * J.x * J.o * ((J.ε 0)) ^ 2) * J.hω + (((2 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 1 7 = J.ω * J.y * J.x * J.o * (J.ε 0) + -(J.ω * J.y * J.pMode * J.o * (J.ε 0)) :=
  by have hrel := J.rExt_rel_eq 1 7 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_1_0 J hM, uq_hsExt_1_1 J hM, uq_hsExt_1_2 J hM, uq_hsExt_1_3 J hM, uq_hsExt_1_4 J hM, uq_hsExt_1_5 J hM, uq_hsExt_1_6 J hM, uq_hsExt_1_7 J hM, uq_hr2Ext_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hr2Ext_1_4 J hM, uq_hr2Ext_1_5 J hM, uq_hr2Ext_1_6 J hM, uq_hr2Ext_open_1_7 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + ((-((4 : κ) * (9 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0)) * J.hω + (-((J.rExt 1 7))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 7 = ((8 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * J.o + (-(2 : κ)) * J.ω * J.y * J.pMode * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM, uq_hrExt_1_4 J hM, uq_hrExt_1_5 J hM, uq_hrExt_1_6 J hM, uq_hrExt_1_7 J hM]; linear_combination ((-((2 : κ) * (9 : κ)⁻¹)) * J.y * J.x * J.o * ((J.ε 0)) ^ 2) * J.hω + (((8 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * J.o + (-(2 : κ)) * J.ω * J.y * J.pMode * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 1 7 = (5 : κ) * J.ω * J.y * J.x * J.o * (J.ε 0) + (-(3 : κ)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_1_0 J hM, uq_hrExt_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hrExt_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hrExt_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hrExt_1_3 J hM, uq_hr2Ext_1_4 J hM, uq_hrExt_1_4 J hM, uq_hr2Ext_1_5 J hM, uq_hrExt_1_5 J hM, uq_hr2Ext_1_6 J hM, uq_hrExt_1_6 J hM, uq_hr2Ext_1_7 J hM, uq_hrExt_1_7 J hM]; linear_combination ((-((4 : κ) * (9 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0)) * J.hω

private lemma uq_hfExtX_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 1 7 = ((15 : κ) * (2 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-(6 : κ)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwx_1 J hM, uq_hux_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwx_2 J hM, uq_hux_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwx_3 J hM, uq_hux_1_3 J hM, uq_hcExt_1_3 J hM, uq_hwx_4 J hM, uq_hux_1_4 J hM, uq_hcExt_1_4 J hM, uq_hwx_5 J hM, uq_hux_1_5 J hM, uq_hcExt_1_5 J hM, uq_hwx_6 J hM, uq_hux_1_6 J hM, uq_hcExt_1_6 J hM, uq_hwx_7 J hM, uq_hux_1_7 J hM, uq_hcExt_1_7 J hM]; linear_combination (((3 : κ)⁻¹) * J.y * J.o * (J.ε 0)) * J.hω

private lemma uq_hfExtY_1_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 1 7 = (-((15 : κ) * (2 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.o * (J.ε 0) + (6 : κ) * J.ω * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((11 : κ) * (2 : κ)⁻¹) * J.ω * J.x * J.o * (J.ε 0) + (-(3 : κ)) * J.ω * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwy_1 J hM, uq_huy_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwy_2 J hM, uq_huy_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwy_3 J hM, uq_huy_1_3 J hM, uq_hcExt_1_3 J hM, uq_hwy_4 J hM, uq_huy_1_4 J hM, uq_hcExt_1_4 J hM, uq_hwy_5 J hM, uq_huy_1_5 J hM, uq_hcExt_1_5 J hM, uq_hwy_6 J hM, uq_huy_1_6 J hM, uq_hcExt_1_6 J hM, uq_hwy_7 J hM, uq_huy_1_7 J hM, uq_hcExt_1_7 J hM]; linear_combination ((5 : κ) * J.ω * J.x * J.o * (J.ε 0) + (-(3 : κ)) * J.ω * J.pMode * J.o * (J.ε 0)) * J.unit_sub_one

private lemma uq_hsExt_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 2 7 = (-(2 : κ)) * J.ω * J.y * J.pMode * J.o + (-(2 : κ)) * J.y * J.pMode * J.o :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_2_0 J hM, uq_huy_2_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_2_1 J hM, uq_huy_2_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_2_2 J hM, uq_huy_2_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_2_3 J hM, uq_huy_2_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_2_4 J hM, uq_huy_2_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_2_5 J hM, uq_huy_2_5 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_2_6 J hM, uq_huy_2_6 J hM, uq_hwx_7 J hM, uq_hwy_7 J hM, uq_hux_2_7 J hM, uq_huy_2_7 J hM]; ring

private lemma uq_hr2Ext_open_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 7 = (2 : κ) * (J.ε 0) * (J.rExt 2 7) + ((2 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM, uq_hrExt_2_4 J hM, uq_hrExt_2_5 J hM, uq_hrExt_2_6 J hM]; linear_combination ((-((8 : κ) * (9 : κ)⁻¹)) * J.y * J.x * J.o * ((J.ε 0)) ^ 2) * J.hω + (((2 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 2 7 = J.ω * J.y * J.pMode * J.o * (J.ε 0) + J.y * J.x * J.o * (J.ε 0) + J.y * J.pMode * J.o * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 2 7 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_2_0 J hM, uq_hsExt_2_1 J hM, uq_hsExt_2_2 J hM, uq_hsExt_2_3 J hM, uq_hsExt_2_4 J hM, uq_hsExt_2_5 J hM, uq_hsExt_2_6 J hM, uq_hsExt_2_7 J hM, uq_hr2Ext_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hr2Ext_2_4 J hM, uq_hr2Ext_2_5 J hM, uq_hr2Ext_2_6 J hM, uq_hr2Ext_open_2_7 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + ((-((16 : κ) * (9 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0)) * J.hω + (-((J.rExt 2 7))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 7 = (2 : κ) * J.ω * J.y * J.pMode * J.o + ((8 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.o + (2 : κ) * J.y * J.pMode * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM, uq_hrExt_2_4 J hM, uq_hrExt_2_5 J hM, uq_hrExt_2_6 J hM, uq_hrExt_2_7 J hM]; linear_combination ((-((8 : κ) * (9 : κ)⁻¹)) * J.y * J.x * J.o * ((J.ε 0)) ^ 2) * J.hω + ((2 : κ) * J.ω * J.y * J.pMode * J.o + ((8 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.o + (2 : κ) * J.y * J.pMode * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 2 7 = (3 : κ) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (5 : κ) * J.y * J.x * J.o * (J.ε 0) + (3 : κ) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_2_0 J hM, uq_hrExt_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hrExt_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hrExt_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hrExt_2_3 J hM, uq_hr2Ext_2_4 J hM, uq_hrExt_2_4 J hM, uq_hr2Ext_2_5 J hM, uq_hrExt_2_5 J hM, uq_hr2Ext_2_6 J hM, uq_hrExt_2_6 J hM, uq_hr2Ext_2_7 J hM, uq_hrExt_2_7 J hM]; linear_combination ((-((16 : κ) * (9 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0)) * J.hω

private lemma uq_hfExtX_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 2 7 = (6 : κ) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((15 : κ) * (2 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (6 : κ) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwx_1 J hM, uq_hux_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwx_2 J hM, uq_hux_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwx_3 J hM, uq_hux_2_3 J hM, uq_hcExt_2_3 J hM, uq_hwx_4 J hM, uq_hux_2_4 J hM, uq_hcExt_2_4 J hM, uq_hwx_5 J hM, uq_hux_2_5 J hM, uq_hcExt_2_5 J hM, uq_hwx_6 J hM, uq_hux_2_6 J hM, uq_hcExt_2_6 J hM, uq_hwx_7 J hM, uq_hux_2_7 J hM, uq_hcExt_2_7 J hM]; linear_combination (((4 : κ) * (3 : κ)⁻¹) * J.y * J.o * (J.ε 0)) * J.hω

private lemma uq_hfExtY_2_7 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 2 7 = (-(6 : κ)) * J.ω * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (3 : κ) * J.ω * J.pMode * J.o * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.x ^ 3 * J.o * (J.ε 0) + (-(6 : κ)) * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((11 : κ) * (2 : κ)⁻¹) * J.x * J.o * (J.ε 0) + (3 : κ) * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwy_1 J hM, uq_huy_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwy_2 J hM, uq_huy_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwy_3 J hM, uq_huy_2_3 J hM, uq_hcExt_2_3 J hM, uq_hwy_4 J hM, uq_huy_2_4 J hM, uq_hcExt_2_4 J hM, uq_hwy_5 J hM, uq_huy_2_5 J hM, uq_hcExt_2_5 J hM, uq_hwy_6 J hM, uq_huy_2_6 J hM, uq_hcExt_2_6 J hM, uq_hwy_7 J hM, uq_huy_2_7 J hM, uq_hcExt_2_7 J hM]; linear_combination ((3 : κ) * J.ω * J.pMode * J.o * (J.ε 0) + (5 : κ) * J.x * J.o * (J.ε 0) + (3 : κ) * J.pMode * J.o * (J.ε 0)) * J.unit_sub_one

private lemma uq_hwx_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 13 = (0 : κ) :=
  by have hN := J.newton_wx 13 (by omega); simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.cast_ofNat, uq_hfExtX_0_7 J hM, uq_hfExtX_1_7 J hM, uq_hfExtX_2_7 J hM] at hN; linear_combination (((9 : κ) * (130 : κ)⁻¹)) * hN

private lemma uq_hwy_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 13 = (0 : κ) :=
  by have hN := J.newton_wy 13 (by omega); simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.cast_ofNat, uq_hfExtY_0_7 J hM, uq_hfExtY_1_7 J hM, uq_hfExtY_2_7 J hM] at hN; linear_combination (((9 : κ) * (130 : κ)⁻¹)) * hN

private lemma uq_hfIntY_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 11 = (J.uy 1 13) + -((J.uy 0 13)) + (-((2 : κ) * (15 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((15 : κ)⁻¹) * J.ω * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (15 : κ)⁻¹) * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((15 : κ)⁻¹)) * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM, uq_huy_0_10 J hM, uq_huy_1_10 J hM, uq_huy_0_11 J hM, uq_huy_1_11 J hM, uq_huy_0_12 J hM, uq_huy_1_12 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_0_7 J hM, uq_hcInt_0_8 J hM, uq_hcInt_0_9 J hM, uq_hcInt_0_10 J hM, sub_self, zero_mul]; ring

private lemma uq_hfIntY_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 11 = (J.uy 2 13) + -((J.uy 0 13)) + ((2 : κ) * (15 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((15 : κ)⁻¹)) * J.ω * J.pMode * J.o * (J.ε 0) + ((4 : κ) * (15 : κ)⁻¹) * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (15 : κ)⁻¹)) * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM, uq_huy_0_10 J hM, uq_huy_2_10 J hM, uq_huy_0_11 J hM, uq_huy_2_11 J hM, uq_huy_0_12 J hM, uq_huy_2_12 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_1_7 J hM, uq_hcInt_1_8 J hM, uq_hcInt_1_9 J hM, uq_hcInt_1_10 J hM, sub_self, zero_mul]; linear_combination ((-((2 : κ) * (15 : κ)⁻¹)) * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((15 : κ)⁻¹) * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hfIntY_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 11 = (J.uy 2 13) + -((J.uy 1 13)) + ((4 : κ) * (15 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (15 : κ)⁻¹)) * J.ω * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (15 : κ)⁻¹) * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((15 : κ)⁻¹)) * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM, uq_huy_1_10 J hM, uq_huy_2_10 J hM, uq_huy_1_11 J hM, uq_huy_2_11 J hM, uq_huy_1_12 J hM, uq_huy_2_12 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_2_7 J hM, uq_hcInt_2_8 J hM, uq_hcInt_2_9 J hM, uq_hcInt_2_10 J hM, sub_self, zero_mul]; linear_combination ((-((2 : κ) * (15 : κ)⁻¹)) * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((15 : κ)⁻¹) * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_huy_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 13 = ((5 : κ) * (132 : κ)⁻¹) * J.ω * J.x ^ 3 * J.o * (J.ε 0) + (-((36 : κ)⁻¹)) * J.ω * J.x * J.o * (J.ε 0) + ((5 : κ) * (132 : κ)⁻¹) * J.x ^ 3 * J.o * (J.ε 0) + ((16 : κ) * (495 : κ)⁻¹) * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((36 : κ)⁻¹)) * J.x * J.o * (J.ε 0) + (-((8 : κ) * (495 : κ)⁻¹)) * J.pMode * J.o * (J.ε 0) :=
  by have hN := J.newton_uy_0 13 (by omega); have hS := J.hsum_uy 13; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_11 J hM, uq_hfIntY_1_11 J hM, uq_hfIntY_2_11 J hM, uq_hfExtY_0_7 J hM, uq_hfExtY_1_7 J hM, uq_hfExtY_2_7 J hM] at hN; linear_combination (((3 : κ) * (44 : κ)⁻¹)) * hN + (((198 : κ)⁻¹)) * hS

private lemma uq_huy_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 13 = (-((5 : κ) * (132 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.o * (J.ε 0) + ((16 : κ) * (495 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((36 : κ)⁻¹) * J.ω * J.x * J.o * (J.ε 0) + (-((8 : κ) * (495 : κ)⁻¹)) * J.ω * J.pMode * J.o * (J.ε 0) :=
  by have hN := J.newton_uy_1 13 (by omega); have hS := J.hsum_uy 13; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_11 J hM, uq_hfIntY_1_11 J hM, uq_hfIntY_2_11 J hM, uq_hfExtY_0_7 J hM, uq_hfExtY_1_7 J hM, uq_hfExtY_2_7 J hM] at hN; linear_combination (((3 : κ) * (44 : κ)⁻¹)) * hN + (((198 : κ)⁻¹)) * hS

private lemma uq_huy_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 13 = (-((16 : κ) * (495 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((8 : κ) * (495 : κ)⁻¹) * J.ω * J.pMode * J.o * (J.ε 0) + (-((5 : κ) * (132 : κ)⁻¹)) * J.x ^ 3 * J.o * (J.ε 0) + (-((16 : κ) * (495 : κ)⁻¹)) * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((36 : κ)⁻¹) * J.x * J.o * (J.ε 0) + ((8 : κ) * (495 : κ)⁻¹) * J.pMode * J.o * (J.ε 0) :=
  by have hN := J.newton_uy_2 13 (by omega); have hS := J.hsum_uy 13; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_11 J hM, uq_hfIntY_1_11 J hM, uq_hfIntY_2_11 J hM, uq_hfExtY_0_7 J hM, uq_hfExtY_1_7 J hM, uq_hfExtY_2_7 J hM] at hN; linear_combination (((3 : κ) * (44 : κ)⁻¹)) * hN + (((198 : κ)⁻¹)) * hS

private lemma uq_hsInt_lin_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 11 = (-((2 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-(2 : κ)) * (J.ux 0 13) + (2 : κ) * (J.ux 1 13) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM, uq_huy_0_10 J hM, uq_huy_1_10 J hM, uq_huy_0_11 J hM, uq_huy_1_11 J hM, uq_huy_0_12 J hM, uq_huy_1_12 J hM, uq_huy_0_13 J hM, uq_huy_1_13 J hM]; ring

private lemma uq_hr2Int_open_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 11 = (2 : κ) * (J.rInt 0 11) + (-((2 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM, uq_hrInt_0_2 J hM, uq_hrInt_0_3 J hM, uq_hrInt_0_4 J hM, uq_hrInt_0_5 J hM, uq_hrInt_0_6 J hM, uq_hrInt_0_7 J hM, uq_hrInt_0_8 J hM, uq_hrInt_0_9 J hM, uq_hrInt_0_10 J hM]; ring

private lemma uq_hrInt_lin_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 11 = (-((2 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (J.ux 0 13) + -((J.ux 1 13)) :=
  by have hrel := J.rInt_rel_eq 0 11 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_0_1 J hM, uq_hsInt_0_2 J hM, uq_hsInt_0_3 J hM, uq_hsInt_0_4 J hM, uq_hsInt_0_5 J hM, uq_hsInt_0_6 J hM, uq_hsInt_0_7 J hM, uq_hsInt_0_8 J hM, uq_hsInt_0_9 J hM, uq_hsInt_0_10 J hM, uq_hsInt_lin_0_11 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hr2Int_0_7 J hM, uq_hr2Int_0_8 J hM, uq_hr2Int_0_9 J hM, uq_hr2Int_0_10 J hM, uq_hr2Int_open_0_11 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel

private lemma uq_hr2Int_lin_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 11 = (-((2 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (2 : κ) * (J.ux 0 13) + (-(2 : κ)) * (J.ux 1 13) :=
  by simp only [uq_hr2Int_open_0_11 J hM, uq_hrInt_lin_0_11 J hM]; ring

private lemma uq_hcInt_lin_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 11 = (-((4 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((4 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (3 : κ) * (J.ux 0 13) + (-(3 : κ)) * (J.ux 1 13) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hrInt_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hrInt_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hrInt_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hrInt_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hrInt_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hrInt_0_6 J hM, uq_hr2Int_0_7 J hM, uq_hrInt_0_7 J hM, uq_hr2Int_0_8 J hM, uq_hrInt_0_8 J hM, uq_hr2Int_0_9 J hM, uq_hrInt_0_9 J hM, uq_hr2Int_0_10 J hM, uq_hrInt_0_10 J hM, uq_hr2Int_lin_0_11 J hM, uq_hrInt_lin_0_11 J hM]; ring

private lemma uq_hfIntX_lin_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 0 11 = (-((2 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (2 : κ) * (J.ux 0 13) + (-(2 : κ)) * (J.ux 1 13) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_0_7 J hM, uq_hcInt_0_8 J hM, uq_hcInt_0_9 J hM, uq_hcInt_0_10 J hM, uq_hcInt_lin_0_11 J hM]; ring

private lemma uq_hsInt_lin_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 11 = ((4 : κ) * (21 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-(2 : κ)) * J.ω * (J.ux 0 13) + (2 : κ) * J.ω * (J.ux 2 13) + ((2 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-(2 : κ)) * (J.ux 0 13) + (2 : κ) * (J.ux 2 13) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hux_0_9 J hM, uq_hux_2_9 J hM, uq_hux_0_10 J hM, uq_hux_2_10 J hM, uq_hux_0_11 J hM, uq_hux_2_11 J hM, uq_hux_0_12 J hM, uq_hux_2_12 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM, uq_huy_0_10 J hM, uq_huy_2_10 J hM, uq_huy_0_11 J hM, uq_huy_2_11 J hM, uq_huy_0_12 J hM, uq_huy_2_12 J hM, uq_huy_0_13 J hM, uq_huy_2_13 J hM]; linear_combination (((2 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hr2Int_open_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 11 = (2 : κ) * J.ω * (J.rInt 1 11) + (-((2 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((4 : κ) * (21 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM, uq_hrInt_1_2 J hM, uq_hrInt_1_3 J hM, uq_hrInt_1_4 J hM, uq_hrInt_1_5 J hM, uq_hrInt_1_6 J hM, uq_hrInt_1_7 J hM, uq_hrInt_1_8 J hM, uq_hrInt_1_9 J hM, uq_hrInt_1_10 J hM]; linear_combination (((4 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hrInt_lin_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 11 = ((4 : κ) * (21 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + J.ω * (J.ux 0 13) + -(J.ω * (J.ux 2 13)) + ((2 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (J.ux 0 13) + -((J.ux 2 13)) :=
  by have hrel := J.rInt_rel_eq 1 11 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_1_1 J hM, uq_hsInt_1_2 J hM, uq_hsInt_1_3 J hM, uq_hsInt_1_4 J hM, uq_hsInt_1_5 J hM, uq_hsInt_1_6 J hM, uq_hsInt_1_7 J hM, uq_hsInt_1_8 J hM, uq_hsInt_1_9 J hM, uq_hsInt_1_10 J hM, uq_hsInt_lin_1_11 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hr2Int_1_7 J hM, uq_hr2Int_1_8 J hM, uq_hr2Int_1_9 J hM, uq_hr2Int_1_10 J hM, uq_hr2Int_open_1_11 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + ((-((7 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + -(J.ω * (J.ux 0 13)) + J.ω * (J.ux 2 13) + -(J.ω * (J.rInt 1 11)) + (-((2 : κ) * (21 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + -((J.ux 0 13)) + (J.ux 2 13) + (J.rInt 1 11)) * J.hω

private lemma uq_hr2Int_lin_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 11 = (-((2 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((4 : κ) * (7 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-(2 : κ)) * (J.ux 0 13) + (2 : κ) * (J.ux 2 13) :=
  by simp only [uq_hr2Int_open_1_11 J hM, uq_hrInt_lin_1_11 J hM]; linear_combination (((8 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (2 : κ) * (J.ux 0 13) + (-(2 : κ)) * (J.ux 2 13)) * J.hω

private lemma uq_hcInt_lin_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 11 = (-((4 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-(3 : κ)) * J.ω * (J.ux 0 13) + (3 : κ) * J.ω * (J.ux 2 13) + ((4 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hrInt_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hrInt_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hrInt_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hrInt_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hrInt_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hrInt_1_6 J hM, uq_hr2Int_1_7 J hM, uq_hrInt_1_7 J hM, uq_hr2Int_1_8 J hM, uq_hrInt_1_8 J hM, uq_hr2Int_1_9 J hM, uq_hrInt_1_9 J hM, uq_hr2Int_1_10 J hM, uq_hrInt_1_10 J hM, uq_hr2Int_lin_1_11 J hM, uq_hrInt_lin_1_11 J hM]; linear_combination ((-((16 : κ) * (21 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + -((J.ux 0 13)) + (J.ux 2 13)) * J.hω

private lemma uq_hfIntX_lin_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 1 11 = ((2 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((4 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (2 : κ) * (J.ux 0 13) + (-(2 : κ)) * (J.ux 2 13) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hux_0_9 J hM, uq_hux_2_9 J hM, uq_hux_0_10 J hM, uq_hux_2_10 J hM, uq_hux_0_11 J hM, uq_hux_2_11 J hM, uq_hux_0_12 J hM, uq_hux_2_12 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_1_7 J hM, uq_hcInt_1_8 J hM, uq_hcInt_1_9 J hM, uq_hcInt_1_10 J hM, uq_hcInt_lin_1_11 J hM]; linear_combination ((-((3 : κ) * (7 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-(3 : κ)) * (J.ux 0 13) + (3 : κ) * (J.ux 2 13)) * J.hω

private lemma uq_hsInt_lin_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 11 = (-((2 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-(2 : κ)) * J.ω * (J.ux 1 13) + (2 : κ) * J.ω * (J.ux 2 13) + (-((4 : κ) * (21 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM, uq_huy_1_10 J hM, uq_huy_2_10 J hM, uq_huy_1_11 J hM, uq_huy_2_11 J hM, uq_huy_1_12 J hM, uq_huy_2_12 J hM, uq_huy_1_13 J hM, uq_huy_2_13 J hM]; linear_combination (((4 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hr2Int_open_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 11 = (-(2 : κ)) * J.ω * (J.rInt 2 11) + (-(2 : κ)) * (J.rInt 2 11) + ((4 : κ) * (21 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM, uq_hrInt_2_2 J hM, uq_hrInt_2_3 J hM, uq_hrInt_2_4 J hM, uq_hrInt_2_5 J hM, uq_hrInt_2_6 J hM, uq_hrInt_2_7 J hM, uq_hrInt_2_8 J hM, uq_hrInt_2_9 J hM, uq_hrInt_2_10 J hM]; linear_combination (((2 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (2 : κ) * (J.rInt 2 11)) * J.hω

private lemma uq_hrInt_lin_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 11 = (-((2 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + J.ω * (J.ux 1 13) + -(J.ω * (J.ux 2 13)) + (-((4 : κ) * (21 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) :=
  by have hrel := J.rInt_rel_eq 2 11 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_2_1 J hM, uq_hsInt_2_2 J hM, uq_hsInt_2_3 J hM, uq_hsInt_2_4 J hM, uq_hsInt_2_5 J hM, uq_hsInt_2_6 J hM, uq_hsInt_2_7 J hM, uq_hsInt_2_8 J hM, uq_hsInt_2_9 J hM, uq_hsInt_2_10 J hM, uq_hsInt_lin_2_11 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hr2Int_2_7 J hM, uq_hr2Int_2_8 J hM, uq_hr2Int_2_9 J hM, uq_hr2Int_2_10 J hM, uq_hr2Int_open_2_11 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + (((2 : κ) * (21 : κ)⁻¹) * J.ω ^ 2 * J.y * J.x * J.pMode * J.o * (J.ε 0) + -(J.ω ^ 2 * (J.rInt 2 11)) + ((2 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + -(J.ω * (J.ux 1 13)) + J.ω * (J.ux 2 13) + -(J.ω * (J.rInt 2 11)) + ((2 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (J.rInt 2 11)) * J.hω

private lemma uq_hr2Int_lin_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 11 = ((4 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (2 : κ) * (J.ux 1 13) + (-(2 : κ)) * (J.ux 2 13) :=
  by simp only [uq_hr2Int_open_2_11 J hM, uq_hrInt_lin_2_11 J hM]; linear_combination (((4 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-(2 : κ)) * (J.ux 1 13) + (2 : κ) * (J.ux 2 13)) * J.hω

private lemma uq_hcInt_lin_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 11 = (-((4 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-(3 : κ)) * J.ω * (J.ux 1 13) + (3 : κ) * J.ω * (J.ux 2 13) + ((4 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-(3 : κ)) * (J.ux 1 13) + (3 : κ) * (J.ux 2 13) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hrInt_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hrInt_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hrInt_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hrInt_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hrInt_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hrInt_2_6 J hM, uq_hr2Int_2_7 J hM, uq_hrInt_2_7 J hM, uq_hr2Int_2_8 J hM, uq_hrInt_2_8 J hM, uq_hr2Int_2_9 J hM, uq_hrInt_2_9 J hM, uq_hr2Int_2_10 J hM, uq_hrInt_2_10 J hM, uq_hr2Int_lin_2_11 J hM, uq_hrInt_lin_2_11 J hM]; linear_combination (((4 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (3 : κ) * (J.ux 1 13) + (-(3 : κ)) * (J.ux 2 13)) * J.hω

private lemma uq_hfIntX_lin_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 2 11 = ((4 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (2 : κ) * (J.ux 1 13) + (-(2 : κ)) * (J.ux 2 13) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_2_7 J hM, uq_hcInt_2_8 J hM, uq_hcInt_2_9 J hM, uq_hcInt_2_10 J hM, uq_hcInt_lin_2_11 J hM]; linear_combination ((-((3 : κ) * (7 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-(3 : κ)) * (J.ux 1 13) + (3 : κ) * (J.ux 2 13)) * J.hω

private lemma uq_hux_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 13 = (-((5 : κ) * (126 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((126 : κ)⁻¹) * J.ω * J.y * J.o * (J.ε 0) + (-((5 : κ) * (126 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((4 : κ) * (147 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((126 : κ)⁻¹) * J.y * J.o * (J.ε 0) :=
  by have hN := J.newton_ux_0 13 (by omega); have hS := J.hsum_ux 13; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_11 J hM, uq_hfIntX_lin_1_11 J hM, uq_hfIntX_lin_2_11 J hM, uq_hfExtX_0_7 J hM, uq_hfExtX_1_7 J hM, uq_hfExtX_2_7 J hM] at hN; linear_combination (((14 : κ)⁻¹)) * hN + ((-((2 : κ) * (189 : κ)⁻¹))) * hS

private lemma uq_hux_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 13 = ((5 : κ) * (126 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((4 : κ) * (147 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((126 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) :=
  by have hN := J.newton_ux_1 13 (by omega); have hS := J.hsum_ux 13; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_11 J hM, uq_hfIntX_lin_1_11 J hM, uq_hfIntX_lin_2_11 J hM, uq_hfExtX_0_7 J hM, uq_hfExtX_1_7 J hM, uq_hfExtX_2_7 J hM] at hN; linear_combination (((14 : κ)⁻¹)) * hN + ((-((2 : κ) * (189 : κ)⁻¹))) * hS

private lemma uq_hux_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 13 = ((4 : κ) * (147 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((5 : κ) * (126 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((4 : κ) * (147 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((126 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by have hN := J.newton_ux_2 13 (by omega); have hS := J.hsum_ux 13; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_11 J hM, uq_hfIntX_lin_1_11 J hM, uq_hfIntX_lin_2_11 J hM, uq_hfExtX_0_7 J hM, uq_hfExtX_1_7 J hM, uq_hfExtX_2_7 J hM] at hN; linear_combination (((14 : κ)⁻¹)) * hN + ((-((2 : κ) * (189 : κ)⁻¹))) * hS

private lemma uq_hsInt_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 11 = ((10 : κ) * (63 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((22 : κ) * (147 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((5 : κ) * (63 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((22 : κ) * (147 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((63 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by simp only [uq_hsInt_lin_0_11 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM]; ring

private lemma uq_hrInt_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 11 = (-((5 : κ) * (63 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((10 : κ) * (147 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((63 : κ)⁻¹) * J.ω * J.y * J.o * (J.ε 0) + (-((5 : κ) * (126 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((10 : κ) * (147 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((126 : κ)⁻¹) * J.y * J.o * (J.ε 0) :=
  by simp only [uq_hrInt_lin_0_11 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM]; ring

private lemma uq_hr2Int_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 11 = (-((10 : κ) * (63 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((34 : κ) * (147 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (63 : κ)⁻¹) * J.ω * J.y * J.o * (J.ε 0) + (-((5 : κ) * (63 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((34 : κ) * (147 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((63 : κ)⁻¹) * J.y * J.o * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_0_11 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM]; ring

private lemma uq_hcInt_0_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 11 = (-((5 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((24 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.ω * J.y * J.o * (J.ε 0) + (-((5 : κ) * (42 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((24 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((42 : κ)⁻¹) * J.y * J.o * (J.ε 0) :=
  by simp only [uq_hcInt_lin_0_11 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM]; ring

private lemma uq_hsInt_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 11 = ((10 : κ) * (63 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((44 : κ) * (147 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((5 : κ) * (63 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((22 : κ) * (147 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((63 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by simp only [uq_hsInt_lin_1_11 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM]; linear_combination (((5 : κ) * (63 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((8 : κ) * (147 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((63 : κ)⁻¹)) * J.y * J.o * (J.ε 0)) * J.hω

private lemma uq_hrInt_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 11 = (-((5 : κ) * (63 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((20 : κ) * (147 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((63 : κ)⁻¹) * J.ω * J.y * J.o * (J.ε 0) + (-((5 : κ) * (126 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((10 : κ) * (147 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((126 : κ)⁻¹) * J.y * J.o * (J.ε 0) :=
  by simp only [uq_hrInt_lin_1_11 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM]; linear_combination ((-((5 : κ) * (126 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((4 : κ) * (147 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((126 : κ)⁻¹) * J.y * J.o * (J.ε 0)) * J.hω

private lemma uq_hr2Int_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 11 = ((5 : κ) * (63 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((34 : κ) * (147 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((63 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((10 : κ) * (63 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((68 : κ) * (147 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_1_11 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM]; ring

private lemma uq_hcInt_1_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 11 = ((5 : κ) * (42 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((24 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((42 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + (-((5 : κ) * (42 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((24 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((42 : κ)⁻¹) * J.y * J.o * (J.ε 0) :=
  by simp only [uq_hcInt_lin_1_11 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM]; linear_combination (((5 : κ) * (42 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((4 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((42 : κ)⁻¹)) * J.y * J.o * (J.ε 0)) * J.hω

private lemma uq_hsInt_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 11 = ((10 : κ) * (63 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((22 : κ) * (147 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((5 : κ) * (63 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((44 : κ) * (147 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((63 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by simp only [uq_hsInt_lin_2_11 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM]; linear_combination ((-((5 : κ) * (63 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((16 : κ) * (147 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((63 : κ)⁻¹) * J.y * J.o * (J.ε 0)) * J.hω

private lemma uq_hrInt_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 11 = (-((5 : κ) * (63 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((10 : κ) * (147 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((63 : κ)⁻¹) * J.ω * J.y * J.o * (J.ε 0) + (-((5 : κ) * (126 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((20 : κ) * (147 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((126 : κ)⁻¹) * J.y * J.o * (J.ε 0) :=
  by simp only [uq_hrInt_lin_2_11 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM]; linear_combination (((5 : κ) * (126 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((8 : κ) * (147 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((126 : κ)⁻¹)) * J.y * J.o * (J.ε 0)) * J.hω

private lemma uq_hr2Int_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 11 = ((5 : κ) * (63 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((68 : κ) * (147 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((63 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + (-((5 : κ) * (63 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((34 : κ) * (147 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((63 : κ)⁻¹) * J.y * J.o * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_2_11 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM]; ring

private lemma uq_hcInt_2_11 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 11 = ((5 : κ) * (42 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((24 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((42 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((5 : κ) * (21 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((24 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((21 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by simp only [uq_hcInt_lin_2_11 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM]; linear_combination ((-((5 : κ) * (42 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((8 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((42 : κ)⁻¹) * J.y * J.o * (J.ε 0)) * J.hω

private lemma uq_hsExt_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 0 8 = ((189 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + ((46 : κ) * (21 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 3 + (-((5 : κ) * (63 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + ((2 : κ) * (189 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((10 : κ) * (63 : κ)⁻¹)) * J.x * (J.ε 0) + ((7 : κ)⁻¹) * J.pMode ^ 2 :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_0_0 J hM, uq_huy_0_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_0_1 J hM, uq_huy_0_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_0_2 J hM, uq_huy_0_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_0_3 J hM, uq_huy_0_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_0_4 J hM, uq_huy_0_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_0_5 J hM, uq_huy_0_5 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_0_6 J hM, uq_huy_0_6 J hM, uq_hwx_7 J hM, uq_hwy_7 J hM, uq_hux_0_7 J hM, uq_huy_0_7 J hM, uq_hwx_8 J hM, uq_hwy_8 J hM, uq_hux_0_8 J hM, uq_huy_0_8 J hM]; linear_combination (((2 : κ) * (7 : κ)⁻¹) * J.pMode ^ 2) * J.hω + (((2 : κ) * (63 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((4 : κ) * (63 : κ)⁻¹) * J.x * (J.ε 0)) * J.unit_sub_one

private lemma uq_hr2Ext_open_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 8 = (2 : κ) * (J.ε 0) * (J.rExt 0 8) + ((29 : κ) * (36 : κ)⁻¹) * J.ω * J.x ^ 4 + (3 : κ) * J.ω * J.x ^ 3 * J.pMode + (-((2 : κ)⁻¹)) * J.ω * J.x ^ 2 + -(J.ω * J.x * J.pMode) + ((3 : κ)⁻¹) * J.ω * J.x * J.o ^ 2 + (-((8 : κ) * (81 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + ((36 : κ)⁻¹) * J.ω + (3 : κ) * J.x ^ 3 * J.pMode + ((7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 + -(J.x * J.pMode) + ((2 : κ) * (3 : κ)⁻¹) * J.x * J.o ^ 2 + (-((16 : κ) * (81 : κ)⁻¹)) * J.x * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM, uq_hrExt_0_4 J hM, uq_hrExt_0_5 J hM, uq_hrExt_0_6 J hM, uq_hrExt_0_7 J hM]; linear_combination (((67 : κ) * (108 : κ)⁻¹) * J.x ^ 4 * ((J.ε 0)) ^ 2 + ((2 : κ) * (3 : κ)⁻¹) * J.x ^ 3 * J.pMode * ((J.ε 0)) ^ 2 + ((2 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * ((J.ε 0)) ^ 2 + (-((7 : κ) * (18 : κ)⁻¹)) * J.x ^ 2 * ((J.ε 0)) ^ 2 + (-((2 : κ) * (9 : κ)⁻¹)) * J.x * J.pMode * ((J.ε 0)) ^ 2 + ((36 : κ)⁻¹) * ((J.ε 0)) ^ 2) * J.hω + (((29 : κ) * (36 : κ)⁻¹) * J.ω * J.x ^ 4 + (3 : κ) * J.ω * J.x ^ 3 * J.pMode + (-((2 : κ)⁻¹)) * J.ω * J.x ^ 2 + -(J.ω * J.x * J.pMode) + ((3 : κ)⁻¹) * J.ω * J.x * J.o ^ 2 + ((36 : κ)⁻¹) * J.ω + (3 : κ) * J.x ^ 3 * J.pMode + ((7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 + -(J.x * J.pMode) + ((2 : κ) * (3 : κ)⁻¹) * J.x * J.o ^ 2) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 0 8 = ((35 : κ) * (72 : κ)⁻¹) * J.ω * J.x ^ 4 * (J.ε 0) + ((5 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((378 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((5 : κ) * (12 : κ)⁻¹)) * J.ω * J.x ^ 2 * (J.ε 0) + (-((23 : κ) * (21 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 3 * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + ((2 : κ)⁻¹) * J.ω * J.x * J.o ^ 2 * (J.ε 0) + (-((41 : κ) * (378 : κ)⁻¹)) * J.ω * J.x + ((24 : κ)⁻¹) * J.ω * (J.ε 0) + ((5 : κ) * (2 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((189 : κ)⁻¹)) * J.x ^ 3 + ((3 : κ) * (14 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + J.x * J.o ^ 2 * (J.ε 0) + (-((41 : κ) * (189 : κ)⁻¹)) * J.x + (-((14 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 0 8 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_0_0 J hM, uq_hsExt_0_1 J hM, uq_hsExt_0_2 J hM, uq_hsExt_0_3 J hM, uq_hsExt_0_4 J hM, uq_hsExt_0_5 J hM, uq_hsExt_0_6 J hM, uq_hsExt_0_7 J hM, uq_hsExt_0_8 J hM, uq_hr2Ext_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hr2Ext_0_4 J hM, uq_hr2Ext_0_5 J hM, uq_hr2Ext_0_6 J hM, uq_hr2Ext_0_7 J hM, uq_hr2Ext_open_0_8 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (((16 : κ) * (27 : κ)⁻¹) * J.x ^ 4 * (J.ε 0) + ((8 : κ) * (9 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((4 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((14 : κ) * (27 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (-((4 : κ) * (9 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((18 : κ)⁻¹) * (J.ε 0)) * J.hω + ((-((378 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((41 : κ) * (378 : κ)⁻¹)) * J.ω * J.x + (-((189 : κ)⁻¹)) * J.x ^ 3 + (-((41 : κ) * (189 : κ)⁻¹)) * J.x + -((J.rExt 0 8))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 8 = ((16 : κ) * (9 : κ)⁻¹) * J.ω * J.x ^ 4 + (8 : κ) * J.ω * J.x ^ 3 * J.pMode + (-((189 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + (-((4 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 + (-((46 : κ) * (21 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 3 + (-(4 : κ)) * J.ω * J.x * J.pMode + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.x * J.o ^ 2 + (-((179 : κ) * (567 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + ((9 : κ)⁻¹) * J.ω + (8 : κ) * J.x ^ 3 * J.pMode + (-((2 : κ) * (189 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((4 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 + (-(4 : κ)) * J.x * J.pMode + ((8 : κ) * (3 : κ)⁻¹) * J.x * J.o ^ 2 + (-((358 : κ) * (567 : κ)⁻¹)) * J.x * (J.ε 0) + (-((7 : κ)⁻¹)) * J.pMode ^ 2 :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM, uq_hrExt_0_4 J hM, uq_hrExt_0_5 J hM, uq_hrExt_0_6 J hM, uq_hrExt_0_7 J hM, uq_hrExt_0_8 J hM]; linear_combination (((67 : κ) * (108 : κ)⁻¹) * J.x ^ 4 * ((J.ε 0)) ^ 2 + ((2 : κ) * (3 : κ)⁻¹) * J.x ^ 3 * J.pMode * ((J.ε 0)) ^ 2 + ((2 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * ((J.ε 0)) ^ 2 + (-((7 : κ) * (18 : κ)⁻¹)) * J.x ^ 2 * ((J.ε 0)) ^ 2 + (-((2 : κ) * (9 : κ)⁻¹)) * J.x * J.pMode * ((J.ε 0)) ^ 2 + ((36 : κ)⁻¹) * ((J.ε 0)) ^ 2) * J.hω + (((16 : κ) * (9 : κ)⁻¹) * J.ω * J.x ^ 4 + (8 : κ) * J.ω * J.x ^ 3 * J.pMode + (-((4 : κ) * (3 : κ)⁻¹)) * J.ω * J.x ^ 2 + (-((46 : κ) * (21 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 3 + (-(4 : κ)) * J.ω * J.x * J.pMode + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.x * J.o ^ 2 + ((9 : κ)⁻¹) * J.ω + (8 : κ) * J.x ^ 3 * J.pMode + ((4 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 + (-(4 : κ)) * J.x * J.pMode + ((8 : κ) * (3 : κ)⁻¹) * J.x * J.o ^ 2 + (-((7 : κ)⁻¹)) * J.pMode ^ 2) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 0 8 = ((35 : κ) * (8 : κ)⁻¹) * J.ω * J.x ^ 4 * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((126 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((35 : κ) * (12 : κ)⁻¹)) * J.ω * J.x ^ 2 * (J.ε 0) + (-((23 : κ) * (7 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 3 * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + ((5 : κ) * (2 : κ)⁻¹) * J.ω * J.x * J.o ^ 2 * (J.ε 0) + (-((235 : κ) * (378 : κ)⁻¹)) * J.ω * J.x + ((5 : κ) * (24 : κ)⁻¹) * J.ω * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + (-((63 : κ)⁻¹)) * J.x ^ 3 + ((15 : κ) * (14 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (5 : κ) * J.x * J.o ^ 2 * (J.ε 0) + (-((235 : κ) * (189 : κ)⁻¹)) * J.x + (-((3 : κ) * (14 : κ)⁻¹)) * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_0_0 J hM, uq_hrExt_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hrExt_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hrExt_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hrExt_0_3 J hM, uq_hr2Ext_0_4 J hM, uq_hrExt_0_4 J hM, uq_hr2Ext_0_5 J hM, uq_hrExt_0_5 J hM, uq_hr2Ext_0_6 J hM, uq_hrExt_0_6 J hM, uq_hr2Ext_0_7 J hM, uq_hrExt_0_7 J hM, uq_hr2Ext_0_8 J hM, uq_hrExt_0_8 J hM]; linear_combination (((44 : κ) * (27 : κ)⁻¹) * J.x ^ 4 * (J.ε 0) + ((14 : κ) * (9 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((4 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((49 : κ) * (54 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (-((4 : κ) * (9 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + ((18 : κ)⁻¹) * (J.ε 0)) * J.hω + ((-((189 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((235 : κ) * (567 : κ)⁻¹)) * J.ω * J.x + (-((2 : κ) * (189 : κ)⁻¹)) * J.x ^ 3 + (-((470 : κ) * (567 : κ)⁻¹)) * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtX_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 0 8 = ((35 : κ) * (8 : κ)⁻¹) * J.ω * J.x ^ 5 * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 4 * J.pMode * (J.ε 0) + (-((126 : κ)⁻¹)) * J.ω * J.x ^ 4 + (-((175 : κ) * (36 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + (-((23 : κ) * (7 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-(15 : κ)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((7 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((86 : κ) * (189 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((25 : κ) * (24 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((23 : κ) * (21 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.ω * J.o ^ 2 * (J.ε 0) + ((23 : κ) * (162 : κ)⁻¹) * J.ω + ((35 : κ) * (2 : κ)⁻¹) * J.x ^ 4 * J.pMode * (J.ε 0) + (-((63 : κ)⁻¹)) * J.x ^ 4 + ((15 : κ) * (14 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-(15 : κ)) * J.x ^ 2 * J.pMode * (J.ε 0) + (7 : κ) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((172 : κ) * (189 : κ)⁻¹)) * J.x ^ 2 + (-((9 : κ) * (14 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.pMode * (J.ε 0) + (-(3 : κ)) * J.o ^ 2 * (J.ε 0) + ((23 : κ) * (81 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwx_1 J hM, uq_hux_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwx_2 J hM, uq_hux_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwx_3 J hM, uq_hux_0_3 J hM, uq_hcExt_0_3 J hM, uq_hwx_4 J hM, uq_hux_0_4 J hM, uq_hcExt_0_4 J hM, uq_hwx_5 J hM, uq_hux_0_5 J hM, uq_hcExt_0_5 J hM, uq_hwx_6 J hM, uq_hux_0_6 J hM, uq_hcExt_0_6 J hM, uq_hwx_7 J hM, uq_hux_0_7 J hM, uq_hcExt_0_7 J hM, uq_hwx_8 J hM, uq_hux_0_8 J hM, uq_hcExt_0_8 J hM]; linear_combination ((-((35 : κ) * (27 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-((5 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((6 : κ) * (7 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (9 : κ)⁻¹) * J.x * (J.ε 0) + ((3 : κ)⁻¹) * J.pMode * (J.ε 0)) * J.hω + (-(J.ω * J.o ^ 2 * (J.ε 0)) + (-(2 : κ)) * J.o ^ 2 * (J.ε 0)) * J.unit_sub_one + (((6 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((162 : κ)⁻¹)) * J.ω + ((3 : κ)⁻¹) * J.x ^ 2 + (-((81 : κ)⁻¹))) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtY_0_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 0 8 = ((35 : κ) * (8 : κ)⁻¹) * J.ω * J.y * J.x ^ 4 * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.ω * J.y * J.x ^ 3 * J.pMode * (J.ε 0) + (-((126 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 + (-((35 : κ) * (12 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * (J.ε 0) + (-((23 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * (J.ε 0) + ((7 : κ) * (2 : κ)⁻¹) * J.ω * J.y * J.x * J.o ^ 2 * (J.ε 0) + (-((173 : κ) * (378 : κ)⁻¹)) * J.ω * J.y * J.x + ((5 : κ) * (24 : κ)⁻¹) * J.ω * J.y * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.y * J.x ^ 3 * J.pMode * (J.ε 0) + (-((63 : κ)⁻¹)) * J.y * J.x ^ 3 + ((15 : κ) * (14 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.y * J.x * J.pMode * (J.ε 0) + (7 : κ) * J.y * J.x * J.o ^ 2 * (J.ε 0) + (-((173 : κ) * (189 : κ)⁻¹)) * J.y * J.x + (-((3 : κ) * (14 : κ)⁻¹)) * J.y * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwy_1 J hM, uq_huy_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwy_2 J hM, uq_huy_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwy_3 J hM, uq_huy_0_3 J hM, uq_hcExt_0_3 J hM, uq_hwy_4 J hM, uq_huy_0_4 J hM, uq_hcExt_0_4 J hM, uq_hwy_5 J hM, uq_huy_0_5 J hM, uq_hcExt_0_5 J hM, uq_hwy_6 J hM, uq_huy_0_6 J hM, uq_hcExt_0_6 J hM, uq_hwy_7 J hM, uq_huy_0_7 J hM, uq_hcExt_0_7 J hM, uq_hwy_8 J hM, uq_huy_0_8 J hM, uq_hcExt_0_8 J hM]; linear_combination (((31 : κ) * (189 : κ)⁻¹) * J.ω * J.y * J.x + ((62 : κ) * (189 : κ)⁻¹) * J.y * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hsExt_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 1 8 = ((189 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + (-((46 : κ) * (21 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 3 + (-((5 : κ) * (63 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 + (-((189 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-((46 : κ) * (21 : κ)⁻¹)) * J.x * J.pMode ^ 3 + ((5 : κ) * (63 : κ)⁻¹) * J.x * (J.ε 0) + (-((7 : κ)⁻¹)) * J.pMode ^ 2 :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_1_0 J hM, uq_huy_1_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_1_1 J hM, uq_huy_1_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_1_2 J hM, uq_huy_1_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_1_3 J hM, uq_huy_1_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_1_4 J hM, uq_huy_1_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_1_5 J hM, uq_huy_1_5 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_1_6 J hM, uq_huy_1_6 J hM, uq_hwx_7 J hM, uq_hwy_7 J hM, uq_hux_1_7 J hM, uq_huy_1_7 J hM, uq_hwx_8 J hM, uq_hwy_8 J hM, uq_hux_1_8 J hM, uq_huy_1_8 J hM]; linear_combination (((3 : κ) * (7 : κ)⁻¹) * J.pMode ^ 2) * J.hω + (((2 : κ) * (63 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.x * (J.ε 0)) * J.unit_sub_one

private lemma uq_hr2Ext_open_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 8 = (2 : κ) * (J.ε 0) * (J.rExt 1 8) + (-((29 : κ) * (36 : κ)⁻¹)) * J.ω * J.x ^ 4 + (3 : κ) * J.ω * J.x ^ 3 * J.pMode + (-((7 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 + ((2 : κ)⁻¹) * J.ω * J.x ^ 2 + -(J.ω * J.x * J.pMode) + ((3 : κ)⁻¹) * J.ω * J.x * J.o ^ 2 + (-((8 : κ) * (81 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((36 : κ)⁻¹)) * J.ω + (-((29 : κ) * (36 : κ)⁻¹)) * J.x ^ 4 + (3 : κ) * J.x ^ 3 * J.pMode + (-((7 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 + ((2 : κ)⁻¹) * J.x ^ 2 + -(J.x * J.pMode) + (-((3 : κ)⁻¹)) * J.x * J.o ^ 2 + ((8 : κ) * (81 : κ)⁻¹) * J.x * (J.ε 0) + (-((36 : κ)⁻¹)) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM, uq_hrExt_1_4 J hM, uq_hrExt_1_5 J hM, uq_hrExt_1_6 J hM, uq_hrExt_1_7 J hM]; linear_combination (((67 : κ) * (108 : κ)⁻¹) * J.x ^ 4 * ((J.ε 0)) ^ 2 + (-((7 : κ) * (3 : κ)⁻¹)) * J.x ^ 3 * J.pMode * ((J.ε 0)) ^ 2 + ((3 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * ((J.ε 0)) ^ 2 + (-((7 : κ) * (18 : κ)⁻¹)) * J.x ^ 2 * ((J.ε 0)) ^ 2 + ((7 : κ) * (9 : κ)⁻¹) * J.x * J.pMode * ((J.ε 0)) ^ 2 + ((36 : κ)⁻¹) * ((J.ε 0)) ^ 2) * J.hω + ((-((29 : κ) * (36 : κ)⁻¹)) * J.ω * J.x ^ 4 + (3 : κ) * J.ω * J.x ^ 3 * J.pMode + (-((7 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 + ((2 : κ)⁻¹) * J.ω * J.x ^ 2 + -(J.ω * J.x * J.pMode) + ((3 : κ)⁻¹) * J.ω * J.x * J.o ^ 2 + (-((36 : κ)⁻¹)) * J.ω + (-((29 : κ) * (36 : κ)⁻¹)) * J.x ^ 4 + (3 : κ) * J.x ^ 3 * J.pMode + (-((7 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 + ((2 : κ)⁻¹) * J.x ^ 2 + -(J.x * J.pMode) + (-((3 : κ)⁻¹)) * J.x * J.o ^ 2 + (-((36 : κ)⁻¹))) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 1 8 = (-((35 : κ) * (72 : κ)⁻¹)) * J.ω * J.x ^ 4 * (J.ε 0) + ((5 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((378 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((3 : κ) * (14 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (12 : κ)⁻¹) * J.ω * J.x ^ 2 * (J.ε 0) + ((23 : κ) * (21 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 3 * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + ((2 : κ)⁻¹) * J.ω * J.x * J.o ^ 2 * (J.ε 0) + (-((41 : κ) * (378 : κ)⁻¹)) * J.ω * J.x + ((14 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-((24 : κ)⁻¹)) * J.ω * (J.ε 0) + (-((35 : κ) * (72 : κ)⁻¹)) * J.x ^ 4 * (J.ε 0) + ((5 : κ) * (2 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((378 : κ)⁻¹) * J.x ^ 3 + (-((3 : κ) * (14 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (12 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + ((23 : κ) * (21 : κ)⁻¹) * J.x * J.pMode ^ 3 * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((2 : κ)⁻¹)) * J.x * J.o ^ 2 * (J.ε 0) + ((41 : κ) * (378 : κ)⁻¹) * J.x + ((14 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) + (-((24 : κ)⁻¹)) * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 1 8 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_1_0 J hM, uq_hsExt_1_1 J hM, uq_hsExt_1_2 J hM, uq_hsExt_1_3 J hM, uq_hsExt_1_4 J hM, uq_hsExt_1_5 J hM, uq_hsExt_1_6 J hM, uq_hsExt_1_7 J hM, uq_hsExt_1_8 J hM, uq_hr2Ext_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hr2Ext_1_4 J hM, uq_hr2Ext_1_5 J hM, uq_hr2Ext_1_6 J hM, uq_hr2Ext_1_7 J hM, uq_hr2Ext_open_1_8 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (((16 : κ) * (27 : κ)⁻¹) * J.x ^ 4 * (J.ε 0) + (-((28 : κ) * (9 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((6 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((14 : κ) * (27 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + ((14 : κ) * (9 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((18 : κ)⁻¹) * (J.ε 0)) * J.hω + ((-((378 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((41 : κ) * (378 : κ)⁻¹)) * J.ω * J.x + ((378 : κ)⁻¹) * J.x ^ 3 + ((41 : κ) * (378 : κ)⁻¹) * J.x + -((J.rExt 1 8))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 8 = (-((16 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 4 + (8 : κ) * J.ω * J.x ^ 3 * J.pMode + (-((189 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + (-((4 : κ) * (7 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 + ((46 : κ) * (21 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 3 + (-(4 : κ)) * J.ω * J.x * J.pMode + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.x * J.o ^ 2 + (-((179 : κ) * (567 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + ((7 : κ)⁻¹) * J.ω * J.pMode ^ 2 + (-((9 : κ)⁻¹)) * J.ω + (-((16 : κ) * (9 : κ)⁻¹)) * J.x ^ 4 + (8 : κ) * J.x ^ 3 * J.pMode + ((189 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((4 : κ) * (7 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 + ((4 : κ) * (3 : κ)⁻¹) * J.x ^ 2 + ((46 : κ) * (21 : κ)⁻¹) * J.x * J.pMode ^ 3 + (-(4 : κ)) * J.x * J.pMode + (-((4 : κ) * (3 : κ)⁻¹)) * J.x * J.o ^ 2 + ((179 : κ) * (567 : κ)⁻¹) * J.x * (J.ε 0) + ((7 : κ)⁻¹) * J.pMode ^ 2 + (-((9 : κ)⁻¹)) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM, uq_hrExt_1_4 J hM, uq_hrExt_1_5 J hM, uq_hrExt_1_6 J hM, uq_hrExt_1_7 J hM, uq_hrExt_1_8 J hM]; linear_combination (((67 : κ) * (108 : κ)⁻¹) * J.x ^ 4 * ((J.ε 0)) ^ 2 + (-((7 : κ) * (3 : κ)⁻¹)) * J.x ^ 3 * J.pMode * ((J.ε 0)) ^ 2 + ((3 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * ((J.ε 0)) ^ 2 + (-((7 : κ) * (18 : κ)⁻¹)) * J.x ^ 2 * ((J.ε 0)) ^ 2 + ((7 : κ) * (9 : κ)⁻¹) * J.x * J.pMode * ((J.ε 0)) ^ 2 + ((36 : κ)⁻¹) * ((J.ε 0)) ^ 2) * J.hω + ((-((16 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 4 + (8 : κ) * J.ω * J.x ^ 3 * J.pMode + (-((4 : κ) * (7 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 + ((46 : κ) * (21 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 3 + (-(4 : κ)) * J.ω * J.x * J.pMode + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.x * J.o ^ 2 + ((7 : κ)⁻¹) * J.ω * J.pMode ^ 2 + (-((9 : κ)⁻¹)) * J.ω + (-((16 : κ) * (9 : κ)⁻¹)) * J.x ^ 4 + (8 : κ) * J.x ^ 3 * J.pMode + (-((4 : κ) * (7 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 + ((4 : κ) * (3 : κ)⁻¹) * J.x ^ 2 + ((46 : κ) * (21 : κ)⁻¹) * J.x * J.pMode ^ 3 + (-(4 : κ)) * J.x * J.pMode + (-((4 : κ) * (3 : κ)⁻¹)) * J.x * J.o ^ 2 + ((7 : κ)⁻¹) * J.pMode ^ 2 + (-((9 : κ)⁻¹))) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 1 8 = (-((35 : κ) * (8 : κ)⁻¹)) * J.ω * J.x ^ 4 * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + (-((126 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((15 : κ) * (14 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((35 : κ) * (12 : κ)⁻¹) * J.ω * J.x ^ 2 * (J.ε 0) + ((23 : κ) * (7 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 3 * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + ((5 : κ) * (2 : κ)⁻¹) * J.ω * J.x * J.o ^ 2 * (J.ε 0) + (-((235 : κ) * (378 : κ)⁻¹)) * J.ω * J.x + ((3 : κ) * (14 : κ)⁻¹) * J.ω * J.pMode ^ 2 * (J.ε 0) + (-((5 : κ) * (24 : κ)⁻¹)) * J.ω * (J.ε 0) + (-((35 : κ) * (8 : κ)⁻¹)) * J.x ^ 4 * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((126 : κ)⁻¹) * J.x ^ 3 + (-((15 : κ) * (14 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((35 : κ) * (12 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + ((23 : κ) * (7 : κ)⁻¹) * J.x * J.pMode ^ 3 * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((5 : κ) * (2 : κ)⁻¹)) * J.x * J.o ^ 2 * (J.ε 0) + ((235 : κ) * (378 : κ)⁻¹) * J.x + ((3 : κ) * (14 : κ)⁻¹) * J.pMode ^ 2 * (J.ε 0) + (-((5 : κ) * (24 : κ)⁻¹)) * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_1_0 J hM, uq_hrExt_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hrExt_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hrExt_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hrExt_1_3 J hM, uq_hr2Ext_1_4 J hM, uq_hrExt_1_4 J hM, uq_hr2Ext_1_5 J hM, uq_hrExt_1_5 J hM, uq_hr2Ext_1_6 J hM, uq_hrExt_1_6 J hM, uq_hr2Ext_1_7 J hM, uq_hrExt_1_7 J hM, uq_hr2Ext_1_8 J hM, uq_hrExt_1_8 J hM]; linear_combination (((44 : κ) * (27 : κ)⁻¹) * J.x ^ 4 * (J.ε 0) + (-((49 : κ) * (9 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((6 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((49 : κ) * (54 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + ((14 : κ) * (9 : κ)⁻¹) * J.x * J.pMode * (J.ε 0) + ((18 : κ)⁻¹) * (J.ε 0)) * J.hω + ((-((189 : κ)⁻¹)) * J.ω * J.x ^ 3 + (-((235 : κ) * (567 : κ)⁻¹)) * J.ω * J.x + ((189 : κ)⁻¹) * J.x ^ 3 + ((235 : κ) * (567 : κ)⁻¹) * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtX_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 1 8 = (-((35 : κ) * (8 : κ)⁻¹)) * J.ω * J.x ^ 5 * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 4 * J.pMode * (J.ε 0) + (-((126 : κ)⁻¹)) * J.ω * J.x ^ 4 + (-((15 : κ) * (14 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((175 : κ) * (36 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + ((23 : κ) * (7 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-(15 : κ)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + ((7 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((86 : κ) * (189 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((9 : κ) * (14 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((25 : κ) * (24 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((23 : κ) * (21 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.ω * J.o ^ 2 * (J.ε 0) + ((23 : κ) * (162 : κ)⁻¹) * J.ω + (-((35 : κ) * (8 : κ)⁻¹)) * J.x ^ 5 * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.x ^ 4 * J.pMode * (J.ε 0) + ((126 : κ)⁻¹) * J.x ^ 4 + (-((15 : κ) * (14 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((175 : κ) * (36 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + ((23 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-(15 : κ)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((7 : κ) * (2 : κ)⁻¹)) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((86 : κ) * (189 : κ)⁻¹) * J.x ^ 2 + ((9 : κ) * (14 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((25 : κ) * (24 : κ)⁻¹)) * J.x * (J.ε 0) + (-((23 : κ) * (21 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.pMode * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.o ^ 2 * (J.ε 0) + (-((23 : κ) * (162 : κ)⁻¹)) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwx_1 J hM, uq_hux_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwx_2 J hM, uq_hux_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwx_3 J hM, uq_hux_1_3 J hM, uq_hcExt_1_3 J hM, uq_hwx_4 J hM, uq_hux_1_4 J hM, uq_hcExt_1_4 J hM, uq_hwx_5 J hM, uq_hux_1_5 J hM, uq_hcExt_1_5 J hM, uq_hwx_6 J hM, uq_hux_1_6 J hM, uq_hcExt_1_6 J hM, uq_hwx_7 J hM, uq_hux_1_7 J hM, uq_hcExt_1_7 J hM, uq_hwx_8 J hM, uq_hux_1_8 J hM, uq_hcExt_1_8 J hM]; linear_combination ((-((35 : κ) * (27 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((35 : κ) * (6 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((5 : κ) * (9 : κ)⁻¹) * J.x * (J.ε 0) + (-((7 : κ) * (6 : κ)⁻¹)) * J.pMode * (J.ε 0)) * J.hω + (-(J.ω * J.o ^ 2 * (J.ε 0)) + J.o ^ 2 * (J.ε 0)) * J.unit_sub_one + (((6 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((162 : κ)⁻¹)) * J.ω + (-((6 : κ)⁻¹)) * J.x ^ 2 + ((162 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtY_1_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 1 8 = (-((35 : κ) * (8 : κ)⁻¹)) * J.ω * J.y * J.x ^ 4 * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.ω * J.y * J.x ^ 3 * J.pMode * (J.ε 0) + (-((126 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 + (-((15 : κ) * (14 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((35 : κ) * (12 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * (J.ε 0) + ((23 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * (J.ε 0) + ((7 : κ) * (2 : κ)⁻¹) * J.ω * J.y * J.x * J.o ^ 2 * (J.ε 0) + (-((173 : κ) * (378 : κ)⁻¹)) * J.ω * J.y * J.x + ((3 : κ) * (14 : κ)⁻¹) * J.ω * J.y * J.pMode ^ 2 * (J.ε 0) + (-((5 : κ) * (24 : κ)⁻¹)) * J.ω * J.y * (J.ε 0) + (-((35 : κ) * (8 : κ)⁻¹)) * J.y * J.x ^ 4 * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.y * J.x ^ 3 * J.pMode * (J.ε 0) + ((126 : κ)⁻¹) * J.y * J.x ^ 3 + (-((15 : κ) * (14 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((35 : κ) * (12 : κ)⁻¹) * J.y * J.x ^ 2 * (J.ε 0) + ((23 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.y * J.x * J.pMode * (J.ε 0) + (-((7 : κ) * (2 : κ)⁻¹)) * J.y * J.x * J.o ^ 2 * (J.ε 0) + ((173 : κ) * (378 : κ)⁻¹) * J.y * J.x + ((3 : κ) * (14 : κ)⁻¹) * J.y * J.pMode ^ 2 * (J.ε 0) + (-((5 : κ) * (24 : κ)⁻¹)) * J.y * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwy_1 J hM, uq_huy_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwy_2 J hM, uq_huy_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwy_3 J hM, uq_huy_1_3 J hM, uq_hcExt_1_3 J hM, uq_hwy_4 J hM, uq_huy_1_4 J hM, uq_hcExt_1_4 J hM, uq_hwy_5 J hM, uq_huy_1_5 J hM, uq_hcExt_1_5 J hM, uq_hwy_6 J hM, uq_huy_1_6 J hM, uq_hcExt_1_6 J hM, uq_hwy_7 J hM, uq_huy_1_7 J hM, uq_hcExt_1_7 J hM, uq_hwy_8 J hM, uq_huy_1_8 J hM, uq_hcExt_1_8 J hM]; linear_combination (((31 : κ) * (189 : κ)⁻¹) * J.ω * J.y * J.x + (-((31 : κ) * (189 : κ)⁻¹)) * J.y * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hsExt_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 2 8 = (-((2 : κ) * (189 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((10 : κ) * (63 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((7 : κ)⁻¹) * J.ω * J.pMode ^ 2 + (-((189 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((46 : κ) * (21 : κ)⁻¹) * J.x * J.pMode ^ 3 + ((5 : κ) * (63 : κ)⁻¹) * J.x * (J.ε 0) :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_2_0 J hM, uq_huy_2_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_2_1 J hM, uq_huy_2_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_2_2 J hM, uq_huy_2_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_2_3 J hM, uq_huy_2_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_2_4 J hM, uq_huy_2_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_2_5 J hM, uq_huy_2_5 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_2_6 J hM, uq_huy_2_6 J hM, uq_hwx_7 J hM, uq_hwy_7 J hM, uq_hux_2_7 J hM, uq_huy_2_7 J hM, uq_hwx_8 J hM, uq_hwy_8 J hM, uq_hux_2_8 J hM, uq_huy_2_8 J hM]; linear_combination (((3 : κ) * (7 : κ)⁻¹) * J.pMode ^ 2) * J.hω + ((-((4 : κ) * (63 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.x * (J.ε 0)) * J.unit_sub_one

private lemma uq_hr2Ext_open_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 8 = (2 : κ) * (J.ε 0) * (J.rExt 2 8) + (3 : κ) * J.ω * J.x ^ 3 * J.pMode + ((7 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 + -(J.ω * J.x * J.pMode) + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x * J.o ^ 2 + ((16 : κ) * (81 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((29 : κ) * (36 : κ)⁻¹) * J.x ^ 4 + (3 : κ) * J.x ^ 3 * J.pMode + (-((2 : κ)⁻¹)) * J.x ^ 2 + -(J.x * J.pMode) + (-((3 : κ)⁻¹)) * J.x * J.o ^ 2 + ((8 : κ) * (81 : κ)⁻¹) * J.x * (J.ε 0) + ((36 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM, uq_hrExt_2_4 J hM, uq_hrExt_2_5 J hM, uq_hrExt_2_6 J hM, uq_hrExt_2_7 J hM]; linear_combination ((-((20 : κ) * (27 : κ)⁻¹)) * J.x ^ 4 * ((J.ε 0)) ^ 2 + (-((4 : κ) * (3 : κ)⁻¹)) * J.x ^ 3 * J.pMode * ((J.ε 0)) ^ 2 + ((3 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * ((J.ε 0)) ^ 2 + ((4 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * ((J.ε 0)) ^ 2 + ((4 : κ) * (9 : κ)⁻¹) * J.x * J.pMode * ((J.ε 0)) ^ 2) * J.hω + ((3 : κ) * J.ω * J.x ^ 3 * J.pMode + ((7 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 + -(J.ω * J.x * J.pMode) + (-((2 : κ) * (3 : κ)⁻¹)) * J.ω * J.x * J.o ^ 2 + ((29 : κ) * (36 : κ)⁻¹) * J.x ^ 4 + (3 : κ) * J.x ^ 3 * J.pMode + (-((2 : κ)⁻¹)) * J.x ^ 2 + -(J.x * J.pMode) + (-((3 : κ)⁻¹)) * J.x * J.o ^ 2 + ((36 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 2 8 = ((5 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((189 : κ)⁻¹) * J.ω * J.x ^ 3 + ((3 : κ) * (14 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + -(J.ω * J.x * J.o ^ 2 * (J.ε 0)) + ((41 : κ) * (189 : κ)⁻¹) * J.ω * J.x + (-((14 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((35 : κ) * (72 : κ)⁻¹) * J.x ^ 4 * (J.ε 0) + ((5 : κ) * (2 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((378 : κ)⁻¹) * J.x ^ 3 + (-((5 : κ) * (12 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (-((23 : κ) * (21 : κ)⁻¹)) * J.x * J.pMode ^ 3 * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((2 : κ)⁻¹)) * J.x * J.o ^ 2 * (J.ε 0) + ((41 : κ) * (378 : κ)⁻¹) * J.x + ((24 : κ)⁻¹) * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 2 8 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_2_0 J hM, uq_hsExt_2_1 J hM, uq_hsExt_2_2 J hM, uq_hsExt_2_3 J hM, uq_hsExt_2_4 J hM, uq_hsExt_2_5 J hM, uq_hsExt_2_6 J hM, uq_hsExt_2_7 J hM, uq_hsExt_2_8 J hM, uq_hr2Ext_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hr2Ext_2_4 J hM, uq_hr2Ext_2_5 J hM, uq_hr2Ext_2_6 J hM, uq_hr2Ext_2_7 J hM, uq_hr2Ext_open_2_8 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + ((-((32 : κ) * (27 : κ)⁻¹)) * J.x ^ 4 * (J.ε 0) + (-((16 : κ) * (9 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((6 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((16 : κ) * (27 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + ((8 : κ) * (9 : κ)⁻¹) * J.x * J.pMode * (J.ε 0)) * J.hω + (((189 : κ)⁻¹) * J.ω * J.x ^ 3 + ((41 : κ) * (189 : κ)⁻¹) * J.ω * J.x + ((378 : κ)⁻¹) * J.x ^ 3 + ((41 : κ) * (378 : κ)⁻¹) * J.x + -((J.rExt 2 8))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 8 = (8 : κ) * J.ω * J.x ^ 3 * J.pMode + ((2 : κ) * (189 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + ((4 : κ) * (7 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 + (-(4 : κ)) * J.ω * J.x * J.pMode + (-((8 : κ) * (3 : κ)⁻¹)) * J.ω * J.x * J.o ^ 2 + ((358 : κ) * (567 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 + ((16 : κ) * (9 : κ)⁻¹) * J.x ^ 4 + (8 : κ) * J.x ^ 3 * J.pMode + ((189 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((4 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 + (-((46 : κ) * (21 : κ)⁻¹)) * J.x * J.pMode ^ 3 + (-(4 : κ)) * J.x * J.pMode + (-((4 : κ) * (3 : κ)⁻¹)) * J.x * J.o ^ 2 + ((179 : κ) * (567 : κ)⁻¹) * J.x * (J.ε 0) + ((9 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM, uq_hrExt_2_4 J hM, uq_hrExt_2_5 J hM, uq_hrExt_2_6 J hM, uq_hrExt_2_7 J hM, uq_hrExt_2_8 J hM]; linear_combination ((-((20 : κ) * (27 : κ)⁻¹)) * J.x ^ 4 * ((J.ε 0)) ^ 2 + (-((4 : κ) * (3 : κ)⁻¹)) * J.x ^ 3 * J.pMode * ((J.ε 0)) ^ 2 + ((3 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * ((J.ε 0)) ^ 2 + ((4 : κ) * (9 : κ)⁻¹) * J.x ^ 2 * ((J.ε 0)) ^ 2 + ((4 : κ) * (9 : κ)⁻¹) * J.x * J.pMode * ((J.ε 0)) ^ 2) * J.hω + ((8 : κ) * J.ω * J.x ^ 3 * J.pMode + ((4 : κ) * (7 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 + (-(4 : κ)) * J.ω * J.x * J.pMode + (-((8 : κ) * (3 : κ)⁻¹)) * J.ω * J.x * J.o ^ 2 + (-((7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 + ((16 : κ) * (9 : κ)⁻¹) * J.x ^ 4 + (8 : κ) * J.x ^ 3 * J.pMode + (-((4 : κ) * (3 : κ)⁻¹)) * J.x ^ 2 + (-((46 : κ) * (21 : κ)⁻¹)) * J.x * J.pMode ^ 3 + (-(4 : κ)) * J.x * J.pMode + (-((4 : κ) * (3 : κ)⁻¹)) * J.x * J.o ^ 2 + ((9 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 2 8 = ((35 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * (J.ε 0) + ((63 : κ)⁻¹) * J.ω * J.x ^ 3 + ((15 : κ) * (14 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.ω * J.x * J.pMode * (J.ε 0) + (-(5 : κ)) * J.ω * J.x * J.o ^ 2 * (J.ε 0) + ((235 : κ) * (189 : κ)⁻¹) * J.ω * J.x + (-((3 : κ) * (14 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * (J.ε 0) + ((35 : κ) * (8 : κ)⁻¹) * J.x ^ 4 * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.x ^ 3 * J.pMode * (J.ε 0) + ((126 : κ)⁻¹) * J.x ^ 3 + (-((35 : κ) * (12 : κ)⁻¹)) * J.x ^ 2 * (J.ε 0) + (-((23 : κ) * (7 : κ)⁻¹)) * J.x * J.pMode ^ 3 * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.x * J.pMode * (J.ε 0) + (-((5 : κ) * (2 : κ)⁻¹)) * J.x * J.o ^ 2 * (J.ε 0) + ((235 : κ) * (378 : κ)⁻¹) * J.x + ((5 : κ) * (24 : κ)⁻¹) * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_2_0 J hM, uq_hrExt_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hrExt_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hrExt_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hrExt_2_3 J hM, uq_hr2Ext_2_4 J hM, uq_hrExt_2_4 J hM, uq_hr2Ext_2_5 J hM, uq_hrExt_2_5 J hM, uq_hr2Ext_2_6 J hM, uq_hrExt_2_6 J hM, uq_hr2Ext_2_7 J hM, uq_hrExt_2_7 J hM, uq_hr2Ext_2_8 J hM, uq_hrExt_2_8 J hM]; linear_combination ((-((52 : κ) * (27 : κ)⁻¹)) * J.x ^ 4 * (J.ε 0) + (-((28 : κ) * (9 : κ)⁻¹)) * J.x ^ 3 * J.pMode * (J.ε 0) + ((6 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((28 : κ) * (27 : κ)⁻¹) * J.x ^ 2 * (J.ε 0) + ((8 : κ) * (9 : κ)⁻¹) * J.x * J.pMode * (J.ε 0)) * J.hω + (((2 : κ) * (189 : κ)⁻¹) * J.ω * J.x ^ 3 + ((470 : κ) * (567 : κ)⁻¹) * J.ω * J.x + ((189 : κ)⁻¹) * J.x ^ 3 + ((235 : κ) * (567 : κ)⁻¹) * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtX_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 2 8 = ((35 : κ) * (2 : κ)⁻¹) * J.ω * J.x ^ 4 * J.pMode * (J.ε 0) + ((63 : κ)⁻¹) * J.ω * J.x ^ 4 + ((15 : κ) * (14 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-(15 : κ)) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-(7 : κ)) * J.ω * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((172 : κ) * (189 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((9 : κ) * (14 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.ω * J.pMode * (J.ε 0) + (3 : κ) * J.ω * J.o ^ 2 * (J.ε 0) + (-((23 : κ) * (81 : κ)⁻¹)) * J.ω + ((35 : κ) * (8 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.x ^ 4 * J.pMode * (J.ε 0) + ((126 : κ)⁻¹) * J.x ^ 4 + (-((175 : κ) * (36 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-((23 : κ) * (7 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-(15 : κ)) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((7 : κ) * (2 : κ)⁻¹)) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((86 : κ) * (189 : κ)⁻¹) * J.x ^ 2 + ((25 : κ) * (24 : κ)⁻¹) * J.x * (J.ε 0) + ((23 : κ) * (21 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.pMode * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.o ^ 2 * (J.ε 0) + (-((23 : κ) * (162 : κ)⁻¹)) :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwx_1 J hM, uq_hux_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwx_2 J hM, uq_hux_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwx_3 J hM, uq_hux_2_3 J hM, uq_hcExt_2_3 J hM, uq_hwx_4 J hM, uq_hux_2_4 J hM, uq_hcExt_2_4 J hM, uq_hwx_5 J hM, uq_hux_2_5 J hM, uq_hcExt_2_5 J hM, uq_hwx_6 J hM, uq_hux_2_6 J hM, uq_hcExt_2_6 J hM, uq_hwx_7 J hM, uq_hux_2_7 J hM, uq_hcExt_2_7 J hM, uq_hwx_8 J hM, uq_hux_2_8 J hM, uq_hcExt_2_8 J hM]; linear_combination (((70 : κ) * (27 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + ((10 : κ) * (3 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((10 : κ) * (9 : κ)⁻¹)) * J.x * (J.ε 0) + (-((2 : κ) * (3 : κ)⁻¹)) * J.pMode * (J.ε 0)) * J.hω + ((2 : κ) * J.ω * J.o ^ 2 * (J.ε 0) + J.o ^ 2 * (J.ε 0)) * J.unit_sub_one + ((-((3 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((81 : κ)⁻¹) * J.ω + (-((6 : κ)⁻¹)) * J.x ^ 2 + ((162 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtY_2_8 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 2 8 = ((35 : κ) * (2 : κ)⁻¹) * J.ω * J.y * J.x ^ 3 * J.pMode * (J.ε 0) + ((63 : κ)⁻¹) * J.ω * J.y * J.x ^ 3 + ((15 : κ) * (14 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * (J.ε 0) + (-(7 : κ)) * J.ω * J.y * J.x * J.o ^ 2 * (J.ε 0) + ((173 : κ) * (189 : κ)⁻¹) * J.ω * J.y * J.x + (-((3 : κ) * (14 : κ)⁻¹)) * J.ω * J.y * J.pMode ^ 2 * (J.ε 0) + ((35 : κ) * (8 : κ)⁻¹) * J.y * J.x ^ 4 * (J.ε 0) + ((35 : κ) * (2 : κ)⁻¹) * J.y * J.x ^ 3 * J.pMode * (J.ε 0) + ((126 : κ)⁻¹) * J.y * J.x ^ 3 + (-((35 : κ) * (12 : κ)⁻¹)) * J.y * J.x ^ 2 * (J.ε 0) + (-((23 : κ) * (7 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + (-((15 : κ) * (2 : κ)⁻¹)) * J.y * J.x * J.pMode * (J.ε 0) + (-((7 : κ) * (2 : κ)⁻¹)) * J.y * J.x * J.o ^ 2 * (J.ε 0) + ((173 : κ) * (378 : κ)⁻¹) * J.y * J.x + ((5 : κ) * (24 : κ)⁻¹) * J.y * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwy_1 J hM, uq_huy_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwy_2 J hM, uq_huy_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwy_3 J hM, uq_huy_2_3 J hM, uq_hcExt_2_3 J hM, uq_hwy_4 J hM, uq_huy_2_4 J hM, uq_hcExt_2_4 J hM, uq_hwy_5 J hM, uq_huy_2_5 J hM, uq_hcExt_2_5 J hM, uq_hwy_6 J hM, uq_huy_2_6 J hM, uq_hcExt_2_6 J hM, uq_hwy_7 J hM, uq_huy_2_7 J hM, uq_hcExt_2_7 J hM, uq_hwy_8 J hM, uq_huy_2_8 J hM, uq_hcExt_2_8 J hM]; linear_combination ((-((62 : κ) * (189 : κ)⁻¹)) * J.ω * J.y * J.x + (-((31 : κ) * (189 : κ)⁻¹)) * J.y * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hwx_14 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 14 = (-((10 : κ) * (33 : κ)⁻¹)) * J.ω * J.x ^ 4 * J.pMode * (J.ε 0) + ((20 : κ) * (77 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2 : κ) * (77 : κ)⁻¹)) * J.ω * J.pMode * (J.ε 0) + (-((10 : κ) * (33 : κ)⁻¹)) * J.x ^ 4 * J.pMode * (J.ε 0) + ((20 : κ) * (77 : κ)⁻¹) * J.x ^ 2 * J.pMode * (J.ε 0) + (-((2 : κ) * (77 : κ)⁻¹)) * J.pMode * (J.ε 0) :=
  by have hN := J.newton_wx 14 (by omega); simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.cast_ofNat, uq_hfExtX_0_8 J hM, uq_hfExtX_1_8 J hM, uq_hfExtX_2_8 J hM] at hN; linear_combination (((9 : κ) * (154 : κ)⁻¹)) * hN

private lemma uq_hwy_14 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 14 = (-((10 : κ) * (33 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 * J.pMode * (J.ε 0) + ((10 : κ) * (77 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * (J.ε 0) + (-((10 : κ) * (33 : κ)⁻¹)) * J.y * J.x ^ 3 * J.pMode * (J.ε 0) + ((10 : κ) * (77 : κ)⁻¹) * J.y * J.x * J.pMode * (J.ε 0) :=
  by have hN := J.newton_wy 14 (by omega); simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.cast_ofNat, uq_hfExtY_0_8 J hM, uq_hfExtY_1_8 J hM, uq_hfExtY_2_8 J hM] at hN; linear_combination (((9 : κ) * (154 : κ)⁻¹)) * hN

private lemma uq_hfIntY_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 12 = (J.uy 1 14) + -((J.uy 0 14)) + (-((205 : κ) * (924 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((4898 : κ) * (1617 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + ((41 : κ) * (924 : κ)⁻¹) * J.ω * J.y * J.pMode ^ 2 * (J.ε 0) + (-((126 : κ)⁻¹)) * J.y * J.x ^ 3 + (-((205 : κ) * (462 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((2449 : κ) * (1617 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + ((378 : κ)⁻¹) * J.y * J.x + ((41 : κ) * (462 : κ)⁻¹) * J.y * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM, uq_huy_0_10 J hM, uq_huy_1_10 J hM, uq_huy_0_11 J hM, uq_huy_1_11 J hM, uq_huy_0_12 J hM, uq_huy_1_12 J hM, uq_huy_0_13 J hM, uq_huy_1_13 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_0_7 J hM, uq_hcInt_0_8 J hM, uq_hcInt_0_9 J hM, uq_hcInt_0_10 J hM, uq_hcInt_0_11 J hM, sub_self, zero_mul]; linear_combination (((1345 : κ) * (1848 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((62 : κ) * (77 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + (-((269 : κ) * (1848 : κ)⁻¹)) * J.y * J.pMode ^ 2 * (J.ε 0)) * J.hω + ((-((126 : κ)⁻¹)) * J.y * J.x ^ 3 + ((378 : κ)⁻¹) * J.y * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hfIntY_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 12 = (J.uy 2 14) + -((J.uy 0 14)) + (-((126 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 + ((205 : κ) * (924 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((2449 : κ) * (1617 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + ((378 : κ)⁻¹) * J.ω * J.y * J.x + (-((41 : κ) * (924 : κ)⁻¹)) * J.ω * J.y * J.pMode ^ 2 * (J.ε 0) + (-((126 : κ)⁻¹)) * J.y * J.x ^ 3 + (-((205 : κ) * (924 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((2449 : κ) * (1617 : κ)⁻¹) * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + ((378 : κ)⁻¹) * J.y * J.x + ((41 : κ) * (924 : κ)⁻¹) * J.y * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM, uq_huy_0_10 J hM, uq_huy_2_10 J hM, uq_huy_0_11 J hM, uq_huy_2_11 J hM, uq_huy_0_12 J hM, uq_huy_2_12 J hM, uq_huy_0_13 J hM, uq_huy_2_13 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_1_7 J hM, uq_hcInt_1_8 J hM, uq_hcInt_1_9 J hM, uq_hcInt_1_10 J hM, uq_hcInt_1_11 J hM, sub_self, zero_mul]; linear_combination (((85 : κ) * (168 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((580 : κ) * (147 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + (-((17 : κ) * (168 : κ)⁻¹)) * J.y * J.pMode ^ 2 * (J.ε 0)) * J.hω + ((-((126 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 + ((378 : κ)⁻¹) * J.ω * J.y * J.x + (-((126 : κ)⁻¹)) * J.y * J.x ^ 3 + ((378 : κ)⁻¹) * J.y * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_hfIntY_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 12 = (J.uy 2 14) + -((J.uy 1 14)) + (-((126 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 + ((205 : κ) * (462 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((2449 : κ) * (1617 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + ((378 : κ)⁻¹) * J.ω * J.y * J.x + (-((41 : κ) * (462 : κ)⁻¹)) * J.ω * J.y * J.pMode ^ 2 * (J.ε 0) + ((205 : κ) * (924 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((4898 : κ) * (1617 : κ)⁻¹) * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + (-((41 : κ) * (924 : κ)⁻¹)) * J.y * J.pMode ^ 2 * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM, uq_huy_1_10 J hM, uq_huy_2_10 J hM, uq_huy_1_11 J hM, uq_huy_2_11 J hM, uq_huy_1_12 J hM, uq_huy_2_12 J hM, uq_huy_1_13 J hM, uq_huy_2_13 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_2_7 J hM, uq_hcInt_2_8 J hM, uq_hcInt_2_9 J hM, uq_hcInt_2_10 J hM, uq_hcInt_2_11 J hM, sub_self, zero_mul]; linear_combination ((-((205 : κ) * (924 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((5078 : κ) * (1617 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + ((41 : κ) * (924 : κ)⁻¹) * J.y * J.pMode ^ 2 * (J.ε 0)) * J.hω + ((-((126 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 + ((378 : κ)⁻¹) * J.ω * J.y * J.x) * (J.eps_sq_sub_one 0)

private lemma uq_huy_0_14 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 14 = ((35 : κ) * (1872 : κ)⁻¹) * J.ω * J.y * J.x ^ 4 * (J.ε 0) + (-((14742 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 + (-((35 : κ) * (2808 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * (J.ε 0) + (-((2110 : κ) * (63063 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (468 : κ)⁻¹) * J.ω * J.y * J.x * J.o ^ 2 * (J.ε 0) + (-((43 : κ) * (22113 : κ)⁻¹)) * J.ω * J.y * J.x + ((5 : κ) * (5616 : κ)⁻¹) * J.ω * J.y * (J.ε 0) + (-((7371 : κ)⁻¹)) * J.y * J.x ^ 3 + ((125 : κ) * (72072 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (234 : κ)⁻¹) * J.y * J.x * J.o ^ 2 * (J.ε 0) + (-((86 : κ) * (22113 : κ)⁻¹)) * J.y * J.x + (-((25 : κ) * (72072 : κ)⁻¹)) * J.y * J.pMode ^ 2 * (J.ε 0) :=
  by have hN := J.newton_uy_0 14 (by omega); have hS := J.hsum_uy 14; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_12 J hM, uq_hfIntY_1_12 J hM, uq_hfIntY_2_12 J hM, uq_hfExtY_0_8 J hM, uq_hfExtY_1_8 J hM, uq_hfExtY_2_8 J hM] at hN; linear_combination (((3 : κ) * (52 : κ)⁻¹)) * hN + (((234 : κ)⁻¹)) * hS

private lemma uq_huy_1_14 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 14 = (-((35 : κ) * (1872 : κ)⁻¹)) * J.ω * J.y * J.x ^ 4 * (J.ε 0) + (-((14742 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 + (-((125 : κ) * (72072 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((35 : κ) * (2808 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * (J.ε 0) + ((2110 : κ) * (63063 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (468 : κ)⁻¹) * J.ω * J.y * J.x * J.o ^ 2 * (J.ε 0) + (-((43 : κ) * (22113 : κ)⁻¹)) * J.ω * J.y * J.x + ((25 : κ) * (72072 : κ)⁻¹) * J.ω * J.y * J.pMode ^ 2 * (J.ε 0) + (-((5 : κ) * (5616 : κ)⁻¹)) * J.ω * J.y * (J.ε 0) + (-((35 : κ) * (1872 : κ)⁻¹)) * J.y * J.x ^ 4 * (J.ε 0) + ((14742 : κ)⁻¹) * J.y * J.x ^ 3 + (-((125 : κ) * (72072 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + ((35 : κ) * (2808 : κ)⁻¹) * J.y * J.x ^ 2 * (J.ε 0) + ((2110 : κ) * (63063 : κ)⁻¹) * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (468 : κ)⁻¹)) * J.y * J.x * J.o ^ 2 * (J.ε 0) + ((43 : κ) * (22113 : κ)⁻¹) * J.y * J.x + ((25 : κ) * (72072 : κ)⁻¹) * J.y * J.pMode ^ 2 * (J.ε 0) + (-((5 : κ) * (5616 : κ)⁻¹)) * J.y * (J.ε 0) :=
  by have hN := J.newton_uy_1 14 (by omega); have hS := J.hsum_uy 14; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_12 J hM, uq_hfIntY_1_12 J hM, uq_hfIntY_2_12 J hM, uq_hfExtY_0_8 J hM, uq_hfExtY_1_8 J hM, uq_hfExtY_2_8 J hM] at hN; linear_combination (((3 : κ) * (52 : κ)⁻¹)) * hN + (((234 : κ)⁻¹)) * hS

private lemma uq_huy_2_14 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 14 = ((7371 : κ)⁻¹) * J.ω * J.y * J.x ^ 3 + ((125 : κ) * (72072 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (234 : κ)⁻¹)) * J.ω * J.y * J.x * J.o ^ 2 * (J.ε 0) + ((86 : κ) * (22113 : κ)⁻¹) * J.ω * J.y * J.x + (-((25 : κ) * (72072 : κ)⁻¹)) * J.ω * J.y * J.pMode ^ 2 * (J.ε 0) + ((35 : κ) * (1872 : κ)⁻¹) * J.y * J.x ^ 4 * (J.ε 0) + ((14742 : κ)⁻¹) * J.y * J.x ^ 3 + (-((35 : κ) * (2808 : κ)⁻¹)) * J.y * J.x ^ 2 * (J.ε 0) + (-((2110 : κ) * (63063 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (468 : κ)⁻¹)) * J.y * J.x * J.o ^ 2 * (J.ε 0) + ((43 : κ) * (22113 : κ)⁻¹) * J.y * J.x + ((5 : κ) * (5616 : κ)⁻¹) * J.y * (J.ε 0) :=
  by have hN := J.newton_uy_2 14 (by omega); have hS := J.hsum_uy 14; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_12 J hM, uq_hfIntY_1_12 J hM, uq_hfIntY_2_12 J hM, uq_hfExtY_0_8 J hM, uq_hfExtY_1_8 J hM, uq_hfExtY_2_8 J hM] at hN; linear_combination (((3 : κ) * (52 : κ)⁻¹)) * hN + (((234 : κ)⁻¹)) * hS

private lemma uq_hsInt_lin_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 12 = (-((10 : κ) * (91 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((70 : κ) * (351 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((6 : κ) * (91 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((70 : κ) * (1053 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((13 : κ) * (15876 : κ)⁻¹) * J.x ^ 4 + (-((20 : κ) * (91 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((35 : κ) * (351 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((5 : κ) * (23814 : κ)⁻¹) * J.x ^ 2 + ((12 : κ) * (91 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((508489 : κ) * (13377 : κ)⁻¹)) * J.pMode ^ 6 + (-((35 : κ) * (1053 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-(2 : κ)) * (J.ux 0 14) + (2 : κ) * (J.ux 1 14) + ((2916 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM, uq_huy_0_10 J hM, uq_huy_1_10 J hM, uq_huy_0_11 J hM, uq_huy_1_11 J hM, uq_huy_0_12 J hM, uq_huy_1_12 J hM, uq_huy_0_13 J hM, uq_huy_1_13 J hM, uq_huy_0_14 J hM, uq_huy_1_14 J hM]; linear_combination (((45 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((2 : κ) * (91 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((27 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((9841142 : κ) * (441441 : κ)⁻¹) * J.pMode ^ 6 + (-((2 : κ) * (273 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0)) * J.hω + (((441 : κ)⁻¹) * J.x ^ 2 * ((J.ε 0)) ^ 2) * J.unit_sub_one + (((13 : κ) * (15876 : κ)⁻¹) * J.x ^ 4 + ((5 : κ) * (23814 : κ)⁻¹) * J.x ^ 2 + ((2916 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Int_open_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 12 = (2 : κ) * (J.rInt 0 12) + ((345 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((140174 : κ) * (27027 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((207 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((140174 : κ) * (81081 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((324 : κ)⁻¹) * J.x ^ 4 + ((690 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((70087 : κ) * (27027 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((486 : κ)⁻¹)) * J.x ^ 2 + (-((414 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((107444804 : κ) * (147147 : κ)⁻¹)) * J.pMode ^ 6 + (-((70087 : κ) * (81081 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + ((2916 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM, uq_hrInt_0_2 J hM, uq_hrInt_0_3 J hM, uq_hrInt_0_4 J hM, uq_hrInt_0_5 J hM, uq_hrInt_0_6 J hM, uq_hrInt_0_7 J hM, uq_hrInt_0_8 J hM, uq_hrInt_0_9 J hM, uq_hrInt_0_10 J hM, uq_hrInt_0_11 J hM]; linear_combination ((-((1685 : κ) * (3003 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((5563 : κ) * (3003 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((337 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((247805804 : κ) * (441441 : κ)⁻¹) * J.pMode ^ 6 + ((5563 : κ) * (9009 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0)) * J.hω + (((324 : κ)⁻¹) * J.x ^ 4 + (-((486 : κ)⁻¹)) * J.x ^ 2 + ((2916 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hrInt_lin_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 12 = ((235 : κ) * (2002 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((54764 : κ) * (27027 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((141 : κ) * (2002 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((54764 : κ) * (81081 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((67 : κ) * (15876 : κ)⁻¹) * J.x ^ 4 + ((235 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((27382 : κ) * (27027 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((38 : κ) * (11907 : κ)⁻¹)) * J.x ^ 2 + (-((141 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((36956048 : κ) * (147147 : κ)⁻¹)) * J.pMode ^ 6 + (-((27382 : κ) * (81081 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (J.ux 0 14) + -((J.ux 1 14)) + ((2916 : κ)⁻¹) :=
  by have hrel := J.rInt_rel_eq 0 12 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_0_1 J hM, uq_hsInt_0_2 J hM, uq_hsInt_0_3 J hM, uq_hsInt_0_4 J hM, uq_hsInt_0_5 J hM, uq_hsInt_0_6 J hM, uq_hsInt_0_7 J hM, uq_hsInt_0_8 J hM, uq_hsInt_0_9 J hM, uq_hsInt_0_10 J hM, uq_hsInt_0_11 J hM, uq_hsInt_lin_0_12 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hr2Int_0_7 J hM, uq_hr2Int_0_8 J hM, uq_hr2Int_0_9 J hM, uq_hr2Int_0_10 J hM, uq_hr2Int_0_11 J hM, uq_hr2Int_open_0_12 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel + ((-((1550 : κ) * (3003 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((1165 : κ) * (1001 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((310 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((156312269 : κ) * (882882 : κ)⁻¹) * J.pMode ^ 6 + ((1165 : κ) * (3003 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0)) * J.hω + (((162 : κ)⁻¹) * J.x ^ 4 + (-((243 : κ)⁻¹)) * J.x ^ 2 + ((1458 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Int_lin_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 12 = ((580 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((83234 : κ) * (9009 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((348 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((83234 : κ) * (27027 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((61 : κ) * (5292 : κ)⁻¹) * J.x ^ 4 + ((1160 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((41617 : κ) * (9009 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((67 : κ) * (7938 : κ)⁻¹)) * J.x ^ 2 + (-((696 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((60452300 : κ) * (49049 : κ)⁻¹)) * J.pMode ^ 6 + (-((41617 : κ) * (27027 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (2 : κ) * (J.ux 0 14) + (-(2 : κ)) * (J.ux 1 14) + ((972 : κ)⁻¹) :=
  by simp only [uq_hr2Int_open_0_12 J hM, uq_hrInt_lin_0_12 J hM]; ring

private lemma uq_hcInt_lin_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 12 = ((1615 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((235420 : κ) * (9009 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((969 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((235420 : κ) * (27027 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((29 : κ) * (1323 : κ)⁻¹) * J.x ^ 4 + ((3230 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((117710 : κ) * (9009 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((125 : κ) * (7938 : κ)⁻¹)) * J.x ^ 2 + (-((1938 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((187749937 : κ) * (49049 : κ)⁻¹)) * J.pMode ^ 6 + (-((117710 : κ) * (27027 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (3 : κ) * (J.ux 0 14) + (-(3 : κ)) * (J.ux 1 14) + ((486 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hrInt_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hrInt_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hrInt_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hrInt_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hrInt_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hrInt_0_6 J hM, uq_hr2Int_0_7 J hM, uq_hrInt_0_7 J hM, uq_hr2Int_0_8 J hM, uq_hrInt_0_8 J hM, uq_hr2Int_0_9 J hM, uq_hrInt_0_9 J hM, uq_hr2Int_0_10 J hM, uq_hrInt_0_10 J hM, uq_hr2Int_0_11 J hM, uq_hrInt_0_11 J hM, uq_hr2Int_lin_0_12 J hM, uq_hrInt_lin_0_12 J hM]; linear_combination ((-((4280 : κ) * (3003 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((783 : κ) * (143 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((856 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((803476633 : κ) * (441441 : κ)⁻¹) * J.pMode ^ 6 + ((261 : κ) * (143 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0)) * J.hω + (((162 : κ)⁻¹) * J.x ^ 4 + (-((243 : κ)⁻¹)) * J.x ^ 2 + ((1458 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hfIntX_lin_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 0 12 = ((580 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((83234 : κ) * (9009 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((348 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((83234 : κ) * (27027 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((67 : κ) * (5292 : κ)⁻¹) * J.x ^ 4 + ((1160 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((41617 : κ) * (9009 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((38 : κ) * (3969 : κ)⁻¹)) * J.x ^ 2 + (-((696 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((60452300 : κ) * (49049 : κ)⁻¹)) * J.pMode ^ 6 + (-((41617 : κ) * (27027 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (2 : κ) * (J.ux 0 14) + (-(2 : κ)) * (J.ux 1 14) + ((972 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_0_7 J hM, uq_hcInt_0_8 J hM, uq_hcInt_0_9 J hM, uq_hcInt_0_10 J hM, uq_hcInt_0_11 J hM, uq_hcInt_lin_0_12 J hM]; linear_combination (((1685 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((5563 : κ) * (1001 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((1011 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((197559608 : κ) * (147147 : κ)⁻¹)) * J.pMode ^ 6 + (-((5563 : κ) * (3003 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0)) * J.hω + ((-((108 : κ)⁻¹)) * J.x ^ 4 + ((162 : κ)⁻¹) * J.x ^ 2 + (-((972 : κ)⁻¹))) * (J.eps_sq_sub_one 0)

private lemma uq_hsInt_lin_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 12 = ((13 : κ) * (15876 : κ)⁻¹) * J.ω * J.x ^ 4 + (-((10 : κ) * (91 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((35 : κ) * (351 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((5 : κ) * (23814 : κ)⁻¹) * J.ω * J.x ^ 2 + ((6 : κ) * (91 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((508489 : κ) * (13377 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + ((35 : κ) * (1053 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-(2 : κ)) * J.ω * (J.ux 0 14) + (2 : κ) * J.ω * (J.ux 2 14) + ((2916 : κ)⁻¹) * J.ω + (-((20 : κ) * (91 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((70 : κ) * (351 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((12 : κ) * (91 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((70 : κ) * (1053 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + (-(2 : κ)) * (J.ux 0 14) + (2 : κ) * (J.ux 2 14) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hux_0_9 J hM, uq_hux_2_9 J hM, uq_hux_0_10 J hM, uq_hux_2_10 J hM, uq_hux_0_11 J hM, uq_hux_2_11 J hM, uq_hux_0_12 J hM, uq_hux_2_12 J hM, uq_hux_0_13 J hM, uq_hux_2_13 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM, uq_huy_0_10 J hM, uq_huy_2_10 J hM, uq_huy_0_11 J hM, uq_huy_2_11 J hM, uq_huy_0_12 J hM, uq_huy_2_12 J hM, uq_huy_0_13 J hM, uq_huy_2_13 J hM, uq_huy_0_14 J hM, uq_huy_2_14 J hM]; linear_combination (((441 : κ)⁻¹) * J.y ^ 2 * J.x ^ 2 * ((J.ε 0)) ^ 2 + ((324 : κ)⁻¹) * J.x ^ 4 * ((J.ε 0)) ^ 2 + ((23 : κ) * (189 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((486 : κ)⁻¹)) * J.x ^ 2 * ((J.ε 0)) ^ 2 + (-((991285 : κ) * (63063 : κ)⁻¹)) * J.pMode ^ 6 + (-((23 : κ) * (567 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + ((2916 : κ)⁻¹) * ((J.ε 0)) ^ 2) * J.hω + (((441 : κ)⁻¹) * J.ω * J.x ^ 2 * ((J.ε 0)) ^ 2) * J.unit_sub_one + (((13 : κ) * (15876 : κ)⁻¹) * J.ω * J.x ^ 4 + ((5 : κ) * (23814 : κ)⁻¹) * J.ω * J.x ^ 2 + ((2916 : κ)⁻¹) * J.ω) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Int_open_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 12 = (2 : κ) * J.ω * (J.rInt 1 12) + (-((324 : κ)⁻¹)) * J.ω * J.x ^ 4 + ((345 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((70087 : κ) * (27027 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((486 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((207 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((107444804 : κ) * (147147 : κ)⁻¹) * J.ω * J.pMode ^ 6 + ((70087 : κ) * (81081 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-((2916 : κ)⁻¹)) * J.ω + (-((324 : κ)⁻¹)) * J.x ^ 4 + (-((345 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((70087 : κ) * (27027 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((486 : κ)⁻¹) * J.x ^ 2 + ((207 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((107444804 : κ) * (147147 : κ)⁻¹) * J.pMode ^ 6 + (-((70087 : κ) * (81081 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-((2916 : κ)⁻¹)) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM, uq_hrInt_1_2 J hM, uq_hrInt_1_3 J hM, uq_hrInt_1_4 J hM, uq_hrInt_1_5 J hM, uq_hrInt_1_6 J hM, uq_hrInt_1_7 J hM, uq_hrInt_1_8 J hM, uq_hrInt_1_9 J hM, uq_hrInt_1_10 J hM, uq_hrInt_1_11 J hM]; linear_combination (((324 : κ)⁻¹) * J.x ^ 4 * ((J.ε 0)) ^ 2 + ((690 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((120154 : κ) * (27027 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((486 : κ)⁻¹)) * J.x ^ 2 * ((J.ε 0)) ^ 2 + (-((414 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((138272 : κ) * (819 : κ)⁻¹)) * J.pMode ^ 6 + ((120154 : κ) * (81081 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + ((2916 : κ)⁻¹) * ((J.ε 0)) ^ 2) * J.hω + ((-((324 : κ)⁻¹)) * J.ω * J.x ^ 4 + ((486 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((2916 : κ)⁻¹)) * J.ω + (-((324 : κ)⁻¹)) * J.x ^ 4 + ((486 : κ)⁻¹) * J.x ^ 2 + (-((2916 : κ)⁻¹))) * (J.eps_sq_sub_one 0)

private lemma uq_hrInt_lin_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 12 = ((67 : κ) * (15876 : κ)⁻¹) * J.ω * J.x ^ 4 + ((235 : κ) * (2002 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((27382 : κ) * (27027 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((38 : κ) * (11907 : κ)⁻¹)) * J.ω * J.x ^ 2 + (-((141 : κ) * (2002 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((36956048 : κ) * (147147 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + ((27382 : κ) * (81081 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + J.ω * (J.ux 0 14) + -(J.ω * (J.ux 2 14)) + ((2916 : κ)⁻¹) * J.ω + ((235 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((54764 : κ) * (27027 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((141 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((54764 : κ) * (81081 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + (J.ux 0 14) + -((J.ux 2 14)) :=
  by have hrel := J.rInt_rel_eq 1 12 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_1_1 J hM, uq_hsInt_1_2 J hM, uq_hsInt_1_3 J hM, uq_hsInt_1_4 J hM, uq_hsInt_1_5 J hM, uq_hsInt_1_6 J hM, uq_hsInt_1_7 J hM, uq_hsInt_1_8 J hM, uq_hsInt_1_9 J hM, uq_hsInt_1_10 J hM, uq_hsInt_1_11 J hM, uq_hsInt_lin_1_12 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hr2Int_1_7 J hM, uq_hr2Int_1_8 J hM, uq_hr2Int_1_9 J hM, uq_hr2Int_1_10 J hM, uq_hr2Int_1_11 J hM, uq_hr2Int_open_1_12 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + ((-((162 : κ)⁻¹)) * J.ω * J.x ^ 4 * ((J.ε 0)) ^ 2 + ((31 : κ) * (15876 : κ)⁻¹) * J.ω * J.x ^ 4 + ((10 : κ) * (91 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((25 : κ) * (546 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((243 : κ)⁻¹) * J.ω * J.x ^ 2 * ((J.ε 0)) ^ 2 + (-((11 : κ) * (11907 : κ)⁻¹)) * J.ω * J.x ^ 2 + (-((6 : κ) * (91 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((439311869 : κ) * (882882 : κ)⁻¹) * J.ω * J.pMode ^ 6 + ((25 : κ) * (1638 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-((1458 : κ)⁻¹)) * J.ω * ((J.ε 0)) ^ 2 + -(J.ω * (J.ux 0 14)) + J.ω * (J.ux 2 14) + -(J.ω * (J.rInt 1 12)) + ((2916 : κ)⁻¹) * J.ω + (-((235 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((54764 : κ) * (27027 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((141 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((54764 : κ) * (81081 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + -((J.ux 0 14)) + (J.ux 2 14) + (J.rInt 1 12)) * J.hω + (((162 : κ)⁻¹) * J.ω * J.x ^ 4 + (-((243 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((1458 : κ)⁻¹) * J.ω) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Int_lin_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 12 = (-((61 : κ) * (5292 : κ)⁻¹)) * J.ω * J.x ^ 4 + ((580 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((41617 : κ) * (9009 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((67 : κ) * (7938 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((348 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((60452300 : κ) * (49049 : κ)⁻¹) * J.ω * J.pMode ^ 6 + ((41617 : κ) * (27027 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-((972 : κ)⁻¹)) * J.ω + (-((61 : κ) * (5292 : κ)⁻¹)) * J.x ^ 4 + (-((580 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((41617 : κ) * (9009 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((67 : κ) * (7938 : κ)⁻¹) * J.x ^ 2 + ((348 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((60452300 : κ) * (49049 : κ)⁻¹) * J.pMode ^ 6 + (-((41617 : κ) * (27027 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-(2 : κ)) * (J.ux 0 14) + (2 : κ) * (J.ux 2 14) + (-((972 : κ)⁻¹)) :=
  by simp only [uq_hr2Int_open_1_12 J hM, uq_hrInt_lin_1_12 J hM]; linear_combination (((67 : κ) * (7938 : κ)⁻¹) * J.x ^ 4 + ((235 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((54764 : κ) * (27027 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((76 : κ) * (11907 : κ)⁻¹)) * J.x ^ 2 + (-((141 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((73912096 : κ) * (147147 : κ)⁻¹)) * J.pMode ^ 6 + ((54764 : κ) * (81081 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + (2 : κ) * (J.ux 0 14) + (-(2 : κ)) * (J.ux 2 14) + ((1458 : κ)⁻¹)) * J.hω

private lemma uq_hcInt_lin_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 12 = (-((3230 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((235420 : κ) * (9009 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((1938 : κ) * (1001 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((235420 : κ) * (27027 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-(3 : κ)) * J.ω * (J.ux 0 14) + (3 : κ) * J.ω * (J.ux 2 14) + ((29 : κ) * (1323 : κ)⁻¹) * J.x ^ 4 + (-((1615 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((117710 : κ) * (9009 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((125 : κ) * (7938 : κ)⁻¹)) * J.x ^ 2 + ((969 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((187749937 : κ) * (49049 : κ)⁻¹)) * J.pMode ^ 6 + (-((117710 : κ) * (27027 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + ((486 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hrInt_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hrInt_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hrInt_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hrInt_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hrInt_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hrInt_1_6 J hM, uq_hr2Int_1_7 J hM, uq_hrInt_1_7 J hM, uq_hr2Int_1_8 J hM, uq_hrInt_1_8 J hM, uq_hr2Int_1_9 J hM, uq_hrInt_1_9 J hM, uq_hr2Int_1_10 J hM, uq_hrInt_1_10 J hM, uq_hr2Int_1_11 J hM, uq_hrInt_1_11 J hM, uq_hr2Int_lin_1_12 J hM, uq_hrInt_lin_1_12 J hM]; linear_combination ((-((162 : κ)⁻¹)) * J.x ^ 4 * ((J.ε 0)) ^ 2 + (-((125 : κ) * (7938 : κ)⁻¹)) * J.x ^ 4 + ((235 : κ) * (2002 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((47402 : κ) * (27027 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((243 : κ)⁻¹) * J.x ^ 2 * ((J.ε 0)) ^ 2 + ((277 : κ) * (23814 : κ)⁻¹) * J.x ^ 2 + (-((141 : κ) * (2002 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((200350792 : κ) * (63063 : κ)⁻¹) * J.pMode ^ 6 + ((47402 : κ) * (81081 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + (-((1458 : κ)⁻¹)) * ((J.ε 0)) ^ 2 + -((J.ux 0 14)) + (J.ux 2 14) + (-((729 : κ)⁻¹))) * J.hω + (((162 : κ)⁻¹) * J.x ^ 4 + (-((243 : κ)⁻¹)) * J.x ^ 2 + ((1458 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hfIntX_lin_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 1 12 = ((67 : κ) * (5292 : κ)⁻¹) * J.ω * J.x ^ 4 + (-((580 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((41617 : κ) * (9009 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((38 : κ) * (3969 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((348 : κ) * (1001 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((60452300 : κ) * (49049 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + (-((41617 : κ) * (27027 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((972 : κ)⁻¹) * J.ω + ((67 : κ) * (5292 : κ)⁻¹) * J.x ^ 4 + ((580 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((41617 : κ) * (9009 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((38 : κ) * (3969 : κ)⁻¹)) * J.x ^ 2 + (-((348 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((60452300 : κ) * (49049 : κ)⁻¹)) * J.pMode ^ 6 + ((41617 : κ) * (27027 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + (2 : κ) * (J.ux 0 14) + (-(2 : κ)) * (J.ux 2 14) + ((972 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hux_0_9 J hM, uq_hux_2_9 J hM, uq_hux_0_10 J hM, uq_hux_2_10 J hM, uq_hux_0_11 J hM, uq_hux_2_11 J hM, uq_hux_0_12 J hM, uq_hux_2_12 J hM, uq_hux_0_13 J hM, uq_hux_2_13 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_1_7 J hM, uq_hcInt_1_8 J hM, uq_hcInt_1_9 J hM, uq_hcInt_1_10 J hM, uq_hcInt_1_11 J hM, uq_hcInt_lin_1_12 J hM]; linear_combination ((-((290 : κ) * (143 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((48005 : κ) * (3003 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((174 : κ) * (143 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((63487496 : κ) * (147147 : κ)⁻¹) * J.pMode ^ 6 + (-((48005 : κ) * (9009 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-(3 : κ)) * (J.ux 0 14) + (3 : κ) * (J.ux 2 14)) * J.hω + ((-((108 : κ)⁻¹)) * J.ω * J.x ^ 4 + ((162 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((972 : κ)⁻¹)) * J.ω + (-((108 : κ)⁻¹)) * J.x ^ 4 + ((162 : κ)⁻¹) * J.x ^ 2 + (-((972 : κ)⁻¹))) * (J.eps_sq_sub_one 0)

private lemma uq_hsInt_lin_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 12 = (-((13 : κ) * (15876 : κ)⁻¹)) * J.ω * J.x ^ 4 + (-((10 : κ) * (91 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((35 : κ) * (351 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((5 : κ) * (23814 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((6 : κ) * (91 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((508489 : κ) * (13377 : κ)⁻¹) * J.ω * J.pMode ^ 6 + ((35 : κ) * (1053 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-(2 : κ)) * J.ω * (J.ux 1 14) + (2 : κ) * J.ω * (J.ux 2 14) + (-((2916 : κ)⁻¹)) * J.ω + (-((13 : κ) * (15876 : κ)⁻¹)) * J.x ^ 4 + (-((20 : κ) * (91 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((35 : κ) * (351 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((5 : κ) * (23814 : κ)⁻¹)) * J.x ^ 2 + ((12 : κ) * (91 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((508489 : κ) * (13377 : κ)⁻¹) * J.pMode ^ 6 + (-((35 : κ) * (1053 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-((2916 : κ)⁻¹)) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM, uq_huy_1_10 J hM, uq_huy_2_10 J hM, uq_huy_1_11 J hM, uq_huy_2_11 J hM, uq_huy_1_12 J hM, uq_huy_2_12 J hM, uq_huy_1_13 J hM, uq_huy_2_13 J hM, uq_huy_1_14 J hM, uq_huy_2_14 J hM]; linear_combination (((441 : κ)⁻¹) * J.y ^ 2 * J.x ^ 2 * ((J.ε 0)) ^ 2 + ((324 : κ)⁻¹) * J.x ^ 4 * ((J.ε 0)) ^ 2 + ((285 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((191 : κ) * (2457 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((486 : κ)⁻¹)) * J.x ^ 2 * ((J.ε 0)) ^ 2 + (-((171 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((991285 : κ) * (63063 : κ)⁻¹)) * J.pMode ^ 6 + ((191 : κ) * (7371 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + ((2916 : κ)⁻¹) * ((J.ε 0)) ^ 2) * J.hω + ((-((441 : κ)⁻¹)) * J.ω * J.x ^ 2 * ((J.ε 0)) ^ 2 + (-((441 : κ)⁻¹)) * J.x ^ 2 * ((J.ε 0)) ^ 2) * J.unit_sub_one + ((-((13 : κ) * (15876 : κ)⁻¹)) * J.ω * J.x ^ 4 + (-((5 : κ) * (23814 : κ)⁻¹)) * J.ω * J.x ^ 2 + (-((2916 : κ)⁻¹)) * J.ω + (-((13 : κ) * (15876 : κ)⁻¹)) * J.x ^ 4 + (-((5 : κ) * (23814 : κ)⁻¹)) * J.x ^ 2 + (-((2916 : κ)⁻¹))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Int_open_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 12 = (-(2 : κ)) * J.ω * (J.rInt 2 12) + (-(2 : κ)) * (J.rInt 2 12) + ((324 : κ)⁻¹) * J.ω * J.x ^ 4 + (-((690 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((70087 : κ) * (27027 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((486 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((414 : κ) * (1001 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((107444804 : κ) * (147147 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + ((70087 : κ) * (81081 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((2916 : κ)⁻¹) * J.ω + (-((345 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((140174 : κ) * (27027 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((207 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((140174 : κ) * (81081 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM, uq_hrInt_2_2 J hM, uq_hrInt_2_3 J hM, uq_hrInt_2_4 J hM, uq_hrInt_2_5 J hM, uq_hrInt_2_6 J hM, uq_hrInt_2_7 J hM, uq_hrInt_2_8 J hM, uq_hrInt_2_9 J hM, uq_hrInt_2_10 J hM, uq_hrInt_2_11 J hM]; linear_combination (((324 : κ)⁻¹) * J.x ^ 4 * ((J.ε 0)) ^ 2 + (-((5 : κ) * (39 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((20 : κ) * (27 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((486 : κ)⁻¹)) * J.x ^ 2 * ((J.ε 0)) ^ 2 + ((13 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((138272 : κ) * (819 : κ)⁻¹)) * J.pMode ^ 6 + (-((20 : κ) * (81 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + ((2916 : κ)⁻¹) * ((J.ε 0)) ^ 2 + (2 : κ) * (J.rInt 2 12)) * J.hω + (((324 : κ)⁻¹) * J.ω * J.x ^ 4 + (-((486 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((2916 : κ)⁻¹) * J.ω) * (J.eps_sq_sub_one 0)

private lemma uq_hrInt_lin_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 12 = (-((67 : κ) * (15876 : κ)⁻¹)) * J.ω * J.x ^ 4 + ((235 : κ) * (2002 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((27382 : κ) * (27027 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((38 : κ) * (11907 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((141 : κ) * (2002 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((36956048 : κ) * (147147 : κ)⁻¹) * J.ω * J.pMode ^ 6 + ((27382 : κ) * (81081 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + J.ω * (J.ux 1 14) + -(J.ω * (J.ux 2 14)) + (-((2916 : κ)⁻¹)) * J.ω + (-((67 : κ) * (15876 : κ)⁻¹)) * J.x ^ 4 + ((235 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((27382 : κ) * (27027 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((38 : κ) * (11907 : κ)⁻¹) * J.x ^ 2 + (-((141 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((36956048 : κ) * (147147 : κ)⁻¹) * J.pMode ^ 6 + (-((27382 : κ) * (81081 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-((2916 : κ)⁻¹)) :=
  by have hrel := J.rInt_rel_eq 2 12 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_2_1 J hM, uq_hsInt_2_2 J hM, uq_hsInt_2_3 J hM, uq_hsInt_2_4 J hM, uq_hsInt_2_5 J hM, uq_hsInt_2_6 J hM, uq_hsInt_2_7 J hM, uq_hsInt_2_8 J hM, uq_hsInt_2_9 J hM, uq_hsInt_2_10 J hM, uq_hsInt_2_11 J hM, uq_hsInt_lin_2_12 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hr2Int_2_7 J hM, uq_hr2Int_2_8 J hM, uq_hr2Int_2_9 J hM, uq_hr2Int_2_10 J hM, uq_hr2Int_2_11 J hM, uq_hr2Int_open_2_12 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + (((648 : κ)⁻¹) * J.ω ^ 2 * J.x ^ 4 + (-((345 : κ) * (1001 : κ)⁻¹)) * J.ω ^ 2 * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((70087 : κ) * (54054 : κ)⁻¹)) * J.ω ^ 2 * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((972 : κ)⁻¹)) * J.ω ^ 2 * J.x ^ 2 + ((207 : κ) * (1001 : κ)⁻¹) * J.ω ^ 2 * J.x * J.pMode ^ 2 * (J.ε 0) + (-((53722402 : κ) * (147147 : κ)⁻¹)) * J.ω ^ 2 * J.pMode ^ 6 + ((70087 : κ) * (162162 : κ)⁻¹) * J.ω ^ 2 * J.pMode ^ 3 * (J.ε 0) + -(J.ω ^ 2 * (J.rInt 2 12)) + ((5832 : κ)⁻¹) * J.ω ^ 2 + ((162 : κ)⁻¹) * J.ω * J.x ^ 4 * ((J.ε 0)) ^ 2 + (-((13 : κ) * (31752 : κ)⁻¹)) * J.ω * J.x ^ 4 + (-((2635 : κ) * (6006 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((6563 : κ) * (1287 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((243 : κ)⁻¹)) * J.ω * J.x ^ 2 * ((J.ε 0)) ^ 2 + (-((5 : κ) * (47628 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((527 : κ) * (2002 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((85091425 : κ) * (441441 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + ((6563 : κ) * (3861 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((1458 : κ)⁻¹) * J.ω * ((J.ε 0)) ^ 2 + -(J.ω * (J.ux 1 14)) + J.ω * (J.ux 2 14) + -(J.ω * (J.rInt 2 12)) + (-((5832 : κ)⁻¹)) * J.ω + ((162 : κ)⁻¹) * J.x ^ 4 * ((J.ε 0)) ^ 2 + (-((31 : κ) * (15876 : κ)⁻¹)) * J.x ^ 4 + (-((635 : κ) * (3003 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((105029 : κ) * (18018 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((243 : κ)⁻¹)) * J.x ^ 2 * ((J.ε 0)) ^ 2 + ((11 : κ) * (11907 : κ)⁻¹) * J.x ^ 2 + ((127 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((76075781 : κ) * (441441 : κ)⁻¹) * J.pMode ^ 6 + ((105029 : κ) * (54054 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + ((1458 : κ)⁻¹) * ((J.ε 0)) ^ 2 + (J.rInt 2 12) + (-((2916 : κ)⁻¹))) * J.hω + ((-((162 : κ)⁻¹)) * J.ω * J.x ^ 4 + ((243 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((1458 : κ)⁻¹)) * J.ω + (-((162 : κ)⁻¹)) * J.x ^ 4 + ((243 : κ)⁻¹) * J.x ^ 2 + (-((1458 : κ)⁻¹))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Int_lin_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 12 = ((61 : κ) * (5292 : κ)⁻¹) * J.ω * J.x ^ 4 + (-((1160 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((41617 : κ) * (9009 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((67 : κ) * (7938 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((696 : κ) * (1001 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((60452300 : κ) * (49049 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + ((41617 : κ) * (27027 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((972 : κ)⁻¹) * J.ω + (-((580 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((83234 : κ) * (9009 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((348 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((83234 : κ) * (27027 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + (2 : κ) * (J.ux 1 14) + (-(2 : κ)) * (J.ux 2 14) :=
  by simp only [uq_hr2Int_open_2_12 J hM, uq_hrInt_lin_2_12 J hM]; linear_combination (((67 : κ) * (7938 : κ)⁻¹) * J.x ^ 4 + (-((235 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((54764 : κ) * (27027 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((76 : κ) * (11907 : κ)⁻¹)) * J.x ^ 2 + ((141 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((73912096 : κ) * (147147 : κ)⁻¹)) * J.pMode ^ 6 + (-((54764 : κ) * (81081 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-(2 : κ)) * (J.ux 1 14) + (2 : κ) * (J.ux 2 14) + ((1458 : κ)⁻¹)) * J.hω

private lemma uq_hcInt_lin_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 12 = ((1615 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((235420 : κ) * (9009 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((969 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((235420 : κ) * (27027 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-(3 : κ)) * J.ω * (J.ux 1 14) + (3 : κ) * J.ω * (J.ux 2 14) + ((29 : κ) * (1323 : κ)⁻¹) * J.x ^ 4 + (-((1615 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((117710 : κ) * (9009 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((125 : κ) * (7938 : κ)⁻¹)) * J.x ^ 2 + ((969 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((187749937 : κ) * (49049 : κ)⁻¹)) * J.pMode ^ 6 + (-((117710 : κ) * (27027 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-(3 : κ)) * (J.ux 1 14) + (3 : κ) * (J.ux 2 14) + ((486 : κ)⁻¹) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hrInt_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hrInt_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hrInt_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hrInt_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hrInt_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hrInt_2_6 J hM, uq_hr2Int_2_7 J hM, uq_hrInt_2_7 J hM, uq_hr2Int_2_8 J hM, uq_hrInt_2_8 J hM, uq_hr2Int_2_9 J hM, uq_hrInt_2_9 J hM, uq_hr2Int_2_10 J hM, uq_hrInt_2_10 J hM, uq_hr2Int_2_11 J hM, uq_hrInt_2_11 J hM, uq_hr2Int_lin_2_12 J hM, uq_hrInt_lin_2_12 J hM]; linear_combination (((61 : κ) * (5292 : κ)⁻¹) * J.ω * J.x ^ 4 + (-((1160 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((41617 : κ) * (9009 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((67 : κ) * (7938 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((696 : κ) * (1001 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((60452300 : κ) * (49049 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + ((41617 : κ) * (27027 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((972 : κ)⁻¹) * J.ω + (-((162 : κ)⁻¹)) * J.x ^ 4 * ((J.ε 0)) ^ 2 + (-((125 : κ) * (7938 : κ)⁻¹)) * J.x ^ 4 + ((10915 : κ) * (6006 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7759 : κ) * (3861 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((243 : κ)⁻¹) * J.x ^ 2 * ((J.ε 0)) ^ 2 + ((277 : κ) * (23814 : κ)⁻¹) * J.x ^ 2 + (-((2183 : κ) * (2002 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((1173566689 : κ) * (441441 : κ)⁻¹) * J.pMode ^ 6 + ((7759 : κ) * (11583 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + (-((1458 : κ)⁻¹)) * ((J.ε 0)) ^ 2 + (3 : κ) * (J.ux 1 14) + (-(3 : κ)) * (J.ux 2 14) + (-((729 : κ)⁻¹))) * J.hω + (((162 : κ)⁻¹) * J.x ^ 4 + (-((243 : κ)⁻¹)) * J.x ^ 2 + ((1458 : κ)⁻¹)) * (J.eps_sq_sub_one 0)

private lemma uq_hfIntX_lin_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 2 12 = ((67 : κ) * (5292 : κ)⁻¹) * J.ω * J.x ^ 4 + (-((1160 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((41617 : κ) * (9009 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((38 : κ) * (3969 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((696 : κ) * (1001 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((60452300 : κ) * (49049 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + ((41617 : κ) * (27027 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((972 : κ)⁻¹) * J.ω + (-((580 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((83234 : κ) * (9009 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((348 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((83234 : κ) * (27027 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + (2 : κ) * (J.ux 1 14) + (-(2 : κ)) * (J.ux 2 14) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_2_7 J hM, uq_hcInt_2_8 J hM, uq_hcInt_2_9 J hM, uq_hcInt_2_10 J hM, uq_hcInt_2_11 J hM, uq_hcInt_lin_2_12 J hM]; linear_combination (((2845 : κ) * (2002 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((31316 : κ) * (3003 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((1707 : κ) * (2002 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((261047104 : κ) * (147147 : κ)⁻¹) * J.pMode ^ 6 + (-((31316 : κ) * (9009 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-(3 : κ)) * (J.ux 1 14) + (3 : κ) * (J.ux 2 14)) * J.hω + ((-((108 : κ)⁻¹)) * J.ω * J.x ^ 4 + ((162 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((972 : κ)⁻¹)) * J.ω) * (J.eps_sq_sub_one 0)

private lemma uq_hux_0_14 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 14 = ((7 : κ) * (360 : κ)⁻¹) * J.ω * J.x ^ 5 * (J.ε 0) + ((47628 : κ)⁻¹) * J.ω * J.x ^ 4 + (-((7 : κ) * (324 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((1270 : κ) * (27027 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (450 : κ)⁻¹) * J.ω * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((1844 : κ) * (893025 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((216 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((2418092 : κ) * (441441 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + (-((1270 : κ) * (81081 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-((150 : κ)⁻¹)) * J.ω * J.o ^ 2 * (J.ε 0) + ((139 : κ) * (218700 : κ)⁻¹) * J.ω + ((23814 : κ)⁻¹) * J.x ^ 4 + ((25 : κ) * (2002 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (225 : κ)⁻¹) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((3688 : κ) * (893025 : κ)⁻¹)) * J.x ^ 2 + (-((15 : κ) * (2002 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((4836184 : κ) * (441441 : κ)⁻¹)) * J.pMode ^ 6 + (-((75 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((139 : κ) * (109350 : κ)⁻¹) :=
  by have hN := J.newton_ux_0 14 (by omega); have hS := J.hsum_ux 14; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_12 J hM, uq_hfIntX_lin_1_12 J hM, uq_hfIntX_lin_2_12 J hM, uq_hfExtX_0_8 J hM, uq_hfExtX_1_8 J hM, uq_hfExtX_2_8 J hM] at hN; linear_combination (((3 : κ) * (50 : κ)⁻¹)) * hN + ((-((2 : κ) * (225 : κ)⁻¹))) * hS

private lemma uq_hux_1_14 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 14 = (-((7 : κ) * (360 : κ)⁻¹)) * J.ω * J.x ^ 5 * (J.ε 0) + ((47628 : κ)⁻¹) * J.ω * J.x ^ 4 + (-((25 : κ) * (2002 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (324 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + (-((1270 : κ) * (27027 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (450 : κ)⁻¹) * J.ω * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((1844 : κ) * (893025 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((15 : κ) * (2002 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((216 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((2418092 : κ) * (441441 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + ((1270 : κ) * (81081 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-((150 : κ)⁻¹)) * J.ω * J.o ^ 2 * (J.ε 0) + ((139 : κ) * (218700 : κ)⁻¹) * J.ω + (-((7 : κ) * (360 : κ)⁻¹)) * J.x ^ 5 * (J.ε 0) + (-((47628 : κ)⁻¹)) * J.x ^ 4 + (-((25 : κ) * (2002 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (324 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((1270 : κ) * (27027 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (450 : κ)⁻¹)) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((1844 : κ) * (893025 : κ)⁻¹) * J.x ^ 2 + ((15 : κ) * (2002 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((216 : κ)⁻¹)) * J.x * (J.ε 0) + ((2418092 : κ) * (441441 : κ)⁻¹) * J.pMode ^ 6 + ((1270 : κ) * (81081 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + ((150 : κ)⁻¹) * J.o ^ 2 * (J.ε 0) + (-((139 : κ) * (218700 : κ)⁻¹)) :=
  by have hN := J.newton_ux_1 14 (by omega); have hS := J.hsum_ux 14; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_12 J hM, uq_hfIntX_lin_1_12 J hM, uq_hfIntX_lin_2_12 J hM, uq_hfExtX_0_8 J hM, uq_hfExtX_1_8 J hM, uq_hfExtX_2_8 J hM] at hN; linear_combination (((3 : κ) * (50 : κ)⁻¹)) * hN + ((-((2 : κ) * (225 : κ)⁻¹))) * hS

private lemma uq_hux_2_14 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 14 = (-((23814 : κ)⁻¹)) * J.ω * J.x ^ 4 + ((25 : κ) * (2002 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (225 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((3688 : κ) * (893025 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((15 : κ) * (2002 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((4836184 : κ) * (441441 : κ)⁻¹) * J.ω * J.pMode ^ 6 + ((75 : κ)⁻¹) * J.ω * J.o ^ 2 * (J.ε 0) + (-((139 : κ) * (109350 : κ)⁻¹)) * J.ω + ((7 : κ) * (360 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + (-((47628 : κ)⁻¹)) * J.x ^ 4 + (-((7 : κ) * (324 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((1270 : κ) * (27027 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (450 : κ)⁻¹)) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((1844 : κ) * (893025 : κ)⁻¹) * J.x ^ 2 + ((216 : κ)⁻¹) * J.x * (J.ε 0) + ((2418092 : κ) * (441441 : κ)⁻¹) * J.pMode ^ 6 + (-((1270 : κ) * (81081 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + ((150 : κ)⁻¹) * J.o ^ 2 * (J.ε 0) + (-((139 : κ) * (218700 : κ)⁻¹)) :=
  by have hN := J.newton_ux_2 14 (by omega); have hS := J.hsum_ux 14; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_12 J hM, uq_hfIntX_lin_1_12 J hM, uq_hfIntX_lin_2_12 J hM, uq_hfExtX_0_8 J hM, uq_hfExtX_1_8 J hM, uq_hfExtX_2_8 J hM] at hN; linear_combination (((3 : κ) * (50 : κ)⁻¹)) * hN + ((-((2 : κ) * (225 : κ)⁻¹))) * hS

private lemma uq_hsInt_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 12 = (-((7 : κ) * (90 : κ)⁻¹)) * J.ω * J.x ^ 5 * (J.ε 0) + (-((135 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (81 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + ((310 : κ) * (27027 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((81 : κ) * (1001 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((54 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((310 : κ) * (81081 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (180 : κ)⁻¹)) * J.x ^ 5 * (J.ε 0) + ((11 : κ) * (15876 : κ)⁻¹) * J.x ^ 4 + (-((270 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (162 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + ((155 : κ) * (27027 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (75 : κ)⁻¹)) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((7501 : κ) * (595350 : κ)⁻¹) * J.x ^ 2 + ((162 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((108 : κ)⁻¹)) * J.x * (J.ε 0) + (-((757195 : κ) * (147147 : κ)⁻¹)) * J.pMode ^ 6 + (-((155 : κ) * (81081 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + ((25 : κ)⁻¹) * J.o ^ 2 * (J.ε 0) + (-((253 : κ) * (72900 : κ)⁻¹)) :=
  by simp only [uq_hsInt_lin_0_12 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM]; ring

private lemma uq_hrInt_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 12 = ((7 : κ) * (180 : κ)⁻¹) * J.ω * J.x ^ 5 * (J.ε 0) + ((10 : κ) * (77 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (162 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((4408 : κ) * (2079 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((6 : κ) * (77 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((108 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((4408 : κ) * (6237 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (360 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + ((17 : κ) * (3969 : κ)⁻¹) * J.x ^ 4 + ((20 : κ) * (77 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (324 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((2204 : κ) * (2079 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (150 : κ)⁻¹) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((2794 : κ) * (297675 : κ)⁻¹)) * J.x ^ 2 + (-((12 : κ) * (77 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((216 : κ)⁻¹) * J.x * (J.ε 0) + (-((3028780 : κ) * (11319 : κ)⁻¹)) * J.pMode ^ 6 + (-((2204 : κ) * (6237 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-((50 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((41 : κ) * (18225 : κ)⁻¹) :=
  by simp only [uq_hrInt_lin_0_12 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM]; ring

private lemma uq_hr2Int_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 12 = ((7 : κ) * (90 : κ)⁻¹) * J.ω * J.x ^ 5 * (J.ε 0) + ((55 : κ) * (91 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (81 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((23162 : κ) * (2457 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((33 : κ) * (91 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((54 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((23162 : κ) * (7371 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (180 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + ((185 : κ) * (15876 : κ)⁻¹) * J.x ^ 4 + ((110 : κ) * (91 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (162 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((11581 : κ) * (2457 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (75 : κ)⁻¹) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((12401 : κ) * (595350 : κ)⁻¹)) * J.x ^ 2 + (-((66 : κ) * (91 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((108 : κ)⁻¹) * J.x * (J.ε 0) + (-((2418092 : κ) * (1911 : κ)⁻¹)) * J.pMode ^ 6 + (-((11581 : κ) * (7371 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-((25 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((353 : κ) * (72900 : κ)⁻¹) :=
  by simp only [uq_hr2Int_lin_0_12 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM]; ring

private lemma uq_hcInt_0_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 12 = ((7 : κ) * (60 : κ)⁻¹) * J.ω * J.x ^ 5 * (J.ε 0) + ((3305 : κ) * (2002 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (54 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((26440 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((1983 : κ) * (2002 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((36 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((26440 : κ) * (3003 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (120 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + ((13 : κ) * (588 : κ)⁻¹) * J.x ^ 4 + ((3305 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (108 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((13220 : κ) * (1001 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (50 : κ)⁻¹) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((757 : κ) * (22050 : κ)⁻¹)) * J.x ^ 2 + (-((1983 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((72 : κ)⁻¹) * J.x * (J.ε 0) + (-((190168029 : κ) * (49049 : κ)⁻¹)) * J.pMode ^ 6 + (-((13220 : κ) * (3003 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-((3 : κ) * (50 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((7 : κ) * (900 : κ)⁻¹) :=
  by simp only [uq_hcInt_lin_0_12 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM]; ring

private lemma uq_hsInt_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 12 = ((7 : κ) * (180 : κ)⁻¹) * J.ω * J.x ^ 5 * (J.ε 0) + ((11 : κ) * (15876 : κ)⁻¹) * J.ω * J.x ^ 4 + (-((135 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (162 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + (-((155 : κ) * (27027 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (75 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((7501 : κ) * (595350 : κ)⁻¹) * J.ω * J.x ^ 2 + ((81 : κ) * (1001 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((108 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((757195 : κ) * (147147 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + ((155 : κ) * (81081 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((25 : κ)⁻¹) * J.ω * J.o ^ 2 * (J.ε 0) + (-((253 : κ) * (72900 : κ)⁻¹)) * J.ω + ((7 : κ) * (90 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + (-((270 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (81 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + (-((310 : κ) * (27027 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((162 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((54 : κ)⁻¹) * J.x * (J.ε 0) + ((310 : κ) * (81081 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) :=
  by simp only [uq_hsInt_lin_1_12 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM]; linear_combination ((-((7 : κ) * (180 : κ)⁻¹)) * J.x ^ 5 * (J.ε 0) + (-((7938 : κ)⁻¹)) * J.x ^ 4 + ((25 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (162 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((2540 : κ) * (27027 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (75 : κ)⁻¹)) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((3688 : κ) * (297675 : κ)⁻¹) * J.x ^ 2 + (-((15 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((108 : κ)⁻¹)) * J.x * (J.ε 0) + ((4836184 : κ) * (147147 : κ)⁻¹) * J.pMode ^ 6 + ((2540 : κ) * (81081 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + ((25 : κ)⁻¹) * J.o ^ 2 * (J.ε 0) + (-((139 : κ) * (36450 : κ)⁻¹))) * J.hω

private lemma uq_hrInt_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 12 = (-((7 : κ) * (360 : κ)⁻¹)) * J.ω * J.x ^ 5 * (J.ε 0) + ((17 : κ) * (3969 : κ)⁻¹) * J.ω * J.x ^ 4 + ((10 : κ) * (77 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (324 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + (-((2204 : κ) * (2079 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (150 : κ)⁻¹) * J.ω * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((2794 : κ) * (297675 : κ)⁻¹)) * J.ω * J.x ^ 2 + (-((6 : κ) * (77 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((216 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((3028780 : κ) * (11319 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + ((2204 : κ) * (6237 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-((50 : κ)⁻¹)) * J.ω * J.o ^ 2 * (J.ε 0) + ((41 : κ) * (18225 : κ)⁻¹) * J.ω + (-((7 : κ) * (180 : κ)⁻¹)) * J.x ^ 5 * (J.ε 0) + ((20 : κ) * (77 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (162 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((4408 : κ) * (2079 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((12 : κ) * (77 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((108 : κ)⁻¹)) * J.x * (J.ε 0) + ((4408 : κ) * (6237 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) :=
  by simp only [uq_hrInt_lin_1_12 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM]; linear_combination (((7 : κ) * (360 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + ((15876 : κ)⁻¹) * J.x ^ 4 + (-((25 : κ) * (2002 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (324 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((1270 : κ) * (27027 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (150 : κ)⁻¹) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((1844 : κ) * (297675 : κ)⁻¹)) * J.x ^ 2 + ((15 : κ) * (2002 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((216 : κ)⁻¹) * J.x * (J.ε 0) + (-((2418092 : κ) * (147147 : κ)⁻¹)) * J.pMode ^ 6 + (-((1270 : κ) * (81081 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-((50 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((139 : κ) * (72900 : κ)⁻¹)) * J.hω

private lemma uq_hr2Int_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 12 = (-((7 : κ) * (180 : κ)⁻¹)) * J.ω * J.x ^ 5 * (J.ε 0) + (-((185 : κ) * (15876 : κ)⁻¹)) * J.ω * J.x ^ 4 + ((55 : κ) * (91 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (162 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + (-((11581 : κ) * (2457 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (75 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((12401 : κ) * (595350 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((33 : κ) * (91 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((108 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + ((2418092 : κ) * (1911 : κ)⁻¹) * J.ω * J.pMode ^ 6 + ((11581 : κ) * (7371 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((25 : κ)⁻¹) * J.ω * J.o ^ 2 * (J.ε 0) + (-((353 : κ) * (72900 : κ)⁻¹)) * J.ω + ((7 : κ) * (180 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + (-((185 : κ) * (15876 : κ)⁻¹)) * J.x ^ 4 + (-((55 : κ) * (91 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (162 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((11581 : κ) * (2457 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (75 : κ)⁻¹)) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((12401 : κ) * (595350 : κ)⁻¹) * J.x ^ 2 + ((33 : κ) * (91 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((108 : κ)⁻¹) * J.x * (J.ε 0) + ((2418092 : κ) * (1911 : κ)⁻¹) * J.pMode ^ 6 + (-((11581 : κ) * (7371 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + ((25 : κ)⁻¹) * J.o ^ 2 * (J.ε 0) + (-((353 : κ) * (72900 : κ)⁻¹)) :=
  by simp only [uq_hr2Int_lin_1_12 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM]; ring

private lemma uq_hcInt_1_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 12 = ((7 : κ) * (60 : κ)⁻¹) * J.ω * J.x ^ 5 * (J.ε 0) + (-((3305 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (54 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((26440 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((1983 : κ) * (1001 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((36 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((26440 : κ) * (3003 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (120 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + ((13 : κ) * (588 : κ)⁻¹) * J.x ^ 4 + (-((3305 : κ) * (2002 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (108 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((13220 : κ) * (1001 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (50 : κ)⁻¹) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((757 : κ) * (22050 : κ)⁻¹)) * J.x ^ 2 + ((1983 : κ) * (2002 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((72 : κ)⁻¹) * J.x * (J.ε 0) + (-((190168029 : κ) * (49049 : κ)⁻¹)) * J.pMode ^ 6 + (-((13220 : κ) * (3003 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-((3 : κ) * (50 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((7 : κ) * (900 : κ)⁻¹) :=
  by simp only [uq_hcInt_lin_1_12 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM]; linear_combination ((-((7 : κ) * (120 : κ)⁻¹)) * J.x ^ 5 * (J.ε 0) + (-((5292 : κ)⁻¹)) * J.x ^ 4 + ((75 : κ) * (2002 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (108 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((1270 : κ) * (9009 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (50 : κ)⁻¹)) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((1844 : κ) * (99225 : κ)⁻¹) * J.x ^ 2 + (-((45 : κ) * (2002 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((72 : κ)⁻¹)) * J.x * (J.ε 0) + ((2418092 : κ) * (49049 : κ)⁻¹) * J.pMode ^ 6 + ((1270 : κ) * (27027 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + ((3 : κ) * (50 : κ)⁻¹) * J.o ^ 2 * (J.ε 0) + (-((139 : κ) * (24300 : κ)⁻¹))) * J.hω

private lemma uq_hsInt_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 12 = ((7 : κ) * (180 : κ)⁻¹) * J.ω * J.x ^ 5 * (J.ε 0) + (-((11 : κ) * (15876 : κ)⁻¹)) * J.ω * J.x ^ 4 + (-((135 : κ) * (1001 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (162 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + (-((155 : κ) * (27027 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (75 : κ)⁻¹) * J.ω * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((7501 : κ) * (595350 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((81 : κ) * (1001 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((108 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + ((757195 : κ) * (147147 : κ)⁻¹) * J.ω * J.pMode ^ 6 + ((155 : κ) * (81081 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-((25 : κ)⁻¹)) * J.ω * J.o ^ 2 * (J.ε 0) + ((253 : κ) * (72900 : κ)⁻¹) * J.ω + (-((7 : κ) * (180 : κ)⁻¹)) * J.x ^ 5 * (J.ε 0) + (-((11 : κ) * (15876 : κ)⁻¹)) * J.x ^ 4 + (-((270 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (162 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + ((155 : κ) * (27027 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (75 : κ)⁻¹) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((7501 : κ) * (595350 : κ)⁻¹)) * J.x ^ 2 + ((162 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((108 : κ)⁻¹)) * J.x * (J.ε 0) + ((757195 : κ) * (147147 : κ)⁻¹) * J.pMode ^ 6 + (-((155 : κ) * (81081 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-((25 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((253 : κ) * (72900 : κ)⁻¹) :=
  by simp only [uq_hsInt_lin_2_12 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM]; linear_combination (((7 : κ) * (180 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + (-((7938 : κ)⁻¹)) * J.x ^ 4 + ((50 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (162 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((2540 : κ) * (27027 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (75 : κ)⁻¹)) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((3688 : κ) * (297675 : κ)⁻¹) * J.x ^ 2 + (-((30 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((108 : κ)⁻¹) * J.x * (J.ε 0) + ((4836184 : κ) * (147147 : κ)⁻¹) * J.pMode ^ 6 + (-((2540 : κ) * (81081 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + ((25 : κ)⁻¹) * J.o ^ 2 * (J.ε 0) + (-((139 : κ) * (36450 : κ)⁻¹))) * J.hω

private lemma uq_hrInt_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 12 = (-((7 : κ) * (360 : κ)⁻¹)) * J.ω * J.x ^ 5 * (J.ε 0) + (-((17 : κ) * (3969 : κ)⁻¹)) * J.ω * J.x ^ 4 + ((10 : κ) * (77 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (324 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + (-((2204 : κ) * (2079 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (150 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((2794 : κ) * (297675 : κ)⁻¹) * J.ω * J.x ^ 2 + (-((6 : κ) * (77 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((216 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + ((3028780 : κ) * (11319 : κ)⁻¹) * J.ω * J.pMode ^ 6 + ((2204 : κ) * (6237 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((50 : κ)⁻¹) * J.ω * J.o ^ 2 * (J.ε 0) + (-((41 : κ) * (18225 : κ)⁻¹)) * J.ω + ((7 : κ) * (360 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + (-((17 : κ) * (3969 : κ)⁻¹)) * J.x ^ 4 + ((20 : κ) * (77 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (324 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((2204 : κ) * (2079 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (150 : κ)⁻¹)) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((2794 : κ) * (297675 : κ)⁻¹) * J.x ^ 2 + (-((12 : κ) * (77 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((216 : κ)⁻¹) * J.x * (J.ε 0) + ((3028780 : κ) * (11319 : κ)⁻¹) * J.pMode ^ 6 + (-((2204 : κ) * (6237 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + ((50 : κ)⁻¹) * J.o ^ 2 * (J.ε 0) + (-((41 : κ) * (18225 : κ)⁻¹)) :=
  by simp only [uq_hrInt_lin_2_12 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM]; linear_combination ((-((7 : κ) * (360 : κ)⁻¹)) * J.x ^ 5 * (J.ε 0) + ((15876 : κ)⁻¹) * J.x ^ 4 + (-((25 : κ) * (1001 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (324 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((1270 : κ) * (27027 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (150 : κ)⁻¹) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((1844 : κ) * (297675 : κ)⁻¹)) * J.x ^ 2 + ((15 : κ) * (1001 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((216 : κ)⁻¹)) * J.x * (J.ε 0) + (-((2418092 : κ) * (147147 : κ)⁻¹)) * J.pMode ^ 6 + ((1270 : κ) * (81081 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) + (-((50 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((139 : κ) * (72900 : κ)⁻¹)) * J.hω

private lemma uq_hr2Int_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 12 = (-((7 : κ) * (180 : κ)⁻¹)) * J.ω * J.x ^ 5 * (J.ε 0) + ((185 : κ) * (15876 : κ)⁻¹) * J.ω * J.x ^ 4 + (-((110 : κ) * (91 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (162 : κ)⁻¹) * J.ω * J.x ^ 3 * (J.ε 0) + (-((11581 : κ) * (2457 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (75 : κ)⁻¹) * J.ω * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((12401 : κ) * (595350 : κ)⁻¹)) * J.ω * J.x ^ 2 + ((66 : κ) * (91 : κ)⁻¹) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + (-((108 : κ)⁻¹)) * J.ω * J.x * (J.ε 0) + (-((2418092 : κ) * (1911 : κ)⁻¹)) * J.ω * J.pMode ^ 6 + ((11581 : κ) * (7371 : κ)⁻¹) * J.ω * J.pMode ^ 3 * (J.ε 0) + (-((25 : κ)⁻¹)) * J.ω * J.o ^ 2 * (J.ε 0) + ((353 : κ) * (72900 : κ)⁻¹) * J.ω + (-((7 : κ) * (90 : κ)⁻¹)) * J.x ^ 5 * (J.ε 0) + (-((55 : κ) * (91 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + ((7 : κ) * (81 : κ)⁻¹) * J.x ^ 3 * (J.ε 0) + (-((23162 : κ) * (2457 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((33 : κ) * (91 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + (-((54 : κ)⁻¹)) * J.x * (J.ε 0) + ((23162 : κ) * (7371 : κ)⁻¹) * J.pMode ^ 3 * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_2_12 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM]; ring

private lemma uq_hcInt_2_12 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 12 = ((7 : κ) * (60 : κ)⁻¹) * J.ω * J.x ^ 5 * (J.ε 0) + ((3305 : κ) * (2002 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (54 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((26440 : κ) * (1001 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((1983 : κ) * (2002 : κ)⁻¹)) * J.ω * J.x * J.pMode ^ 2 * (J.ε 0) + ((36 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((26440 : κ) * (3003 : κ)⁻¹)) * J.ω * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (120 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + ((13 : κ) * (588 : κ)⁻¹) * J.x ^ 4 + (-((3305 : κ) * (2002 : κ)⁻¹)) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (108 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((13220 : κ) * (1001 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + ((7 : κ) * (50 : κ)⁻¹) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + (-((757 : κ) * (22050 : κ)⁻¹)) * J.x ^ 2 + ((1983 : κ) * (2002 : κ)⁻¹) * J.x * J.pMode ^ 2 * (J.ε 0) + ((72 : κ)⁻¹) * J.x * (J.ε 0) + (-((190168029 : κ) * (49049 : κ)⁻¹)) * J.pMode ^ 6 + (-((13220 : κ) * (3003 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + (-((3 : κ) * (50 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((7 : κ) * (900 : κ)⁻¹) :=
  by simp only [uq_hcInt_lin_2_12 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM]; linear_combination (((7 : κ) * (120 : κ)⁻¹) * J.x ^ 5 * (J.ε 0) + (-((5292 : κ)⁻¹)) * J.x ^ 4 + ((75 : κ) * (1001 : κ)⁻¹) * J.x ^ 3 * J.pMode ^ 2 * (J.ε 0) + (-((7 : κ) * (108 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((1270 : κ) * (9009 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 3 * (J.ε 0) + (-((7 : κ) * (50 : κ)⁻¹)) * J.x ^ 2 * J.o ^ 2 * (J.ε 0) + ((1844 : κ) * (99225 : κ)⁻¹) * J.x ^ 2 + (-((45 : κ) * (1001 : κ)⁻¹)) * J.x * J.pMode ^ 2 * (J.ε 0) + ((72 : κ)⁻¹) * J.x * (J.ε 0) + ((2418092 : κ) * (49049 : κ)⁻¹) * J.pMode ^ 6 + (-((1270 : κ) * (27027 : κ)⁻¹)) * J.pMode ^ 3 * (J.ε 0) + ((3 : κ) * (50 : κ)⁻¹) * J.o ^ 2 * (J.ε 0) + (-((139 : κ) * (24300 : κ)⁻¹))) * J.hω

private lemma uq_hsExt_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 0 9 = (-((6 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.pMode ^ 2 * J.o + ((6 : κ) * (7 : κ)⁻¹) * J.y * J.pMode ^ 2 * J.o :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_0_0 J hM, uq_huy_0_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_0_1 J hM, uq_huy_0_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_0_2 J hM, uq_huy_0_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_0_3 J hM, uq_huy_0_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_0_4 J hM, uq_huy_0_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_0_5 J hM, uq_huy_0_5 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_0_6 J hM, uq_huy_0_6 J hM, uq_hwx_7 J hM, uq_hwy_7 J hM, uq_hux_0_7 J hM, uq_huy_0_7 J hM, uq_hwx_8 J hM, uq_hwy_8 J hM, uq_hux_0_8 J hM, uq_huy_0_8 J hM, uq_hwx_9 J hM, uq_hwy_9 J hM, uq_hux_0_9 J hM, uq_huy_0_9 J hM]; ring

private lemma uq_hr2Ext_open_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 9 = (2 : κ) * (J.ε 0) * (J.rExt 0 9) + (2 : κ) * J.ω * J.y * J.x ^ 2 * J.o + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o + (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.o + J.y * J.x ^ 2 * J.o + ((8 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.pMode * J.o + (-((9 : κ)⁻¹)) * J.y * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM, uq_hrExt_0_4 J hM, uq_hrExt_0_5 J hM, uq_hrExt_0_6 J hM, uq_hrExt_0_7 J hM, uq_hrExt_0_8 J hM]; linear_combination (J.y * J.x ^ 2 * J.o * ((J.ε 0)) ^ 2 + (-((9 : κ)⁻¹)) * J.y * J.o * ((J.ε 0)) ^ 2) * J.hω + ((2 : κ) * J.ω * J.y * J.x ^ 2 * J.o + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o + (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.o + J.y * J.x ^ 2 * J.o + ((8 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.pMode * J.o + (-((9 : κ)⁻¹)) * J.y * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 0 9 = ((5 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (2 : κ) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((3 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.pMode ^ 2 * J.o * (J.ε 0) + (-((3 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((5 : κ) * (6 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (4 : κ) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((3 : κ) * (7 : κ)⁻¹)) * J.y * J.pMode ^ 2 * J.o * (J.ε 0) + (-((6 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 0 9 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_0_0 J hM, uq_hsExt_0_1 J hM, uq_hsExt_0_2 J hM, uq_hsExt_0_3 J hM, uq_hsExt_0_4 J hM, uq_hsExt_0_5 J hM, uq_hsExt_0_6 J hM, uq_hsExt_0_7 J hM, uq_hsExt_0_8 J hM, uq_hsExt_0_9 J hM, uq_hr2Ext_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hr2Ext_0_4 J hM, uq_hr2Ext_0_5 J hM, uq_hr2Ext_0_6 J hM, uq_hr2Ext_0_7 J hM, uq_hr2Ext_0_8 J hM, uq_hr2Ext_open_0_9 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (((4 : κ) * (3 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((2 : κ) * (9 : κ)⁻¹)) * J.y * J.o * (J.ε 0)) * J.hω + (-((J.rExt 0 9))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 0 9 = ((16 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o + ((16 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o + ((6 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.pMode ^ 2 * J.o + (-((8 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.o + ((8 : κ) * (3 : κ)⁻¹) * J.y * J.x ^ 2 * J.o + ((32 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.pMode * J.o + (-((6 : κ) * (7 : κ)⁻¹)) * J.y * J.pMode ^ 2 * J.o + (-((4 : κ) * (9 : κ)⁻¹)) * J.y * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_0_0 J hM, uq_hrExt_0_1 J hM, uq_hrExt_0_2 J hM, uq_hrExt_0_3 J hM, uq_hrExt_0_4 J hM, uq_hrExt_0_5 J hM, uq_hrExt_0_6 J hM, uq_hrExt_0_7 J hM, uq_hrExt_0_8 J hM, uq_hrExt_0_9 J hM]; linear_combination (J.y * J.x ^ 2 * J.o * ((J.ε 0)) ^ 2 + (-((9 : κ)⁻¹)) * J.y * J.o * ((J.ε 0)) ^ 2) * J.hω + (((16 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o + ((16 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o + ((6 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.pMode ^ 2 * J.o + (-((8 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.o + ((8 : κ) * (3 : κ)⁻¹) * J.y * J.x ^ 2 * J.o + ((32 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.pMode * J.o + (-((6 : κ) * (7 : κ)⁻¹)) * J.y * J.pMode ^ 2 * J.o + (-((4 : κ) * (9 : κ)⁻¹)) * J.y * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 0 9 = ((35 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (10 : κ) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((9 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((35 : κ) * (6 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (20 : κ) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.y * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (6 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_0_0 J hM, uq_hrExt_0_0 J hM, uq_hr2Ext_0_1 J hM, uq_hrExt_0_1 J hM, uq_hr2Ext_0_2 J hM, uq_hrExt_0_2 J hM, uq_hr2Ext_0_3 J hM, uq_hrExt_0_3 J hM, uq_hr2Ext_0_4 J hM, uq_hrExt_0_4 J hM, uq_hr2Ext_0_5 J hM, uq_hrExt_0_5 J hM, uq_hr2Ext_0_6 J hM, uq_hrExt_0_6 J hM, uq_hr2Ext_0_7 J hM, uq_hrExt_0_7 J hM, uq_hr2Ext_0_8 J hM, uq_hrExt_0_8 J hM, uq_hr2Ext_0_9 J hM, uq_hrExt_0_9 J hM]; linear_combination (((7 : κ) * (3 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((2 : κ) * (9 : κ)⁻¹)) * J.y * J.o * (J.ε 0)) * J.hω

private lemma uq_hfExtX_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 0 9 = ((140 : κ) * (9 : κ)⁻¹) * J.ω * J.y * J.x ^ 3 * J.o * (J.ε 0) + (15 : κ) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((18 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((20 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.x * J.o * (J.ε 0) + (-(3 : κ)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + ((70 : κ) * (9 : κ)⁻¹) * J.y * J.x ^ 3 * J.o * (J.ε 0) + (30 : κ) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((18 : κ) * (7 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((10 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0) + (-(6 : κ)) * J.y * J.pMode * J.o * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.y * J.o ^ 3 * (J.ε 0) + (-((32 : κ) * (81 : κ)⁻¹)) * J.y * J.o :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwx_1 J hM, uq_hux_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwx_2 J hM, uq_hux_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwx_3 J hM, uq_hux_0_3 J hM, uq_hcExt_0_3 J hM, uq_hwx_4 J hM, uq_hux_0_4 J hM, uq_hcExt_0_4 J hM, uq_hwx_5 J hM, uq_hux_0_5 J hM, uq_hcExt_0_5 J hM, uq_hwx_6 J hM, uq_hux_0_6 J hM, uq_hcExt_0_6 J hM, uq_hwx_7 J hM, uq_hux_0_7 J hM, uq_hcExt_0_7 J hM, uq_hwx_8 J hM, uq_hux_0_8 J hM, uq_hcExt_0_8 J hM, uq_hwx_9 J hM, uq_hux_0_9 J hM, uq_hcExt_0_9 J hM]; linear_combination ((-((5 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0)) * J.hω + (((4 : κ) * (81 : κ)⁻¹) * J.y * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtY_0_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 0 9 = (-((140 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 4 * J.o * (J.ε 0) + (-(15 : κ)) * J.ω * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + (-((18 : κ) * (7 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + (15 : κ) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + (11 : κ) * J.ω * J.x * J.pMode * J.o * (J.ε 0) + ((9 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (3 : κ)⁻¹)) * J.ω * J.o * (J.ε 0) + (-((70 : κ) * (9 : κ)⁻¹)) * J.x ^ 4 * J.o * (J.ε 0) + (-(30 : κ)) * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + ((18 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + ((15 : κ) * (2 : κ)⁻¹) * J.x ^ 2 * J.o * (J.ε 0) + (22 : κ) * J.x * J.pMode * J.o * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.x * J.o ^ 3 * (J.ε 0) + ((32 : κ) * (81 : κ)⁻¹) * J.x * J.o + (-((9 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (6 : κ)⁻¹)) * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_0_0 J hM, uq_hcExt_0_0 J hM, uq_hwy_1 J hM, uq_huy_0_1 J hM, uq_hcExt_0_1 J hM, uq_hwy_2 J hM, uq_huy_0_2 J hM, uq_hcExt_0_2 J hM, uq_hwy_3 J hM, uq_huy_0_3 J hM, uq_hcExt_0_3 J hM, uq_hwy_4 J hM, uq_huy_0_4 J hM, uq_hcExt_0_4 J hM, uq_hwy_5 J hM, uq_huy_0_5 J hM, uq_hcExt_0_5 J hM, uq_hwy_6 J hM, uq_huy_0_6 J hM, uq_hcExt_0_6 J hM, uq_hwy_7 J hM, uq_huy_0_7 J hM, uq_hcExt_0_7 J hM, uq_hwy_8 J hM, uq_huy_0_8 J hM, uq_hcExt_0_8 J hM, uq_hwy_9 J hM, uq_huy_0_9 J hM, uq_hcExt_0_9 J hM]; linear_combination (((35 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + (10 : κ) * J.ω * J.x * J.pMode * J.o * (J.ε 0) + ((9 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (3 : κ)⁻¹)) * J.ω * J.o * (J.ε 0) + ((35 : κ) * (6 : κ)⁻¹) * J.x ^ 2 * J.o * (J.ε 0) + (20 : κ) * J.x * J.pMode * J.o * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (6 : κ)⁻¹)) * J.o * (J.ε 0)) * J.unit_sub_one + ((-((4 : κ) * (81 : κ)⁻¹)) * J.x * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hsExt_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 1 9 = ((12 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.pMode ^ 2 * J.o + ((6 : κ) * (7 : κ)⁻¹) * J.y * J.pMode ^ 2 * J.o :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_1_0 J hM, uq_huy_1_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_1_1 J hM, uq_huy_1_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_1_2 J hM, uq_huy_1_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_1_3 J hM, uq_huy_1_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_1_4 J hM, uq_huy_1_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_1_5 J hM, uq_huy_1_5 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_1_6 J hM, uq_huy_1_6 J hM, uq_hwx_7 J hM, uq_hwy_7 J hM, uq_hux_1_7 J hM, uq_huy_1_7 J hM, uq_hwx_8 J hM, uq_hwy_8 J hM, uq_hux_1_8 J hM, uq_huy_1_8 J hM, uq_hwx_9 J hM, uq_hwy_9 J hM, uq_hux_1_9 J hM, uq_huy_1_9 J hM]; ring

private lemma uq_hr2Ext_open_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 9 = (2 : κ) * (J.ε 0) * (J.rExt 1 9) + (2 : κ) * J.ω * J.y * J.x ^ 2 * J.o + (-((8 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o + (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.o + J.y * J.x ^ 2 * J.o + (-((4 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o + (-((9 : κ)⁻¹)) * J.y * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM, uq_hrExt_1_4 J hM, uq_hrExt_1_5 J hM, uq_hrExt_1_6 J hM, uq_hrExt_1_7 J hM, uq_hrExt_1_8 J hM]; linear_combination (-(J.y * J.x ^ 2 * J.o * ((J.ε 0)) ^ 2) + ((4 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * ((J.ε 0)) ^ 2 + ((9 : κ)⁻¹) * J.y * J.o * ((J.ε 0)) ^ 2) * J.hω + ((2 : κ) * J.ω * J.y * J.x ^ 2 * J.o + (-((8 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o + (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.o + J.y * J.x ^ 2 * J.o + (-((4 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o + (-((9 : κ)⁻¹)) * J.y * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 1 9 = ((5 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-(4 : κ)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((6 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.pMode ^ 2 * J.o * (J.ε 0) + (-((3 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((5 : κ) * (6 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-(2 : κ)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((3 : κ) * (7 : κ)⁻¹)) * J.y * J.pMode ^ 2 * J.o * (J.ε 0) + (-((6 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 1 9 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_1_0 J hM, uq_hsExt_1_1 J hM, uq_hsExt_1_2 J hM, uq_hsExt_1_3 J hM, uq_hsExt_1_4 J hM, uq_hsExt_1_5 J hM, uq_hsExt_1_6 J hM, uq_hsExt_1_7 J hM, uq_hsExt_1_8 J hM, uq_hsExt_1_9 J hM, uq_hr2Ext_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hr2Ext_1_4 J hM, uq_hr2Ext_1_5 J hM, uq_hr2Ext_1_6 J hM, uq_hr2Ext_1_7 J hM, uq_hr2Ext_1_8 J hM, uq_hr2Ext_open_1_9 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + ((-((4 : κ) * (3 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((8 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (9 : κ)⁻¹) * J.y * J.o * (J.ε 0)) * J.hω + (-((J.rExt 1 9))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 1 9 = ((16 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o + (-((32 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o + (-((12 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.pMode ^ 2 * J.o + (-((8 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.o + ((8 : κ) * (3 : κ)⁻¹) * J.y * J.x ^ 2 * J.o + (-((16 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o + (-((6 : κ) * (7 : κ)⁻¹)) * J.y * J.pMode ^ 2 * J.o + (-((4 : κ) * (9 : κ)⁻¹)) * J.y * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_1_0 J hM, uq_hrExt_1_1 J hM, uq_hrExt_1_2 J hM, uq_hrExt_1_3 J hM, uq_hrExt_1_4 J hM, uq_hrExt_1_5 J hM, uq_hrExt_1_6 J hM, uq_hrExt_1_7 J hM, uq_hrExt_1_8 J hM, uq_hrExt_1_9 J hM]; linear_combination (-(J.y * J.x ^ 2 * J.o * ((J.ε 0)) ^ 2) + ((4 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * ((J.ε 0)) ^ 2 + ((9 : κ)⁻¹) * J.y * J.o * ((J.ε 0)) ^ 2) * J.hω + (((16 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o + (-((32 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode * J.o + (-((12 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.pMode ^ 2 * J.o + (-((8 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.o + ((8 : κ) * (3 : κ)⁻¹) * J.y * J.x ^ 2 * J.o + (-((16 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o + (-((6 : κ) * (7 : κ)⁻¹)) * J.y * J.pMode ^ 2 * J.o + (-((4 : κ) * (9 : κ)⁻¹)) * J.y * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 1 9 = ((35 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-(20 : κ)) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((18 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((35 : κ) * (6 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-(10 : κ)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.y * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (6 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_1_0 J hM, uq_hrExt_1_0 J hM, uq_hr2Ext_1_1 J hM, uq_hrExt_1_1 J hM, uq_hr2Ext_1_2 J hM, uq_hrExt_1_2 J hM, uq_hr2Ext_1_3 J hM, uq_hrExt_1_3 J hM, uq_hr2Ext_1_4 J hM, uq_hrExt_1_4 J hM, uq_hr2Ext_1_5 J hM, uq_hrExt_1_5 J hM, uq_hr2Ext_1_6 J hM, uq_hrExt_1_6 J hM, uq_hr2Ext_1_7 J hM, uq_hrExt_1_7 J hM, uq_hr2Ext_1_8 J hM, uq_hrExt_1_8 J hM, uq_hr2Ext_1_9 J hM, uq_hrExt_1_9 J hM]; linear_combination ((-((7 : κ) * (3 : κ)⁻¹)) * J.y * J.x ^ 2 * J.o * (J.ε 0) + ((8 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (9 : κ)⁻¹) * J.y * J.o * (J.ε 0)) * J.hω

private lemma uq_hfExtX_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 1 9 = ((140 : κ) * (9 : κ)⁻¹) * J.ω * J.y * J.x ^ 3 * J.o * (J.ε 0) + (-(30 : κ)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((36 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((20 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.x * J.o * (J.ε 0) + (6 : κ) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + ((70 : κ) * (9 : κ)⁻¹) * J.y * J.x ^ 3 * J.o * (J.ε 0) + (-(15 : κ)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((18 : κ) * (7 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((10 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0) + (3 : κ) * J.y * J.pMode * J.o * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.y * J.o ^ 3 * (J.ε 0) + (-((32 : κ) * (81 : κ)⁻¹)) * J.y * J.o :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwx_1 J hM, uq_hux_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwx_2 J hM, uq_hux_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwx_3 J hM, uq_hux_1_3 J hM, uq_hcExt_1_3 J hM, uq_hwx_4 J hM, uq_hux_1_4 J hM, uq_hcExt_1_4 J hM, uq_hwx_5 J hM, uq_hux_1_5 J hM, uq_hcExt_1_5 J hM, uq_hwx_6 J hM, uq_hux_1_6 J hM, uq_hcExt_1_6 J hM, uq_hwx_7 J hM, uq_hux_1_7 J hM, uq_hcExt_1_7 J hM, uq_hwx_8 J hM, uq_hux_1_8 J hM, uq_hcExt_1_8 J hM, uq_hwx_9 J hM, uq_hux_1_9 J hM, uq_hcExt_1_9 J hM]; linear_combination (((5 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.o * (J.ε 0) + (-(2 : κ)) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω + (((4 : κ) * (81 : κ)⁻¹) * J.y * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtY_1_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 1 9 = (-((140 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 4 * J.o * (J.ε 0) + (30 : κ) * J.ω * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + ((36 : κ) * (7 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + (15 : κ) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + (-(22 : κ)) * J.ω * J.x * J.pMode * J.o * (J.ε 0) + (-((18 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (3 : κ)⁻¹)) * J.ω * J.o * (J.ε 0) + (-((70 : κ) * (9 : κ)⁻¹)) * J.x ^ 4 * J.o * (J.ε 0) + (15 : κ) * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + ((18 : κ) * (7 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + ((15 : κ) * (2 : κ)⁻¹) * J.x ^ 2 * J.o * (J.ε 0) + (-(11 : κ)) * J.x * J.pMode * J.o * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.x * J.o ^ 3 * (J.ε 0) + ((32 : κ) * (81 : κ)⁻¹) * J.x * J.o + (-((9 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (6 : κ)⁻¹)) * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_1_0 J hM, uq_hcExt_1_0 J hM, uq_hwy_1 J hM, uq_huy_1_1 J hM, uq_hcExt_1_1 J hM, uq_hwy_2 J hM, uq_huy_1_2 J hM, uq_hcExt_1_2 J hM, uq_hwy_3 J hM, uq_huy_1_3 J hM, uq_hcExt_1_3 J hM, uq_hwy_4 J hM, uq_huy_1_4 J hM, uq_hcExt_1_4 J hM, uq_hwy_5 J hM, uq_huy_1_5 J hM, uq_hcExt_1_5 J hM, uq_hwy_6 J hM, uq_huy_1_6 J hM, uq_hcExt_1_6 J hM, uq_hwy_7 J hM, uq_huy_1_7 J hM, uq_hcExt_1_7 J hM, uq_hwy_8 J hM, uq_huy_1_8 J hM, uq_hcExt_1_8 J hM, uq_hwy_9 J hM, uq_huy_1_9 J hM, uq_hcExt_1_9 J hM]; linear_combination (((35 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + (-(20 : κ)) * J.ω * J.x * J.pMode * J.o * (J.ε 0) + (-((18 : κ) * (7 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (3 : κ)⁻¹)) * J.ω * J.o * (J.ε 0) + ((35 : κ) * (6 : κ)⁻¹) * J.x ^ 2 * J.o * (J.ε 0) + (-(10 : κ)) * J.x * J.pMode * J.o * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (6 : κ)⁻¹)) * J.o * (J.ε 0)) * J.unit_sub_one + ((-((4 : κ) * (81 : κ)⁻¹)) * J.x * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hsExt_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sExt 2 9 = (-((6 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.pMode ^ 2 * J.o + (-((12 : κ) * (7 : κ)⁻¹)) * J.y * J.pMode ^ 2 * J.o :=
  by simp only [TrueTripleJetData.sExt, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_2_0 J hM, uq_huy_2_0 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_2_1 J hM, uq_huy_2_1 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_2_2 J hM, uq_huy_2_2 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_2_3 J hM, uq_huy_2_3 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_2_4 J hM, uq_huy_2_4 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_2_5 J hM, uq_huy_2_5 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_2_6 J hM, uq_huy_2_6 J hM, uq_hwx_7 J hM, uq_hwy_7 J hM, uq_hux_2_7 J hM, uq_huy_2_7 J hM, uq_hwx_8 J hM, uq_hwy_8 J hM, uq_hux_2_8 J hM, uq_huy_2_8 J hM, uq_hwx_9 J hM, uq_hwy_9 J hM, uq_hux_2_9 J hM, uq_huy_2_9 J hM]; ring

private lemma uq_hr2Ext_open_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 9 = (2 : κ) * (J.ε 0) * (J.rExt 2 9) + (2 : κ) * J.ω * J.y * J.x ^ 2 * J.o + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o + (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.o + J.y * J.x ^ 2 * J.o + (-((4 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o + (-((9 : κ)⁻¹)) * J.y * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM, uq_hrExt_2_4 J hM, uq_hrExt_2_5 J hM, uq_hrExt_2_6 J hM, uq_hrExt_2_7 J hM, uq_hrExt_2_8 J hM]; linear_combination (((8 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * ((J.ε 0)) ^ 2) * J.hω + ((2 : κ) * J.ω * J.y * J.x ^ 2 * J.o + ((4 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o + (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.o + J.y * J.x ^ 2 * J.o + (-((4 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o + (-((9 : κ)⁻¹)) * J.y * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hrExt_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rExt 2 9 = ((5 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (2 : κ) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((3 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.pMode ^ 2 * J.o * (J.ε 0) + (-((3 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((5 : κ) * (6 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-(2 : κ)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((6 : κ) * (7 : κ)⁻¹) * J.y * J.pMode ^ 2 * J.o * (J.ε 0) + (-((6 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by have hrel := J.rExt_rel_eq 2 9 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsExt_2_0 J hM, uq_hsExt_2_1 J hM, uq_hsExt_2_2 J hM, uq_hsExt_2_3 J hM, uq_hsExt_2_4 J hM, uq_hsExt_2_5 J hM, uq_hsExt_2_6 J hM, uq_hsExt_2_7 J hM, uq_hsExt_2_8 J hM, uq_hsExt_2_9 J hM, uq_hr2Ext_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hr2Ext_2_4 J hM, uq_hr2Ext_2_5 J hM, uq_hr2Ext_2_6 J hM, uq_hr2Ext_2_7 J hM, uq_hr2Ext_2_8 J hM, uq_hr2Ext_open_2_9 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * (J.ε 0)) * hrel + (((16 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0)) * J.hω + (-((J.rExt 2 9))) * (J.eps_sq_sub_one 0)

private lemma uq_hr2Ext_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Ext 2 9 = ((16 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o + ((16 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o + ((6 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.pMode ^ 2 * J.o + (-((8 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.o + ((8 : κ) * (3 : κ)⁻¹) * J.y * J.x ^ 2 * J.o + (-((16 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o + ((12 : κ) * (7 : κ)⁻¹) * J.y * J.pMode ^ 2 * J.o + (-((4 : κ) * (9 : κ)⁻¹)) * J.y * J.o :=
  by simp only [TrueTripleJetData.r2Ext, cauchySeq, finSum, Nat.reduceSub, uq_hrExt_2_0 J hM, uq_hrExt_2_1 J hM, uq_hrExt_2_2 J hM, uq_hrExt_2_3 J hM, uq_hrExt_2_4 J hM, uq_hrExt_2_5 J hM, uq_hrExt_2_6 J hM, uq_hrExt_2_7 J hM, uq_hrExt_2_8 J hM, uq_hrExt_2_9 J hM]; linear_combination (((8 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * ((J.ε 0)) ^ 2) * J.hω + (((16 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o + ((16 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode * J.o + ((6 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.pMode ^ 2 * J.o + (-((8 : κ) * (9 : κ)⁻¹)) * J.ω * J.y * J.o + ((8 : κ) * (3 : κ)⁻¹) * J.y * J.x ^ 2 * J.o + (-((16 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o + ((12 : κ) * (7 : κ)⁻¹) * J.y * J.pMode ^ 2 * J.o + (-((4 : κ) * (9 : κ)⁻¹)) * J.y * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hcExt_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cExt 2 9 = ((35 : κ) * (3 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (10 : κ) * J.ω * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((9 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((35 : κ) * (6 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-(10 : κ)) * J.y * J.x * J.pMode * J.o * (J.ε 0) + ((18 : κ) * (7 : κ)⁻¹) * J.y * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (6 : κ)⁻¹)) * J.y * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.cExt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Ext_2_0 J hM, uq_hrExt_2_0 J hM, uq_hr2Ext_2_1 J hM, uq_hrExt_2_1 J hM, uq_hr2Ext_2_2 J hM, uq_hrExt_2_2 J hM, uq_hr2Ext_2_3 J hM, uq_hrExt_2_3 J hM, uq_hr2Ext_2_4 J hM, uq_hrExt_2_4 J hM, uq_hr2Ext_2_5 J hM, uq_hrExt_2_5 J hM, uq_hr2Ext_2_6 J hM, uq_hrExt_2_6 J hM, uq_hr2Ext_2_7 J hM, uq_hrExt_2_7 J hM, uq_hr2Ext_2_8 J hM, uq_hrExt_2_8 J hM, uq_hr2Ext_2_9 J hM, uq_hrExt_2_9 J hM]; linear_combination (((16 : κ) * (3 : κ)⁻¹) * J.y * J.x * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hfExtX_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtX 2 9 = ((140 : κ) * (9 : κ)⁻¹) * J.ω * J.y * J.x ^ 3 * J.o * (J.ε 0) + (15 : κ) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((18 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((20 : κ) * (3 : κ)⁻¹)) * J.ω * J.y * J.x * J.o * (J.ε 0) + (-(3 : κ)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + ((70 : κ) * (9 : κ)⁻¹) * J.y * J.x ^ 3 * J.o * (J.ε 0) + (-(15 : κ)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((36 : κ) * (7 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((10 : κ) * (3 : κ)⁻¹)) * J.y * J.x * J.o * (J.ε 0) + (3 : κ) * J.y * J.pMode * J.o * (J.ε 0) + ((3 : κ) * (2 : κ)⁻¹) * J.y * J.o ^ 3 * (J.ε 0) + (-((32 : κ) * (81 : κ)⁻¹)) * J.y * J.o :=
  by simp only [TrueTripleJetData.fExtX, cauchySeq, finSum, Nat.reduceSub, uq_hwx_0 J hM, uq_hux_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwx_1 J hM, uq_hux_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwx_2 J hM, uq_hux_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwx_3 J hM, uq_hux_2_3 J hM, uq_hcExt_2_3 J hM, uq_hwx_4 J hM, uq_hux_2_4 J hM, uq_hcExt_2_4 J hM, uq_hwx_5 J hM, uq_hux_2_5 J hM, uq_hcExt_2_5 J hM, uq_hwx_6 J hM, uq_hux_2_6 J hM, uq_hcExt_2_6 J hM, uq_hwx_7 J hM, uq_hux_2_7 J hM, uq_hcExt_2_7 J hM, uq_hwx_8 J hM, uq_hux_2_8 J hM, uq_hcExt_2_8 J hM, uq_hwx_9 J hM, uq_hux_2_9 J hM, uq_hcExt_2_9 J hM]; linear_combination ((-(4 : κ)) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω + (((4 : κ) * (81 : κ)⁻¹) * J.y * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hfExtY_2_9 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fExtY 2 9 = (-((140 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 4 * J.o * (J.ε 0) + (-(15 : κ)) * J.ω * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + (-((18 : κ) * (7 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + (15 : κ) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + (11 : κ) * J.ω * J.x * J.pMode * J.o * (J.ε 0) + ((9 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (3 : κ)⁻¹)) * J.ω * J.o * (J.ε 0) + (-((70 : κ) * (9 : κ)⁻¹)) * J.x ^ 4 * J.o * (J.ε 0) + (15 : κ) * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + (-((36 : κ) * (7 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + ((15 : κ) * (2 : κ)⁻¹) * J.x ^ 2 * J.o * (J.ε 0) + (-(11 : κ)) * J.x * J.pMode * J.o * (J.ε 0) + (-((3 : κ) * (2 : κ)⁻¹)) * J.x * J.o ^ 3 * (J.ε 0) + ((32 : κ) * (81 : κ)⁻¹) * J.x * J.o + ((18 : κ) * (7 : κ)⁻¹) * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (6 : κ)⁻¹)) * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fExtY, cauchySeq, finSum, Nat.reduceSub, uq_hwy_0 J hM, uq_huy_2_0 J hM, uq_hcExt_2_0 J hM, uq_hwy_1 J hM, uq_huy_2_1 J hM, uq_hcExt_2_1 J hM, uq_hwy_2 J hM, uq_huy_2_2 J hM, uq_hcExt_2_2 J hM, uq_hwy_3 J hM, uq_huy_2_3 J hM, uq_hcExt_2_3 J hM, uq_hwy_4 J hM, uq_huy_2_4 J hM, uq_hcExt_2_4 J hM, uq_hwy_5 J hM, uq_huy_2_5 J hM, uq_hcExt_2_5 J hM, uq_hwy_6 J hM, uq_huy_2_6 J hM, uq_hcExt_2_6 J hM, uq_hwy_7 J hM, uq_huy_2_7 J hM, uq_hcExt_2_7 J hM, uq_hwy_8 J hM, uq_huy_2_8 J hM, uq_hcExt_2_8 J hM, uq_hwy_9 J hM, uq_huy_2_9 J hM, uq_hcExt_2_9 J hM]; linear_combination (((35 : κ) * (3 : κ)⁻¹) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + (10 : κ) * J.ω * J.x * J.pMode * J.o * (J.ε 0) + ((9 : κ) * (7 : κ)⁻¹) * J.ω * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (3 : κ)⁻¹)) * J.ω * J.o * (J.ε 0) + ((35 : κ) * (6 : κ)⁻¹) * J.x ^ 2 * J.o * (J.ε 0) + (-(10 : κ)) * J.x * J.pMode * J.o * (J.ε 0) + ((18 : κ) * (7 : κ)⁻¹) * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (6 : κ)⁻¹)) * J.o * (J.ε 0)) * J.unit_sub_one + ((-((4 : κ) * (81 : κ)⁻¹)) * J.x * J.o) * (J.eps_sq_sub_one 0)

private lemma uq_hwx_15 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wx 15 = (-((56 : κ) * (243 : κ)⁻¹)) * J.ω * J.y * J.x ^ 3 * J.o * (J.ε 0) + ((8 : κ) * (81 : κ)⁻¹) * J.ω * J.y * J.x * J.o * (J.ε 0) + (-((28 : κ) * (243 : κ)⁻¹)) * J.y * J.x ^ 3 * J.o * (J.ε 0) + ((4 : κ) * (81 : κ)⁻¹) * J.y * J.x * J.o * (J.ε 0) + (-((45 : κ)⁻¹)) * J.y * J.o ^ 3 * (J.ε 0) + ((64 : κ) * (10935 : κ)⁻¹) * J.y * J.o :=
  by have hN := J.newton_wx 15 (by omega); simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.cast_ofNat, uq_hfExtX_0_9 J hM, uq_hfExtX_1_9 J hM, uq_hfExtX_2_9 J hM] at hN; linear_combination (((20 : κ)⁻¹)) * hN

private lemma uq_hwy_15 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.wy 15 = ((56 : κ) * (243 : κ)⁻¹) * J.ω * J.x ^ 4 * J.o * (J.ε 0) + (-((2 : κ) * (9 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.o * (J.ε 0) + ((2 : κ) * (81 : κ)⁻¹) * J.ω * J.o * (J.ε 0) + ((28 : κ) * (243 : κ)⁻¹) * J.x ^ 4 * J.o * (J.ε 0) + (-((9 : κ)⁻¹)) * J.x ^ 2 * J.o * (J.ε 0) + ((45 : κ)⁻¹) * J.x * J.o ^ 3 * (J.ε 0) + (-((64 : κ) * (10935 : κ)⁻¹)) * J.x * J.o + ((81 : κ)⁻¹) * J.o * (J.ε 0) :=
  by have hN := J.newton_wy 15 (by omega); simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.cast_ofNat, uq_hfExtY_0_9 J hM, uq_hfExtY_1_9 J hM, uq_hfExtY_2_9 J hM] at hN; linear_combination (((20 : κ)⁻¹)) * hN

private lemma uq_hfIntY_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 0 13 = (J.uy 1 15) + -((J.uy 0 15)) + (-((15 : κ) * (44 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + (-((262 : κ) * (385 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + ((4 : κ)⁻¹) * J.ω * J.x * J.pMode * J.o * (J.ε 0) + ((131 : κ) * (385 : κ)⁻¹) * J.ω * J.pMode ^ 2 * J.o * (J.ε 0) + (-((15 : κ) * (44 : κ)⁻¹)) * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + ((4 : κ)⁻¹) * J.x * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM, uq_huy_0_10 J hM, uq_huy_1_10 J hM, uq_huy_0_11 J hM, uq_huy_1_11 J hM, uq_huy_0_12 J hM, uq_huy_1_12 J hM, uq_huy_0_13 J hM, uq_huy_1_13 J hM, uq_huy_0_14 J hM, uq_huy_1_14 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_0_7 J hM, uq_hcInt_0_8 J hM, uq_hcInt_0_9 J hM, uq_hcInt_0_10 J hM, uq_hcInt_0_11 J hM, uq_hcInt_0_12 J hM, sub_self, zero_mul]; linear_combination (((5 : κ) * (22 : κ)⁻¹) * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + (-((16 : κ) * (165 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + (-((6 : κ)⁻¹)) * J.x * J.pMode * J.o * (J.ε 0) + ((8 : κ) * (165 : κ)⁻¹) * J.pMode ^ 2 * J.o * (J.ε 0)) * J.hω

private lemma uq_hfIntY_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 1 13 = (J.uy 2 15) + -((J.uy 0 15)) + (-((15 : κ) * (44 : κ)⁻¹)) * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + ((262 : κ) * (385 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + ((4 : κ)⁻¹) * J.x * J.pMode * J.o * (J.ε 0) + (-((131 : κ) * (385 : κ)⁻¹)) * J.pMode ^ 2 * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM, uq_huy_0_10 J hM, uq_huy_2_10 J hM, uq_huy_0_11 J hM, uq_huy_2_11 J hM, uq_huy_0_12 J hM, uq_huy_2_12 J hM, uq_huy_0_13 J hM, uq_huy_2_13 J hM, uq_huy_0_14 J hM, uq_huy_2_14 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_1_7 J hM, uq_hcInt_1_8 J hM, uq_hcInt_1_9 J hM, uq_hcInt_1_10 J hM, uq_hcInt_1_11 J hM, uq_hcInt_1_12 J hM, sub_self, zero_mul]; linear_combination (((5 : κ) * (44 : κ)⁻¹) * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + (-((202 : κ) * (231 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + (-((12 : κ)⁻¹)) * J.x * J.pMode * J.o * (J.ε 0) + ((101 : κ) * (231 : κ)⁻¹) * J.pMode ^ 2 * J.o * (J.ε 0)) * J.hω

private lemma uq_hfIntY_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntY 2 13 = (J.uy 2 15) + -((J.uy 1 15)) + ((15 : κ) * (44 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + ((262 : κ) * (385 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + (-((4 : κ)⁻¹)) * J.ω * J.x * J.pMode * J.o * (J.ε 0) + (-((131 : κ) * (385 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * J.o * (J.ε 0) + ((262 : κ) * (385 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + (-((131 : κ) * (385 : κ)⁻¹)) * J.pMode ^ 2 * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.fIntY, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM, uq_huy_1_10 J hM, uq_huy_2_10 J hM, uq_huy_1_11 J hM, uq_huy_2_11 J hM, uq_huy_1_12 J hM, uq_huy_2_12 J hM, uq_huy_1_13 J hM, uq_huy_2_13 J hM, uq_huy_1_14 J hM, uq_huy_2_14 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_2_7 J hM, uq_hcInt_2_8 J hM, uq_hcInt_2_9 J hM, uq_hcInt_2_10 J hM, uq_hcInt_2_11 J hM, uq_hcInt_2_12 J hM, sub_self, zero_mul]; linear_combination ((-((5 : κ) * (44 : κ)⁻¹)) * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + (-((898 : κ) * (1155 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + ((12 : κ)⁻¹) * J.x * J.pMode * J.o * (J.ε 0) + ((449 : κ) * (1155 : κ)⁻¹) * J.pMode ^ 2 * J.o * (J.ε 0)) * J.hω

private lemma uq_huy_0_15 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 0 15 = (-((225 : κ) * (4004 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + (-((1252 : κ) * (105105 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + ((15 : κ) * (364 : κ)⁻¹) * J.ω * J.x * J.pMode * J.o * (J.ε 0) + ((626 : κ) * (105105 : κ)⁻¹) * J.ω * J.pMode ^ 2 * J.o * (J.ε 0) + (-((225 : κ) * (2002 : κ)⁻¹)) * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + ((1252 : κ) * (105105 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + ((15 : κ) * (182 : κ)⁻¹) * J.x * J.pMode * J.o * (J.ε 0) + (-((626 : κ) * (105105 : κ)⁻¹)) * J.pMode ^ 2 * J.o * (J.ε 0) :=
  by have hN := J.newton_uy_0 15 (by omega); have hS := J.hsum_uy 15; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_13 J hM, uq_hfIntY_1_13 J hM, uq_hfIntY_2_13 J hM, uq_hfExtY_0_9 J hM, uq_hfExtY_1_9 J hM, uq_hfExtY_2_9 J hM] at hN; linear_combination (((9 : κ) * (182 : κ)⁻¹)) * hN + (((273 : κ)⁻¹)) * hS

private lemma uq_huy_1_15 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 1 15 = ((225 : κ) * (2002 : κ)⁻¹) * J.ω * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + ((2504 : κ) * (105105 : κ)⁻¹) * J.ω * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + (-((15 : κ) * (182 : κ)⁻¹)) * J.ω * J.x * J.pMode * J.o * (J.ε 0) + (-((1252 : κ) * (105105 : κ)⁻¹)) * J.ω * J.pMode ^ 2 * J.o * (J.ε 0) + ((225 : κ) * (4004 : κ)⁻¹) * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + ((1252 : κ) * (105105 : κ)⁻¹) * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + (-((15 : κ) * (364 : κ)⁻¹)) * J.x * J.pMode * J.o * (J.ε 0) + (-((626 : κ) * (105105 : κ)⁻¹)) * J.pMode ^ 2 * J.o * (J.ε 0) :=
  by have hN := J.newton_uy_1 15 (by omega); have hS := J.hsum_uy 15; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_13 J hM, uq_hfIntY_1_13 J hM, uq_hfIntY_2_13 J hM, uq_hfExtY_0_9 J hM, uq_hfExtY_1_9 J hM, uq_hfExtY_2_9 J hM] at hN; linear_combination (((9 : κ) * (182 : κ)⁻¹)) * hN + (((273 : κ)⁻¹)) * hS

private lemma uq_huy_2_15 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.uy 2 15 = (-((225 : κ) * (4004 : κ)⁻¹)) * J.ω * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + (-((1252 : κ) * (105105 : κ)⁻¹)) * J.ω * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + ((15 : κ) * (364 : κ)⁻¹) * J.ω * J.x * J.pMode * J.o * (J.ε 0) + ((626 : κ) * (105105 : κ)⁻¹) * J.ω * J.pMode ^ 2 * J.o * (J.ε 0) + ((225 : κ) * (4004 : κ)⁻¹) * J.x ^ 3 * J.pMode * J.o * (J.ε 0) + (-((2504 : κ) * (105105 : κ)⁻¹)) * J.x ^ 2 * J.pMode ^ 2 * J.o * (J.ε 0) + (-((15 : κ) * (364 : κ)⁻¹)) * J.x * J.pMode * J.o * (J.ε 0) + ((1252 : κ) * (105105 : κ)⁻¹) * J.pMode ^ 2 * J.o * (J.ε 0) :=
  by have hN := J.newton_uy_2 15 (by omega); have hS := J.hsum_uy 15; simp only [TrueTripleJetData.avgExtY, TrueTripleJetData.extTermY, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntY_0_13 J hM, uq_hfIntY_1_13 J hM, uq_hfIntY_2_13 J hM, uq_hfExtY_0_9 J hM, uq_hfExtY_1_9 J hM, uq_hfExtY_2_9 J hM] at hN; linear_combination (((9 : κ) * (182 : κ)⁻¹)) * hN + (((273 : κ)⁻¹)) * hS

private lemma uq_hsInt_lin_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 13 = (-((5 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (49 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((5 : κ) * (21 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) + (-(2 : κ)) * (J.ux 0 15) + (2 : κ) * (J.ux 1 15) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_huy_0_2 J hM, uq_huy_1_2 J hM, uq_huy_0_3 J hM, uq_huy_1_3 J hM, uq_huy_0_4 J hM, uq_huy_1_4 J hM, uq_huy_0_5 J hM, uq_huy_1_5 J hM, uq_huy_0_6 J hM, uq_huy_1_6 J hM, uq_huy_0_7 J hM, uq_huy_1_7 J hM, uq_huy_0_8 J hM, uq_huy_1_8 J hM, uq_huy_0_9 J hM, uq_huy_1_9 J hM, uq_huy_0_10 J hM, uq_huy_1_10 J hM, uq_huy_0_11 J hM, uq_huy_1_11 J hM, uq_huy_0_12 J hM, uq_huy_1_12 J hM, uq_huy_0_13 J hM, uq_huy_1_13 J hM, uq_huy_0_14 J hM, uq_huy_1_14 J hM, uq_huy_0_15 J hM, uq_huy_1_15 J hM]; linear_combination (((10 : κ) * (63 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((8 : κ) * (147 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hr2Int_open_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 13 = (2 : κ) * (J.rInt 0 13) + (-((5 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((40 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((5 : κ) * (21 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_0_0 J hM, uq_hrInt_0_1 J hM, uq_hrInt_0_2 J hM, uq_hrInt_0_3 J hM, uq_hrInt_0_4 J hM, uq_hrInt_0_5 J hM, uq_hrInt_0_6 J hM, uq_hrInt_0_7 J hM, uq_hrInt_0_8 J hM, uq_hrInt_0_9 J hM, uq_hrInt_0_10 J hM, uq_hrInt_0_11 J hM, uq_hrInt_0_12 J hM]; linear_combination (((10 : κ) * (63 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((20 : κ) * (147 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hrInt_lin_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 13 = (-((5 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((19 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((5 : κ) * (21 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) + (J.ux 0 15) + -((J.ux 1 15)) :=
  by have hrel := J.rInt_rel_eq 0 13 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_0_0 J hM, uq_hsInt_0_1 J hM, uq_hsInt_0_2 J hM, uq_hsInt_0_3 J hM, uq_hsInt_0_4 J hM, uq_hsInt_0_5 J hM, uq_hsInt_0_6 J hM, uq_hsInt_0_7 J hM, uq_hsInt_0_8 J hM, uq_hsInt_0_9 J hM, uq_hsInt_0_10 J hM, uq_hsInt_0_11 J hM, uq_hsInt_0_12 J hM, uq_hsInt_lin_0_13 J hM, uq_hr2Int_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hr2Int_0_7 J hM, uq_hr2Int_0_8 J hM, uq_hr2Int_0_9 J hM, uq_hr2Int_0_10 J hM, uq_hr2Int_0_11 J hM, uq_hr2Int_0_12 J hM, uq_hr2Int_open_0_13 J hM] at hrel; linear_combination (((2 : κ)⁻¹)) * hrel + (((20 : κ) * (63 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((4 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((4 : κ) * (63 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hr2Int_lin_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 13 = (-((5 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((78 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((7 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((5 : κ) * (7 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((7 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) + (2 : κ) * (J.ux 0 15) + (-(2 : κ)) * (J.ux 1 15) :=
  by simp only [uq_hr2Int_open_0_13 J hM, uq_hrInt_lin_0_13 J hM]; ring

private lemma uq_hcInt_lin_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 13 = (-((10 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((198 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((2 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((10 : κ) * (7 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (7 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) + (3 : κ) * (J.ux 0 15) + (-(3 : κ)) * (J.ux 1 15) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_0_0 J hM, uq_hrInt_0_0 J hM, uq_hr2Int_0_1 J hM, uq_hrInt_0_1 J hM, uq_hr2Int_0_2 J hM, uq_hrInt_0_2 J hM, uq_hr2Int_0_3 J hM, uq_hrInt_0_3 J hM, uq_hr2Int_0_4 J hM, uq_hrInt_0_4 J hM, uq_hr2Int_0_5 J hM, uq_hrInt_0_5 J hM, uq_hr2Int_0_6 J hM, uq_hrInt_0_6 J hM, uq_hr2Int_0_7 J hM, uq_hrInt_0_7 J hM, uq_hr2Int_0_8 J hM, uq_hrInt_0_8 J hM, uq_hr2Int_0_9 J hM, uq_hrInt_0_9 J hM, uq_hr2Int_0_10 J hM, uq_hrInt_0_10 J hM, uq_hr2Int_0_11 J hM, uq_hrInt_0_11 J hM, uq_hr2Int_0_12 J hM, uq_hrInt_0_12 J hM, uq_hr2Int_lin_0_13 J hM, uq_hrInt_lin_0_13 J hM]; linear_combination (((20 : κ) * (63 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((18 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((4 : κ) * (63 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hfIntX_lin_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 0 13 = (-((5 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((78 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((7 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((5 : κ) * (7 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((7 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) + (2 : κ) * (J.ux 0 15) + (-(2 : κ)) * (J.ux 1 15) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_1_2 J hM, uq_hux_0_3 J hM, uq_hux_1_3 J hM, uq_hux_0_4 J hM, uq_hux_1_4 J hM, uq_hux_0_5 J hM, uq_hux_1_5 J hM, uq_hux_0_6 J hM, uq_hux_1_6 J hM, uq_hux_0_7 J hM, uq_hux_1_7 J hM, uq_hux_0_8 J hM, uq_hux_1_8 J hM, uq_hux_0_9 J hM, uq_hux_1_9 J hM, uq_hux_0_10 J hM, uq_hux_1_10 J hM, uq_hux_0_11 J hM, uq_hux_1_11 J hM, uq_hux_0_12 J hM, uq_hux_1_12 J hM, uq_hux_0_13 J hM, uq_hux_1_13 J hM, uq_hux_0_14 J hM, uq_hux_1_14 J hM, uq_hcInt_0_0 J hM, uq_hcInt_0_1 J hM, uq_hcInt_0_2 J hM, uq_hcInt_0_3 J hM, uq_hcInt_0_4 J hM, uq_hcInt_0_5 J hM, uq_hcInt_0_6 J hM, uq_hcInt_0_7 J hM, uq_hcInt_0_8 J hM, uq_hcInt_0_9 J hM, uq_hcInt_0_10 J hM, uq_hcInt_0_11 J hM, uq_hcInt_0_12 J hM, uq_hcInt_lin_0_13 J hM]; linear_combination ((-((10 : κ) * (21 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((20 : κ) * (49 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((2 : κ) * (21 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hsInt_lin_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 13 = (-((5 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-(2 : κ)) * J.ω * (J.ux 0 15) + (2 : κ) * J.ω * (J.ux 2 15) + (-((5 : κ) * (21 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (49 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) + (-(2 : κ)) * (J.ux 0 15) + (2 : κ) * (J.ux 2 15) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hux_0_9 J hM, uq_hux_2_9 J hM, uq_hux_0_10 J hM, uq_hux_2_10 J hM, uq_hux_0_11 J hM, uq_hux_2_11 J hM, uq_hux_0_12 J hM, uq_hux_2_12 J hM, uq_hux_0_13 J hM, uq_hux_2_13 J hM, uq_hux_0_14 J hM, uq_hux_2_14 J hM, uq_huy_0_2 J hM, uq_huy_2_2 J hM, uq_huy_0_3 J hM, uq_huy_2_3 J hM, uq_huy_0_4 J hM, uq_huy_2_4 J hM, uq_huy_0_5 J hM, uq_huy_2_5 J hM, uq_huy_0_6 J hM, uq_huy_2_6 J hM, uq_huy_0_7 J hM, uq_huy_2_7 J hM, uq_huy_0_8 J hM, uq_huy_2_8 J hM, uq_huy_0_9 J hM, uq_huy_2_9 J hM, uq_huy_0_10 J hM, uq_huy_2_10 J hM, uq_huy_0_11 J hM, uq_huy_2_11 J hM, uq_huy_0_12 J hM, uq_huy_2_12 J hM, uq_huy_0_13 J hM, uq_huy_2_13 J hM, uq_huy_0_14 J hM, uq_huy_2_14 J hM, uq_huy_0_15 J hM, uq_huy_2_15 J hM]; linear_combination ((-((5 : κ) * (63 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((8 : κ) * (147 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((63 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hr2Int_open_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 13 = (2 : κ) * J.ω * (J.rInt 1 13) + ((5 : κ) * (21 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((40 : κ) * (49 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((21 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_1_0 J hM, uq_hrInt_1_1 J hM, uq_hrInt_1_2 J hM, uq_hrInt_1_3 J hM, uq_hrInt_1_4 J hM, uq_hrInt_1_5 J hM, uq_hrInt_1_6 J hM, uq_hrInt_1_7 J hM, uq_hrInt_1_8 J hM, uq_hrInt_1_9 J hM, uq_hrInt_1_10 J hM, uq_hrInt_1_11 J hM, uq_hrInt_1_12 J hM]; linear_combination ((-((20 : κ) * (63 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((20 : κ) * (21 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((4 : κ) * (63 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hrInt_lin_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 13 = (-((5 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((19 : κ) * (49 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + J.ω * (J.ux 0 15) + -(J.ω * (J.ux 2 15)) + (-((5 : κ) * (21 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((19 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) + (J.ux 0 15) + -((J.ux 2 15)) :=
  by have hrel := J.rInt_rel_eq 1 13 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_1_0 J hM, uq_hsInt_1_1 J hM, uq_hsInt_1_2 J hM, uq_hsInt_1_3 J hM, uq_hsInt_1_4 J hM, uq_hsInt_1_5 J hM, uq_hsInt_1_6 J hM, uq_hsInt_1_7 J hM, uq_hsInt_1_8 J hM, uq_hsInt_1_9 J hM, uq_hsInt_1_10 J hM, uq_hsInt_1_11 J hM, uq_hsInt_1_12 J hM, uq_hsInt_lin_1_13 J hM, uq_hr2Int_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hr2Int_1_7 J hM, uq_hr2Int_1_8 J hM, uq_hr2Int_1_9 J hM, uq_hr2Int_1_10 J hM, uq_hr2Int_1_11 J hM, uq_hr2Int_1_12 J hM, uq_hr2Int_open_1_13 J hM] at hrel; linear_combination (((2 : κ)⁻¹) * J.ω) * hrel + (((25 : κ) * (126 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((8 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (126 : κ)⁻¹)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + -(J.ω * (J.ux 0 15)) + J.ω * (J.ux 2 15) + -(J.ω * (J.rInt 1 13)) + ((5 : κ) * (21 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((19 : κ) * (49 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((21 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0) + -((J.ux 0 15)) + (J.ux 2 15) + (J.rInt 1 13)) * J.hω

private lemma uq_hr2Int_lin_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 13 = ((5 : κ) * (7 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((78 : κ) * (49 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((7 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0) + (-(2 : κ)) * (J.ux 0 15) + (2 : κ) * (J.ux 2 15) :=
  by simp only [uq_hr2Int_open_1_13 J hM, uq_hrInt_lin_1_13 J hM]; linear_combination ((-((10 : κ) * (21 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((38 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((2 : κ) * (21 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) + (2 : κ) * (J.ux 0 15) + (-(2 : κ)) * (J.ux 2 15)) * J.hω

private lemma uq_hcInt_lin_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 13 = ((10 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((198 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((2 : κ) * (7 : κ)⁻¹)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-(3 : κ)) * J.ω * (J.ux 0 15) + (3 : κ) * J.ω * (J.ux 2 15) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_1_0 J hM, uq_hrInt_1_0 J hM, uq_hr2Int_1_1 J hM, uq_hrInt_1_1 J hM, uq_hr2Int_1_2 J hM, uq_hrInt_1_2 J hM, uq_hr2Int_1_3 J hM, uq_hrInt_1_3 J hM, uq_hr2Int_1_4 J hM, uq_hrInt_1_4 J hM, uq_hr2Int_1_5 J hM, uq_hrInt_1_5 J hM, uq_hr2Int_1_6 J hM, uq_hrInt_1_6 J hM, uq_hr2Int_1_7 J hM, uq_hrInt_1_7 J hM, uq_hr2Int_1_8 J hM, uq_hrInt_1_8 J hM, uq_hr2Int_1_9 J hM, uq_hrInt_1_9 J hM, uq_hr2Int_1_10 J hM, uq_hrInt_1_10 J hM, uq_hr2Int_1_11 J hM, uq_hrInt_1_11 J hM, uq_hr2Int_1_12 J hM, uq_hrInt_1_12 J hM, uq_hr2Int_lin_1_13 J hM, uq_hrInt_lin_1_13 J hM]; linear_combination (((5 : κ) * (9 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((75 : κ) * (49 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((9 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0) + -((J.ux 0 15)) + (J.ux 2 15)) * J.hω

private lemma uq_hfIntX_lin_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 1 13 = (-((5 : κ) * (7 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((78 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((7 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) + (2 : κ) * (J.ux 0 15) + (-(2 : κ)) * (J.ux 2 15) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_0_2 J hM, uq_hux_2_2 J hM, uq_hux_0_3 J hM, uq_hux_2_3 J hM, uq_hux_0_4 J hM, uq_hux_2_4 J hM, uq_hux_0_5 J hM, uq_hux_2_5 J hM, uq_hux_0_6 J hM, uq_hux_2_6 J hM, uq_hux_0_7 J hM, uq_hux_2_7 J hM, uq_hux_0_8 J hM, uq_hux_2_8 J hM, uq_hux_0_9 J hM, uq_hux_2_9 J hM, uq_hux_0_10 J hM, uq_hux_2_10 J hM, uq_hux_0_11 J hM, uq_hux_2_11 J hM, uq_hux_0_12 J hM, uq_hux_2_12 J hM, uq_hux_0_13 J hM, uq_hux_2_13 J hM, uq_hux_0_14 J hM, uq_hux_2_14 J hM, uq_hcInt_1_0 J hM, uq_hcInt_1_1 J hM, uq_hcInt_1_2 J hM, uq_hcInt_1_3 J hM, uq_hcInt_1_4 J hM, uq_hcInt_1_5 J hM, uq_hcInt_1_6 J hM, uq_hcInt_1_7 J hM, uq_hcInt_1_8 J hM, uq_hcInt_1_9 J hM, uq_hcInt_1_10 J hM, uq_hcInt_1_11 J hM, uq_hcInt_1_12 J hM, uq_hcInt_lin_1_13 J hM]; linear_combination (((25 : κ) * (21 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((127 : κ) * (49 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (21 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0) + (-(3 : κ)) * (J.ux 0 15) + (3 : κ) * (J.ux 2 15)) * J.hω

private lemma uq_hsInt_lin_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 13 = (-((5 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-(2 : κ)) * J.ω * (J.ux 1 15) + (2 : κ) * J.ω * (J.ux 2 15) + (-((5 : κ) * (21 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.sInt, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM, uq_huy_1_2 J hM, uq_huy_2_2 J hM, uq_huy_1_3 J hM, uq_huy_2_3 J hM, uq_huy_1_4 J hM, uq_huy_2_4 J hM, uq_huy_1_5 J hM, uq_huy_2_5 J hM, uq_huy_1_6 J hM, uq_huy_2_6 J hM, uq_huy_1_7 J hM, uq_huy_2_7 J hM, uq_huy_1_8 J hM, uq_huy_2_8 J hM, uq_huy_1_9 J hM, uq_huy_2_9 J hM, uq_huy_1_10 J hM, uq_huy_2_10 J hM, uq_huy_1_11 J hM, uq_huy_2_11 J hM, uq_huy_1_12 J hM, uq_huy_2_12 J hM, uq_huy_1_13 J hM, uq_huy_2_13 J hM, uq_huy_1_14 J hM, uq_huy_2_14 J hM, uq_huy_1_15 J hM, uq_huy_2_15 J hM]; linear_combination (((10 : κ) * (63 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (21 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hr2Int_open_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 13 = (-(2 : κ)) * J.ω * (J.rInt 2 13) + (-(2 : κ)) * (J.rInt 2 13) + ((5 : κ) * (21 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((40 : κ) * (49 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((21 : κ)⁻¹)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + ((40 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) :=
  by simp only [TrueTripleJetData.r2Int, cauchySeq, finSum, Nat.reduceSub, uq_hrInt_2_0 J hM, uq_hrInt_2_1 J hM, uq_hrInt_2_2 J hM, uq_hrInt_2_3 J hM, uq_hrInt_2_4 J hM, uq_hrInt_2_5 J hM, uq_hrInt_2_6 J hM, uq_hrInt_2_7 J hM, uq_hrInt_2_8 J hM, uq_hrInt_2_9 J hM, uq_hrInt_2_10 J hM, uq_hrInt_2_11 J hM, uq_hrInt_2_12 J hM]; linear_combination (((10 : κ) * (63 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((20 : κ) * (147 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0) + (2 : κ) * (J.rInt 2 13)) * J.hω

private lemma uq_hrInt_lin_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 13 = (-((5 : κ) * (21 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + J.ω * (J.ux 1 15) + -(J.ω * (J.ux 2 15)) + (-((5 : κ) * (21 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((19 : κ) * (49 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((21 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by have hrel := J.rInt_rel_eq 2 13 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hsInt_2_0 J hM, uq_hsInt_2_1 J hM, uq_hsInt_2_2 J hM, uq_hsInt_2_3 J hM, uq_hsInt_2_4 J hM, uq_hsInt_2_5 J hM, uq_hsInt_2_6 J hM, uq_hsInt_2_7 J hM, uq_hsInt_2_8 J hM, uq_hsInt_2_9 J hM, uq_hsInt_2_10 J hM, uq_hsInt_2_11 J hM, uq_hsInt_2_12 J hM, uq_hsInt_lin_2_13 J hM, uq_hr2Int_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hr2Int_2_7 J hM, uq_hr2Int_2_8 J hM, uq_hr2Int_2_9 J hM, uq_hr2Int_2_10 J hM, uq_hr2Int_2_11 J hM, uq_hr2Int_2_12 J hM, uq_hr2Int_open_2_13 J hM] at hrel; linear_combination ((-((2 : κ)⁻¹)) * J.ω + (-((2 : κ)⁻¹))) * hrel + (((5 : κ) * (42 : κ)⁻¹) * J.ω ^ 2 * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((20 : κ) * (49 : κ)⁻¹) * J.ω ^ 2 * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((42 : κ)⁻¹)) * J.ω ^ 2 * J.y * J.pMode * J.o * (J.ε 0) + -(J.ω ^ 2 * (J.rInt 2 13)) + ((5 : κ) * (18 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((55 : κ) * (49 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((18 : κ)⁻¹)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + -(J.ω * (J.ux 1 15)) + J.ω * (J.ux 2 15) + -(J.ω * (J.rInt 2 13)) + ((10 : κ) * (63 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((54 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((2 : κ) * (63 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0) + (J.rInt 2 13)) * J.hω

private lemma uq_hr2Int_lin_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 13 = ((5 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((78 : κ) * (49 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((7 : κ)⁻¹)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + ((78 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (2 : κ) * (J.ux 1 15) + (-(2 : κ)) * (J.ux 2 15) :=
  by simp only [uq_hr2Int_open_2_13 J hM, uq_hrInt_lin_2_13 J hM]; linear_combination (((10 : κ) * (21 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (21 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0) + (-(2 : κ)) * (J.ux 1 15) + (2 : κ) * (J.ux 2 15)) * J.hω

private lemma uq_hcInt_lin_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 13 = (-((198 : κ) * (49 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-(3 : κ)) * J.ω * (J.ux 1 15) + (3 : κ) * J.ω * (J.ux 2 15) + ((10 : κ) * (7 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (7 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0) + (-(3 : κ)) * (J.ux 1 15) + (3 : κ) * (J.ux 2 15) :=
  by simp only [TrueTripleJetData.cInt, cauchySeq, finSum, Nat.reduceSub, uq_hr2Int_2_0 J hM, uq_hrInt_2_0 J hM, uq_hr2Int_2_1 J hM, uq_hrInt_2_1 J hM, uq_hr2Int_2_2 J hM, uq_hrInt_2_2 J hM, uq_hr2Int_2_3 J hM, uq_hrInt_2_3 J hM, uq_hr2Int_2_4 J hM, uq_hrInt_2_4 J hM, uq_hr2Int_2_5 J hM, uq_hrInt_2_5 J hM, uq_hr2Int_2_6 J hM, uq_hrInt_2_6 J hM, uq_hr2Int_2_7 J hM, uq_hrInt_2_7 J hM, uq_hr2Int_2_8 J hM, uq_hrInt_2_8 J hM, uq_hr2Int_2_9 J hM, uq_hrInt_2_9 J hM, uq_hr2Int_2_10 J hM, uq_hrInt_2_10 J hM, uq_hr2Int_2_11 J hM, uq_hrInt_2_11 J hM, uq_hr2Int_2_12 J hM, uq_hrInt_2_12 J hM, uq_hr2Int_lin_2_13 J hM, uq_hrInt_lin_2_13 J hM]; linear_combination (((5 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((78 : κ) * (49 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((7 : κ)⁻¹)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((85 : κ) * (63 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((9 : κ) * (7 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((17 : κ) * (63 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) + (3 : κ) * (J.ux 1 15) + (-(3 : κ)) * (J.ux 2 15)) * J.hω

private lemma uq_hfIntX_lin_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.fIntX 2 13 = ((5 : κ) * (7 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((78 : κ) * (49 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((7 : κ)⁻¹)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + ((78 : κ) * (49 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (2 : κ) * (J.ux 1 15) + (-(2 : κ)) * (J.ux 2 15) :=
  by simp only [TrueTripleJetData.fIntX, TrueTripleJetData.iEdge, TrueTripleJetData.jEdge, cauchySeq, finSum, Nat.reduceAdd, Nat.reduceSub, uq_hux_1_2 J hM, uq_hux_2_2 J hM, uq_hux_1_3 J hM, uq_hux_2_3 J hM, uq_hux_1_4 J hM, uq_hux_2_4 J hM, uq_hux_1_5 J hM, uq_hux_2_5 J hM, uq_hux_1_6 J hM, uq_hux_2_6 J hM, uq_hux_1_7 J hM, uq_hux_2_7 J hM, uq_hux_1_8 J hM, uq_hux_2_8 J hM, uq_hux_1_9 J hM, uq_hux_2_9 J hM, uq_hux_1_10 J hM, uq_hux_2_10 J hM, uq_hux_1_11 J hM, uq_hux_2_11 J hM, uq_hux_1_12 J hM, uq_hux_2_12 J hM, uq_hux_1_13 J hM, uq_hux_2_13 J hM, uq_hux_1_14 J hM, uq_hux_2_14 J hM, uq_hcInt_2_0 J hM, uq_hcInt_2_1 J hM, uq_hcInt_2_2 J hM, uq_hcInt_2_3 J hM, uq_hcInt_2_4 J hM, uq_hcInt_2_5 J hM, uq_hcInt_2_6 J hM, uq_hcInt_2_7 J hM, uq_hcInt_2_8 J hM, uq_hcInt_2_9 J hM, uq_hcInt_2_10 J hM, uq_hcInt_2_11 J hM, uq_hcInt_2_12 J hM, uq_hcInt_lin_2_13 J hM]; linear_combination ((-((5 : κ) * (42 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((107 : κ) * (49 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((42 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) + (-(3 : κ)) * (J.ux 1 15) + (3 : κ) * (J.ux 2 15)) * J.hω

private lemma uq_hux_0_15 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 0 15 = ((25 : κ) * (462 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (539 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (462 : κ)⁻¹)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + ((25 : κ) * (231 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (539 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (231 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0) :=
  by have hN := J.newton_ux_0 15 (by omega); have hS := J.hsum_ux 15; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_13 J hM, uq_hfIntX_lin_1_13 J hM, uq_hfIntX_lin_2_13 J hM, uq_hfExtX_0_9 J hM, uq_hfExtX_1_9 J hM, uq_hfExtX_2_9 J hM] at hN; linear_combination (((9 : κ) * (176 : κ)⁻¹)) * hN + ((-((132 : κ)⁻¹))) * hS

private lemma uq_hux_1_15 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 1 15 = (-((25 : κ) * (231 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((4 : κ) * (539 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((5 : κ) * (231 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((25 : κ) * (462 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((2 : κ) * (539 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((5 : κ) * (462 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by have hN := J.newton_ux_1 15 (by omega); have hS := J.hsum_ux 15; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_13 J hM, uq_hfIntX_lin_1_13 J hM, uq_hfIntX_lin_2_13 J hM, uq_hfExtX_0_9 J hM, uq_hfExtX_1_9 J hM, uq_hfExtX_2_9 J hM] at hN; linear_combination (((9 : κ) * (176 : κ)⁻¹)) * hN + ((-((132 : κ)⁻¹))) * hS

private lemma uq_hux_2_15 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.ux 2 15 = ((25 : κ) * (462 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((2 : κ) * (539 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (462 : κ)⁻¹)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((25 : κ) * (462 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((4 : κ) * (539 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((5 : κ) * (462 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by have hN := J.newton_ux_2 15 (by omega); have hS := J.hsum_ux 15; simp only [TrueTripleJetData.avgExtX, TrueTripleJetData.extTermX, Nat.reduceSub, Nat.cast_ofNat, uq_hfIntX_lin_0_13 J hM, uq_hfIntX_lin_1_13 J hM, uq_hfIntX_lin_2_13 J hM, uq_hfExtX_0_9 J hM, uq_hfExtX_1_9 J hM, uq_hfExtX_2_9 J hM] at hN; linear_combination (((9 : κ) * (176 : κ)⁻¹)) * hN + ((-((132 : κ)⁻¹))) * hS

private lemma uq_hsInt_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 0 13 = (-((130 : κ) * (231 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((10 : κ) * (539 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((26 : κ) * (231 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((130 : κ) * (231 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((26 : κ) * (231 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [uq_hsInt_lin_0_13 J hM, uq_hux_0_15 J hM, uq_hux_1_15 J hM, uq_hux_2_15 J hM]; ring

private lemma uq_hrInt_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 0 13 = (-((5 : κ) * (66 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((29 : κ) * (77 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((66 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((5 : κ) * (66 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((66 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [uq_hrInt_lin_0_13 J hM, uq_hux_0_15 J hM, uq_hux_1_15 J hM, uq_hux_2_15 J hM]; ring

private lemma uq_hr2Int_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 0 13 = (-((30 : κ) * (77 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((846 : κ) * (539 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((6 : κ) * (77 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((30 : κ) * (77 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((6 : κ) * (77 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_0_13 J hM, uq_hux_0_15 J hM, uq_hux_1_15 J hM, uq_hux_2_15 J hM]; ring

private lemma uq_hcInt_0_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 0 13 = (-((145 : κ) * (154 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((2160 : κ) * (539 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((29 : κ) * (154 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((145 : κ) * (154 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((29 : κ) * (154 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [uq_hcInt_lin_0_13 J hM, uq_hux_0_15 J hM, uq_hux_1_15 J hM, uq_hux_2_15 J hM]; ring

private lemma uq_hsInt_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 1 13 = (-((130 : κ) * (231 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((10 : κ) * (539 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((26 : κ) * (231 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((130 : κ) * (231 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((10 : κ) * (539 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((26 : κ) * (231 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [uq_hsInt_lin_1_13 J hM, uq_hux_0_15 J hM, uq_hux_1_15 J hM, uq_hux_2_15 J hM]; ring

private lemma uq_hrInt_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 1 13 = (-((5 : κ) * (66 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((29 : κ) * (77 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((66 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((5 : κ) * (66 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((29 : κ) * (77 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((66 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [uq_hrInt_lin_1_13 J hM, uq_hux_0_15 J hM, uq_hux_1_15 J hM, uq_hux_2_15 J hM]; ring

private lemma uq_hr2Int_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 1 13 = ((30 : κ) * (77 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((846 : κ) * (539 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((6 : κ) * (77 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_1_13 J hM, uq_hux_0_15 J hM, uq_hux_1_15 J hM, uq_hux_2_15 J hM]; ring

private lemma uq_hcInt_1_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 1 13 = ((145 : κ) * (154 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((2160 : κ) * (539 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((29 : κ) * (154 : κ)⁻¹)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [uq_hcInt_lin_1_13 J hM, uq_hux_0_15 J hM, uq_hux_1_15 J hM, uq_hux_2_15 J hM]; ring

private lemma uq_hsInt_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.sInt 2 13 = (-((130 : κ) * (231 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((26 : κ) * (231 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((130 : κ) * (231 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((10 : κ) * (539 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((26 : κ) * (231 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [uq_hsInt_lin_2_13 J hM, uq_hux_0_15 J hM, uq_hux_1_15 J hM, uq_hux_2_15 J hM]; linear_combination (((25 : κ) * (77 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((12 : κ) * (539 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((5 : κ) * (77 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hrInt_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.rInt 2 13 = (-((5 : κ) * (66 : κ)⁻¹)) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((66 : κ)⁻¹) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + (-((5 : κ) * (66 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((29 : κ) * (77 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((66 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [uq_hrInt_lin_2_13 J hM, uq_hux_0_15 J hM, uq_hux_1_15 J hM, uq_hux_2_15 J hM]; linear_combination ((-((25 : κ) * (154 : κ)⁻¹)) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((6 : κ) * (539 : κ)⁻¹)) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((5 : κ) * (154 : κ)⁻¹) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hr2Int_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.r2Int 2 13 = ((30 : κ) * (77 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((846 : κ) * (539 : κ)⁻¹) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((6 : κ) * (77 : κ)⁻¹)) * J.ω * J.y * J.pMode * J.o * (J.ε 0) + ((846 : κ) * (539 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) :=
  by simp only [uq_hr2Int_lin_2_13 J hM, uq_hux_0_15 J hM, uq_hux_1_15 J hM, uq_hux_2_15 J hM]; ring

private lemma uq_hcInt_2_13 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    J.cInt 2 13 = (-((2160 : κ) * (539 : κ)⁻¹)) * J.ω * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + ((145 : κ) * (154 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + (-((29 : κ) * (154 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0) :=
  by simp only [uq_hcInt_lin_2_13 J hM, uq_hux_0_15 J hM, uq_hux_1_15 J hM, uq_hux_2_15 J hM]; linear_combination (((75 : κ) * (154 : κ)⁻¹) * J.y * J.x ^ 2 * J.pMode * J.o * (J.ε 0) + ((18 : κ) * (539 : κ)⁻¹) * J.y * J.x * J.pMode ^ 2 * J.o * (J.ε 0) + (-((15 : κ) * (154 : κ)⁻¹)) * J.y * J.pMode * J.o * (J.ε 0)) * J.hω

private lemma uq_hI_15 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (hM : J.IsUnifQ0) :
    ((20 : κ) * (567 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((4 : κ) * (567 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((10 : κ) * (567 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((2 : κ) * (567 : κ)⁻¹)) * J.y * J.o * (J.ε 0) = 0 :=
  by have h := J.hinertia 15 (by omega); simp only [cauchySeq, finSum, Nat.reduceSub, uq_hux_0_0 J hM, uq_huy_0_0 J hM, uq_hux_1_0 J hM, uq_huy_1_0 J hM, uq_hux_2_0 J hM, uq_huy_2_0 J hM, uq_hwx_0 J hM, uq_hwy_0 J hM, uq_hux_0_1 J hM, uq_huy_0_1 J hM, uq_hux_1_1 J hM, uq_huy_1_1 J hM, uq_hux_2_1 J hM, uq_huy_2_1 J hM, uq_hwx_1 J hM, uq_hwy_1 J hM, uq_hux_0_2 J hM, uq_huy_0_2 J hM, uq_hux_1_2 J hM, uq_huy_1_2 J hM, uq_hux_2_2 J hM, uq_huy_2_2 J hM, uq_hwx_2 J hM, uq_hwy_2 J hM, uq_hux_0_3 J hM, uq_huy_0_3 J hM, uq_hux_1_3 J hM, uq_huy_1_3 J hM, uq_hux_2_3 J hM, uq_huy_2_3 J hM, uq_hwx_3 J hM, uq_hwy_3 J hM, uq_hux_0_4 J hM, uq_huy_0_4 J hM, uq_hux_1_4 J hM, uq_huy_1_4 J hM, uq_hux_2_4 J hM, uq_huy_2_4 J hM, uq_hwx_4 J hM, uq_hwy_4 J hM, uq_hux_0_5 J hM, uq_huy_0_5 J hM, uq_hux_1_5 J hM, uq_huy_1_5 J hM, uq_hux_2_5 J hM, uq_huy_2_5 J hM, uq_hwx_5 J hM, uq_hwy_5 J hM, uq_hux_0_6 J hM, uq_huy_0_6 J hM, uq_hux_1_6 J hM, uq_huy_1_6 J hM, uq_hux_2_6 J hM, uq_huy_2_6 J hM, uq_hwx_6 J hM, uq_hwy_6 J hM, uq_hux_0_7 J hM, uq_huy_0_7 J hM, uq_hux_1_7 J hM, uq_huy_1_7 J hM, uq_hux_2_7 J hM, uq_huy_2_7 J hM, uq_hwx_7 J hM, uq_hwy_7 J hM, uq_hux_0_8 J hM, uq_huy_0_8 J hM, uq_hux_1_8 J hM, uq_huy_1_8 J hM, uq_hux_2_8 J hM, uq_huy_2_8 J hM, uq_hwx_8 J hM, uq_hwy_8 J hM, uq_hux_0_9 J hM, uq_huy_0_9 J hM, uq_hux_1_9 J hM, uq_huy_1_9 J hM, uq_hux_2_9 J hM, uq_huy_2_9 J hM, uq_hwx_9 J hM, uq_hwy_9 J hM, uq_hux_0_10 J hM, uq_huy_0_10 J hM, uq_hux_1_10 J hM, uq_huy_1_10 J hM, uq_hux_2_10 J hM, uq_huy_2_10 J hM, uq_hwx_10 J hM, uq_hwy_10 J hM, uq_hux_0_11 J hM, uq_huy_0_11 J hM, uq_hux_1_11 J hM, uq_huy_1_11 J hM, uq_hux_2_11 J hM, uq_huy_2_11 J hM, uq_hwx_11 J hM, uq_hwy_11 J hM, uq_hux_0_12 J hM, uq_huy_0_12 J hM, uq_hux_1_12 J hM, uq_huy_1_12 J hM, uq_hux_2_12 J hM, uq_huy_2_12 J hM, uq_hwx_12 J hM, uq_hwy_12 J hM, uq_hux_0_13 J hM, uq_huy_0_13 J hM, uq_hux_1_13 J hM, uq_huy_1_13 J hM, uq_hux_2_13 J hM, uq_huy_2_13 J hM, uq_hwx_13 J hM, uq_hwy_13 J hM, uq_hux_0_14 J hM, uq_huy_0_14 J hM, uq_hux_1_14 J hM, uq_huy_1_14 J hM, uq_hux_2_14 J hM, uq_huy_2_14 J hM, uq_hwx_14 J hM, uq_hwy_14 J hM, uq_hux_0_15 J hM, uq_huy_0_15 J hM, uq_hux_1_15 J hM, uq_huy_1_15 J hM, uq_hux_2_15 J hM, uq_huy_2_15 J hM, uq_hwx_15 J hM, uq_hwy_15 J hM] at h; linear_combination ((1 : κ)) * h + ((-((22 : κ) * (147 : κ)⁻¹)) * J.y * J.x * J.pMode * J.o * (J.ε 0)) * J.hω

end

lemma march_uniform_q0_15 {κ : Type*} [Field κ] [CharZero κ] (J : TrueTripleJetData κ) (he10 : J.ε 1 = J.ε 0) (he20 : J.ε 2 = J.ε 0) (hq0 : J.qMode = 0) :
    ((-((50 : κ) * (2673 : κ)⁻¹)) * J.ω * J.x ^ 3 * (J.ε 0) + ((10 : κ) * (891 : κ)⁻¹) * J.ω * J.x * (J.ε 0) + (-((25 : κ) * (2673 : κ)⁻¹)) * J.x ^ 3 * (J.ε 0) + ((5 : κ) * (891 : κ)⁻¹) * J.x * (J.ε 0) + (-((54 : κ)⁻¹)) * J.o ^ 2 * (J.ε 0) + ((4 : κ) * (729 : κ)⁻¹) = 0) ∧
    (((20 : κ) * (567 : κ)⁻¹) * J.ω * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((4 : κ) * (567 : κ)⁻¹)) * J.ω * J.y * J.o * (J.ε 0) + ((10 : κ) * (567 : κ)⁻¹) * J.y * J.x ^ 2 * J.o * (J.ε 0) + (-((2 : κ) * (567 : κ)⁻¹)) * J.y * J.o * (J.ε 0) = 0) := by
  have hM : J.IsUnifQ0 := ⟨he10, he20, hq0⟩
  exact ⟨uq_hI_12 J hM, uq_hI_15 J hM⟩

end TrueTripleJetData
end Saari.EqualMass
