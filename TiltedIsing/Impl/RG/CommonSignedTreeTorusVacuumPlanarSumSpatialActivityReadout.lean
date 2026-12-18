-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledEvaluation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledReadout
import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! # Evaluate a scalar connected activity and read its labelled logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Absolute convergence in the four labelled coordinates evaluates the
ordinary scalar activity at one. The mixed coefficient is the mixed
readout of the logarithm based at the same finite moment. -/
theorem vacuumPlanarSpatial_scalarActivity_basedLog_of_summable
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (F : B →L[ℂ] ℂ) (hF : F 1 = 1) (X : A → B) (x u v : A)
    (hX : AnalyticAt ℂ X x) (N : ℕ) (hN : ∀ t, X t ^ N = 0) :
    let c (n : ℕ) (t : A) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F.toLinearMap (X t)) n
    let J (n : ℕ) := vacuumPlanarSpatial_labelledJet (c n) x u v
    let Z (t : A) := F (NormedSpace.exp (X t))
    Summable (fun n : ℕ => ‖J (n+1)‖) →
    Z x ≠ 0 ∧ HasSum (fun n : ℕ => (2 : ℂ)⁻¹ * (J (n+1)).snd.snd)
      ((2 : ℂ)⁻¹ * sourceDirectionalDerivative [u,v] (fun t => Complex.log (Z t / Z x)) x) := by
  intro c J Z hsucc
  let G := vacuumPlanarSpatial_labelledContinuousMap F
  let Y := vacuumPlanarSpatial_labelledJet X x u v
  let C := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries G.toLinearMap Y)
  have hMap (n) : J n = C n := vacuumPlanarSpatial_labelledJet_momentLogCoeff F X x u v hX n
  have hG : G 1 = 1 := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
    · exact hF
    all_goals exact map_zero F
  have hJ : Summable (fun n => ‖J n‖) := (summable_nat_add_iff 1).mp hsucc
  have hC : Summable (fun n => ‖C n‖) := hJ.congr (fun n => congrArg norm (hMap n))
  have hExp : NormedSpace.exp (∑' n, C n) = G (NormedSpace.exp Y) :=
    firstSourceFunctional_exp_log_of_summable G hG Y hC
  have hZexp : vacuumPlanarSpatial_labelledJet Z x u v = NormedSpace.exp (∑' n, J n) :=
    (vacuumPlanarSpatial_labelledJet_evaluatedMoment F X x u v hX N hN).trans
      (hExp.symm.trans (congrArg NormedSpace.exp (tsum_congr fun n => (hMap n).symm)))
  have hZ : AnalyticAt ℂ Z x := (F.analyticAt _).comp ((NormedSpace.exp_analytic (𝕂 := ℂ) (X x)).comp hX)
  have hr := vacuumPlanarSpatial_labelledJet_basedLog_of_exp Z x u v hZ (∑' n, J n) hZexp
  have hzero : J 0 = 0 := by
    have h : c 0 = fun _ => 0 := by funext t; simp [c, firstSourceOrdinaryLogCoefficient]
    exact (congrArg (fun f => vacuumPlanarSpatial_labelledJet f x u v) h).trans
      (vacuumPlanarSpatial_labelledJet_const 0 x u v)
  have hs := hJ.of_norm.hasSum
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.range_one, Finset.sum_singleton, hzero, sub_zero] at hs
  let P : VacuumPlanarSpatialLabelledJet ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (TrivSqZeroExt ℂ ℂ) (TrivSqZeroExt ℂ ℂ))
  let Q := (2 : ℂ)⁻¹ • P
  have hz : Z x ≠ 0 := by
    have hh := congrArg (fun a : VacuumPlanarSpatialLabelledJet ℂ => a.fst.fst) hZexp
    change Z x = _ at hh
    rw [TrivSqZeroExt.fst_exp, TrivSqZeroExt.fst_exp, ← Complex.exp_eq_exp_ℂ] at hh
    exact hh.trans_ne (Complex.exp_ne_zero _)
  refine ⟨hz,?_⟩
  change HasSum (fun n : ℕ => Q (J (n+1))) _
  rw [hr]
  exact hs.map Q Q.continuous

end TiltedIsing.Impl.RG.Packet3

