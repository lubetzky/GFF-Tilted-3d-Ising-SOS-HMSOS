-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledEvaluation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic

/-! # Normalization cancels the scalar factor in the labelled source algebra -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

/-- A neighbourhood equality preserves all four labelled coefficients. -/
theorem vacuumPlanarSpatial_labelledJet_congr
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {f g : A → B} {x : A} (u v : A) (h : f =ᶠ[𝓝 x] g) :
    vacuumPlanarSpatial_labelledJet f x u v = vacuumPlanarSpatial_labelledJet g x u v := by
  have hV : (fun t => fderiv ℂ f t v) =ᶠ[𝓝 x] fun t => fderiv ℂ g t v :=
    h.fderiv.mono (fun _ ht => DFunLike.congr_fun ht v)
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · exact h.eq_of_nhds
  · exact DFunLike.congr_fun h.fderiv_eq v
  · exact DFunLike.congr_fun h.fderiv_eq u
  · exact DFunLike.congr_fun hV.fderiv_eq u

/-- At activity one, a centred exterior moment has the exponential of
its summed positive activity series as its normalized labelled two-jet.
The scalar moment is cancelled using its nonzero constant term. -/
theorem vacuumPlanarSpatial_labelledJet_normalizedMoment_of_summable
    {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormedRing D] [NormOneClass D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (F : VacuumPlanarSpatialLabelledJet B →L[ℂ] VacuumPlanarSpatialLabelledJet D)
    (hF : F 1 = 1) (X : VacuumPlanarSpatialLabelledJet B)
    (ε : D →ₐ[ℂ] ℂ) (hε : Continuous ε)
    (Y : A → D) (x u v : A) (hY : AnalyticAt ℂ Y x) (h₀ : ε (Y x) ≠ 0)
    (hJ : vacuumPlanarSpatial_labelledJet Y x u v = F (NormedSpace.exp X)) :
    let π := (Algebra.ofId ℂ D).comp ε
    let projJet := vacuumPlanarSpatial_labelledAlgMap π
    let L := firstSourceOrdinaryLogSeries (firstSourceExternalMomentSeries F.toLinearMap X)
    let P := L - PowerSeries.map projJet.toRingHom L
    Summable (fun n => ‖PowerSeries.coeff n P‖) →
    vacuumPlanarSpatial_labelledJet (fun t => (ε (Y t))⁻¹ • Y t) x u v =
      NormedSpace.exp (∑' n, PowerSeries.coeff n P) := by
  intro π projJet L P hAbs
  let ι := Algebra.ofId ℂ D
  let α := vacuumPlanarSpatial_labelledAlgMap ε
  let I := vacuumPlanarSpatial_labelledAlgMap ι
  let T := vacuumPlanarSpatial_labelledJet Y x u v
  have hProjJet (a : VacuumPlanarSpatialLabelledJet D) : projJet a = I (α a) := rfl
  have hπ (a b : D) : Commute (π a) b := Algebra.commutes _ _
  let εL : D →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
  let ιL : ℂ →L[ℂ] D := Algebra.linearMap ℂ D |>.mkContinuous ‖(1 : D)‖ (fun s => by
    rw [Algebra.coe_linearMap, Algebra.algebraMap_eq_smul_one, norm_smul, mul_comm])
  have hCont : Continuous projJet :=
    ((vacuumPlanarSpatial_labelledContinuousMap ιL).continuous.comp
      (vacuumPlanarSpatial_labelledContinuousMap εL).continuous)
  have hExp := vacuumPlanarSpatial_functional_centered_eval_of_summable F hF X projJet
    (vacuumPlanarSpatial_labelledAlgMap_central π hπ) hCont hAbs
  rw [← hJ] at hExp
  let y (t : A) := ε (Y t)
  let Q (t : A) := (y t)⁻¹ • Y t
  have hy : AnalyticAt ℂ y x := (εL.analyticAt _).comp hY
  have hQ : AnalyticAt ℂ Q x := (hy.inv h₀).smul hY
  have hy' : AnalyticAt ℂ (ιL ∘ y) x := (ιL.analyticAt _).comp hy
  have hIdentity : (fun t => (ιL ∘ y) t * Q t) =ᶠ[𝓝 x] Y := by
    filter_upwards [hy.continuousAt.eventually_ne h₀] with t ht
    change algebraMap ℂ D (y t) * ((y t)⁻¹ • Y t) = Y t
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
  have hScalar : vacuumPlanarSpatial_labelledJet (ιL ∘ y) x u v = projJet T :=
    (vacuumPlanarSpatial_labelledJet_map ιL y x u v hy).trans
      (congrArg (vacuumPlanarSpatial_labelledMap ιL.toLinearMap)
        (vacuumPlanarSpatial_labelledJet_map εL Y x u v hY))
  have hProduct : projJet T * vacuumPlanarSpatial_labelledJet Q x u v = T := by
    rw [← hScalar, ← vacuumPlanarSpatial_labelledJet_mul _ _ _ _ _ hy' hQ]
    exact vacuumPlanarSpatial_labelledJet_congr u v hIdentity
  have hUnit : IsUnit (projJet T) := by
    rw [hProjJet, TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
    change IsUnit (algebraMap ℂ D (ε (Y x)))
    exact (isUnit_iff_ne_zero.mpr h₀).map (algebraMap ℂ D)
  exact hUnit.mul_right_inj.mp (hProduct.trans hExp.symm)

end TiltedIsing.Impl.RG.Packet3

