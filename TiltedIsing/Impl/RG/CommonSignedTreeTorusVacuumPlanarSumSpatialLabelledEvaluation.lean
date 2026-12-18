-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledExponential
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! # The actual and formal activity moments at a labelled two-jet -/

public section

namespace TiltedIsing.Impl.RG.Packet3

variable {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]

/-- Each actual connected coefficient restricts to the two-source jet
of its formal activity. The activity is still a formal variable here. -/
theorem vacuumPlanarSpatial_labelledJet_momentLogCoeff
    (E : B →L[ℂ] D) (f : A → B) (x u v : A) (hf : AnalyticAt ℂ f x) (n : ℕ) :
    let log (t : A) := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E.toLinearMap (f t))
    let F := vacuumPlanarSpatial_labelledContinuousMap E
    let X := vacuumPlanarSpatial_labelledJet f x u v
    vacuumPlanarSpatial_labelledJet (fun t => log t n) x u v =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap X) n := by
  intro log F X
  let m (t : A) := firstSourceExternalMomentSeries E.toLinearMap (f t)
  have hm (k : ℕ) : AnalyticAt ℂ (fun t => PowerSeries.coeff k (m t)) x := by
    have ha : AnalyticAt ℂ (fun t => f t^k) x := hf.pow k
    unfold m firstSourceExternalMomentSeries
    simp only [PowerSeries.coeff_mk, ContinuousLinearMap.coe_coe]
    exact ((E.analyticAt _).comp ha).const_smul (c := (k.factorial : ℂ)⁻¹)
  let M := PowerSeries.mk (fun k => vacuumPlanarSpatial_labelledJet (fun t => PowerSeries.coeff k (m t)) x u v)
  have hM : M = firstSourceExternalMomentSeries F.toLinearMap X := by
    apply PowerSeries.ext
    intro k
    rw [show M = _ from rfl, PowerSeries.coeff_mk]
    exact vacuumPlanarSpatial_labelledJet_momentCoeff E f x u v hf k
  exact (vacuumPlanarSpatial_labelledJet_connectedCoeff m x u v hm n).trans
    (congrArg (fun M => firstSourceOrdinaryLogCoefficient M n) hM)

/-- The actual finite Gaussian polynomial at activity one lifts to the
evaluated functional on the two labelled source variables. -/
theorem vacuumPlanarSpatial_labelledJet_evaluatedMoment
    (E : B →L[ℂ] D) (f : A → B) (x u v : A) (hf : AnalyticAt ℂ f x)
    (N : ℕ) (hN : ∀ t, f t ^ N = 0) :
    vacuumPlanarSpatial_labelledJet (fun t => E (NormedSpace.exp (f t))) x u v =
      vacuumPlanarSpatial_labelledContinuousMap E
        (NormedSpace.exp (vacuumPlanarSpatial_labelledJet f x u v)) := by
  have he : AnalyticAt ℂ (fun t => NormedSpace.exp (f t)) x :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (f x)).comp hf
  refine (vacuumPlanarSpatial_labelledJet_map E (fun t => NormedSpace.exp (f t)) x u v he).trans ?_
  exact congrArg (vacuumPlanarSpatial_labelledMap E.toLinearMap)
    (vacuumPlanarSpatial_labelledJet_exp_of_pow_eq_zero f x u v hf N hN)

end TiltedIsing.Impl.RG.Packet3

