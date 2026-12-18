-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthSelectionTails
import Mathlib.Tactic

/-! # Integrability of fixed-width torus selected densities -/
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The fixed-width lifted density is integrable on its pinned cell. -/
theorem referencePlanar_widthLiftedDensity_integrable {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w L : ℝ) (hw : 0 < w) (hL : 0 < L) (hwL : w ≤ L)
    (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Integrable (referencePlanar_widthLiftedDensity w L hL M h n χ s j)
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)) := by
  have hQ : MeasurableSet (referencePlanar_centralConfigs (r := r) (q := q) L
      (referenceUV_bareOutputSite s j)) := by
    unfold referencePlanar_centralConfigs
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet
  have hp : Continuous (referencePlanar_barePotential (r := r) (q := q)
      (referencePlanar_widthPeriodicLift w L)) := by
    unfold referencePlanar_barePotential
    apply continuous_finsetProd
    intro i _
    exact (referencePlanar_widthPotentialLine_continuous w L hw hwL).comp
      ((continuous_apply _).sub (continuous_apply _))
  unfold referencePlanar_widthLiftedDensity
  refine (integrable_indicator_iff hQ).mpr ?_
  change Integrable _ ((referencePlanar_barePinnedMeasure _).restrict _)
  rw [← referencePlanar_torusPinned_eq_restrict]
  exact referencePlanar_torusPinned_integrable L _ _
    (hp.mul (referencePlanar_torusBandLog_continuous L hL M h n χ s j))

end TiltedIsing.Impl.RG
