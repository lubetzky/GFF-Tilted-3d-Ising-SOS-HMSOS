-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusComparison
public import TiltedIsing.Impl.RG.ReferencePlanarWidthMajorant
import Mathlib.Tactic

/-! # Fixed-width selected densities on growing tori

The central-cell lift uses the full Gaussian potential at fixed width. These
local results are ingredients for the fixed-width selection-tail transfer. -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The selected torus density lifted to the pinned central configuration cell. -/
@[expose] noncomputable def referencePlanar_widthLiftedDensity {r q f : ℕ}
    (w L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    ReferenceUVBarePositions r q → ℂ :=
  (referencePlanar_centralConfigs L (referenceUV_bareOutputSite s j)).indicator fun x =>
    referencePlanar_barePotential (referencePlanar_widthPeriodicLift w L) x *
      (referencePlanar_bareSelection χ s j).bandLogDensity (referenceUV_spatialBand L hL M h n) x

/-- The lifted density is measurable when the side is at least the width. -/
theorem referencePlanar_widthLiftedDensity_measurable {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w L : ℝ) (hw : 0 < w) (hL : 0 < L) (hwL : w ≤ L)
    (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Measurable (referencePlanar_widthLiftedDensity w L hL M h n χ s j) := by
  unfold referencePlanar_widthLiftedDensity
  refine Measurable.indicator ?_ ?_
  · have hp : Continuous (referencePlanar_barePotential (r := r) (q := q)
        (referencePlanar_widthPeriodicLift w L)) := by
      unfold referencePlanar_barePotential
      apply continuous_finsetProd
      intro i _
      exact (referencePlanar_widthPotentialLine_continuous w L hw hwL).comp
        ((continuous_apply _).sub (continuous_apply _))
    exact (hp.mul (referencePlanar_torusBandLog_continuous L hL M h n χ s j)).measurable
  · unfold referencePlanar_centralConfigs
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet

/-- The fixed-width lifted selected densities converge pointwise to the planar
selected density as the side tends to infinity. -/
theorem referencePlanar_widthLiftedDensity_tendsto {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    Tendsto (fun k => referencePlanar_widthLiftedDensity w (referencePlanar_side k)
      (referencePlanar_side_pos k) M h n χ s j x) atTop
      (𝓝 (referencePlanar_widthSelectedDensity w χ s j h n x)) := by
  have hin : ∀ᶠ k in atTop,
      x ∈ referencePlanar_centralConfigs (referencePlanar_side k)
        (referenceUV_bareOutputSite s j) := by
    have hfin : ∀ i, ∀ᶠ k in atTop, ‖x i‖ ≤ referencePlanar_side k / 2 := fun i =>
      (referencePlanar_side_tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop _
    filter_upwards [eventually_all.mpr hfin] with k hk
    intro i _
    dsimp only
    split_ifs
    · exact Set.mem_univ _
    · exact mem_closedBall_zero_iff.mpr (hk i)
  refine (referencePlanar_widthSelectedDensity_tendsto w hw M h n hM χ s j x).congr' ?_
  filter_upwards [hin] with k hk
  unfold referencePlanar_widthLiftedDensity
  rw [Set.indicator_of_mem hk]

end TiltedIsing.Impl.RG
