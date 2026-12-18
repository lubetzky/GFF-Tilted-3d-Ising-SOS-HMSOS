-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameLimit
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Setwise passage through the adapted endpoint series

The passage is valid on every measurable set, including collision diagonals.
The domination is uniform in the cutoff and summable over coupling orders.
-/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Dominated convergence commutes with the vector-measure coefficient sum.
The setwise hypotheses can be obtained from the weighted-variation estimates. -/
theorem referencePlanar_sumCoefficients_tendsto_of_dominated
    {X : Type*} [MeasurableSpace X]
    (μ : ℕ → ℕ → VectorMeasure X ℂ) (ν : ℕ → VectorMeasure X ℂ)
    (hμ : ∀ N, (∑' n, (μ N n).variation univ) ≠ ⊤)
    (hν : (∑' n, (ν n).variation univ) ≠ ⊤)
    (b : ℕ → ℝ) (hb : Summable b)
    (hbound : ∀ N n S, ‖μ N n S‖ ≤ b n)
    (hlim : ∀ n S, MeasurableSet S → Tendsto (fun N => μ N n S) atTop (nhds (ν n S))) :
    ∀ S, MeasurableSet S → Tendsto
      (fun N => referenceUV_sumCoefficients (μ N) (hμ N) S) atTop
      (nhds (referenceUV_sumCoefficients ν hν S)) := by
  intro S hS
  change Tendsto (fun N => ∑' n, μ N n S) atTop (nhds (∑' n, ν n S))
  apply tendsto_tsum_of_dominated_convergence hb (fun n => hlim n S hS)
  exact Filter.Eventually.of_forall (fun N n => hbound N n S)

/-- At nonzero coupling, orderwise convergence and a summable uniform
majorant give the unshifted frame limit through the shifted series. -/
theorem referencePlanar_frameLimit_of_orderwise_dominated
    {X : Type*} [MeasurableSpace X]
    (μ : ℕ → ℕ → VectorMeasure X ℂ) (ν : ℕ → VectorMeasure X ℂ)
    (g : ℂ) (hg : g ≠ 0)
    (hu : ∀ N, (∑' n, (g^n • μ N n).variation univ) ≠ ⊤)
    (hs : ∀ N, (∑' n, (g^(n+1) • μ N n).variation univ) ≠ ⊤)
    (he : (∑' n, (g^(n+1) • ν n).variation univ) ≠ ⊤)
    (b : ℕ → ℝ) (hb : Summable b)
    (hbound : ∀ N n S, ‖(g^(n+1) • μ N n) S‖ ≤ b n)
    (hlim : ∀ n S, MeasurableSet S → Tendsto
      (fun N => (g^(n+1) • μ N n) S) atTop (nhds ((g^(n+1) • ν n) S))) :
    ∀ S, MeasurableSet S → Tendsto
      (fun N => referenceUV_sumCoefficients (fun n => g^n • μ N n) (hu N) S) atTop
      (nhds ((g⁻¹ • referenceUV_sumCoefficients (fun n => g^(n+1) • ν n) he) S)) := by
  apply referencePlanar_frameLimit_of_shifted μ g hg hu hs
  exact referencePlanar_sumCoefficients_tendsto_of_dominated
    (fun N n => g^(n+1) • μ N n) (fun n => g^(n+1) • ν n) hs he b hb hbound hlim

end TiltedIsing.Impl.RG
