-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
import all TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

/-! # Normal convergence of the signed, all-degree coefficient series -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

private theorem o4SumCoefficients_etvDist_le
    {X : Type*} [MeasurableSpace X]
    (F G : ℕ → VectorMeasure X ℂ)
    (hF : (∑' k, (F k).variation Set.univ) ≠ ⊤)
    (hG : (∑' k, (G k).variation Set.univ) ≠ ⊤) :
    (referenceUV_sumCoefficients F hF).etvDist (referenceUV_sumCoefficients G hG) ≤
      ∑' k, (F k).etvDist (G k) := by
  let H (k : ℕ) := F k-G k
  have hH : (∑' k, (H k).variation Set.univ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hF,hG⟩)
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun k => by
      have h := VectorMeasure.etvDist_triangle (F k) 0 (G k)
      rw [VectorMeasure.etvDist_zero_right,VectorMeasure.etvDist_zero_left] at h
      exact h
  have hFG : referenceUV_sumCoefficients F hF - referenceUV_sumCoefficients G hG =
      referenceUV_sumCoefficients H hH := by
    apply VectorMeasure.ext
    intro s _
    change (∑' k, F k s) - (∑' k, G k s) = ∑' k, (F k s-G k s)
    exact (((referenceUV_measureSeries_summable F hF s).of_norm).tsum_sub
      (referenceUV_measureSeries_summable G hG s).of_norm).symm
  unfold VectorMeasure.etvDist
  rw [hFG]
  exact (referenceUV_sumCoefficients_variation_le H hH Set.univ).trans_eq
    (Measure.sum_apply _ MeasurableSet.univ)

/-- A summable common majorant turns degreewise total variation convergence
into total variation convergence of the signed coefficient series. This
applies to the real period filter and to the integer UV cutoff filter. -/
theorem o4SumCoefficients_tendsto_of_dominated
    {X ι : Type*} [MeasurableSpace X] (l : Filter ι) [l.IsCountablyGenerated]
    (F : ι → ℕ → VectorMeasure X ℂ) (G : ℕ → VectorMeasure X ℂ)
    (hF : ∀ t, (∑' k, (F t k).variation Set.univ) ≠ ⊤)
    (hG : (∑' k, (G k).variation Set.univ) ≠ ⊤)
    (B : ℕ → ℝ≥0∞) (hB : (∑' k, B k) ≠ ⊤)
    (hDom : ∀ᶠ t in l, ∀ k, (F t k).etvDist (G k) ≤ B k)
    (hlim : ∀ k, Tendsto (fun t => (F t k).etvDist (G k)) l (𝓝 0)) :
    Tendsto (fun t => (referenceUV_sumCoefficients (F t) (hF t)).etvDist
      (referenceUV_sumCoefficients G hG)) l (𝓝 0) := by
  letI : MeasurableSpace ℕ := ⊤
  haveI : MeasurableSingletonClass ℕ := ⟨fun _ => trivial⟩
  let S (t : ι) (k : ℕ) := (F t k).etvDist (G k)
  have h := tendsto_lintegral_filter_of_dominated_convergence
    (μ := (Measure.count : Measure ℕ)) (f := fun _ => 0) (F := S) B
    (Eventually.of_forall fun _ => measurable_of_countable _)
    (hDom.mono fun _ ht => ae_of_all _ ht)
    (by rwa [lintegral_count])
    (ae_of_all _ hlim)
  simp only [lintegral_count,tsum_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun t => o4SumCoefficients_etvDist_le (F t) G (hF t) hG)

end TiltedIsing.Impl.RG
