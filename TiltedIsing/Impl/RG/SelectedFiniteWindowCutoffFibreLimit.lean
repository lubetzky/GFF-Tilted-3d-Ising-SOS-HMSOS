-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFibreVariationLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowFibreVariationLimit
import TiltedIsing.Impl.RG.SelectedReceivingHistorySeries

/-! # Signed fibre limits at fixed period -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- At fixed period a bounded strong weight transfers the common
price to each cutoff limit. The signed fibre sum inherits that
price and converges in the same weight. -/
theorem finiteWindowCutoffFibre_of_pricedRows
    {α I X : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot]
    [MeasurableSpace X] [Countable I]
    (U : α → I → VectorMeasure X ℂ) (V : I → VectorMeasure X ℂ)
    (u : α → VectorMeasure X ℂ) (W : X → ℝ≥0∞) (hW : ∀ x, 1 ≤ W x)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (hBound : ∀ x, W x ≤ C)
    (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤)
    (hMass : ∀ᶠ t in l, ∀ i, (∫⁻ x, W x ∂(U t i).variation) ≤ e i)
    (hLim : ∀ i, Tendsto (fun t => (U t i - V i).variation univ) l (𝓝 0))
    (hSigned : ∀ᶠ t in l, ∀ E, MeasurableSet E → HasSum (fun i => U t i E) (u t E)) :
    ∃ v : VectorMeasure X ℂ,
      (∀ E, MeasurableSet E → HasSum (fun i => V i E) (v E)) ∧
      (∫⁻ x, W x ∂v.variation) ≤ ∑' i, e i ∧
      Tendsto (fun t => ∫⁻ x, W x ∂(u t - v).variation) l (𝓝 0) := by
  have hWeighted (i : I) :
      Tendsto (fun t => ∫⁻ x, W x ∂(U t i - V i).variation) l (𝓝 0) := by
    have hC' := ((ENNReal.continuous_const_mul hC).tendsto 0).comp (hLim i)
    rw [mul_zero] at hC'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC'
      (fun _ => zero_le) fun t => ?_
    exact (lintegral_mono hBound).trans_eq (lintegral_const C)
  have hLimitMass (i : I) : (∫⁻ x, W x ∂(V i).variation) ≤ e i := by
    have ht := (hWeighted i).add (tendsto_const_nhds (x := e i))
    rw [zero_add] at ht
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [hMass] with t ht
    have hv : (V i).variation ≤ (U t i - V i).variation + (U t i).variation := by
      calc
        _ = (-(U t i - V i) + U t i).variation := by congr 1; abel
        _ ≤ _ := by
          have h : (-(U t i - V i) + U t i).variation ≤
              (-(U t i - V i)).variation + (U t i).variation := VectorMeasure.variation_add_le
          simpa only [VectorMeasure.variation_neg] using h
    refine (lintegral_mono' hv le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add le_rfl (ht i)
  obtain ⟨v,hvMass,hvSigned⟩ := exists_receivingWord_of_weightedHistoryMass V W hW
    _ he.ne (ENNReal.tsum_le_tsum hLimitMass)
  refine ⟨v,hvSigned,hvMass,?_⟩
  exact weightedVariation_tendsto_of_signedRowLimits U (fun _ => V) u (fun _ => v)
    (fun _ => W) (fun _ => hW) e he
    (hSigned.mono fun _ h E hE => ⟨h E hE,hvSigned E hE⟩)
    (hMass.mono fun _ h i => ⟨h i,hLimitMass i⟩) hWeighted

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
