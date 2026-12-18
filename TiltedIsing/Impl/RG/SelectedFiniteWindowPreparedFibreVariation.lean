-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceivingHistorySeries
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Weighted variation through signed grouping on one receiving word -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Signed setwise reconstruction transfers dominated weighted row
convergence to the same grouped receiving word. Both limits use the
moving spatial weight of the finite word. -/
theorem receivingWord_weightedVariation_tendsto_of_setwise_envelope
    {ι I X : Type*} [MeasurableSpace X] {l : Filter ι} [l.IsCountablyGenerated]
    (w : ι → X → ℝ≥0∞) (a : ι → I → VectorMeasure X ℂ) (b : I → VectorMeasure X ℂ)
    (u : ι → VectorMeasure X ℂ) (v : VectorMeasure X ℂ) (e : I → ℝ≥0∞)
    (hE : (∑' p, e p) ≠ ⊤)
    (hA : ∀ᶠ x in l, ∀ E, MeasurableSet E → HasSum (fun p => a x p E) (u x E))
    (hB : ∀ E, MeasurableSet E → HasSum (fun p => b p E) (v E))
    (hW : ∀ᶠ x in l, ∀ y, 1 ≤ w x y)
    (hBound : ∀ᶠ x in l, ∀ p, (∫⁻ y, w x y ∂(a x p - b p).variation) ≤ e p)
    (hRow : ∀ p, Tendsto (fun x => ∫⁻ y, w x y ∂(a x p - b p).variation) l (𝓝 0)) :
    Tendsto (fun x => ∫⁻ y, w x y ∂(u x - v).variation) l (𝓝 0) := by
  let err (x : ι) (p : I) := ∫⁻ y, w x y ∂(a x p - b p).variation
  have hSum : Tendsto (fun x => ∑' p, err x p) l (𝓝 0) := by
    letI : MeasurableSpace I := ⊤
    have hMeas (f : I → ℝ≥0∞) : Measurable f := fun _ _ => trivial
    have hCount (f : I → ℝ≥0∞) : ∫⁻ p, f p ∂Measure.count = ∑' p, f p :=
      lintegral_count' (hMeas f)
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (μ := (Measure.count : Measure I)) (F := err) (f := fun _ => 0) e
      (Eventually.of_forall fun x => hMeas (err x))
      (hBound.mono fun _ hx => Eventually.of_forall hx) (by rwa [hCount])
      (Eventually.of_forall hRow)
    simpa only [hCount, tsum_zero] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hA,hW,hBound] with x hx hW hBound
  have hFin : (∑' p, (a x p - b p).variation Set.univ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hE
    apply ENNReal.tsum_le_tsum
    intro p
    rw [← lintegral_one]
    exact (lintegral_mono hW).trans (hBound p)
  have hs E (hE : MeasurableSet E) :
      HasSum (fun p => (a x p - b p) E) ((u x - v) E) := by
    simpa only [VectorMeasure.sub_apply] using (hx E hE).sub (hB E hE)
  have hv := receivingWord_variation_le_of_setwise (fun p => a x p - b p) (u x - v) hFin hs
  refine (lintegral_mono' hv le_rfl).trans_eq ?_
  rw [lintegral_sum_measure]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
