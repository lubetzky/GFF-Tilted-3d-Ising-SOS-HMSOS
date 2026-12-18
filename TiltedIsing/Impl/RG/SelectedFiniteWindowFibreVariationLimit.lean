-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreEnvelope
import TiltedIsing.Impl.RG.SelectedReceivingHistorySeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Weighted limits of the signed prepared word fibres -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem weightedVariation_tendsto_of_signedRowLimits
    {α I X : Type*} {l : Filter α} [l.IsCountablyGenerated] [MeasurableSpace X]
    (A B : α → I → VectorMeasure X ℂ) (v z : α → VectorMeasure X ℂ)
    (W : α → X → ℝ≥0∞) (hW : ∀ t x, 1 ≤ W t x)
    (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤)
    (hSigned : ∀ᶠ t in l, ∀ E, MeasurableSet E →
      HasSum (fun i => A t i E) (v t E) ∧ HasSum (fun i => B t i E) (z t E))
    (hMass : ∀ᶠ t in l, ∀ i, (∫⁻ x, W t x ∂(A t i).variation) ≤ e i ∧
      (∫⁻ x, W t x ∂(B t i).variation) ≤ e i)
    (hLim : ∀ i, Tendsto (fun t => ∫⁻ x, W t x ∂(A t i - B t i).variation) l (𝓝 0)) :
    Tendsto (fun t => ∫⁻ x, W t x ∂(v t - z t).variation) l (𝓝 0) := by
  let D t i := A t i - B t i
  let f t i := ∫⁻ x, W t x ∂(D t i).variation
  let bound i := e i + e i
  have hBound : ∀ᶠ t in l, ∀ i, f t i ≤ bound i := hMass.mono fun t h i => by
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add (h i).1 (h i).2
  have hb : (∑' i, bound i) < ⊤ := by
    rw [show (∑' i, bound i) = (∑' i, e i) + ∑' i, e i from ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨he,he⟩
  have ht : Tendsto (fun t => ∑' i, f t i) l (𝓝 0) := by
    letI : MeasurableSpace I := ⊤
    letI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := (Measure.count : Measure I))
      (F := f) (f := fun _ => 0) bound (.of_forall fun _ _ _ => trivial)
      (hBound.mono fun _ h => Measure.ae_count_iff.mpr h)
      (by rw [lintegral_count]; exact hb.ne) (Measure.ae_count_iff.mpr hLim)
    simpa only [lintegral_count, lintegral_zero] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => zero_le)
  filter_upwards [hBound,hSigned] with t hB hS
  have hFinite : (∑' i, (D t i).variation univ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hb.ne (ENNReal.tsum_le_tsum fun i => ?_)
    refine le_trans ?_ (hB i)
    rw [← lintegral_one]
    exact lintegral_mono (hW t)
  have hDifference (E : Set X) (hE : MeasurableSet E) :
      HasSum (fun i => D t i E) ((v t - z t) E) := by
    simpa only [D, VectorMeasure.sub_apply] using (hS E hE).1.sub (hS E hE).2
  refine (lintegral_mono' (receivingWord_variation_le_of_setwise (D t) (v t - z t)
    hFinite hDifference) le_rfl).trans_eq ?_
  rw [lintegral_sum_measure]

/-- A common summable price and convergence on the individual signed
rows imply convergence in weighted variation of the grouped word.
The weight may vary with the period. Both signed histories use the
same ordered labels, including any restored atoms in the fibre. -/
theorem finiteWindowPreparedFibre_weightedVariation_tendsto_of_rowEnvelope
    {α I : Type*} {l : Filter α} [l.IsCountablyGenerated] {m : ℕ}
    (p : I → SectorWord m) (q : SectorWord m)
    (A B : α → ∀ i, VM (p i).1 m) (v z : α → VM q.1 m)
    (W : α → Pos q.1 m → ℝ≥0∞) (hW : ∀ t x, 1 ≤ W t x)
    (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤) :
    let G := p ⁻¹' {q}
    let row (D : α → ∀ i, VM (p i).1 m) (t : α) (i : G) : VM q.1 m :=
      cast (congrArg (fun y : SectorWord m => VM y.1 m)
        (show p i.val = q from i.property)) (D t i.val)
    (∀ᶠ t in l, ∀ E, MeasurableSet E →
      HasSum (fun i => row A t i E) (v t E) ∧ HasSum (fun i => row B t i E) (z t E)) →
    (∀ᶠ t in l, ∀ i,
      (∫⁻ x, W t x ∂(row A t i).variation) ≤ e i.val ∧
      (∫⁻ x, W t x ∂(row B t i).variation) ≤ e i.val) →
    (∀ i, Tendsto (fun t => ∫⁻ x, W t x ∂(row A t i - row B t i).variation) l (𝓝 0)) →
    Tendsto (fun t => ∫⁻ x, W t x ∂(v t - z t).variation) l (𝓝 0) := by
  intro G row hSigned hMass hLim
  have hF : (∑' i : G, e i.val) < ⊤ :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective e).trans_lt he
  exact weightedVariation_tendsto_of_signedRowLimits (row A) (row B) v z W hW
    (fun i => e i.val) hF hSigned hMass hLim

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
