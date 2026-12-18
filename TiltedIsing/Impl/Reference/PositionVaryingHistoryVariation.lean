-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionHistoryVariationLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Pinned history comparison with a varying planar density -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Weighted variation of the signed pushforwards tends to zero when their
density difference does and the two placements agree eventually at each
configuration. Both densities can vary along the same filter. -/
theorem pinnedHistoryPushforward_weightedVariation_tendsto_of_varyingDensity
    {ι X Y Z : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableEq Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    (D : ι → X × Y → ℂ) (E : ι → X × Y → ℂ)
    (k : ι → X × Y → Z) (k₀ : X × Y → Z)
    (W : ι → Z → ℝ≥0∞) (V : X × Y → ℝ≥0∞)
    (hk₀ : Measurable k₀)
    (hMeas : ∀ᶠ L in l, Measurable (D L) ∧ Integrable (D L) (μ.variation.prod m) ∧
      Measurable (E L) ∧ Integrable (E L) (μ.variation.prod m) ∧
      Measurable (k L) ∧ Measurable (W L))
    (hV : ∀ p, V p < ⊤)
    (hWeight : ∀ᶠ L in l, ∀ p, W L (k L p) ≤ V p ∧ W L (k₀ p) ≤ V p)
    (G : X × Y → ℝ≥0∞) (hG : (∫⁻ p, G p ∂μ.variation.prod m) < ⊤)
    (hDom : ∀ᶠ L in l, ∀ᵐ p ∂μ.variation.prod m,
      ‖D L p - E L p‖ₑ * V p ≤ G p ∧ ‖E L p‖ₑ * V p ≤ G p)
    (hLim : ∀ᵐ p ∂μ.variation.prod m,
      Tendsto (fun L => ‖D L p - E L p‖ₑ) l (𝓝 0) ∧ ∀ᶠ L in l, k L p = k₀ p) :
    Tendsto (fun L => ∫⁻ z, W L z ∂(pinnedHistoryPushforward μ m (D L) (k L) -
        pinnedHistoryPushforward μ m (E L) k₀).variation) l (𝓝 0) := by
  let S (L : ι) := {p | k L p ≠ k₀ p}
  let M := μ.variation.prod m
  have hDensity : Tendsto (fun L => ∫⁻ p, ‖D L p - E L p‖ₑ * W L (k L p) ∂M) l (𝓝 0) := by
    rw [← lintegral_zero (μ := M)]
    refine tendsto_lintegral_filter_of_dominated_convergence G ?_ ?_ hG.ne ?_
    · filter_upwards [hMeas] with L ⟨hD, _, hE, _, hk, hW⟩
      exact ((hD.sub hE).enorm.mul (hW.comp hk))
    · filter_upwards [hWeight, hDom] with L hW hB
      filter_upwards [hB] with p hp
      exact (mul_le_mul' le_rfl (hW p).1).trans hp.1
    · filter_upwards [hLim] with p hp
      have hUpper : Tendsto (fun L => ‖D L p - E L p‖ₑ * V p) l (𝓝 0) := by
        simpa only [zero_mul] using ENNReal.Tendsto.mul_const (b := V p) hp.1 (Or.inr (hV p).ne)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
        (Eventually.of_forall fun _ => zero_le)
        (hWeight.mono fun L hW => mul_le_mul' le_rfl (hW p).1)
  have hTail (c : ι → X × Y → Z) (hc : ∀ᶠ L in l, Measurable (c L))
      (hcV : ∀ᶠ L in l, ∀ p, W L (c L p) ≤ V p) :
      Tendsto (fun L => ∫⁻ p, ‖(S L).indicator (E L) p‖ₑ * W L (c L p) ∂M) l (𝓝 0) := by
    rw [← lintegral_zero (μ := M)]
    refine tendsto_lintegral_filter_of_dominated_convergence G ?_ ?_ hG.ne ?_
    · filter_upwards [hMeas, hc] with L ⟨_, _, hE, _, hk, hW⟩ hc
      exact ((hE.indicator (measurableSet_eq_fun hk hk₀).compl).enorm.mul (hW.comp hc))
    · filter_upwards [hcV, hDom] with L hW hB
      filter_upwards [hB] with p hp
      by_cases hs : p ∈ S L
      · simpa only [indicator_of_mem hs] using (mul_le_mul' le_rfl (hW p)).trans hp.2
      · simp [hs]
    · filter_upwards [hLim] with p hp
      refine tendsto_const_nhds.congr' (hp.2.mono fun L he => ?_)
      have hs : p ∉ S L := not_not_intro he
      simp [hs]
  have hTail₁ := hTail k (hMeas.mono fun _ h => h.2.2.2.2.1)
    (hWeight.mono fun _ h p => (h p).1)
  have hTail₂ := hTail (fun _ => k₀) (Eventually.of_forall fun _ => hk₀)
    (hWeight.mono fun _ h p => (h p).2)
  have hSum := (hDensity.add hTail₁).add hTail₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hSum)
    (Eventually.of_forall fun _ => zero_le) ?_
  exact hMeas.mono fun L ⟨hD, hDi, hE, hEi, hk, hW⟩ =>
    pinnedHistoryPushforward_weightedVariation_le μ m hD hE hDi hEi hk hk₀ (W L) hW

end TiltedIsing.Impl.Reference.Packet7R1
