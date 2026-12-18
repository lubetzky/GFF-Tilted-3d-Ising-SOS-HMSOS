-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalDeterminantPressure
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPressureGauge
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # Canonical determinant pressure in the original weight gauge -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Topology Transfer Weak51

/-- At the same fixed-weight members used by the native canonical partition
comparison, the dressed determinant pressure tends uniformly to the free
pressure in the canonical log gauge. The scale cap is uniform in the weight
and the error threshold precedes the sufficiently cold temperature
(Theorem 5.39 [`thm:canonical-local-limit`]; Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem physicalPacketFive_canonicalDeterminant_toFreePressure_on_member
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ S > (0 : ℝ),
      ∀ {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S → b ≤ S →
      ∀ {C₀ c₀ Y : ℝ}, 0 < C₀ → 0 < c₀ → 0 < Y →
      ∀ η > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          physicalChartParameterNorm y.val ≤ Y * coefficientRgMovingScale C₀ c₀ β →
          |hmsosTunedDressedPressure (sourceFastSetup (P.fast i) y) - Real.log i.val.a -
            freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates i.val)| ≤ η := by
  obtain ⟨K, S, hK, hS, hdet⟩ := physicalPacketFive_canonicalDeterminantPressure_on_member W
  refine ⟨S, hS, ?_⟩
  intro support s b P hs hb C₀ c₀ Y hC₀ hc₀ hY η hη
  obtain ⟨C, hC, hdet⟩ := hdet P hs hb hC₀ hc₀ hY
  obtain ⟨d, hd, hg⟩ := coefficientRgCanonicalFreePressureGauge_of_weightRatio W K hK (η / 2) (half_pos hη)
  have hlim : Tendsto (fun β => C * coefficientRgMovingScale C₀ c₀ β) atTop (𝓝 0) := by
    simpa only [coefficientRgMovingScale, mul_zero] using
      (firstBulkRate_tendsto_zero C₀ c₀ hc₀).const_mul C
  have hsmall := hlim.eventually_le_const (lt_min hd (half_pos hη))
  filter_upwards [hdet, hsmall] with β hdet hsmall
  intro i y hy
  let δ := coefficientRgMovingScale C₀ c₀ β
  let Q := sourceFastSetup (P.fast i) y
  let p := hmsosTunedDressedPressure Q
  let f := Real.log i.val.a + freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates i.val)
  have hcold : C * δ ≤ min d (η / 2) := hsmall
  obtain ⟨ρ, hρ, hdev, hpressure⟩ := hdet i y hy
  have hdist : coefficientRgLiquidWeightRatioDistance i.val ρ ≤ d := by
    have h := hdev.deviation 0 (by norm_num) (0,0)
      ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (h.trans (hcold.trans (min_le_left ..)))
  let f₀ := freeSectorPressure (openDensitySimplexReverse ρ) +
    Real.log (coefficientRgOrientedFreeWeights ρ).a
  change |p - Real.log i.val.a - freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates i.val)| ≤ η
  rw [sub_sub]
  change |p - f| ≤ η
  calc
    |p - f| ≤ |p - f₀| + |f₀ - f| := abs_sub_le _ _ _
    _ ≤ η / 2 + η / 2 := add_le_add
      (hpressure.trans (hcold.trans (min_le_right ..))) (hg i ⟨ρ, hρ⟩ hdist)
    _ = η := add_halves η

end TiltedIsing.Impl.RG.Packet3
