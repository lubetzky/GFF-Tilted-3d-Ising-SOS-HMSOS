-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StoppedProducerFromCompactPreparation
public import TiltedIsing.Impl.RG.CriticalFlowStoppedChartExactOn
import TiltedIsing.Impl.RG.CriticalFlowCanonicalNearFreeLawOn
import TiltedIsing.Impl.RG.CriticalFlowScopedPressureOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Set Transfer

local notation "windowsFilter" => SProd.sprod
  (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))

/-- Assemble the exact chart and stopped producer with the same compact
prepared family at the chart tolerance. -/
theorem packet10_stoppedProducersOn_exactChart_of_compactPreparedReadouts
    (F : Family) (hF : Admissible F)
    {Buv rate : CoefficientRgCompactLiquidWeightSet → {v : ℝ // 0 < v} → ℝ}
    {Nseed : CoefficientRgCompactLiquidWeightSet → {v : ℝ // 0 < v} → ℝ → ℕ}
    (P : ∀ (W : CoefficientRgCompactLiquidWeightSet) (ε : {v : ℝ // 0 < v}),
      PacketFiveCanonicalPreparedCompactSelection windowsFilter F W (max 1 F.D.shapeConstant)
        ε.val (Buv W ε) (rate W ε) (Nseed W ε))
    (error : CoefficientRgCompactLiquidWeightSet → {v : ℝ // 0 < v} → Finset CoefficientRgEdge → ℝ)
    (hError : ∀ W ε E, 0 < error W ε E)
    (hPrepared : ∀ W ε β hβ hb, ∃ N : Finset CoefficientRgEdge → ℕ,
      (P W ε).size β hβ hb = N ∅ ∧ ∀ ξ w,
        ((P W ε).selected β hβ hb ξ w).HasWindows ∧
        ((P W ε).selected β hβ hb ξ w).HasSourceEstimate (error W ε) N)
    (d : CoefficientRgCompactLiquidWeightSet → ℝ → ℝ)
    (hReadout : ∀ W β hβ hb ξ w,
      ((P W (⟨1, one_pos⟩ : {v : ℝ // 0 < v})).selected β hβ hb ξ w).HasStoppedReadout (ξ := ξ) (d W β))
    (hWinding : ∀ δ > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
      ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K),
        ∃ b > (0 : ℝ), PacketFiveTunedWindingReadouts hb
          (coefficientRgSlopeMemSlice F.range ξ.property β) δ (max 1 F.D.shapeConstant) b) :
    ∃ D : Packet10SectorLawStoppedProducerInputsOn F,
      D.weights = s8PreparedWeightSet_exactChart F hF ∧ Nonempty D.weights.weights := by
  refine packet10_sectorLawChartInputsOn_exactChart_of_compactReadouts F hF
    (fun D : Packet10SectorLawStoppedProducerInputsOn F => D.weights)
    (physicalPacketFive_canonicalLawAtRateScopedOn_of_source_and_nearFreeNormalization
      F.D F.K F.range (max 1 F.D.shapeConstant) (le_max_right ..))
    (fun W => coefficientRgCanonicalPressureChart_of_scopedLawOn_and_normalization W)
    ?_ P error hError hPrepared hWinding
  intro W H hH hScoped cold hCold chart hSector
  let C : Packet10SectorLawChartInputsOn F := {
    weights := W
    shape := min H (max 1 F.D.shapeConstant)
    shape_le := le_min hH (le_max_right ..)
    scopedLaw := hScoped
    threshold := cold
    threshold_pos := hCold
    pressureChart := fun β hβ hb x y hx => chart β hβ hb ⟨(x, y), hx⟩
    sectorSource := by
      intro β hβ hb x y hx
      obtain ⟨b, hbPos, hAt⟩ := hSector β hβ hb ⟨(x, y), hx⟩
      refine ⟨b, hbPos, fun s => ?_⟩
      obtain ⟨u, hU⟩ := hAt s
      refine ⟨u, fun E => ?_⟩
      obtain ⟨r, K, hr, hK, hTail⟩ := hU E
      refine ⟨r, K, hr, hK, ?_⟩
      filter_upwards [hTail] with k hk
      obtain ⟨D, Δ, R, radius, cost, size, hSource, hBounds⟩ := hk
      refine ⟨D, Δ, R, radius, cost, size, ?_, hBounds⟩
      intro G U hU hShape hSize X hX twist hTwist hUnit
      exact hSource G U hU (hShape.trans (min_le_left ..)) hSize X hX twist hTwist hUnit
  }
  exact ⟨packet10_stoppedProducersOn_of_compactPreparedReadouts C (P W (⟨1, one_pos⟩ : {v : ℝ // 0 < v}))
    (min_le_right ..) (d W) (hReadout W), rfl⟩

end TiltedIsing.Impl.RG.Weak51
