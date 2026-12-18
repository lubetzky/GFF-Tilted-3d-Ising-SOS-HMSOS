-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StoppedRemergeScaleCap
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerWithOmissionCapsOn
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMixedScaleProfile
import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart

/-! # Stopped production on the compact slopes with all three caps -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Lozenge Packet3 Transfer
open TiltedIsing.Impl.Reference.GMT17Printed

/-- The chart producer, with canonical-law estimates on the admissible slopes and
with the exact compact weight set required by the stopped selector. -/
def Packet10RemergeChartOn : Prop :=
  ∀ (F : Family) (hF : Admissible F), ∃ C : Packet10SectorLawChartInputsOn F,
    C.weights = s8PreparedWeightSet_exactChart F hF

/-- Use the physical omission callback during the stopped selection. The chart,
cutoff, and cap all refer to the alignment on which the GMT17 Proposition 10 input supplies the reference estimates. -/
theorem packet10_stoppedProducersForP8_of_remergeChartOn
    {F : Family} (hF : Admissible F) (C : Packet10SectorLawChartInputsOn F)
    (hWeights : C.weights = s8PreparedWeightSet_exactChart F hF)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : GMT17Proposition10Input) (cutoff : ℝ) :
    ∃ (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (start : ℝ),
      P.toPacket10SectorLawStoppedProducerInputsOn.toPacket10SectorLawChartInputsOn =
        C.raiseThreshold start ∧
      P.hRun.cutoff = cutoff ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val := by
  have hW : Nonempty C.weights.weights := by
    rw [hWeights, s8PreparedWeightSet_exactChart_weights]
    let density : s8ExactChartDensitySet F hF := ⟨s8ReferenceDensity, Set.mem_insert _ _⟩
    have hr := fixedZeroExactChartRadius_pos _ (s8ExactChartDensitySet_compact F hF)
    exact ⟨⟨_, ⟨(density, ⟨0, Metric.mem_closedBall_self hr.le⟩), rfl⟩⟩⟩
  let sites : ℕ ≃ HexCoord := (Denumerable.eqv (ℤ × ℤ)).symm
  obtain ⟨D, start, hChart, ⟨A, _, hCap, hCutoff⟩, _⟩ :=
    packet10_stoppedProducers_of_y102OmissionInputs_withCapsOn hF C hWeights hW hL hP
      hBulk hBrouwer hPrinted (.trivial F C.weights)
      (fun support _ => packet10StoppedP188RemergeScaleCap support hPrinted) sites cutoff
      (fun _ hF S p n lo hlo hG hStopped hRatio hA hReceive hSite hLongCaps hFamilyMass =>
        uvSectionS8Y102Inputs_of_carrierClosed_withMassProfile (hF := hF)
          S p n lo hlo hG hStopped hReceive hSite hLongCaps hFamilyMass hRatio hA)
  let P := Packet10SectorLawStoppedProducerInputsForP8On.of_alignment_of_proposition10
    D A hPrinted (packet10StoppedP188RemergeScaleCap_spec hCap).1
  exact ⟨P, start, hChart, hCutoff, hCap⟩

end TiltedIsing.Impl.RG.Weak51
