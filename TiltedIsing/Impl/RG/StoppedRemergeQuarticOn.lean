-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StoppedRemergeScaleCap
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerThresholdOn
public import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsInput12On
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyFromInputs
import TiltedIsing.Impl.RG.CriticalFlowTunedGeometryExactChart
public import TiltedIsing.Impl.RG.AtomicCovarianceOn
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerSelectedWithQuarticOn
import TiltedIsing.Impl.RG.StoppedProducerExactRemergeChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMixedScaleProfile
import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart

/-! # Stopped production on the compact slopes with all three caps -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Transfer PhysicalT3Successor
open TiltedIsing.Impl.Reference.GMT17Printed

/-- Produce the stopped inputs and the quartic bound on their common run. -/
theorem packet10_stoppedProducersForP8_withQuartic_of_remergeChartOn
    {F : Family} (hF : Admissible F) (C : Packet10SectorLawChartInputsOn F)
    (hWeights : C.weights = s8PreparedWeightSet_exactChart F hF)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : GMT17Proposition10Input) (cutoff : ℝ) :
    ∃ (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (start : ℝ),
      P.toPacket10SectorLawStoppedProducerInputsOn.toPacket10SectorLawChartInputsOn =
        C.raiseThreshold start ∧
      P.hRun.cutoff = cutoff ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val ∧
      Packet8AtomicQuarticOn P := by
  have hW : Nonempty C.weights.weights := by
    rw [hWeights, s8PreparedWeightSet_exactChart_weights]
    let density : s8ExactChartDensitySet F hF := ⟨s8ReferenceDensity, Set.mem_insert _ _⟩
    have hr := fixedZeroExactChartRadius_pos _ (s8ExactChartDensitySet_compact F hF)
    exact ⟨⟨_, ⟨(density, ⟨0, Metric.mem_closedBall_self hr.le⟩), rfl⟩⟩⟩
  let sites : ℕ ≃ HexCoord := (Denumerable.eqv (ℤ × ℤ)).symm
  have hSelected :
      ∃ (D : Packet10SectorLawStoppedProducerInputsOn F) (start : ℝ),
        D.toPacket10SectorLawChartInputsOn = C.raiseThreshold start ∧
        ∃ A : Packet10StoppedP188AlignmentOn hF D,
          A.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap A.support hPrinted).val ∧
          A.cutoff = cutoff ∧
          ∃ L : P188.Pos, P188.Along A.selection (fun d T => |T.quarticLimit| ≤ L.val * d) := by
    cases C with
    | mk weights shape hShape hScoped threshold hThreshold pressureChart sectorSource =>
      change weights = s8PreparedWeightSet_exactChart F hF at hWeights
      subst weights
      obtain ⟨D, start, hChart, ⟨A, _, hCap, hCutoff, hQuartic⟩, _⟩ :=
        packet10_stoppedProducers_of_selectedOmissionProfiles_withQuarticOn hF _ hW hL hP
          hBulk hBrouwer hPrinted (.trivial F _) (fun support _ =>
            packet10StoppedP188RemergeScaleCap support hPrinted) sites cutoff (by
              intro S p n lo hlo hG hStopped hRatio hA hReceive hSite hLongCaps hFamilyMass
              obtain ⟨Nsite, rate, budget, Kroot, Ksize, Abar, tRoot,
                  hKroot, hKsize, hAbar, htRoot, hDecay, hBudget, hInputs⟩ :=
                uvSectionS8Y102Inputs_of_carrierClosed_withMassProfile (hF := hF)
                  S p n lo hlo hG hStopped hReceive hSite hLongCaps hFamilyMass hRatio hA
              exact ⟨rate, budget, s8SelectedOmissionProfileAtReserves_of_uniformInputs
                S n p lo hlo hStopped rate budget Nsite Kroot Ksize Abar tRoot
                hKroot hKsize hAbar htRoot hDecay hBudget hInputs⟩)
      exact ⟨D, start, hChart, A, hCap, hCutoff, hQuartic⟩
  obtain ⟨D, start, hChart, A, hCap, hCutoff, hQuartic⟩ := hSelected
  let P := Packet10SectorLawStoppedProducerInputsForP8On.of_alignment_of_proposition10
    D A hPrinted (packet10StoppedP188RemergeScaleCap_spec hCap).1
  exact ⟨P, start, hChart, hCutoff, hCap, hQuartic⟩

/-- The inputs produce an exact-chart stopped run with its quartic estimate. -/
theorem packet10_stoppedProducersForP8_withQuartic_of_approvedInputsOn
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      P.weights = s8PreparedWeightSet_exactChart F hF ∧ P.hRun.cutoff = 0 ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val ∧
      Packet8AtomicQuarticOn P := by
  obtain ⟨C, hWeights⟩ :=
    packet10_remergeChartOn_of_approvedInputs hP hBulk hL hBrouwer hksw hPrinted F hF
  obtain ⟨P, start, hChart, hCutoff, hCap, hQuartic⟩ :=
    packet10_stoppedProducersForP8_withQuartic_of_remergeChartOn
      hF C hWeights hL hP hBulk hBrouwer hPrinted 0
  have hExact : P.weights = C.weights :=
    (congrArg Packet10SectorLawChartInputsOn.weights hChart).trans
      (show (C.raiseThreshold start).weights = C.weights from rfl)
  exact ⟨P, hExact.trans hWeights, hCutoff, hCap, hQuartic⟩

end TiltedIsing.Impl.RG.Weak51
