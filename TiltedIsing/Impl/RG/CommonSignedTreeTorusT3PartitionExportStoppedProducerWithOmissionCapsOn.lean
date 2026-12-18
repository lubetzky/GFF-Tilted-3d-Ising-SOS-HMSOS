-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerSelectedWithOmissionCapsOn
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyFromInputs
public import TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart
public import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsInput12On

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Transfer PhysicalT3Successor
open scoped NNReal

/-- Assemble the fixed-run stopped producer on the exact-chart weight set
from the selected stencil and omission profiles at the ′ caps. -/
theorem packet10_stoppedProducers_of_y102OmissionInputs_withCapsOn
    {F : Family} (hF : Admissible F) (C : Packet10SectorLawChartInputsOn F)
    (hWeights : C.weights = s8PreparedWeightSet_exactChart F hF)
    (hW : Nonempty C.weights.weights)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (extension : S8SelectionTrialExtension F C.weights) (extraScale : P188.Pos → P188.Pos → P188.Pos)
    (sites : ℕ ≃ HexCoord) (cutoff : ℝ)
    (hY102Inputs : ∀ (F : Family) (hF : Admissible F)
        (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : P188.Pos) (N : ℕ)
        (lo : ℝ) (hlo : 0 < lo) (_hGuards : S8SelectedReceiverGuards S p)
        (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
        (_hRatio : S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4)
        (_hA : S.A.val ≤ p.val / 16)
        (_hReceive : S8NativeSectionReceiver S N)
        (_hSite : S8SelectedSiteBudgetWithStencil S p N lo hlo)
        (_hLongCaps : S8SelectedLongNativeCaps S p.val)
        (_hFamilyMass : UVSectionLongNativeFamilyMassInputs S p N lo hlo),
      ∃ (Nsite : ℝ → ℕ) (rate : P188.Pos) (budget : ℝ≥0)
        (Kroot Ksize Abar tRoot : ℝ),
        0 ≤ Kroot ∧ 0 ≤ Ksize ∧ 0 < Abar ∧ 0 < tRoot ∧
        (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot) < 1 ∧
        ((Abar⁻¹ * Kroot + Ksize) * (S.s.val / 2)⁻¹^2 *
          (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
            (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
            (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) +
        (Ksize * (S.s.val / 2)⁻¹^2 *
          (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
            (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
            (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) ≤ (budget : ℝ) ∧
        ∀ᶠ β : ℝ in atTop, ∀ Nseed : ℕ, max N (Nsite β) ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8SelectedOmissionProfileInputs S β
              (Classical.choose hStopped.compensated) rate.val Kroot Ksize Abar tRoot
              (s8DatumOfTuple S x).toPhysicalDatum) :
    ∃ (D : Packet10SectorLawStoppedProducerInputsOn F) (start : ℝ),
      D.toPacket10SectorLawChartInputsOn = C.raiseThreshold start ∧
      (∃ (A : Packet10StoppedP188AlignmentOn hF D) (p : P188.Pos),
        A.selection.s.val ≤ (extraScale A.support p).val ∧ A.cutoff = cutoff) ∧
      ∃ B q : ℝ, 0 < q ∧ ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K,
        D.nativeScale β ξ ≤ coefficientRgMovingScale B q β := by
  cases C with
  | mk weights shape hShape hScoped threshold hThreshold pressureChart sectorSource =>
    change weights = s8PreparedWeightSet_exactChart F hF at hWeights
    subst weights
    apply packet10_stoppedProducers_of_selectedOmissionProfiles_withCapsOn hF _ hW hL hP
      hbulk hBrouwer hPrinted extension extraScale sites cutoff
    intro S p n lo hlo hG hStopped hRatioCap hPressureA hReceive hSite hLongCaps hFamilyMass
    obtain ⟨Nsite, rate, budget, Kroot, Ksize, Abar, tRoot,
      hKroot, hKsize, hAbar, htRoot, hRatio, hBudget, hInputs⟩ :=
      hY102Inputs F hF S p n lo hlo hG hStopped hRatioCap hPressureA hReceive hSite
        hLongCaps hFamilyMass
    exact ⟨rate, budget, s8SelectedOmissionProfileAtReserves_of_uniformInputs
      S n p lo hlo hStopped rate budget Nsite Kroot Ksize Abar tRoot
      hKroot hKsize hAbar htRoot hRatio hBudget hInputs⟩

/-- Build the fields on the same stopped run. The selector has
already imposed the common GMT17 Proposition 10 scale cap. -/
theorem packet10_stoppedProducersForP8_of_y102OmissionInputsOn
    {F : Family} (hF : Admissible F) (C : Packet10SectorLawChartInputsOn F)
    (hWeights : C.weights = s8PreparedWeightSet_exactChart F hF)
    (hW : Nonempty C.weights.weights)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (extension : S8SelectionTrialExtension F C.weights)
    (sites : ℕ ≃ HexCoord) (cutoff : ℝ)
    (hY102Inputs : ∀ (F : Family) (hF : Admissible F)
        (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : P188.Pos) (N : ℕ)
        (lo : ℝ) (hlo : 0 < lo) (_hGuards : S8SelectedReceiverGuards S p)
        (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
        (_hRatio : S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4)
        (_hA : S.A.val ≤ p.val / 16)
        (_hReceive : S8NativeSectionReceiver S N)
        (_hSite : S8SelectedSiteBudgetWithStencil S p N lo hlo)
        (_hLongCaps : S8SelectedLongNativeCaps S p.val)
        (_hFamilyMass : UVSectionLongNativeFamilyMassInputs S p N lo hlo),
      ∃ (Nsite : ℝ → ℕ) (rate : P188.Pos) (budget : ℝ≥0)
        (Kroot Ksize Abar tRoot : ℝ),
        0 ≤ Kroot ∧ 0 ≤ Ksize ∧ 0 < Abar ∧ 0 < tRoot ∧
        (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot) < 1 ∧
        ((Abar⁻¹ * Kroot + Ksize) * (S.s.val / 2)⁻¹^2 *
          (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
            (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
            (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) +
        (Ksize * (S.s.val / 2)⁻¹^2 *
          (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
            (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
            (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) ≤ (budget : ℝ) ∧
        ∀ᶠ β : ℝ in atTop, ∀ Nseed : ℕ, max N (Nsite β) ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8SelectedOmissionProfileInputs S β
              (Classical.choose hStopped.compensated) rate.val Kroot Ksize Abar tRoot
              (s8DatumOfTuple S x).toPhysicalDatum) :
    ∃ (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (start : ℝ),
      P.toPacket10SectorLawStoppedProducerInputsOn.toPacket10SectorLawChartInputsOn =
        C.raiseThreshold start ∧ P.hRun.cutoff = cutoff := by
  let extraScale (support : P188.Pos) (_ : P188.Pos) :=
    (packet10_stoppedP188_packet7ScaleCap_of_proposition10 support hPrinted).choose
  obtain ⟨D, start, hChart, ⟨A, _, hCap, hCutoff⟩, _⟩ :=
    packet10_stoppedProducers_of_y102OmissionInputs_withCapsOn hF C hWeights hW hL hP
      hbulk hBrouwer hPrinted extension extraScale sites cutoff hY102Inputs
  exact ⟨.of_alignment_of_proposition10 D A hPrinted hCap, start, hChart, hCutoff⟩

end TiltedIsing.Impl.RG.Weak51
