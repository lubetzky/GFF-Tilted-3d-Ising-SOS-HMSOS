-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StoppedProducerExactAlignedS8
public import TiltedIsing.Impl.RG.CriticalFlowStoppedChartTunedOmissionProfiles
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8StoppedPointwiseSelectionInverseWithOmissionCaps

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 PhysicalT3Successor Set Transfer
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped NNReal

local notation "Pos" => {x : ℝ // 0 < x}

/-- Omission profiles at the raised receiving floor on a compact weight family,
with the selected ratio and pressure bounds and the two long-native records. -/
@[expose] def PacketFiveCompactS8Omission
    (F : Family) (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput) : Prop :=
  ∀ (W : CoefficientRgCompactLiquidWeightSet), Nonempty W.weights →
  ∀ (S : S8Selection F W) (p : Pos)
    (n : ℕ) (lo : ℝ) (hlo : 0 < lo), S8SelectedReceiverGuards S p →
    ∀ hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo,
      S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4 → S.A.val ≤ p.val / 16 →
      S8NativeSectionReceiver S n → S8SelectedSiteBudgetWithStencil S p n lo hlo →
      S8SelectedLongNativeCaps S p.val → UVSectionLongNativeFamilyMassInputs S p n lo hlo →
      ∃ (rate : Pos) (budget : ℝ≥0),
        S8SelectedOmissionProfileAtReserves S n p lo hlo hStopped rate budget

/-- Supply the tuned-native input by selecting the trial and the stopped
receiving contracts together before applying the omission profile. -/
theorem packet10_stoppedProducersOn_exactChart_of_alignedS8Readouts_and_compactOmission
    (F : Family) (hF : Admissible F) (sites : ℕ ≃ HexCoord)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (hBrouwer : BrouwerFixedPointInput) (hPrinted : GMT17Proposition10Input)
    (hksw : KSWDraft.Theorem1Statement)
    (hReadouts : ∀ (W : CoefficientRgCompactLiquidWeightSet) (ε : Pos),
      Nonempty W.weights →
      ∃ (S : S8Selection F W) (Buv rate : ℝ) (Nseed : ℝ → ℕ) (lower upper Cr : Pos)
        (r stopRadius error : Finset CoefficientRgEdge → ℝ),
        max 1 F.D.shapeConstant ≤ S.H.val ∧ (∀ E, 0 < r E) ∧ (∀ E, 0 < stopRadius E) ∧
        (∀ E, 0 < error E) ∧
        PacketFiveAlignedS8MemberReadouts S ε.val Buv rate Nseed lower upper Cr r stopRadius error sites)
    (hOmission : PacketFiveCompactS8Omission F hL hP) :
    ∃ D : Packet10SectorLawStoppedProducerInputsOn F,
      D.weights = s8PreparedWeightSet_exactChart F hF ∧ Nonempty D.weights.weights := by
  apply packet10_stoppedProducersOn_exactChart_of_alignedS8Readouts_and_tunedNative
    F hF sites hL hP hBrouwer hPrinted hksw hReadouts
  intro hL hP hBrouwer hPrinted
  apply physicalPacketFive_compactTunedNative_of_trialSelectionAndOmissionProfiles
    F hL hP hBrouwer hPrinted sites
  intro W hW extension
  let H : Pos := ⟨max 1 F.D.shapeConstant, zero_lt_one.trans_le (le_max_left ..)⟩
  obtain ⟨S, p, _, lo, I, ci, cg, _, a, _, N, budget, rate, hlo, hFree, hH,
    _, hRatio, hA, hTrial, _, hGuards, hShort, _, _, _, _, _, _, hStopped, _,
    _, _, _, _, hNative, _, _, hLong, hcd, hcdp, _, hReceive⟩ :=
    s8Selection_exists_withStoppedComparisonInverseAndPointwiseShellsAndOmissionCaps F hF W hW
      hL hP hbulk hBrouwer hPrinted extension (fun _ _ => ⟨1, one_pos⟩)
      H (le_max_left ..) (le_max_right ..) ⟨2, by norm_num⟩ le_rfl
  refine ⟨S, p, N, lo, I, ci, cg, a, budget, rate, hlo, hStopped, hTrial,
    hH.ge, hNative, hGuards, hFree, hcd, hcdp, hLong, hShort, ?_, ?_⟩
  · intro n hn
    exact ⟨(hReceive n hn).2.2, (hReceive n hn).1⟩
  · intro n _
    exact hOmission W hW S p n lo hlo hGuards hStopped hRatio hA

end TiltedIsing.Impl.RG.Weak51
