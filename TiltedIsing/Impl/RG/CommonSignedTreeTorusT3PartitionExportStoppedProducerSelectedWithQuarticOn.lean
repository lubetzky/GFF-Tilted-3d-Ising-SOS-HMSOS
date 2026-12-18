-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStoppedProducerMemberReadoutsOn
import TiltedIsing.Impl.RG.AtomicQuarticWithStoppedMemberReadouts
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8StoppedPointwiseSelectionInverseWithOmissionCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonSelectedWindows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonWindowBudget

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Transfer
open scoped NNReal

private theorem selectedQuartic_of_heq {F : Family}
    {W W' : CoefficientRgCompactLiquidWeightSet} {support support' : P188.Pos}
    {P : P188.Selection F W support} {P' : P188.Selection F W' support'}
    (hWeight : W = W') (hSupport : support = support') (hSelection : HEq P P')
    (hQuartic : ∃ L : P188.Pos, P188.Along P (fun d T => |T.quarticLimit| ≤ L.val * d)) :
    ∃ L : P188.Pos, P188.Along P' (fun d T => |T.quarticLimit| ≤ L.val * d) := by
  subst W' support'
  cases eq_of_heq hSelection
  exact hQuartic

/-- Retain the quartic estimate when assembling the stopped producer on the selected run. -/
theorem packet10_stoppedProducers_of_selectedOmissionProfiles_withQuarticOn
    {F : Family} (hF : Admissible F) (C : Packet10SectorLawChartInputsOn F)
    (hW : Nonempty C.weights.weights)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (extension : S8SelectionTrialExtension F C.weights) (extraScale : P188.Pos → P188.Pos → P188.Pos)
    (sites : ℕ ≃ HexCoord) (cutoff : ℝ)
    (hOmission : ∀ (S : S8Selection F C.weights) (p : P188.Pos) (n : ℕ)
      (lo : ℝ) (hlo : 0 < lo) (_hG : S8SelectedReceiverGuards S p)
      (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
      (_hRatio : S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4)
      (_hA : S.A.val ≤ p.val / 16),
      S8NativeSectionReceiver S n → S8SelectedSiteBudgetWithStencil S p n lo hlo →
      S8SelectedLongNativeCaps S p.val → UVSectionLongNativeFamilyMassInputs S p n lo hlo →
      ∃ (rate : P188.Pos) (budget : ℝ≥0),
        S8SelectedOmissionProfileAtReserves S n p lo hlo hStopped rate budget) :
    ∃ (D : Packet10SectorLawStoppedProducerInputsOn F) (start : ℝ),
      D.toPacket10SectorLawChartInputsOn = C.raiseThreshold start ∧
      (∃ (A : Packet10StoppedP188AlignmentOn hF D) (p : P188.Pos),
        A.selection.s.val ≤ (extraScale A.support p).val ∧ A.cutoff = cutoff ∧
        ∃ L : P188.Pos, P188.Along A.selection (fun d T => |T.quarticLimit| ≤ L.val * d)) ∧
      ∃ B q : ℝ, 0 < q ∧ ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K,
        D.nativeScale β ξ ≤ coefficientRgMovingScale B q β := by
  let H : P188.Pos := ⟨max 1 C.shape, zero_lt_one.trans_le (le_max_left ..)⟩
  have hH : 1 ≤ H.val := le_max_left ..
  have hShape : F.D.shapeConstant ≤ H.val := C.shape_le.trans (le_max_right ..)
  obtain ⟨S, p, ext, lo, I, ci, cg, BFlow, a, Cflow, n, budget, rate, hlo, hFree, hSizeH,
    _, hRatio, hA, _, hMarked, hG, hShort, hρ, _, hComparison, hScaleCaps, hScalarScale, hExtra,
    hStopped, hSampled, hI, hInv, _, hcg, hNative, hFlow, hMatch, hLong, hcd, hcdp,
    ⟨e, K, Cp, he, hK, hCp, hPoint⟩, hSection⟩ :=
    s8Selection_exists_withStoppedComparisonInverseAndPointwiseShellsAndOmissionCaps F hF C.weights hW
      hL hP hbulk hBrouwer hPrinted extension extraScale H hH hShape ⟨2, by norm_num⟩ le_rfl
  obtain ⟨Buv, rateUV, hWindows⟩ :=
    s8Stopped_nativeWindows_of_selectedContracts_and_omissionWithCaps S p n lo hlo hG hStopped
      hFree hcd hcdp hLong hShort budget rate (fun k hk => (hSection k hk).2.2)
      (fun k hk => (hSection k hk).1) (fun k _ => hOmission S p k lo hlo hG hStopped hRatio hA)
  have hWindows' : ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ Nwin : ℕ,
        ∀ (ξ : F.K) (i : C.weights.weights)
          (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
          ∀ hw : S8MarkedAt hβ ξ i y sites,
            S8NativeWindowsAt hβ ξ i y sites hw Nwin (max 0 Buv) rateUV.val := by
    filter_upwards [hWindows] with β hWindows
    intro hβ
    obtain ⟨Nwin, hAt⟩ := hWindows hβ
    refine ⟨Nwin, fun ξ i y sites hy hw => ?_⟩
    exact S8NativeWindowsAt.mono_budget (S := S) (Buv := Buv) (le_max_right 0 Buv)
      (hAt ξ i y sites hy hw)
  obtain ⟨P, _, _, hs, _, _, _, _, hQuartic, start, hStart, hRead⟩ :=
    s8Stopped_p188MemberReadoutsWithQuartic_of_selectedComparison hF S hW hL hP hShort hG hScaleCaps hMarked
      Cflow hρ (hSizeH.symm ▸ hH) hI hInv hlo hcg hFlow (le_max_left ..) rateUV.property
      hStopped.toS8SelectedStoppedPreflightLegacy hSampled hMatch hScalarScale
      hComparison hNative hWindows' he hK hCp hPoint
  have hShapeC : C.shape ≤ S.H.val := by rw [hSizeH]; exact le_max_right ..
  obtain ⟨D, hChart, ⟨A, hSupport, hSelection, hScale, hCutoff⟩, hDecay⟩ :=
    packet10_stoppedProducers_of_p188MemberReadoutsOn hF C P sites hStart hShapeC cutoff
      (fun β hβ ξ i => hRead β hβ ξ i sites)
  have hWeight : D.weights = C.weights :=
    (congrArg Packet10SectorLawChartInputsOn.weights hChart).trans
      (show (C.raiseThreshold start).weights = C.weights from rfl)
  refine ⟨D, start, hChart, ⟨A, p, ?_, hCutoff, ?_⟩, hDecay⟩
  · simpa only [hScale, hs, hSupport] using hExtra
  · exact selectedQuartic_of_heq hWeight.symm hSupport.symm hSelection.symm hQuartic

end TiltedIsing.Impl.RG.Weak51
