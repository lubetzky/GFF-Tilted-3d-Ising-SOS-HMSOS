-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOnDerivativeFirstPlane
public import TiltedIsing.Impl.RG.StoppedRemergeNativeResponseOnAndHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyFromInputs
import TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChartGuardedCaps
import TiltedIsing.Impl.RG.GaussianUVYNativeCharacterComposition

/-! # Compact Route D on the history-capped run -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory FiniteWindow.TwoRun
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

/-- Compact Route D with native response, source-shell summability and the
ordinary-history mark on the same stopped selection.

| Premise | Content |
| --- | --- |
| `hBulk`, `hL`, `hksw`, `hPrinted` | External inputs |
| `hDensity` | hypothesis |
| `hUVRadius` | hypothesis |
| `hAnnular` | hypothesis |
| `hSignedVolumeLimits` | hypothesis |
| `hWard` | hypothesis |
| `hUV` | hypothesis |
| `hMarkedBudget` | with the ordinary-history mark supplied |
-/
theorem coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_markedBudget_of_historyCappedSelection
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistory
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    (hDensity : Packet8AtomicSupplyOn I hCaps (fun P => ∃ C, 0 < C ∧ Packet8AtomicDensityOn P C)) →
    (hUVRadius : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicUVRadiusOn P))) →
    (hWard : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicWardOn P))) →
    (hUV : Packet8AtomicSupplyOn I hCaps (fun P =>
      ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ Packet8AtomicRadius (fun r => Packet8AtomicUVCommonDiscOn P r γ δ))) →
    (hSignedVolumeLimits : ∀ F hF, Packet8AtomicMemberAnchoredLimitsOn (I F hF)) →
    let hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P) :=
      fun F hF _ _ => (hSelected F hF).choose_spec.2.2.2.2.1
    let hShell := packet8_atomicShellSupply_of_quartic_and_vacuumCapOn
      hQuartic (fun F hF => (hSelected F hF).choose_spec.2.2.2.1)
    let hPlane := packet8_atomicPlaneSupply_of_quartic_and_memberAnchoredLimitsOn
      hQuartic hSignedVolumeLimits
    let density (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hDensity F hF
    let uv (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hUV F hF
    let radiusBeforeBand (F : Family) (hF : Admissible F) :=
      min (min (packet8AtomicSupply_atOn hUVRadius F hF).choose
        (packet8AtomicSupply_atOn hShell F hF).choose)
        (min (min (packet8AtomicSupply_atOn hWard F hF).choose
          (uv F hF).choose_spec.choose_spec.2.2.choose)
          (min (packet8AtomicSupply_atOn hPlane F hF).choose 1))
    (hMarkedBudget : ∀ F hF, Packet8C3OrdinaryHistoryMarkOn (I F hF) → ∃ band : ℝ, 0 < band ∧
      Packet8AtomicMarkedBudgetOn (I F hF) (density F hF).choose (min (radiusBeforeBand F hF) band)) →
    (hAnnular : Packet10AtomicAnnularOn I) →
    CoefficientRgTheorem := by
  intro hSelected I hCaps hDensity hUVRadius
    hWard hUV hSignedVolumeLimits hQuartic hShell hPlane density uv radiusBeforeBand hMarkedBudget hAnnular
  let hP := honeycombTorusParitySignInput_holds
  let hBrouwer := brouwerFixedPointInput_holds
  refine coefficientRgTheorem_of_tracedWorkerProducers_forP8On_and_selectedDiagonalMass
    hP hL hBrouwer hPrinted I packet8UVYNativeCharacterReadout_of_step1 ?_ ?_ ?_
  · intro F hF
    let C := (density F hF).choose
    let uvt := packet8AtomicSupply_atOn hUVRadius F hF
    let shell := packet8AtomicSupply_atOn hShell F hF
    let ward := packet8AtomicSupply_atOn hWard F hF
    let uvAt := uv F hF
    let uvRadius := uvAt.choose_spec.choose_spec.2.2
    let plane := packet8AtomicSupply_atOn hPlane F hF
    obtain ⟨_, _, _, _, hQuarticAt, hCorrected, hBulkAt, hSummability, _, _, hHistory⟩ :=
      (hSelected F hF).choose_spec
    obtain ⟨band, hBand, hBudget⟩ := hMarkedBudget F hF hHistory
    let r := min (radiusBeforeBand F hF) band
    have hr : 0 < r :=
      lt_min (lt_min (lt_min uvt.choose_spec.1 shell.choose_spec.1)
        (lt_min (lt_min ward.choose_spec.1 uvRadius.choose_spec.1)
          (lt_min plane.choose_spec.1 zero_lt_one))) hBand
    have hBefore : r ≤ radiusBeforeBand F hF := min_le_left _ _
    have hLeft : r ≤ min uvt.choose shell.choose := hBefore.trans (min_le_left _ _)
    have hRight : r ≤ min (min ward.choose uvRadius.choose) (min plane.choose 1) :=
      hBefore.trans (min_le_right _ _)
    have hMid : r ≤ min ward.choose uvRadius.choose := hRight.trans (min_le_left _ _)
    have hEnd : r ≤ min plane.choose 1 := hRight.trans (min_le_right _ _)
    have hShellAt := shell.choose_spec.2 r hr (hLeft.trans (min_le_right _ _))
    have hLattice := packet8AtomicLatticeOn_of_sourceShellSummabilityByEdgeSet (I F hF) hSummability
    have hRows := packet8AtomicBandRowsOn_of_markedBudget hr hLattice hBudget
    have hP4At := packet8AtomicP4On_of_bandRows hShellAt hRows
    exact packet8NativeInputsForP8On_of_atomicP4_of_nativeBulk (I F hF) (C := C) (r := r)
        (density F hF).choose_spec.1 hr (hEnd.trans (min_le_right _ _))
        uvAt.choose_spec.choose_spec.1 uvAt.choose_spec.choose_spec.2.1
        hCorrected hQuarticAt (density F hF).choose_spec.2 hBulkAt
        hLattice
        hShellAt
        (uvt.choose_spec.2 r hr (hLeft.trans (min_le_left _ _)))
        (ward.choose_spec.2 r hr (hMid.trans (min_le_left _ _)))
        (uvRadius.choose_spec.2 r hr (hMid.trans (min_le_right _ _)))
        (plane.choose_spec.2 r hr (hEnd.trans (min_le_left _ _))) hP4At
  · intro F hF
    obtain ⟨β₉, hAt⟩ := hAnnular F hF
    refine ⟨β₉, fun β hβ hb x y hx => ?_⟩
    obtain ⟨B, hCompare⟩ := hAt β hβ hb x y hx
    exact packet9_annularEdgeSourceCumulantAt_of_largeScaleComparison _ B hCompare
  · intro F hF
    refine selectedDiagonalMass_of_s8SectionInputs_exactChart_guardedX109Caps
      F hF hksw hL hP hBulk hBrouwer hPrinted ?_ ?_
    · intro S p N lo hlo hGuards hStopped hReceive hSite hLongCaps
      let hFamilyMass := uvSectionLongNativeFamilyMassInputs_of_guardedSelectedContracts
        (hL := hL) (hP := hP) F hF S p N lo hlo hGuards hStopped hReceive hSite hLongCaps
      exact uvSectionS8LongNativeInputAfterFloor_of_familyInputs S p N lo hlo hFamilyMass
    · intro S p N lo hlo hGuards hStopped hReceive hSite hLongCaps hA hRatio hFamilyMass
      obtain ⟨Nsite, rate, budget, Kroot, Ksize, Abar, tRoot,
        hKroot, hKsize, hAbar, htRoot, hRatio', hBudget, hInputs⟩ :=
        uvSectionS8Y102Inputs_of_carrierClosed_withMassProfile (hF := hF)
          S p N lo hlo hGuards hStopped hReceive hSite hLongCaps hFamilyMass hRatio hA
      exact uvSectionS8NativeOmissionInputAfterFloor_of_profileAtReserves_and_binder
        S N p lo hlo hGuards hStopped hReceive hSite
        ⟨rate, budget, s8SelectedOmissionProfileAtReserves_of_uniformInputs S N p lo hlo hStopped
          rate budget Nsite Kroot Ksize Abar tRoot hKroot hKsize hAbar htRoot
          hRatio' hBudget hInputs⟩

/-- Derivative-first plane convergence supplies the UV radius on the
history-capped stopped selection. -/
theorem coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_markedBudget_of_derivativeFirstPlaneLimits_and_historyCap
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistory
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    (hDensity : Packet8AtomicSupplyOn I hCaps (fun P => ∃ C, 0 < C ∧ Packet8AtomicDensityOn P C)) →
    (hPlane : ∀ F hF, Packet8DerivativeFirstPlaneLimitsOn (I F hF)) →
    (hWard : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicWardOn P))) →
    (hUV : Packet8AtomicSupplyOn I hCaps (fun P =>
      ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ Packet8AtomicRadius (fun r => Packet8AtomicUVCommonDiscOn P r γ δ))) →
    (hSignedVolumeLimits : ∀ F hF, Packet8AtomicMemberAnchoredLimitsOn (I F hF)) →
    let hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P) :=
      fun F hF _ _ => (hSelected F hF).choose_spec.2.2.2.2.1
    let hUVRadius : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicUVRadiusOn P)) :=
      fun F hF hCap hAt => packet8_atomicUVRadiusOn_of_derivativeFirstPlaneLimits (I F hF)
        (hQuartic F hF hCap hAt) (hPlane F hF)
    let hShell := packet8_atomicShellSupply_of_quartic_and_vacuumCapOn
      hQuartic (fun F hF => (hSelected F hF).choose_spec.2.2.2.1)
    let hPlaneShell := packet8_atomicPlaneSupply_of_quartic_and_memberAnchoredLimitsOn
      hQuartic hSignedVolumeLimits
    let density (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hDensity F hF
    let uv (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hUV F hF
    let radiusBeforeBand (F : Family) (hF : Admissible F) :=
      min (min (packet8AtomicSupply_atOn hUVRadius F hF).choose
        (packet8AtomicSupply_atOn hShell F hF).choose)
        (min (min (packet8AtomicSupply_atOn hWard F hF).choose
          (uv F hF).choose_spec.choose_spec.2.2.choose)
          (min (packet8AtomicSupply_atOn hPlaneShell F hF).choose 1))
    (hMarkedBudget : ∀ F hF, Packet8C3OrdinaryHistoryMarkOn (I F hF) → ∃ band : ℝ, 0 < band ∧
      Packet8AtomicMarkedBudgetOn (I F hF) (density F hF).choose (min (radiusBeforeBand F hF) band)) →
    (hAnnular : Packet10AtomicAnnularOn I) →
    CoefficientRgTheorem := by
  intro hSelected I hCaps hDensity hPlane hWard hUV hSignedVolumeLimits
    hQuartic hUVRadius hShell hPlaneShell density uv radiusBeforeBand hMarkedBudget hAnnular
  exact coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_markedBudget_of_historyCappedSelection
    hBulk hL hksw hPrinted hDensity hUVRadius hWard hUV hSignedVolumeLimits hMarkedBudget hAnnular

end TiltedIsing.Impl.RG.Weak51
