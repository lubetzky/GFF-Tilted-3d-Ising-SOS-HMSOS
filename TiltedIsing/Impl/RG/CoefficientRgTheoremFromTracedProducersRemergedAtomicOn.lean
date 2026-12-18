-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StoppedRemergeProducerOn
public import TiltedIsing.Impl.RG.AtomicCovarianceOn
public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersOn
public import TiltedIsing.Impl.RG.StoppedRemergeQuarticOn
import TiltedIsing.Impl.RG.StoppedProducerExactCompactOmission
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyFromInputs
import TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChartGuardedCaps
import TiltedIsing.Impl.RG.GaussianUVYNativeCharacterComposition

/-! # Theorem 5.1 with compact stopped production and atomic consumer premises -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

local notation "r1Disc" => packet7C3NativeOneSourceComplexDisc_of_proposition10
local notation "w4Pair" => packet7W4_centeredPairMassLimit_of_proposition10_and_seedData

/-- A family estimate allowed to use R1 and W4 on its stopped member. -/
def Packet8AtomicSupplyOn {hPrinted : GMT17Proposition10Input}
    (I : ∀ F : Family, ∀ hF : Admissible F, Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hCaps : ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (packet10StoppedP188RemergeScaleCap (I F hF).hRun.support hPrinted).val)
    (claim : ∀ {F : Family} {hF : Admissible F},
      Packet10SectorLawStoppedProducerInputsForP8On F hF → Prop) : Prop :=
  ∀ F hF,
    let A := (I F hF).hRun
    let hCap := packet10StoppedP188RemergeScaleCap_spec (hCaps F hF)
    (type_of% ((r1Disc A.support.val A.support.property hPrinted).choose_spec.2
      A.selection.P hCap.2.1)) →
    (type_of% ((w4Pair A.support.val A.support.property hPrinted).choose_spec.2
      A.selection.P hCap.2.2)) →
    claim (I F hF)

theorem packet8AtomicSupply_atOn {hPrinted : GMT17Proposition10Input}
    {I : ∀ F : Family, ∀ hF : Admissible F, Packet10SectorLawStoppedProducerInputsForP8On F hF}
    {hCaps : ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (packet10StoppedP188RemergeScaleCap (I F hF).hRun.support hPrinted).val}
    {claim : ∀ {F : Family} {hF : Admissible F},
      Packet10SectorLawStoppedProducerInputsForP8On F hF → Prop}
    (h : Packet8AtomicSupplyOn I hCaps claim) (F : Family) (hF : Admissible F) :
    claim (I F hF) := by
  let A := (I F hF).hRun
  have hCap := packet10StoppedP188RemergeScaleCap_spec (hCaps F hF)
  exact h F hF
    ((r1Disc A.support.val A.support.property hPrinted).choose_spec.2 A.selection.P hCap.2.1)
    ((w4Pair A.support.val A.support.property hPrinted).choose_spec.2 A.selection.P hCap.2.2)

/-- The large-scale annular comparison on the exact stopped law. -/
def Packet10AtomicAnnularOn
    (I : ∀ F : Family, ∀ hF : Admissible F, Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  ∀ (F : Family) (hF : Admissible F), ∃ β₉ : ℝ,
    let Q := packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
      (I F hF).toPacket10SectorLawStoppedProducerInputsOn β₉
    ∀ β (hβ : Q.threshold ≤ β) (hb : β ∈ (F.D.slice β).betaRange)
      (x y : ℝ) (hx : (x, y) ∈ F.K),
      let ν := (Q.select β hβ hb x y hx).val
      ∃ B : CoefficientRgBulkSourceResponseData ν, Packet9AnnularLargeScaleComparisonInput ν B

/-- Recover the exact compact chart from the inputs, then select the
stopped run with the common GMT17 input, R1 and W4 cap. -/
theorem packet10_stoppedProducersForP8_of_approvedInputsOn
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      P.weights = s8PreparedWeightSet_exactChart F hF ∧ P.hRun.cutoff = 0 ∧
      P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val := by
  let sites : ℕ ≃ HexCoord := (Denumerable.eqv (ℤ × ℤ)).symm
  obtain ⟨D, hWeights, _⟩ := packet10_stoppedProducersOn_exactChart_of_approvedInputs
    F hF sites hL hP hBulk hBrouwer hPrinted hksw
  obtain ⟨P, start, hChart, hCutoff, hCap⟩ := packet10_stoppedProducersForP8_of_remergeChartOn
    hF D.toPacket10SectorLawChartInputsOn hWeights hL hP hBulk hBrouwer hPrinted 0
  have hExact := congrArg Packet10SectorLawChartInputsOn.weights hChart
  change P.weights = D.weights at hExact
  exact ⟨P, hExact.trans hWeights, hCutoff, hCap⟩

/-- Theorem 5.1 using compact slopes and the same stopped sector law.

| Premise | Content |
| --- | --- |
| `hP`, `hBulk`, `hL`, `hBrouwer`, `hksw`, `hPrinted` | External inputs |
| `hDensity` | selected density transfer |
| `hUVRadius` | tested UV terminal radius and limits |
| `hCorrected` | corrected run |
| `hSourceShell` | shell summability and stopped source germ |
| `hLattice` | lattice series, shell and UV reconstruction |
| `hShell` | tested four-source shell regularity |
| `hWard` | labelled Ward match |
| `hUV` | measured UV pair multiplier |
| `hPlane` | anchored labelled plane limits |
| `hRows` | marked row comparison for the contracted plane |
| `hAnnular` | large-scale annular comparison |
-/
theorem coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn
    (hP : HoneycombTorusParitySignInput) (hBulk : WeightedBulkLocalStatisticsInput)
    (hL : FreeLiquidLawExistenceInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withQuartic_of_approvedInputsOn hF hL hP hBulk hBrouwer hksw hPrinted
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    (hDensity : Packet8AtomicSupplyOn I hCaps (fun P => ∃ C, 0 < C ∧ Packet8AtomicDensityOn P C)) →
    (hUVRadius : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicUVRadiusOn P))) →
    (hCorrected : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicCorrectedOn P)) →
    (hSourceShell : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicBulkOn P)) →
    (hLattice : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicLatticeOn P)) →
    (hShell : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicShellOn P))) →
    (hWard : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicWardOn P))) →
    (hUV : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicUVOn P))) →
    (hPlane : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicPlaneOn P))) →
    let density (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hDensity F hF
    let radius (F : Family) (hF : Admissible F) :=
      min (min (packet8AtomicSupply_atOn hUVRadius F hF).choose
        (packet8AtomicSupply_atOn hShell F hF).choose)
        (min (min (packet8AtomicSupply_atOn hWard F hF).choose
          (packet8AtomicSupply_atOn hUV F hF).choose)
          (min (packet8AtomicSupply_atOn hPlane F hF).choose 1))
    (hRows : ∀ F hF, Packet8AtomicRowsOn (I F hF)
      (density F hF).choose (radius F hF)) →
    (hAnnular : Packet10AtomicAnnularOn I) →
    CoefficientRgTheorem := by
  intro hSelected I hCaps hDensity hUVRadius hCorrected hSourceShell hLattice
    hShell hWard hUV hPlane density radius hRows hAnnular
  refine coefficientRgTheorem_of_tracedWorkerProducers_forP8On_and_selectedDiagonalMass
    hP hL hBrouwer hPrinted I packet8UVYNativeCharacterReadout_of_step1 ?_ ?_ ?_
  · intro F hF
    let C := (density F hF).choose
    let r := radius F hF
    let uvt := packet8AtomicSupply_atOn hUVRadius F hF
    let shell := packet8AtomicSupply_atOn hShell F hF
    let ward := packet8AtomicSupply_atOn hWard F hF
    let uv := packet8AtomicSupply_atOn hUV F hF
    let plane := packet8AtomicSupply_atOn hPlane F hF
    have hr : 0 < r :=
      lt_min (lt_min uvt.choose_spec.1 shell.choose_spec.1)
        (lt_min (lt_min ward.choose_spec.1 uv.choose_spec.1)
          (lt_min plane.choose_spec.1 zero_lt_one))
    have hLeft : r ≤ min uvt.choose shell.choose := min_le_left _ _
    have hRight : r ≤ min (min ward.choose uv.choose) (min plane.choose 1) := min_le_right _ _
    have hMid : r ≤ min ward.choose uv.choose := hRight.trans (min_le_left _ _)
    have hEnd : r ≤ min plane.choose 1 := hRight.trans (min_le_right _ _)
    exact packet8NativeInputsForP8On_of_atomicEventually (I F hF) (C := C) (r := r)
        (density F hF).choose_spec.1 hr (hEnd.trans (min_le_right _ _))
        (packet8AtomicSupply_atOn hCorrected F hF) (hSelected F hF).choose_spec.2.2.2
        (density F hF).choose_spec.2 (packet8AtomicSupply_atOn hSourceShell F hF)
        (packet8AtomicSupply_atOn hLattice F hF)
        (shell.choose_spec.2 r hr (hLeft.trans (min_le_right _ _)))
        (uvt.choose_spec.2 r hr (hLeft.trans (min_le_left _ _)))
        (ward.choose_spec.2 r hr (hMid.trans (min_le_left _ _)))
        (uv.choose_spec.2 r hr (hMid.trans (min_le_right _ _)))
        (plane.choose_spec.2 r hr (hEnd.trans (min_le_left _ _))) (hRows F hF)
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

end TiltedIsing.Impl.RG.Weak51
