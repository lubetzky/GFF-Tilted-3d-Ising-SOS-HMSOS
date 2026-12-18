-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOnNativeResponseAndSourceShell
public import TiltedIsing.Impl.RG.AtomicMarkedBudgetOn

/-! # Compact Route D with the weighted marked budget -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory FiniteWindow.TwoRun
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

/-- Compact Route D on one receiving-capped stopped run, with the band radius
intersected with the uniform shell, plane, Ward and UV test radii. The same
run supplies the quartic and corrected estimates and the native bulk response.

| Premise | Content |
| --- | --- |
| `hBulk`, `hL`, `hksw`, `hPrinted` | External inputs |
| `hDensity` | hypothesis |
| `hUVRadius` | hypothesis |
| `hAnnular` | hypothesis |
| `hSignedVolumeLimits` | hypothesis |
| `hWard` | hypothesis |
| `hUV` | hypothesis |
| `hMarkedBudget` | hypothesis |
-/
theorem coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_markedBudget_of_nativeResponse_and_signedVolumeLimits_and_lattice
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndSourceShell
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
    (hMarkedBudget : ∀ F hF, ∃ band : ℝ, 0 < band ∧
      Packet8AtomicMarkedBudgetOn (I F hF) (density F hF).choose (min (radiusBeforeBand F hF) band)) →
    (hAnnular : Packet10AtomicAnnularOn I) →
    CoefficientRgTheorem := by
  intro hSelected I hCaps hDensity hUVRadius
    hWard hUV hSignedVolumeLimits hQuartic hShell hPlane density uv radiusBeforeBand
    hMarkedBudget hAnnular
  refine coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_bandRows_of_nativeResponse_and_signedVolumeLimits_and_lattice
    hBulk hL hksw hPrinted hDensity hUVRadius hWard hUV hSignedVolumeLimits ?_ hAnnular
  intro F hF
  obtain ⟨band, hBand, hBudget⟩ := hMarkedBudget F hF
  have hRadius : 0 < radiusBeforeBand F hF :=
    lt_min
      (lt_min (packet8AtomicSupply_atOn hUVRadius F hF).choose_spec.1
        (packet8AtomicSupply_atOn hShell F hF).choose_spec.1)
      (lt_min
        (lt_min (packet8AtomicSupply_atOn hWard F hF).choose_spec.1
          (uv F hF).choose_spec.choose_spec.2.2.choose_spec.1)
        (lt_min (packet8AtomicSupply_atOn hPlane F hF).choose_spec.1 zero_lt_one))
  exact ⟨band, hBand, packet8AtomicBandRowsOn_of_markedBudget (lt_min hRadius hBand)
    (packet8AtomicLatticeOn_of_sourceShellSummabilityByEdgeSet (I F hF)
      (hSelected F hF).choose_spec.2.2.2.2.2.2.2) hBudget⟩

end TiltedIsing.Impl.RG.Weak51
