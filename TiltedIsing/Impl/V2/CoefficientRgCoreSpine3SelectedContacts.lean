-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.V2.CoefficientRgCore
public import TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagEndToEndWiring
import all TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagEndToEndWiring
public import TiltedIsing.Impl.V2.CoefficientRgCoreSpine4ShortLagProbe

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory FiniteWindow.TwoRun Metric Set
open Packet3 Packet3.Item5PrescribedExpansion FiniteWindow
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap Topology
open TiltedIsing.V2

/-- The canonical ShortLag probe with the ordinary contacts supplied by
Proposition 10 on the selected support. -/
theorem coefficientRgCoreV2_of_shortLag_endToEnd_of_selectedContacts
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hBulk := weightedBulkLocalStatisticsInput_holds
    let hL := freeLiquidLawExistenceInput_holds
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    let densityRows := shortLagProbe_densityRowsAndClosed hksw hPrinted
    let hClosed := densityRows.2
    let hRows := densityRows.1
    let hDensity := packet8_atomicDensitySupply_on_shortLagCappedSelection
      hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall hClosed hRows
    let hAnchoredShell : ∀ F hF, ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∃ μ f, ∀ r : ℝ, 0 < r → r ≤ cap → Packet8AtomicAnchored D g r μ f :=
      PlaneContract.packet8_selectedShortLagFamily_anchoredShell hBulk hL hksw hPrinted
    let hS : ∀ F hF, SelectedTwoSourcePlane (I F hF) :=
      fun F hF => selectedTwoSourcePlane_of_anchoredShell (I F hF) (hAnchoredShell F hF)
    let hTerminalBound := fun F hF =>
      let caps := (hSelected F hF).choose_spec.2.2
      packet8Ward_selectedTerminalBound_of_remergeAndReceivingCaps (I F hF) hPrinted caps.1 caps.2.1
    let hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P) :=
      fun F hF _ _ => (hSelected F hF).choose_spec.2.2.2.2.1
    let hWard := wardSupply_onSelectedFamily_of_terminalBound hPrinted I hCaps
      (fun F hF => (hSelected F hF).choose_spec.2.2.2.1) hQuartic hS hTerminalBound
    let hUV : Packet8AtomicSupplyOn I hCaps (fun P =>
      ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ Packet8AtomicRadius (fun r => Packet8AtomicUVCommonDiscOn P r γ δ)) :=
      fun F hF _ _ => uvCommonDisc_of_twoSourcePlane (hS F hF)
    let hSignedVolumeLimits : ∀ F hF, Packet8AtomicMemberAnchoredLimitsOn (I F hF) :=
      fun F hF => (selectedLimits_of_twoSourcePlane (hS F hF)).1
    let hPlane : ∀ F hF, Packet8DerivativeFirstPlaneLimitsOn (I F hF) :=
      fun F hF =>
        let ⟨R, hR, cap, hc, hLimits⟩ := (selectedLimits_of_twoSourcePlane (hS F hF)).2
        ⟨R, hR, cap, hc, fun i g hg => (hLimits i g hg).1⟩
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
    let bandCap (F : Family) (hF : Admissible F) :=
      min Real.pi ((I F hF).hRun.selection.s.val / (I F hF).hRun.support.val)
    (hRouteBH3 : ∀ F hF, ShortLagRouteBH3On (I F hF) (density F hF).choose
      (min (radiusBeforeBand F hF) (min 1 (bandCap F hF)))) →
    (hCalibration : ∀ F hF,
      PlaneContract.Packet9RouteBSelectedLocalizedIncoming (I F hF).hRun.support.val →
      ShortLagProbeReferenceCalibrationOn (I F hF) (density F hF).choose) →
    CoefficientRgCoreV2 := by
  intro hBulk hL ε hε hsmall hSelected I hCaps densityRows hClosed hRows hDensity
    hAnchoredShell hS hTerminalBound hQuartic hWard hUV hSignedVolumeLimits hPlane
    hUVRadius hShell hPlaneShell density uv radiusBeforeBand bandCap hRouteBH3 hCalibration
  refine coefficientRgCoreV2_of_shortLag_endToEnd hksw hPrinted hRouteBH3 ?_ hCalibration
  intro F hF
  let sp := (I F hF).hRun.support
  exact PlaneContract.packet9RouteB_selectedOrdinaryContacts_of_proposition10
    sp.val sp.property hPrinted

end TiltedIsing.Impl.RG.Weak51

end
