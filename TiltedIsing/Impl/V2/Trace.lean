-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.TraceRouteD
public import TiltedIsing.Impl.V2.TraceShortLagDressing
import TiltedIsing.Impl.KSW.KSWTheorem1Proof
import TiltedIsing.Impl.V2.TraceCoefficientRgTheoremShortLagEndToEndProbe
import TiltedIsing.Impl.V2.TraceCoefficientRgTheoremShortLagReferenceCalibration
import TiltedIsing.Impl.V2.TraceCoefficientRgTheoremShortLagKeptGlue
import TiltedIsing.Impl.V2.TraceSelectedShortLagAnchoredShell
import TiltedIsing.Impl.V2.TraceRouteBProjectedBandReadCanonical
import TiltedIsing.Impl.V2.TraceAtomicDensityShortLagSupply
import all TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagEndToEndProbe

public section

namespace TiltedIsing.V2

open Filter MeasureTheory Set
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Brouwer
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Height
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open scoped ENNReal NNReal Topology

/-- The sector law, stopped source and height limits on a single short-lag
selection, conditional on the printed reference input. -/
theorem tracePackageV2_1_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) :
    TracePackageV2_1 := by
  let hPrinted := h12
  let hksw := TiltedIsing.KSWDraft.theorem1
  let hBulk := weightedBulkLocalStatisticsInput_holds
  let hL := freeLiquidLawExistenceInput_holds
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  let hε : 0 < ε := by dsimp [ε]; positivity
  let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
    dsimp [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  let hSelected (F : Family) (hF : Admissible F) :=
    traceShortLagPickV2_1_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
  let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
  let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
  let densityRows := shortLagProbe_densityRowsAndClosed_forTrace hksw hPrinted
  let hClosed := densityRows.2
  let hRows := densityRows.1
  let hDensity := packet8_atomicDensitySupply_on_shortLagCappedSelection_forTrace
    hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
    hksw hPrinted ε hε hsmall hClosed hRows
  let hAnchoredShell : ∀ F hF, ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
    ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
      let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
      ∃ μ f, ∀ r : ℝ, 0 < r → r ≤ cap → Packet8AtomicAnchored D g r μ f :=
    PlaneContract.packet8_selectedShortLagFamily_anchoredShell_forTrace hBulk hL hksw hPrinted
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
  have hRouteBH3 : ∀ F hF, ShortLagRouteBH3On (I F hF) (density F hF).choose
      (min (radiusBeforeBand F hF) (min 1 (bandCap F hF))) := by
    intro F hF
    let r := min (radiusBeforeBand F hF) (min 1 (bandCap F hF))
    exact shortLagRouteBH3On_of_compactF54 (I F hF) _ r
      ((hSelected F hF).choose_spec.2.2.2.2.1)
      (shortLagCompactF54At_on_of_approvedInputs_forTrace hksw hPrinted F hF r
        ((min_le_right ..).trans (min_le_left ..)))
  have hMarkedBudget : ∀ F hF, Packet8C3OrdinaryHistoryMarkOn (I F hF) →
      ∃ band : ℝ, 0 < band ∧ Packet8AtomicMarkedBudgetOn (I F hF)
        (density F hF).choose (min (radiusBeforeBand F hF) band) := by
    intro F hF _
    let band : ℝ := 1
    have hband : 0 < band := zero_lt_one
    have hRowsAt : ShortLagRouteBRows (I F hF) (density F hF).choose
        (min (radiusBeforeBand F hF) (min band (bandCap F hF))) := by
      exact shortLagRouteBRows_of_commonScale_forTrace hBulk hL hksw hPrinted F hF
        (density F hF).choose _ (hRouteBH3 F hF)
    have hRadius : 0 < radiusBeforeBand F hF := by
      exact lt_min
        (lt_min (packet8AtomicSupply_atOn hUVRadius F hF).choose_spec.1
          (packet8AtomicSupply_atOn hShell F hF).choose_spec.1)
        (lt_min
          (lt_min (packet8AtomicSupply_atOn hWard F hF).choose_spec.1
            (uv F hF).choose_spec.choose_spec.2.2.choose_spec.1)
          (lt_min (packet8AtomicSupply_atOn hPlaneShell F hF).choose_spec.1 zero_lt_one))
    have hcap : 0 < bandCap F hF :=
      lt_min Real.pi_pos (div_pos (I F hF).hRun.selection.s.property (I F hF).hRun.support.property)
    let b := min band (bandCap F hF)
    let r := min (radiusBeforeBand F hF) b
    have hrCap : r ≤ bandCap F hF := (min_le_right _ _).trans (min_le_right _ _)
    have hBandRead := packet8RouteBProjectedBandReadOn_of_shortLag_forTrace
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall (r := r)
      (hrCap.trans (min_le_left _ _)) (hrCap.trans (min_le_right _ _))
    exact ⟨b, lt_min hband hcap,
      shortLagMarkedBudget_of_rows (lt_min hRadius (lt_min hband hcap)) hRowsAt hBandRead⟩
  exact tracePackageV2_1_of_routeDStoppedInputs
    hPrinted ε hε hsmall I (fun F hF => (hSelected F hF).dressing)
    (fun F hF => (hSelected F hF).firstStep)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    hCaps
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    hDensity hAnchoredShell hTerminalBound hMarkedBudget
    (fun F hF hTerminal => by
      exact (shortLagProbe_referenceComponents_of_calibration_forTrace hBulk hL hksw hPrinted F hF
        (density F hF).choose hTerminal (shortLagProbe_referenceCalibration_of_approvedInputs_forTrace
          hBulk hL hksw hPrinted F hF (density F hF).choose)).toReferenceComponentsNear
        (density F hF).choose_spec.2)

end TiltedIsing.V2
