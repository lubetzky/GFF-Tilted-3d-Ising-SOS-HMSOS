-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartStoppedSeedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartStoppedRatios

/-! # Ordinary receiving bounds from the stopped local coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Transfer Weak51
open scoped ENNReal

/-- Both ordinary representatives have a common cap on the supplied
matched prefix. The strong UV seed pays sampling, and the quartic
entries of the local cap pay the causal normalization. -/
theorem nativePrepared_stoppedOrdinaryCaps_of_seedReserve_and_localCaps
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S κmax : ℝ, 0 < S ∧ 0 < κmax ∧
    ∀ (C : JetFlowConstants),
    @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C → C.κ ≤ κmax →
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d),
      T.support = support → T.scale.val ≤ S → T.IsMatched →
    ∀ (J : ℕ) (e : ℝ), 0 < e → e ≤ r →
    let D := T.native
    let A := movingNativeChart T.outer
    let V := T.compensated
    let s := infraredScale D.shell
    V.normAt (2 * C.κ) (2 * C.ρ) (s 0) ≤ ENNReal.ofReal e →
    (0 < J → SourceRGShellBounds D 0 (Real.sqrt 2 * C.κ) C.c₁ C.cΓ (T.shells 0)) →
    (∀ j ≤ J, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (T.shells j)) →
    (∀ j ≤ J, (T.prescription.localCoefficients j).magnitude ≤ e) →
    ∀ j ≤ J, (PhysicalT2BulkHistory.input A V j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (B * e) ∧
      (sourceRGSourceFreeInput D T.shells T.prescription V j).normAt C.κ C.ρ (s j) ≤
        ENNReal.ofReal (B * e) := by
  obtain ⟨S, r₁, _, hS, hr₁, _, hRatios⟩ :=
    prescription_stoppedRatios_le_of_localCaps support hsupport
  obtain ⟨κmax, hκmax, hOrdinary⟩ := nativePrepared_stoppedOrdinaryCaps_of_seedReserve
  refine ⟨S, κmax, hS, hκmax, ?_⟩
  intro C hC hκ
  obtain ⟨r₂, B, hr₂, hB, hCaps⟩ := hOrdinary C hC hκ
  refine ⟨min r₁ r₂, B, lt_min hr₁ hr₂, hB, ?_⟩
  intro F β x y hb hx w d T hSupport hScale hMatched J e he her D A V s hSeed hWide hShell hLocal
  have hNorm := hRatios T hSupport hScale J e he (her.trans (min_le_left _ _)) hLocal
  exact hCaps T hMatched J e he.le (her.trans (min_le_right _ _)) hSeed hWide hShell
    (fun j hj => (hNorm j hj).2) hLocal

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
