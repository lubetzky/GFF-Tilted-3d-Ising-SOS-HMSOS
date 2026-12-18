-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.SelectedShortLagAnchoredShell
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceSelectedShortLagOccurrenceFromRatioBall
public import TiltedIsing.Impl.V2.TraceFiniteWindowSignedShellRatioTransportedFromPassages

public import TiltedIsing.Impl.RG.SelectedShortLagOccurrenceFromRatioBall

import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTransportedFromPassages

import TiltedIsing.Impl.RG.InfraredAdaptedCutoffEstimates

public section

open scoped NNReal

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1

/-- Trace selection variant of the declaration at `SelectedShortLagAnchoredShell.lean`. -/
theorem packet8_selectedShortLagFamily_p267SharedRecurrence_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
        hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F) (_D₀ : AdaptedInfraredCutoffData),
      P267SharedRecurrence (hSelected F hF).choose.hRun.selection.P := by
  intro ε hε hsmall hSelected F hF D₀
  let P := (hSelected F hF).choose.hRun.selection.P
  have hUV := packet9UVPhysicalBall_on_vacuumPacket P
  obtain ⟨d, hd, Z, hCut, hPeriod, hNative, hTest⟩ :=
    packet9RatioPassagesShellBallAndUV_on_shortLag_forTrace hBulk hL hksw hPrinted F hF D₀
  refine packet8_selectedShortLagFamily_p267SharedRecurrence_of_physicalBall_and_ratioBall_forTrace
    hBulk hL hksw hPrinted F hF D₀ hUV ⟨d, hd, Z, hCut, hPeriod, hNative, ?_⟩
  intro i g hg J r hJ
  exact (hTest i g hg (by decide : 0 < (2 : ℕ)) J r hJ).1

/-- Trace selection variant of the declaration at `SelectedShortLagAnchoredShell.lean`. -/
theorem packet8_selectedShortLagFamily_anchoredShell_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
        hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    ∀ F hF, ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∃ μ f, ∀ r : ℝ, 0 < r → r ≤ cap → Packet8AtomicAnchored D g r μ f := by
  intro ε hε hsmall hSelected I F hF
  exact packet8_selectedAnchoredShell_of_p267SharedRecurrence (I F hF)
    (packet8_selectedShortLagFamily_p267SharedRecurrence_forTrace hBulk hL hksw hPrinted F hF
      honeycombAdaptedInfraredCutoffData)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
