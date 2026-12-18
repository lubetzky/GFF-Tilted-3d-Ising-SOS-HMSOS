-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBPhysicalShortLagReadout
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceStoppedRemergeShortLagInnerR0Cap

public import TiltedIsing.Impl.RG.RouteBPhysicalStoppedReadout

public import TiltedIsing.Impl.RG.StoppedRemergeShortLagInnerR0Cap

import Mathlib.Tactic.Tauto

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Packet3 FiniteWindow.TwoRun TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference.GMT17Printed

local instance traceRouteBPhysicalShortLagOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Trace selection variant of the declaration at `RouteBPhysicalShortLagReadout.lean`. -/
theorem packet9RouteBLatticeScalar_hasSum_on_shortLagSelection_forTrace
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
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    ∀ F hF, let P := I F hF
      Packet8AtomicEventuallyOn P (fun A _ =>
        ∀ (B₀ : HmsosCanonicalAnalyticBulkResponse)
          (hUV : ∀ E, (B₀.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E))
          (hShell : ∀ E j,
            (B₀.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j),
        let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
        ∀ (m : ℕ), 3 ≤ m + 1 → ∀ ε R S
          (a : Fin (m + 1) → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
          ∀ (k : ℕ+) (lam : ℝ), 0 < lam → ∀ j : ℕ,
          let test := packet9LatticeProfiles a k
          let Y := (packet8NativeRunYPhysical A.trajectory).routeBAllOrderScale lam
          HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
            ((m + 1).factorial : ℂ) * (((lam ^ (m + 1))⁻¹ : ℝ) : ℂ) *
              Y.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, test i (e i))
            (packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) test)) := by
  intro ε hε hsmall hSelected I F hF P
  have hSelectedData := (hSelected F hF).choose_spec
  have hCorrected : Packet8AtomicCorrectedOn P := by tauto
  have hNative : Packet9SelectedNativeSourceShellByEdgeSetOn P := by tauto
  obtain ⟨C, B, M, K, cPlanar, Cp, _, hM, _, _, hCp, _, hCaps, hDisc⟩ :=
    packet10_selectedShortLagFamily_causalFlowCapsWithRunningDisc_forTrace hBulk hL hksw hPrinted F hF
  exact packet9RouteBLatticeScalar_hasSum_on_stoppedTrace_of_runningDisc P C hM.le hCp
    hCorrected hCaps hDisc hNative

end TiltedIsing.Impl.RG.Weak51

end
