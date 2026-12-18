-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.FiniteWindowTransportedShellLimitsOnLeaf
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceFiniteWindowTransportedShellLimitsOnShortLag

public import TiltedIsing.Impl.RG.FiniteWindowTransportedShellLimitsOnShortLag

import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDFCompactOn

import Mathlib.Tactic

public section

open Filter Set TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference.GMT17Printed

open scoped Topology NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock

open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.Packet7R1

open FiniteWindow

/-- Trace selection variant of the declaration at `FiniteWindowTransportedShellLimitsOnLeaf.lean`. -/
theorem packet9StagedTransportedShellLimits_on_canonicalLeaf_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) (C : ℝ) :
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
    ∀ (F : Family) (hF : Admissible F),
    Packet8AtomicEventuallyOn (I F hF) fun A J =>
      let D := A.trajectory.native
      let R := packet7C3ReferenceDensityHistory D J.inverse _
        (packet8_stoppedReference_of_packet5On (I F hF)).radius_pos J.field_pos
      let u := R.coupling A.trajectory.quarticLimit
      ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched R C),
        let c := packet9ChiralityTransport D (Classical.choice hd).c
        Packet9StagedTransportedShellLimits D u c := by
  intro ε hε hsmall hSelected I F hF
  have h := on_selectedTrace_of_chartUniform (I F hF) C Packet9StagedTransportedShellLimits
    (by
      obtain ⟨d, hd, _, _, _, h⟩ :=
        packet9OccurrenceRowsM_and_transportedShellLimits_on_canonicalShortLag_forTrace hBulk hL hksw hPrinted F hF
      exact ⟨d, hd, fun i u hu c => ((h i u hu).2.2 c).1⟩)
  unfold Packet8AtomicEventuallyOn at h ⊢
  filter_upwards [h] with β₀ hβ₀
  intro hbase
  have h' := hβ₀ hbase
  unfold Packet8AtomicAtOn at h' ⊢
  dsimp only at h' ⊢
  intro β hβ hb x y hx hd
  exact h' β hβ hb x y hx (Classical.choice hd)

end TiltedIsing.Impl.RG.Weak51
