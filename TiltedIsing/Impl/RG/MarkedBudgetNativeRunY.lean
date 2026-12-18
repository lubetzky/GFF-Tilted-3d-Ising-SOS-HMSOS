-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetItem5RouteB

/-! # Consumer adapter for the native item-five run -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG
open TiltedIsing.Impl.RG.Packet3
open scoped Topology
local notation "Z" => ℤ × ℤ

variable {F : Family} {β x y : ℝ}
variable {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights} {d : ℝ}

/-- The Fourier calibration on the consumer's test ball. identifies the
singleton remainder on its sampling band, so this contract does not ask for
equality of the untrimmed rows away from that band. -/
def Packet8NativeYBandCalibration (T : Packet8NativeTrajectoryAt hb hx w d)
    (Y : Item5PrescribedExpansion
      (physicalKernelChart (movingNativeChart T.outer) false)) (v : ℂ) (r : ℝ) : Prop :=
  ∀ j i t p, p ∈ Metric.ball 0 r →
    latticeMultiplier (fun z : Z => T.shellPair j ![(z, i), (0, t)]) p =
      latticeMultiplier (fun z : Z =>
        2 * (v * p180Item5Pair (Y.connectedOutput j) ![i, t] z)) p

/-- The band calibration and absolute summability give Route B's `hY` in
precisely the quantifier order consumed by `p180MarkedBudget_of_f54Runs`. -/
theorem p180Item5Read_of_nativeYBandCalibration
    (T : Packet8NativeTrajectoryAt hb hx w d) {r : ℝ}
    (Y : Item5PrescribedExpansion
      (physicalKernelChart (movingNativeChart T.outer) false)) (v : ℂ)
    (hcal : Packet8NativeYBandCalibration T Y v r)
    (habs : ∀ j i t p, p ∈ Metric.ball 0 r →
      Summable (fun z : Z => ‖heightTestPhase p (-z) *
        (2 * (v * p180Item5Pair (Y.connectedOutput j) ![i, t] z))‖)) :
    ∀ j i t p, p ∈ Metric.ball 0 r → ∀ b,
      HasSum (fun z : Z => heightTestPhase p (-z) * T.shellPair j ![(z, i), (0, t)]) b →
      p180Item5Read v Y j i t p b := by
  intro j i t p hp b hs
  have htargetSummable : Summable (fun z : Z =>
      heightTestPhase p (-z) * (2 * (v * p180Item5Pair (Y.connectedOutput j) ![i, t] z))) :=
    Summable.of_norm (habs j i t p hp)
  have htarget := htargetSummable.hasSum
  have hsum : (∑' z : Z, heightTestPhase p (-z) *
      (2 * (v * p180Item5Pair (Y.connectedOutput j) ![i, t] z))) = b := by
    calc
      _ = latticeMultiplier (fun z : Z =>
          2 * (v * p180Item5Pair (Y.connectedOutput j) ![i, t] z)) p := rfl
      _ = latticeMultiplier (fun z : Z => T.shellPair j ![(z, i), (0, t)]) p :=
        (hcal j i t p hp).symm
      _ = ∑' z : Z, heightTestPhase p (-z) * T.shellPair j ![(z, i), (0, t)] := rfl
      _ = b := hs.tsum_eq
  exact hsum ▸ htarget

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
