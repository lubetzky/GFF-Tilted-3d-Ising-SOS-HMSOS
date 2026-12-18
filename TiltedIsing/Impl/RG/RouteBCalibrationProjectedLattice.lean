-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBHigherBandCancellation
import TiltedIsing.Impl.RG.RouteBCalibrationProjectedZero

/-! # Signed lattice reads on the projected calibration run -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The two runs agree on the seed. At each positive shell the signed
sum of the removed rows vanishes on the tested band. -/
theorem packet9RouteB_projectedLatticeRead_of_cancel
    {G : KernelChart} (U : Item5PrescribedExpansion G) {m : ℕ}
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (lam : ℝ) (j : ℕ) {z : ℂ}
    (hFull : HasSum (testedContribution U A lam j) z)
    (hCancel : 0 < j → HasSum (fun e =>
      testedContribution U A lam j e - testedContribution U.withoutLocalMass A lam j e) 0) :
    HasSum (testedContribution U.withoutLocalMass A lam j) z := by
  cases j with
  | zero => exact U.withoutLocalMass_routeBAllOrder_hasSum_zero A lam hFull
  | succ j =>
    have h := hFull.sub (hCancel (Nat.zero_lt_succ j))
    rw [sub_zero] at h
    refine h.congr_fun fun e => ?_
    exact (sub_sub_cancel (testedContribution U A lam (j + 1) e)
      (testedContribution U.withoutLocalMass A lam (j + 1) e)).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
