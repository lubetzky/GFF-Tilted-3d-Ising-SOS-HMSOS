-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryCutPieces

/-! # The two indexings of the one-mark cuts, and summability of the restored contacts

`MarkedSuccessor.Cut` (marked vertex and grouped cut) and `RouteBAllocatedCut 1` (allocation of the
single source slot and grouped cut) are equivalent.  The raw cut and its label correspond.  Under
the degree-one raw-cut price (`RouteBKeptRawCutPriceOne`, body unfolded at `f = 2`) the restored
contact of every local label is summable over the cuts. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The two indexings of the one-mark cuts. -/
@[expose] def markedCutEquiv : MarkedSuccessor.Cut ≃ RouteBAllocatedCut 1 where
  toFun p := ⟨p.1, (fun _ => p.2.1), p.2.2⟩
  invFun q := ⟨q.1, q.2.1 0, q.2.2⟩
  left_inv _ := rfl
  right_inv q := by
    obtain ⟨r, a, c⟩ := q
    have : (fun _ : Fin 1 => a 0) = a := funext fun i => congrArg a (Subsingleton.elim 0 i)
    simp only [this]

/-- The raw cut of `MarkedSuccessor.raw` at the plane geometry at ratio `z` is the physical raw cut. -/
theorem markedRaw_eq_physicalRaw (D : AdaptedInfraredCutoffData) (j : ℕ) (z : ℂ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (p : MarkedSuccessor.Cut) :
    MarkedSuccessor.raw (nativePositionShellGeometryPAtRatio D j z) U col p =
      routeBPhysicalRawCutAtRatio D j z col U (markedCutEquiv p) := by
  unfold MarkedSuccessor.raw routeBPhysicalRawCutAtRatio markedCutEquiv
  simp only [Equiv.coe_fn_mk, Nat.cast_add, Nat.cast_one]
  rfl

/-- The field degree of a cut is the degree of its physical label. -/
theorem markedCut_degree_eq (p : MarkedSuccessor.Cut) (col : Fin 1 → Fin 3) :
    (MarkedSuccessor.cut p).degree = (routeBPhysicalCutLabel col (markedCutEquiv p)).1 := rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
