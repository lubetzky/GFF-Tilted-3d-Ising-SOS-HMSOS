-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellRows
public import TiltedIsing.Impl.Reference.PositionShellPlacement
public import TiltedIsing.Impl.RG.DiracParityWickGraphs
import Mathlib.Tactic

/-! # The sum of the signed BBF histories is the connected Wick sum

Step (b1) of the plane readout, piece 1.  At fixed endpoint covariance, the signed history
densities `nativePositionHistoryDensity` summed over the compatible spanning-tree histories add up
to the Wick sign times the connected Wick graph sum.  The identity is algebraic: it does not use
the positions of the endpoints, so it applies pointwise in the vertex translations once the
positions are expressed in vertex coordinates. -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The signed BBF history densities of all compatible tree histories add up to the Wick sign
times the connected Wick graph sum of the endpoint covariance matrix. -/
theorem nativePositionHistoryDensity_sum_eq {s q t : ℕ}
    (A : GaussianOccurrenceFamily (Fin s) (q + q + t)) (C : Matrix (Fin q) (Fin q) ℂ) :
    ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        nativePositionHistoryDensity A C H.1.val H.2.val =
      A.wickSign * ∑ σ : Equiv.Perm (Fin q),
        if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
          gaussianMomentCoefficient C σ else 0 := by
  rw [← diracReplicaConnectedMoment_wick_graph_sum,
    gaussianReplicaConnectedMoment_signed_tree_expansion, Finset.mul_sum, Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort (wickSpanningTrees (V := Fin s))]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.mul_sum]
  refine (Finset.sum_coe_sort (compatibleContractionHistories T.val.toList A.blackVertex A.whiteVertex)
    (fun h => nativePositionHistoryDensity A C T.val (h : ContractionHistory q T.val.toList.length))).trans ?_
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold nativePositionHistoryDensity
  ring

end TiltedIsing.Impl.Reference.Packet7R1
