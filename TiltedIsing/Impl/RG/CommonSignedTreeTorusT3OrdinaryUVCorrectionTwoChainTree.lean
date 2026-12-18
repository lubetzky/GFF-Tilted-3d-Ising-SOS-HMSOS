-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFullTree
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainOrder
import Mathlib.Tactic

/-! # The native Wick tree of the two-compensator white chain -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The original labels read in child order give the same permutation
whose sign appears in the full-tree vertex weight. -/
theorem physicalT3_fullCorrection_labels_concat {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) (e : Equiv.Perm (Fin N)) :
    List.ofFn (e * gaussianOccurrencePermutation _ a.partition) =
      ((Finset.univ : Finset (Fin r)).sort (· ≤ ·)).flatMap (fun i => (a.words i).map e) := by
  change List.ofFn (e ∘ gaussianOccurrencePermutation _ a.partition) = _
  rw [← List.map_ofFn, gaussianOccurrencePermutation_ofFn]
  exact List.map_flatMap (g := a.words)

/-- The chain begins at the quartic, goes through the first
compensator and ends at the second compensator. -/
@[expose] def whiteTwoCompensatorEdges : Finset (ForestPair (Fin 3)) :=
  {⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩}

/-- Moving the three children preserves the native spanning-tree
membership of the two prescribed contractions. -/
theorem physicalT3_whiteTwoCompensatorEdges_mem (σ : Equiv.Perm (Fin 3)) :
    firstTreeEdgeSetRelabel σ whiteTwoCompensatorEdges ∈ wickSpanningTrees := by
  apply (firstTreeEdgeSetRelabel_mem_iff σ _).mpr
  apply (firstTree_mem_wickSpanningTrees_iff _).mpr
  have he : forestEdgeSetGraph (fun e : ForestPair (Fin 3) => e.1.1)
      (fun e : ForestPair (Fin 3) => e.1.2) whiteTwoCompensatorEdges =
      SimpleGraph.pathGraph 3 := by
    ext i j
    rw [SimpleGraph.pathGraph_adj]
    change s(i,j) ∈ (forestEdgeSetGraph _ _ whiteTwoCompensatorEdges).edgeSet ↔ _
    rw [← SimpleGraph.mem_edgeFinset, forestEdgeSetGraph_edgeFinset]
    fin_cases i <;> fin_cases j <;> simp [whiteTwoCompensatorEdges]
  rw [he]
  exact SimpleGraph.isTree_pathGraph_add_one 2

end TiltedIsing.Impl.RG.Packet3
