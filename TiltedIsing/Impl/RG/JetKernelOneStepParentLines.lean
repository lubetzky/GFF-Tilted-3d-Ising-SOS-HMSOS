-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistoryAssignmentCount
public import TiltedIsing.Impl.RG.JetKernelOneStepTreeWeights
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import Mathlib.Tactic

/-!
# Original selected occurrences on the rooted BBF lines

 The graph edge, its list position and its selected black
and white occurrence slots are identified before defining spatial rows.
The rooted edge correspondence is a bijection, so there is no extra
edge-order or orientation multiplicity.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The ordered forest-edge list enumerates the graph's actual edges. -/
@[expose] noncomputable def jetKernelOneStepEdgeListEquiv {r : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) :
    Fin S.toList.length ≃
      (forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
        (fun e => e.1.2) S).edgeSet := by
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) S
  let f : Fin S.toList.length → G.edgeSet := fun k =>
    ⟨s((S.toList.get k).val.1, (S.toList.get k).val.2), by
      apply SimpleGraph.mem_edgeFinset.mp
      rw [forestEdgeSetGraph_edgeFinset]
      exact Finset.mem_image.mpr ⟨S.toList.get k,
        Finset.mem_toList.mp (List.get_mem _ _), rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    exact S.nodup_toList.injective_get
      (forestPair_endpoints_injective (congrArg Subtype.val h))
  · intro e
    have he : e.val ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e.property
    rw [forestEdgeSetGraph_edgeFinset] at he
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp he
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr ha)
    refine ⟨k, Subtype.ext ?_⟩
    change s((S.toList.get k).val.1, (S.toList.get k).val.2) = e.val
    rw [hk]
    exact hae

/-- The actual parent line's position in the original BBF edge list. -/
@[expose] noncomputable def jetKernelOneStepParentLineIndex {r : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (root : Fin (r + 1)) :
    {v : Fin (r + 1) // v ≠ root} ≃ Fin S.toList.length :=
  (Equiv.ofBijective _ (renormalizedAnchorParentEdge_bijective _
    (wickSpanningTrees_isTree hS) root)).trans (jetKernelOneStepEdgeListEquiv S).symm

/-- The history selects original black and white slots;
the parent-line index selects the same geometric edge in its original
list order. The equality identifies both endpoints, permitting the
black endpoint to be either the parent or the child. -/
theorem jetKernelOneStep_parent_line_endpoints {r q : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (root : Fin (r + 1)) (b w : Fin q → Fin (r + 1))
    (h : JetKernelOneStepCompatibleHistories S.toList b w)
    (v : {v : Fin (r + 1) // v ≠ root}) :
    let k := jetKernelOneStepParentLineIndex S hS root v
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) S
    s(b (jetKernelOneStepHistoryBlackEmbedding h.val k),
      w (jetKernelOneStepHistoryWhiteEmbedding h.val k)) =
        s(v.val, renormalizedAnchorParent G (wickSpanningTrees_isTree hS).connected root v) := by
  dsimp only
  have hh := jetKernelOneStep_history_embedding_endpoints S.toList b w h.val
    (Finset.mem_filter.mp h.property).2 (jetKernelOneStepParentLineIndex S hS root v)
  apply hh.trans
  have he := (jetKernelOneStepEdgeListEquiv S).apply_symm_apply
    (renormalizedAnchorParentEdge _ (wickSpanningTrees_isTree hS).connected root v)
  exact congrArg Subtype.val he

/-- The left side is the weighted absolute product of
the actual history-selected covariance entries. The right side is its
exact product in the parent-edge coordinates used by the spatial norm.
No covariance bound or spatial summation is used for this identity. -/
theorem jetKernelOneStep_parent_row_product {r q : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (root : Fin (r + 1)) (h : ContractionHistory q S.toList.length)
    (C : Matrix (Fin q) (Fin q) ℂ) (w : Fin S.toList.length → ℝ) :
    ‖contractionCovarianceProduct C h‖ * (∏ k, w k) =
      ∏ v : {v : Fin (r + 1) // v ≠ root},
        ‖C (jetKernelOneStepHistoryBlackEmbedding h (jetKernelOneStepParentLineIndex S hS root v))
          (jetKernelOneStepHistoryWhiteEmbedding h (jetKernelOneStepParentLineIndex S hS root v))‖ *
            w (jetKernelOneStepParentLineIndex S hS root v) := by
  rw [jetKernelOneStep_history_row_product]
  exact (Equiv.prod_comp (jetKernelOneStepParentLineIndex S hS root)
    (fun k => ‖C (jetKernelOneStepHistoryBlackEmbedding h k)
      (jetKernelOneStepHistoryWhiteEmbedding h k)‖ * w k)).symm

end TiltedIsing.Impl.RG
