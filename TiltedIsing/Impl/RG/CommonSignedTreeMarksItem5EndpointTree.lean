-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredDescent

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SpatialWord
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkSteiner
import Mathlib.Tactic

/-! # Spatial trees of initial endpoint occurrences

See the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The vertices are the ordered field
positions and all allocated source anchors. Coincident vertices keep their
original labels. Each undirected edge is recorded once.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The finite set of spanning-tree costs attains its infimum. -/
theorem exists_minimumEndpointTree {n : ℕ} (hn : 0 < n) (s : ℝ)
    (x : Fin n → Pt) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧
      conditionalRGPositionTreeLength s x = conditionalRGPositionTreeCost s x T := by
  let C := {r : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧
      r = conditionalRGPositionTreeCost s x T}
  have hfinite : Set.Finite C := by
    apply (((Set.toFinite {T : SimpleGraph (Fin n) | T.IsTree}).image
      (conditionalRGPositionTreeCost s x))).subset
    rintro _ ⟨T, hT, rfl⟩
    exact ⟨T, hT, rfl⟩
  obtain ⟨T, _, hT⟩ := (@SimpleGraph.connected_top (Fin n) ⟨⟨0, hn⟩⟩).exists_isTree_le
  have hnonempty : C.Nonempty := ⟨_, T, hT, rfl⟩
  exact hfinite.isCompact.sInf_mem hnonempty

/-- A minimizing tree for the endpoint's ordered positions. The empty
word of positions has no edges. -/
noncomputable def item5EndpointTree {n : ℕ} (s : ℝ) (x : Fin n → Pt) :
    SimpleGraph (Fin n) :=
  if hn : 0 < n then (exists_minimumEndpointTree hn s x).choose else ⊥

theorem item5EndpointTree_isTree {n : ℕ} (hn : 0 < n) (s : ℝ) (x : Fin n → Pt) :
    (item5EndpointTree s x).IsTree := by
  rw [item5EndpointTree, dite_eq_left hn]
  exact (exists_minimumEndpointTree hn s x).choose_spec.1

/-- Ordered vertices of an endpoint's internal tree, with each edge
oriented from its smaller slot index to its larger slot index. -/
noncomputable def item5EndpointTreeEdges {n : ℕ} (s : ℝ) (x : Fin n → Pt) :
    Finset (Fin n × Fin n) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter fun ij =>
    ij.1 < ij.2 ∧ (item5EndpointTree s x).Adj ij.1 ij.2

/-- Geometry of an initial endpoint, with allocated sources attached
at their anchors before the relative positions are summed. -/
def Item5RemainderSlot.endpointPositions (u : Item5RemainderSlot) :
    Fin (u.degree + u.word.length) → Pt :=
  Fin.append u.positions (fun i => anchor (u.word.get i))

/-- The internal links, listed by slot occurrence so that coincident
geometric links from different slots are still distinct. -/
noncomputable def Item5RemainderSlot.endpointLinks (u : Item5RemainderSlot) (s : ℝ) :
    List (Pt × Pt) :=
  (item5EndpointTreeEdges s u.endpointPositions).toList.map fun ij =>
    (u.endpointPositions ij.1, u.endpointPositions ij.2)

theorem item5EndpointTreeEdges_sum {n : ℕ} (s : ℝ) (x : Fin n → Pt) :
    (∑ ij ∈ item5EndpointTreeEdges s x, conditionalRGScaledEdgeLength s (x ij.1) (x ij.2)) =
      conditionalRGPositionTreeLength s x := by
  classical
  rw [item5EndpointTreeEdges, Finset.sum_filter, Finset.sum_product]
  change conditionalRGPositionTreeCost s x (item5EndpointTree s x) = _
  by_cases hn : 0 < n
  · rw [item5EndpointTree, dite_eq_left hn]
    exact (exists_minimumEndpointTree hn s x).choose_spec.2.symm
  · have hn' : n = 0 := by omega
    subst n
    rw [conditionalRGPositionTreeCost, Finset.univ_eq_empty, Finset.sum_empty]
    change 0 = sInf {r : ℝ | ∃ T : SimpleGraph (Fin 0), T.IsTree ∧ _}
    have hempty : {r : ℝ | ∃ T : SimpleGraph (Fin 0), T.IsTree ∧
        r = conditionalRGPositionTreeCost s x T} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro r ⟨T, hT, _⟩
      obtain ⟨i⟩ := hT.1.nonempty
      exact i.elim0
    rw [hempty, Real.sInf_empty]

/-- The entire internal tree costs exactly the exponential length
already present in the joint endpoint weight. -/
theorem Item5RemainderSlot.endpointLinks_sum (u : Item5RemainderSlot) (s : ℝ) :
    (∑ i : Fin (u.endpointLinks s).length,
      conditionalRGScaledEdgeLength s ((u.endpointLinks s).get i).1
        ((u.endpointLinks s).get i).2) =
      conditionalRGPositionTreeLength s u.endpointPositions := by
  classical
  rw [← List.sum_ofFn]
  change (List.ofFn ((fun e : Pt × Pt => conditionalRGScaledEdgeLength s e.1 e.2) ∘
    (u.endpointLinks s).get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]
  simp only [endpointLinks, List.map_map]
  rw [Finset.toList, Multiset.sum_map_toList]
  exact item5EndpointTreeEdges_sum s u.endpointPositions

end TiltedIsing.Impl.RG.Packet3
