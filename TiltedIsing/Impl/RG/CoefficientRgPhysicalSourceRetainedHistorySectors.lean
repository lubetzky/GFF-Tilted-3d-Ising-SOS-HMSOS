-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedBilinear
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
import Mathlib.Tactic

/-! # Retained marked sectors of the connected contraction -/

public section

namespace TiltedIsing.Impl.RG

/-- In a branching Wick history a marked bilinear has an internal occurrence.
Consequently a complete marked degree of two gives zero or one retained
marked occurrences. A spanning tree with an ordinary endpoint has a line
incident on the marked vertex (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGBilinearHistory_contractedSlot
    {r q n : ℕ} (hr : 0 < r)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) :
    ∃ slot : Fin (q + q + n), a.owner slot = root ∧ slot.val < q + q := by
  classical
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨v, hv⟩ := (wickSpanningTrees_isTree h.1.property).preconnected.exists_adj_of_nontrivial
    root
  let e : G.edgeSet := ⟨s(root, v), hv⟩
  let E := jetKernelOneStepEdgeListEquiv h.1.val
  let k := E.symm e
  have he := jetKernelOneStep_history_embedding_endpoints h.1.val.toList a.blackVertex
    a.whiteVertex h.2.val (Finset.mem_filter.mp h.2.property).2 k
  have hpair :
      s(a.blackVertex (jetKernelOneStepHistoryBlackEmbedding h.2.val k),
        a.whiteVertex (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)) = s(root, v) :=
    he.trans (congrArg Subtype.val (E.apply_symm_apply e))
  rcases Sym2.eq_iff.mp hpair with ⟨hblack, _⟩ | ⟨_, hwhite⟩
  · let i := jetKernelOneStepHistoryBlackEmbedding h.2.val k
    refine ⟨sourceBlackBlock q n i, ?_, ?_⟩
    · exact hblack
    · change i.val < q + q
      have := i.isLt
      omega
  · let i := jetKernelOneStepHistoryWhiteEmbedding h.2.val k
    refine ⟨sourceWhiteBlock q n i, ?_, ?_⟩
    · exact hwhite
    · change q + i.val < q + q
      have := i.isLt
      omega

/-- A complete marked degree of two leaves three cases in the ordered
datum: two contracted legs, or a designated retained leg and an internal
leg in either order. This exhausts all branching histories
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGBilinearHistory_retention_cases
    {r q n : ℕ} (hr : 0 < r)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (order : Fin 2 ≃ Fin (a.words root).length) :
    let first := (a.words root).get (order 0)
    let second := (a.words root).get (order 1)
    (first.val < q + q ∧ second.val < q + q) ∨
      (first.val < q + q ∧ ∃ k, second = sourceRetainedBlock q n k) ∨
      (second.val < q + q ∧ ∃ k, first = sourceRetainedBlock q n k) := by
  intro first second
  obtain ⟨j, howner, hj⟩ := sourceRGBilinearHistory_contractedSlot hr a h root
  have hindex : ∃ i : Fin 2, (a.words root).get (order i) = j := by
    have getAt : (a.words root).get (howner ▸ a.wordSlot j) = j := by
      cases howner
      exact a.get_wordSlot j
    exact ⟨order.symm (howner ▸ a.wordSlot j), by rw [order.apply_symm_apply, getAt]⟩
  have hcases : first.val < q + q ∨ second.val < q + q := by
    obtain ⟨i, hi⟩ := hindex
    fin_cases i
    · left
      have he : first = j := hi
      rwa [he]
    · right
      have he : second = j := hi
      rwa [he]
  have hretained (i : Fin (q + q + n)) (hi : ¬ i.val < q + q) :
      ∃ k, i = sourceRetainedBlock q n k := by
    refine ⟨⟨i.val - (q + q), by
      have := i.isLt
      omega⟩, Fin.ext ?_⟩
    change i.val = q + q + (i.val - (q + q))
    omega
  rcases hcases with hf | hs
  · by_cases hs : second.val < q + q
    · exact Or.inl ⟨hf, hs⟩
    · exact Or.inr (Or.inl ⟨hf, hretained second hs⟩)
  · by_cases hf : first.val < q + q
    · exact Or.inl ⟨hf, hs⟩
    · exact Or.inr (Or.inr ⟨hs, hretained first hf⟩)

end TiltedIsing.Impl.RG
