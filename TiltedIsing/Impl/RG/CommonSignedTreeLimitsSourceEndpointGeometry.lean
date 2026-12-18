-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceEndpointTail
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeGeometry
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointGeometry
import Mathlib.Tactic

/-! # Invariance of the joint source endpoint cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

private theorem positionTreeCost_comp_perm {n : ℕ} (s : ℝ) (x : Fin n → Pt)
    (e : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    conditionalRGPositionTreeCost s (x ∘ e) G =
      conditionalRGPositionTreeCost s x (G.map e.toEmbedding) := by
  classical
  rw [initialEndpoint_positionTreeCost_eq, initialEndpoint_positionTreeCost_eq]
  trans ∑ k ∈ G.edgeFinset.map e.toEmbedding.sym2Map, initialEndpoint_scaledSym2Cost s x k
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro k _
    induction k using Sym2.inductionOn with
    | hf i j => rfl
  · apply Finset.sum_congr
    · ext k
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map]
      rw [SimpleGraph.edgeSet_map e.toEmbedding G]
      rfl
    · intro _ _
      rfl

/-- Relabeling the actual ordered vertices transports their spanning
trees bijectively with the same length, including repeated sites. -/
theorem item6_positionTreeLength_comp_perm {n : ℕ} (s : ℝ) (x : Fin n → Pt)
    (e : Equiv.Perm (Fin n)) :
    conditionalRGPositionTreeLength s (x ∘ e) = conditionalRGPositionTreeLength s x := by
  unfold conditionalRGPositionTreeLength
  congr 1
  ext c
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact ⟨G.map e.toEmbedding, (SimpleGraph.Iso.map e G).isTree_iff.mp hG,
      positionTreeCost_comp_perm s x e G⟩
  · rintro ⟨G, hG, rfl⟩
    refine ⟨G.map e.symm.toEmbedding, (SimpleGraph.Iso.map e.symm G).isTree_iff.mp hG, ?_⟩
    have h := positionTreeCost_comp_perm s (x ∘ e) e.symm G
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using h

private theorem append_comp_perm {n m : ℕ} (x : Fin n → Pt) (y : Fin m → Pt)
    (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin m)) :
    Fin.append (x ∘ e) (y ∘ f) =
      Fin.append x y ∘ ((finSumFinEquiv.symm.trans (Equiv.sumCongr e f)).trans finSumFinEquiv) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Function.comp_apply, Fin.append_left,
      Fin.append_right, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- The actual span of all field and source anchors is invariant under
independent permutations of either complete labelled word. -/
theorem item6_positionTreeLength_append_comp_perm {n m : ℕ} (s : ℝ)
    (x : Fin n → Pt) (y : Fin m → Pt) (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin m)) :
    conditionalRGPositionTreeLength s (Fin.append (x ∘ e) (y ∘ f)) =
      conditionalRGPositionTreeLength s (Fin.append x y) := by
  rw [append_comp_perm]
  exact item6_positionTreeLength_comp_perm _ _ _

/-- The simultaneous degree and range cutoff on the sourced endpoint.
The predicate tests all original source anchors before any allocation. -/
@[expose] noncomputable def sourceEndpointTruncate (U : PosWord → Raw) (s : ℝ) (N : ℕ) :
    PosWord → Raw :=
  fun e n a x =>
    if n ≤ N ∧ conditionalRGPositionTreeLength s
        (Fin.append x (anchor ∘ (e.1 :: e.2).get)) ≤ N then U e n a x else 0

/-- The cutoff respects the original alternating field order and color
support of every sourced endpoint coefficient. -/
theorem sourceEndpointTruncate_law_of_sourceLaw {U : PosWord → Raw}
    (hU : SourceLaw U) (s : ℝ) (N : ℕ) : SourceLaw (sourceEndpointTruncate U s N) := by
  intro e n a x
  refine ⟨fun σ => ?_, fun h => ?_⟩
  · have h : conditionalRGPositionTreeLength s (Fin.append (x ∘ σ) (anchor ∘ (e.1 :: e.2).get)) =
        conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ (e.1 :: e.2).get)) :=
      item6_positionTreeLength_append_comp_perm s x (anchor ∘ (e.1 :: e.2).get) σ (Equiv.refl _)
    simp only [sourceEndpointTruncate, h]
    split_ifs
    · exact (hU e n a x).1 σ
    · simp
  · simp only [sourceEndpointTruncate]
    split_ifs
    · exact (hU e n a x).2 h
    · rfl

private theorem treeLength_of_get_eq {m n : ℕ} (s : ℝ) (x : Fin n → Pt)
    (l : List CoefficientRgEdge) (e : Fin m → CoefficientRgEdge)
    (hm : l.length = m) (he : ∀ i : Fin l.length, l.get i = e (Fin.cast hm i)) :
    conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ l.get)) =
      conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e)) := by
  subst m
  have h : l.get = e := funext he
  rw [h]

private theorem posWord_treeLength_ofFn {m n : ℕ}
    (s : ℝ) (x : Fin n → Pt) (e : Fin (m + 1) → CoefficientRgEdge) :
    conditionalRGPositionTreeLength s
      (Fin.append x (anchor ∘ (e 0 :: List.ofFn (e ∘ Fin.succ)).get)) =
        conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e)) := by
  rw [show e 0 :: List.ofFn (e ∘ Fin.succ) = List.ofFn e from List.ofFn_succ.symm]
  exact treeLength_of_get_eq s x _ e List.length_ofFn (List.get_ofFn e)

private theorem append_translate {n m : ℕ} (x : Fin n → Pt) (y : Fin m → Pt) (t : Pt) :
    Fin.append (fun i => x i + t) (fun i => y i + t) =
      fun i => (Fin.append x y) i + t := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right]

/-- The cutoff keeps the full source-word symmetry, including repeated
source labels, because it tests the joint spanning-tree length. -/
theorem sourceEndpointTruncate_symmetry_of_sourceSymmetry {U : PosWord → Raw}
    (hU : KernelChart.sourceSymmetry U) (s : ℝ) (N : ℕ) :
    KernelChart.sourceSymmetry (sourceEndpointTruncate U s N) := by
  intro m e π
  funext n a x
  have h : conditionalRGPositionTreeLength s (Fin.append x ((anchor ∘ e) ∘ π)) =
      conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e)) :=
    item6_positionTreeLength_append_comp_perm s x (anchor ∘ e) (Equiv.refl _) π
  simp only [sourceEndpointTruncate, posWord_treeLength_ofFn, ← Function.comp_assoc, h]
  split_ifs
  · exact congrFun (congrFun (congrFun (hU m e π) n) a) x
  · rfl

/-- The cutoff is invariant under simultaneous field and source
translation, so it preserves the source kernel's shape and character. -/
theorem sourceEndpointTruncate_translation_of_sourceTranslation
    {p : Fin 2 → ℝ × ℝ} {U : PosWord → Raw} (hU : SourceTranslation p U) (s : ℝ) (N : ℕ) :
    SourceTranslation p (sourceEndpointTruncate U s N) := by
  intro m e f t hf n a x
  have hxy : anchor ∘ f = fun i => anchor (e i) + t :=
    funext fun i => (hf i).2
  simp only [sourceEndpointTruncate, posWord_treeLength_ofFn, hxy, ← Function.comp_apply (f := anchor),
    append_translate, item5_positionTreeLength_translate]
  split_ifs
  · exact hU m e f t hf n a x
  · simp

/-- The difference from the literal cutoff is exactly the tail on the
positive-word carrier used by the endpoint budget. -/
theorem sourceEndpointTruncate_difference (U : PosWord → Raw) (s : ℝ) (N : ℕ) :
    item5Difference (Item5Expansion.positiveWords U)
        (Item5Expansion.positiveWords (sourceEndpointTruncate U s N)) =
      sourceTruncationTail (Item5Expansion.positiveWords U) s N := by
  funext e n a x
  cases e with
  | nil => simp [item5Difference, Item5Expansion.positiveWords, sourceTruncationTail]
  | cons e es =>
    simp only [item5Difference, Item5Expansion.positiveWords, sourceEndpointTruncate,
      sourceTruncationTail]
    split_ifs <;> simp

end TiltedIsing.Impl.RG.Packet3
