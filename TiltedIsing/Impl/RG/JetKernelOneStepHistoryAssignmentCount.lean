-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistoryIncidence
import Mathlib.Tactic

/-!
# Compatible deletion histories counted by vertex capacities
 This connects the original recursive deletion
histories of the signed BBF formula to the incident-field assignment
count. Its capacities count original contracted occurrences, including
occurrences having identical physical data.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Every edge of a compatible history has precisely its prescribed
endpoints when both original occurrence embeddings are evaluated. -/
theorem jetKernelOneStep_history_embedding_endpoints
    {V : Type*} [Fintype V] [LinearOrder V]
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V)
    (h : ContractionHistory q es.length)
    (hc : ContractionHistoryCompatible es b w h) (k : Fin es.length) :
    s(b (jetKernelOneStepHistoryBlackEmbedding h k),
      w (jetKernelOneStepHistoryWhiteEmbedding h k)) =
      s((es.get k).val.1, (es.get k).val.2) := by
  have hh := (jetKernelOneStep_history_compatible_slots es b w h).mp hc
  have hz : k.val < (List.zipWith (fun i j => s(b i, w j))
      (contractionHistoryBlack h) (contractionHistoryWhite h)).length := by
    simpa only [List.length_zipWith, contractionHistoryBlack_length,
      contractionHistoryWhite_length, min_self] using k.isLt
  have hm : k.val < (es.map (fun e => s(e.val.1, e.val.2))).length := by
    simpa only [List.length_map] using k.isLt
  have he := congrArg (fun l : List (Sym2 V) => l[k.val]?) hh
  rw [List.getElem?_eq_getElem hz, List.getElem?_eq_getElem hm] at he
  simp only [List.getElem_zipWith, List.getElem_map, Option.some.injEq] at he
  simpa only [jetKernelOneStepHistoryBlackEmbedding, jetKernelOneStepHistoryWhiteEmbedding,
    Function.Embedding.coeFn_mk, List.get_eq_getElem, Fin.val_cast] using he

/-- The actual endpoint-compatible deletion-history carrier. -/
abbrev JetKernelOneStepCompatibleHistories
    {V : Type*} [Fintype V] [LinearOrder V]
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V) :=
  {h : ContractionHistory q es.length // h ∈ compatibleContractionHistories es b w}

/-- No permutation or color-orientation factor is introduced when a
history is sent to its original black/white assignments. -/
@[expose] def jetKernelOneStepHistoryPairedAssignment
    {V : Type*} [Fintype V] [LinearOrder V]
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V)
    (h : JetKernelOneStepCompatibleHistories es b w) :
    JetKernelOneStepPairedAssignment es.get b w :=
  ⟨(jetKernelOneStepHistoryBlackEmbedding h.val, jetKernelOneStepHistoryWhiteEmbedding h.val),
    jetKernelOneStep_history_embedding_endpoints es b w h.val
      (Finset.mem_filter.mp h.property).2⟩

/-- `es` is the actual ordered edge list and `b,w`
are the original contracted-slot owners. The left side counts precisely
`compatibleContractionHistories es b w`. Every incidence is assigned to
a distinct original occurrence at its endpoint; the right side is the
product of the local falling factorials. No counting bound is assumed. -/
theorem jetKernelOneStep_compatible_histories_card_bound
    {V : Type*} [Fintype V] [LinearOrder V]
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V) :
    (compatibleContractionHistories es b w).card ≤
      ∏ v, (Nat.card {j : Fin q ⊕ Fin q // Sum.elim b w j = v}).descFactorial
        (Nat.card {x : Fin es.length × Bool // jetKernelOneStepIncidenceVertex es.get x = v}) := by
  have hi : Function.Injective (jetKernelOneStepHistoryPairedAssignment es b w) := by
    intro h h' he
    apply Subtype.ext
    exact jetKernelOneStep_history_embeddings_injective (congrArg Subtype.val he)
  have h := (Nat.card_le_card_of_injective
    (jetKernelOneStepHistoryPairedAssignment es b w) hi).trans
    (jetKernelOneStep_paired_assignments_card_bound es.get b w)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h

end TiltedIsing.Impl.RG
