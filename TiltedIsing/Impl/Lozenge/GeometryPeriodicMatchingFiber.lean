-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicMatching
public import TiltedIsing.Impl.Lozenge.TorusPatternCount
public import TiltedIsing.Impl.Lozenge.TorusSectors
public import TiltedIsing.Impl.Lozenge.GeometryMatching

/-!
# Exceptional edges and periodic matching fibers

The exact matching-fiber injection behind the proof of Lemma 3.9 [`lem:periodic-unions`]. Exceptional
edges and cycle choices are counted together on the actual finite graph.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open SimpleGraph
open scoped symmDiff

/-- The exceptional-edge subset of an actual finite perfect matching
(the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
noncomputable def matchingExceptionalSelection {V : Type*} [Finite V]
    {G : SimpleGraph V} (E : Finset (Sym2 V))
    (M : {M : G.Subgraph // M.IsPerfectMatching}) : Finset (Sym2 V) := by
  classical
  exact E.filter (· ∈ M.val.edgeSet)

/-- Equal exceptional subsets and equal feedback-edge decisions determine
an actual perfect matching. Deleting exceptions may leave cycles, and
the decisions on those cycles are retained (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem perfectMatching_eq_of_exceptional_and_feedback {V : Type*} [Finite V]
    {G : SimpleGraph V} (E : Finset (Sym2 V))
    (hdeg : ∀ v, ((G.deleteEdges (E : Set _)).neighborSet v).ncard ≤ 2)
    (M N : {M : G.Subgraph // M.IsPerfectMatching})
    (hE : matchingExceptionalSelection E M = matchingExceptionalSelection E N)
    (hcycle : ∀ c : CyclicComponents (G.deleteEdges (E : Set _)),
      cycleFeedbackEdge c ∈ M.val.edgeSet ↔ cycleFeedbackEdge c ∈ N.val.edgeSet) : M = N := by
  classical
  apply Subtype.ext
  apply perfectMatching_eq_of_symmDiff_isAcyclic M.val N.val M.property N.property
  apply (delete_cycleFeedbackEdges_isAcyclic hdeg).anti
  intro x y hxy
  have hG : G.Adj x y := by
    rcases hxy with h | h
    · exact M.val.adj_sub h.1
    · exact N.val.adj_sub h.1
  have hex : s(x,y) ∉ E := by
    intro he
    have heq := Finset.ext_iff.mp hE s(x,y)
    simp only [matchingExceptionalSelection, Finset.mem_filter, he, true_and,
      Subgraph.mem_edgeSet] at heq
    rcases hxy with h | h
    · exact h.2 (heq.mp h.1)
    · exact h.2 (heq.mpr h.1)
  refine SimpleGraph.deleteEdges_adj.mpr
    ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hG, hex⟩, ?_⟩
  rintro ⟨c, hc⟩
  have hs := hcycle c
  rw [hc] at hs
  simp only [Subgraph.mem_edgeSet] at hs
  rcases hxy with h | h
  · exact h.2 (hs.mp h.1)
  · exact h.2 (hs.mpr h.1)

/-- A perfect matching with at most `m` exceptional edges. This counts
matchings themselves; exceptional sets are extracted, not supplied as
additional data (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
def ExceptionalBudgetMatchings {V : Type*} [Finite V]
    (G : SimpleGraph V) (E : Finset (Sym2 V)) (m : ℕ) :=
  {M : {M : G.Subgraph // M.IsPerfectMatching} //
    (matchingExceptionalSelection E M).card ≤ m}

/-- Exact exceptional subsets and one bit for each cycle form an
injective code on the finite matching family (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
noncomputable def exceptionalBudgetMatchingCode {V : Type*} [Finite V]
    {G : SimpleGraph V} (E : Finset (Sym2 V)) (m : ℕ)
    (M : ExceptionalBudgetMatchings G E m) :
    {F : Finset E // F.card ≤ m} × (CyclicComponents (G.deleteEdges (E : Set _)) → Bool) := by
  classical
  refine (⟨(matchingExceptionalSelection E M.val).subtype (· ∈ E), ?_⟩,
    fun c => decide (cycleFeedbackEdge c ∈ M.val.val.edgeSet))
  have heq : ((matchingExceptionalSelection E M.val).subtype (· ∈ E)).card =
      (matchingExceptionalSelection E M.val).card := by
    rw [Finset.card_subtype]
    congr 1
    exact Finset.filter_eq_self.mpr (fun e he => (Finset.mem_filter.mp he).1)
  rw [heq]
  exact M.property

/-- The exact matching code loses no edge, including on noncontractible
class supports. -/
theorem exceptionalBudgetMatchingCode_injective {V : Type*} [Finite V]
    {G : SimpleGraph V} (E : Finset (Sym2 V)) (m : ℕ)
    (hdeg : ∀ v, ((G.deleteEdges (E : Set _)).neighborSet v).ncard ≤ 2) :
    Function.Injective (exceptionalBudgetMatchingCode (G := G) E m) := by
  classical
  intro M N h
  apply Subtype.ext
  apply perfectMatching_eq_of_exceptional_and_feedback E hdeg M.val N.val
  · have hs := congrArg (fun z => z.1.val) h
    change (matchingExceptionalSelection E M.val).subtype (· ∈ E) =
      (matchingExceptionalSelection E N.val).subtype (· ∈ E) at hs
    ext e
    by_cases he : e ∈ E
    · have hh := Finset.ext_iff.mp hs ⟨e, he⟩
      simpa using hh
    · simp [matchingExceptionalSelection, he]
  · intro c
    have hh := congrFun (congrArg Prod.snd h) c
    simpa only [exceptionalBudgetMatchingCode, decide_eq_decide] using hh

/-- The binomial exceptional-edge count multiplies the actual cycle
fiber, rather than treating an unproved fiber bound as a hypothesis. -/
theorem exceptionalBudgetMatchings_card_le {V : Type*} [Finite V]
    {G : SimpleGraph V} (E : Finset (Sym2 V)) (m : ℕ)
    (hdeg : ∀ v, ((G.deleteEdges (E : Set _)).neighborSet v).ncard ≤ 2) :
    Nat.card (ExceptionalBudgetMatchings G E m) ≤
      (∑ j ∈ Finset.range (m + 1), E.card.choose j) *
        2 ^ Nat.card (CyclicComponents (G.deleteEdges (E : Set _))) := by
  classical
  letI := Fintype.ofFinite V
  have h := Nat.card_le_card_of_injective _ (exceptionalBudgetMatchingCode_injective E m hdeg)
  rw [Nat.card_prod, Nat.card_fun, show Nat.card Bool = 2 by simp] at h
  have hcount : Nat.card {F : Finset E // F.card ≤ m} =
      ∑ j ∈ Finset.range (m + 1), E.card.choose j := by
    simpa [SixUnionSmallSubsets] using sixUnionSmallSubsets_card E m
  rwa [hcount] at h

end TiltedIsing.Impl.Lozenge
