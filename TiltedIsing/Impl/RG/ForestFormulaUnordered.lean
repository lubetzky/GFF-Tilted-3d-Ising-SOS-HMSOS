-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaFreeze
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Order independence of forest derivatives and graphs

Combinatorial infrastructure for collecting the ordered Taylor histories of
the proof of Theorem 5.10 [`thm:truncated_expectation_bound`] into unordered forests. The graph and iterated derivative depend only
on the forest edge set. All orderings of an acyclic, loopless, simple edge set
are admissible component-joining histories.
-/

public section

open Classical MvPolynomial
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V E : Type*} [Fintype E]

/-- Differentiate once in every edge occurrence, in the order of the list. -/
@[expose] noncomputable def forestHistoryDerivative (es : List E) (p : MvPolynomial E ℝ) :
    MvPolynomial E ℝ := es.foldl (fun q e => pderiv e q) p

omit [Fintype E] in
/-- Polynomial partial derivatives commute, so the history derivative is
independent of its ordering. -/
theorem forestHistoryDerivative_perm {es fs : List E} (hp : es.Perm fs)
    (p : MvPolynomial E ℝ) :
    forestHistoryDerivative es p = forestHistoryDerivative fs p := by
  exact hp.foldl_eq' (fun e _ f _ q => pderiv_comm f e q) p

omit [Fintype E] in
theorem forestHistoryGraph_eq_foldl (a b : E → V) (G : SimpleGraph V) (es : List E) :
    forestHistoryGraph a b G es = es.foldl (forestJoinEdge a b) G := by
  induction es generalizing G with
  | nil => rfl
  | cons e es ih => exact ih _

omit [Fintype E] in
/-- Adjoining the same edges in another order produces exactly the same graph. -/
theorem forestHistoryGraph_perm (a b : E → V) (G : SimpleGraph V)
    {es fs : List E} (hp : es.Perm fs) :
    forestHistoryGraph a b G es = forestHistoryGraph a b G fs := by
  simp only [forestHistoryGraph_eq_foldl]
  exact hp.foldl_eq' (fun e _ f _ H => by simp [forestJoinEdge, sup_assoc, sup_comm,
    sup_left_comm]) G

omit [Fintype E] in
/-- An acyclic terminal graph forces admissibility, when the starting graph is
disjoint from the listed edges and the edge labels have distinct unordered endpoints. -/
theorem forestHistoryAdmissible_of_isAcyclic (a b : E → V)
    (hab : ∀ e, a e ≠ b e) (hinj : Function.Injective (fun e => s(a e, b e)))
    (G : SimpleGraph V) (es : List E) (hnd : es.Nodup)
    (hdis : ∀ e ∈ es, ¬ G.Adj (a e) (b e))
    (hacyc : (forestHistoryGraph a b G es).IsAcyclic) :
    ForestHistoryAdmissible a b G es := by
  induction es generalizing G with
  | nil => trivial
  | cons e es ih =>
    have hpre : (forestJoinEdge a b G e).IsAcyclic :=
      hacyc.anti (forestHistoryGraph_le a b _ es)
    have hn : ¬ G.Reachable (a e) (b e) := by
      intro hr
      rcases (SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mp hpre).2 hr with heq | hadj
      · exact hab e heq
      · exact hdis e (List.mem_cons_self) hadj
    refine ⟨hn, ih _ hnd.of_cons ?_ hacyc⟩
    intro f hf hfa
    rcases hfa with hfa | hfa
    · exact hdis f (List.mem_cons_of_mem e hf) hfa
    · have hfe : s(a f, b f) = s(a e, b e) := by
        rcases (SimpleGraph.edge_adj _ _ _ _).mp hfa with ⟨hfa, _⟩
        rcases hfa with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp only [h₁, h₂]
        · simp only [h₁, h₂, Sym2.eq_swap]
      exact (List.nodup_cons.mp hnd).1 (hinj hfe ▸ hf)

/-- For an empty starting graph, ordered histories are exactly the lists of
distinct edges whose final graph is a forest. -/
theorem forestHistoryAdmissible_from_empty_iff (a b : E → V)
    (hab : ∀ e, a e ≠ b e) (hinj : Function.Injective (fun e => s(a e, b e)))
    (es : List E) :
    ForestHistoryAdmissible a b ⊥ es ↔
      es.Nodup ∧ (forestHistoryGraph a b ⊥ es).IsAcyclic := by
  constructor
  · intro hs
    exact ⟨forestHistoryAdmissible_nodup a b hs,
      forestHistoryGraph_isAcyclic a b SimpleGraph.isAcyclic_bot hs⟩
  · rintro ⟨hnd, hac⟩
    exact forestHistoryAdmissible_of_isAcyclic a b hab hinj ⊥ es hnd (by simp) hac

/-- Every permutation of a forest's edge list is a valid ordered history. -/
theorem forestHistoryAdmissible_perm (a b : E → V)
    (hab : ∀ e, a e ≠ b e) (hinj : Function.Injective (fun e => s(a e, b e)))
    {es fs : List E} (hp : es.Perm fs) :
    ForestHistoryAdmissible a b ⊥ es ↔ ForestHistoryAdmissible a b ⊥ fs := by
  rw [forestHistoryAdmissible_from_empty_iff a b hab hinj,
    forestHistoryAdmissible_from_empty_iff a b hab hinj,
    forestHistoryGraph_perm a b ⊥ hp, hp.nodup_iff]

/-- A node-independent polynomial forest derivative, once in each edge variable. -/
@[expose] noncomputable def forestDerivative (S : Finset E) (p : MvPolynomial E ℝ) :
    MvPolynomial E ℝ := forestHistoryDerivative S.toList p

omit [Fintype E] in
theorem forestHistoryDerivative_eq_finset {es : List E} (hnd : es.Nodup)
    (p : MvPolynomial E ℝ) :
    forestHistoryDerivative es p = forestDerivative es.toFinset p := by
  apply forestHistoryDerivative_perm
  exact (List.toFinset_toList hnd).symm

end TiltedIsing.Impl.RG
