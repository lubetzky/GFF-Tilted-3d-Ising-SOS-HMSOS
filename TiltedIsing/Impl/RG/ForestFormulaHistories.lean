-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaOrdered
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-!
# Finite ordered forest histories

The Taylor expansion at source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`] is expanded into an actual finite sum of
ordered edge histories. Histories only join different components. Their graph is
therefore a forest and no edge occurrence can repeat. Each summand is a nested
simplex integral; its continuity and integrability are proved before exchanging
the finite sums with integrals.
-/

public section

open Classical MvPolynomial MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V E : Type*} [Fintype E]

/-- All component-joining histories with at most `d` edges, including the empty
history. The starting graph need not be connected or acyclic. -/
@[expose] noncomputable def forestHistories (a b : E → V) :
    ℕ → SimpleGraph V → Finset (List E)
  | 0, _ => {[]}
  | d + 1, G => insert [] ((forestActiveEdges a b G).biUnion fun e =>
      (forestHistories a b d (forestJoinEdge a b G e)).image (List.cons e))

/-- The graph after adjoining all edges in the specified order. -/
@[expose] def forestHistoryGraph (a b : E → V) : SimpleGraph V → List E → SimpleGraph V
  | G, [] => G
  | G, e :: es => forestHistoryGraph a b (forestJoinEdge a b G e) es

/-- Each successive edge joins distinct components of the preceding graph. -/
@[expose] def ForestHistoryAdmissible (a b : E → V) : SimpleGraph V → List E → Prop
  | _, [] => True
  | G, e :: es => ¬ G.Reachable (a e) (b e) ∧
      ForestHistoryAdmissible a b (forestJoinEdge a b G e) es

theorem mem_forestHistories_iff (a b : E → V) (d : ℕ) (G : SimpleGraph V)
    (es : List E) : es ∈ forestHistories a b d G ↔
      es.length ≤ d ∧ ForestHistoryAdmissible a b G es := by
  induction d generalizing G es with
  | zero => cases es <;> simp [forestHistories, ForestHistoryAdmissible]
  | succ d ih =>
    cases es with
    | nil => simp [forestHistories, ForestHistoryAdmissible]
    | cons e es =>
      simp only [forestHistories, Finset.mem_insert,
        List.cons_ne_nil, false_or, Finset.mem_biUnion, Finset.mem_image,
        List.cons.injEq, mem_forestActiveEdges, ih,
        List.length_cons, Nat.add_le_add_iff_right, ForestHistoryAdmissible]
      constructor
      · rintro ⟨f, hf, xs, hxs, rfl, rfl⟩
        exact ⟨hxs.1, hf, hxs.2⟩
      · rintro ⟨hlen, he, hes⟩
        exact ⟨e, he, es, ⟨hlen, hes⟩, rfl, rfl⟩

omit [Fintype E] in
theorem forestHistoryGraph_le (a b : E → V) (G : SimpleGraph V) (es : List E) :
    G ≤ forestHistoryGraph a b G es := by
  induction es generalizing G with
  | nil => exact le_rfl
  | cons e es ih => exact le_trans le_sup_left (ih _)

theorem forestHistoryGraph_isAcyclic (a b : E → V) {G : SimpleGraph V}
    (hG : G.IsAcyclic) {es : List E} (hes : ForestHistoryAdmissible a b G es) :
    (forestHistoryGraph a b G es).IsAcyclic := by
  induction es generalizing G with
  | nil => exact hG
  | cons e es ih =>
    exact ih (forestJoinEdge_isAcyclic a b hG e
      ((mem_forestActiveEdges a b G e).mpr hes.1)) hes.2

omit [Fintype E] in
theorem forestHistoryAdmissible_not_reachable (a b : E → V) {G : SimpleGraph V}
    {es : List E} (hes : ForestHistoryAdmissible a b G es) {e : E} (he : e ∈ es) :
    ¬ G.Reachable (a e) (b e) := by
  induction es generalizing G with
  | nil => simp at he
  | cons f es ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact hes.1
    · exact fun hr => ih hes.2 he (hr.mono le_sup_left)

omit [Fintype E] in
theorem forestHistoryAdmissible_nodup (a b : E → V) {G : SimpleGraph V}
    {es : List E} (hes : ForestHistoryAdmissible a b G es) : es.Nodup := by
  induction es generalizing G with
  | nil => exact List.nodup_nil
  | cons e es ih =>
    refine List.nodup_cons.mpr ⟨?_, ih hes.2⟩
    intro he
    have hn := forestHistoryAdmissible_not_reachable a b hes.2 he
    have hne : a e ≠ b e := fun h => hes.1 (h ▸ SimpleGraph.Reachable.rfl)
    apply hn
    apply SimpleGraph.Adj.reachable
    exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)

/-- The contribution of an ordered history: successive integration parameters
decrease from `t` to zero, and the terminal evaluation sets all remaining
cross-component variables to zero. -/
@[expose] noncomputable def forestHistoryIntegral (a b : E → V) :
    List E → SimpleGraph V → (E → ℝ) → ℝ → MvPolynomial E ℝ → ℝ
  | [], G, q, _, p => eval (forestTaylorPoint (forestActiveEdges a b G) q 0) p
  | e :: es, G, q, t, p => ∫ s in (0 : ℝ)..t,
      forestHistoryIntegral a b es (forestJoinEdge a b G e)
        (forestTaylorPoint (forestActiveEdges a b G) q s) s (pderiv e p)

omit [Fintype E] in
lemma continuous_forestTaylorPoint (S : Finset E) :
    Continuous (fun z : (E → ℝ) × ℝ => forestTaylorPoint S z.1 z.2) := by
  apply continuous_pi
  intro e
  by_cases he : e ∈ S
  · simpa [forestTaylorPoint, he] using (continuous_snd : Continuous fun z : (E → ℝ) × ℝ => z.2)
  · simp only [forestTaylorPoint, ite_eq_right he]
    exact (continuous_apply e).comp continuous_fst

/-- Every ordered simplex contribution depends continuously on the frozen
coordinates and upper limit. No admissibility assumption is needed. -/
theorem forestHistoryIntegral_continuous (a b : E → V) (es : List E)
    (G : SimpleGraph V) (p : MvPolynomial E ℝ) :
    Continuous (fun z : (E → ℝ) × ℝ => forestHistoryIntegral a b es G z.1 z.2 p) := by
  induction es generalizing G p with
  | nil =>
    exact p.continuous_eval.comp ((continuous_forestTaylorPoint
      (forestActiveEdges a b G)).comp (continuous_fst.prodMk continuous_const))
  | cons e es ih =>
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (s := fun z : (E → ℝ) × ℝ => z.2) _ continuous_snd
    exact (ih (forestJoinEdge a b G e) (pderiv e p)).comp
      (((continuous_forestTaylorPoint (forestActiveEdges a b G)).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk continuous_snd)

theorem forestHistoryIntegral_intervalIntegrable (a b : E → V) (es : List E)
    (G : SimpleGraph V) (S : Finset E) (q : E → ℝ) (p : MvPolynomial E ℝ)
    (t : ℝ) : IntervalIntegrable (fun s =>
      forestHistoryIntegral a b es G (forestTaylorPoint S q s) s p) volume 0 t := by
  apply Continuous.intervalIntegrable
  exact (forestHistoryIntegral_continuous a b es G p).comp
    (((continuous_forestTaylorPoint S).comp
      (continuous_const.prodMk continuous_id)).prodMk continuous_id)

private lemma histories_cons_disjoint (a b : E → V) (d : ℕ) (G : SimpleGraph V) :
    Set.PairwiseDisjoint (↑(forestActiveEdges a b G)) (fun e =>
      (forestHistories a b d (forestJoinEdge a b G e)).image (List.cons e)) := by
  intro e _ f _ hef
  apply Finset.disjoint_left.mpr
  intro es he hf
  obtain ⟨xs, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨ys, _, hy⟩ := Finset.mem_image.mp hf
  exact hef (List.cons.inj hy).1.symm

/-- Expand the recursive Taylor expression as a finite sum over ordered forests.
The integral/sum exchange uses the continuity theorem above for each summand. -/
theorem orderedForestPolynomial_eq_sum_histories (a b : E → V) (d : ℕ)
    (G : SimpleGraph V) (q : E → ℝ) (t : ℝ) (p : MvPolynomial E ℝ) :
    orderedForestPolynomial a b d G q t p =
      ∑ es ∈ forestHistories a b d G, forestHistoryIntegral a b es G q t p := by
  induction d generalizing G q t p with
  | zero => simp [orderedForestPolynomial, forestHistories, forestHistoryIntegral]
  | succ d ih =>
    have hn : [] ∉ (forestActiveEdges a b G).biUnion (fun e =>
        (forestHistories a b d (forestJoinEdge a b G e)).image (List.cons e)) := by simp
    rw [forestHistories, Finset.sum_insert hn,
      Finset.sum_biUnion (histories_cons_disjoint a b d G)]
    simp only [forestHistoryIntegral, orderedForestPolynomial]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_image (fun _ _ _ _ h => List.cons.inj h |>.2)]
    simp only [forestHistoryIntegral]
    rw [← intervalIntegral.integral_finsetSum (fun es _ =>
      forestHistoryIntegral_intervalIntegrable a b es (forestJoinEdge a b G e)
        (forestActiveEdges a b G) q (pderiv e p) t)]
    apply intervalIntegral.integral_congr
    intro s _
    exact ih _ _ _ _

/-- The polynomial moment at all ones is a finite sum of ordered simplex
contributions. This is an intermediate statement, before the sectors of each
unordered forest are collected into its unit cube. -/
theorem polynomial_ordered_history_formula (a b : E → V) (hab : ∀ e, a e ≠ b e)
    (p : MvPolynomial E ℝ) :
    eval (fun _ => (1 : ℝ)) p =
      ∑ es ∈ forestHistories a b (Fintype.card E) ⊥,
        forestHistoryIntegral a b es ⊥ (fun _ => 0) 1 p := by
  rw [polynomial_ordered_forest_formula a b hab,
    orderedForestPolynomial_eq_sum_histories]

end TiltedIsing.Impl.RG
