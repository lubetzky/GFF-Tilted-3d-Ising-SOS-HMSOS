-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaTaylor
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic

/-!
# Ordered polynomial forest expansion

An exact recursive ordered forest formula for the polynomial application at source
the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. Each branch joins two distinct components, freezes the newly connected
coordinates at the integration parameter, and differentiates in the chosen edge.
The nested bounds enforce decreasing edge parameters. The separate conversion to
unordered forests and cube integrals is not asserted in this module.
-/

public section

open Classical MvPolynomial MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V E : Type*} [Fintype E]

/-- The still unconnected pairs, indexed by the finite pair-variable carrier. -/
@[expose] noncomputable def forestActiveEdges (a b : E → V) (G : SimpleGraph V) : Finset E :=
  Finset.univ.filter fun e => ¬ G.Reachable (a e) (b e)

@[simp] lemma mem_forestActiveEdges (a b : E → V) (G : SimpleGraph V) (e : E) :
    e ∈ forestActiveEdges a b G ↔ ¬ G.Reachable (a e) (b e) := by
  simp [forestActiveEdges]

/-- Join the components containing the two endpoints of `e`. -/
@[expose] def forestJoinEdge (a b : E → V) (G : SimpleGraph V) (e : E) : SimpleGraph V :=
  G ⊔ SimpleGraph.edge (a e) (b e)

lemma forestActiveEdges_join_subset (a b : E → V) (G : SimpleGraph V) (e : E) :
    forestActiveEdges a b (forestJoinEdge a b G e) ⊆ forestActiveEdges a b G := by
  intro f hf
  simp only [mem_forestActiveEdges] at hf ⊢
  exact fun hr => hf (hr.mono le_sup_left)

lemma forestActiveEdges_join_card_lt (a b : E → V) (G : SimpleGraph V)
    (e : E) (he : e ∈ forestActiveEdges a b G) :
    (forestActiveEdges a b (forestJoinEdge a b G e)).card <
      (forestActiveEdges a b G).card := by
  have hne : a e ≠ b e := fun h => (mem_forestActiveEdges a b G e).mp he
    (h ▸ SimpleGraph.Reachable.rfl)
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨forestActiveEdges_join_subset a b G e, ?_⟩
  intro hEq
  have he' := hEq ▸ he
  have hadj : (forestJoinEdge a b G e).Adj (a e) (b e) :=
    by
      change G.Adj (a e) (b e) ∨ (SimpleGraph.edge (a e) (b e)).Adj (a e) (b e)
      exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  exact (mem_forestActiveEdges a b _ e).mp he' hadj.reachable

/-- Every edge chosen in the recursion preserves the forest property. -/
theorem forestJoinEdge_isAcyclic (a b : E → V) {G : SimpleGraph V}
    (hG : G.IsAcyclic) (e : E) (he : e ∈ forestActiveEdges a b G) :
    (forestJoinEdge a b G e).IsAcyclic :=
  SimpleGraph.IsAcyclic.sup_edge_of_not_reachable
    ((mem_forestActiveEdges a b G e).mp he) hG

omit [Fintype E] in
lemma forestTaylorPoint_freeze {S T : Finset E} (hTS : T ⊆ S) (q : E → ℝ) (s : ℝ) :
    forestTaylorPoint T (forestTaylorPoint S q s) s = forestTaylorPoint S q s := by
  funext e
  simp only [forestTaylorPoint]
  by_cases hT : e ∈ T
  · simp [hT, hTS hT]
  · simp [hT]

/-- Ordered forest Taylor expansion. Depth at least the number of active pairs is
sufficient; branches actually terminate earlier when no components can be joined.
At a branch, all newly connected pair variables acquire the current parameter. -/
@[expose] noncomputable def orderedForestPolynomial (a b : E → V) :
    ℕ → SimpleGraph V → (E → ℝ) → ℝ → MvPolynomial E ℝ → ℝ
  | 0, G, q, _, p => eval (forestTaylorPoint (forestActiveEdges a b G) q 0) p
  | d + 1, G, q, t, p =>
      eval (forestTaylorPoint (forestActiveEdges a b G) q 0) p +
        ∑ e ∈ forestActiveEdges a b G, ∫ s in (0 : ℝ)..t,
          orderedForestPolynomial a b d (forestJoinEdge a b G e)
            (forestTaylorPoint (forestActiveEdges a b G) q s) s (pderiv e p)

/-- Exact ordered forest formula for every polynomial. The recursion contains only
cross-component edges and thus only forests; no forest formula is assumed as a premise. -/
theorem orderedForestPolynomial_eq_eval (a b : E → V) (d : ℕ) (G : SimpleGraph V)
    (q : E → ℝ) (t : ℝ) (p : MvPolynomial E ℝ)
    (hd : (forestActiveEdges a b G).card ≤ d) :
    orderedForestPolynomial a b d G q t p =
      eval (forestTaylorPoint (forestActiveEdges a b G) q t) p := by
  induction d generalizing G q t p with
  | zero =>
    have hS : forestActiveEdges a b G = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    rw [orderedForestPolynomial]
    apply congrArg (fun x : E → ℝ => eval x p)
    funext e
    simp [hS, forestTaylorPoint]
  | succ d ih =>
    rw [orderedForestPolynomial]
    conv_rhs => rw [polynomial_forest_taylor_step p (forestActiveEdges a b G) q t]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [ih (forestJoinEdge a b G e) _ s (pderiv e p) (by
      have hlt := forestActiveEdges_join_card_lt a b G e he
      omega)]
    rw [forestTaylorPoint_freeze (forestActiveEdges_join_subset a b G e)]

/-- Starting from the empty graph evaluates the polynomial at all ones. Pair endpoints
must be distinct, exactly as for the unordered pair variables in the source formula. -/
theorem polynomial_ordered_forest_formula (a b : E → V) (hab : ∀ e, a e ≠ b e)
    (p : MvPolynomial E ℝ) :
    eval (fun _ => (1 : ℝ)) p =
      orderedForestPolynomial a b (Fintype.card E) ⊥ (fun _ => 0) 1 p := by
  have hS : forestActiveEdges a b (⊥ : SimpleGraph V) = Finset.univ := by
    ext e
    simp [forestActiveEdges, hab e]
  rw [orderedForestPolynomial_eq_eval a b (Fintype.card E) _ _ _ _ (by
    rw [hS]; exact le_rfl)]
  apply congrArg (fun x : E → ℝ => eval x p)
  funext e
  simp [hS, forestTaylorPoint]

end TiltedIsing.Impl.RG
