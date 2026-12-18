-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

/-! # A cost bound along paths of a graph

Let `d` be a real function on a set `Q`, and let each vertex `v` of a graph carry a subset `supp v`
of `Q`. Suppose that `d` moves by at most `len v` inside `supp v`, and that across each edge
`s(u, u')` there are points of `supp u` and `supp u'` between which `d` moves by at most `w s(u, u')`.
Then `d` moves by at most the sum of the vertex costs and the edge costs along a path joining two
vertices (`path_cost_bound`). This is the abstract form of the geometry lemma for native
histories (Plan B): the vertices are the primitives of a tree history and the edges
its selected lines.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3

variable {V Q : Type*} (G : SimpleGraph V) (supp : V → Set Q) (d : Q → ℝ) (len : V → ℝ)
  (w : Sym2 V → ℝ)

/-- Along a walk, a function that moves by at most the vertex costs inside each vertex set and the
edge costs across each edge moves by at most the sum of the costs of the walk. -/
theorem walk_cost_bound
    (hprim : ∀ v, ∀ z ∈ supp v, ∀ z' ∈ supp v, d z' ≤ d z + len v)
    (hstep : ∀ u u', G.Adj u u' → ∃ x ∈ supp u, ∃ x' ∈ supp u', d x' ≤ d x + w s(u, u'))
    {u v : V} (p : G.Walk u v) :
    ∀ s ∈ supp u, ∀ z ∈ supp v,
      d z ≤ d s + (p.support.map len).sum + (p.edges.map w).sum := by
  induction p with
  | nil =>
    intro s hs z hz
    simpa using hprim _ s hs z hz
  | @cons u u' v h q ih =>
    intro s hs z hz
    obtain ⟨x, hx, x', hx', hxx'⟩ := hstep u u' h
    have h1 := hprim u s hs x hx
    have h2 := ih x' hx' z hz
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
      List.sum_cons]
    linarith

/-- For two vertices joined by a path, the total cost is bounded by the sum of all vertex costs
and any common bound `W` of the edge costs summed over finite sets of edges. -/
theorem path_cost_bound [Fintype V] (hlen : ∀ v, 0 ≤ len v) (W : ℝ)
    (hW : ∀ F : Finset (Sym2 V), ∑ ε ∈ F, w ε ≤ W)
    (hprim : ∀ v, ∀ z ∈ supp v, ∀ z' ∈ supp v, d z' ≤ d z + len v)
    (hstep : ∀ u u', G.Adj u u' → ∃ x ∈ supp u, ∃ x' ∈ supp u', d x' ≤ d x + w s(u, u'))
    {u v : V} (hr : G.Reachable u v) :
    ∀ s ∈ supp u, ∀ z ∈ supp v, d z ≤ d s + ∑ v, len v + W := by
  intro s hs z hz
  obtain ⟨p⟩ := hr
  let q := p.toPath
  have h := walk_cost_bound G supp d len w hprim hstep q.1 s hs z hz
  have h1 : (q.1.support.map len).sum ≤ ∑ v, len v := by
    rw [← List.sum_toFinset len q.2.support_nodup]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hlen v
  have h2 : (q.1.edges.map w).sum ≤ W := by
    rw [← List.sum_toFinset w q.2.isTrail.edges_nodup]
    exact hW _
  linarith

end TiltedIsing.Impl.RG.Packet3
