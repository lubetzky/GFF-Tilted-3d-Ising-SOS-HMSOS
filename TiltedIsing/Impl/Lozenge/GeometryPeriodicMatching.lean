-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicCycles

/-!
# Feedback edges for two-orientation matching counts

The proof of Lemma 3.9 [`lem:periodic-unions`] reduces the periodic matching count to one binary choice on
each cyclic component. The lemmas here prove the underlying finite graph
argument, including the fact that different cycles cannot overlap in a graph
of maximum degree two.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open SimpleGraph
open scoped symmDiff

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- A simple cycle saturates every ambient neighbour at its vertices when the
ambient degree is at most two (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem cycle_adj_iff_of_degree_le_two
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2)
    {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    {x : V} (hx : x ∈ p.toSubgraph.verts) (y : V) :
    p.toSubgraph.Adj x y ↔ G.Adj x y := by
  have hn := hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hx)
  have heq : p.toSubgraph.neighborSet x = G.neighborSet x :=
    Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x) (by rw [hn]; exact hdeg x)
  exact Set.ext_iff.mp heq y

/-- A cycle in a graph of maximum degree two is an entire connected component,
the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem cycle_spans_component_of_degree_le_two
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2)
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    p.toSubgraph.verts = (G.connectedComponentMk v).supp := by
  obtain ⟨c, hc⟩ := p.toSubgraph_connected.exists_verts_eq_connectedComponentSupp
    (fun x hx y hy => (cycle_adj_iff_of_degree_le_two hdeg hp hx y).mpr hy)
  have hv : v ∈ c.supp := by rw [← hc]; exact p.mem_verts_toSubgraph.mpr p.start_mem_support
  have heq : G.connectedComponentMk v = c := hv
  rwa [heq]

/-- Components carrying a cycle; isolated vertices and finite paths are
excluded. The predicate uses actual walks in the graph (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
def CyclicComponent (G : SimpleGraph V) (c : G.ConnectedComponent) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.toSubgraph.verts = c.supp

/-- The finite family of cyclic components of the remaining graph. -/
abbrev CyclicComponents (G : SimpleGraph V) := {c : G.ConnectedComponent // CyclicComponent G c}

/-- Every cyclic component contains an edge of an actual spanning cycle. -/
theorem feedbackEdge_exists (c : CyclicComponents G) :
    ∃ e : Sym2 V, ∃ (v : V) (p : G.Walk v v),
      p.IsCycle ∧ p.toSubgraph.verts = c.val.supp ∧ e ∈ p.edges := by
  obtain ⟨v, p, hp, hc⟩ := c.property
  have hn : p.edges ≠ [] := by simpa using hp.not_nil
  exact ⟨p.edges.head hn, v, p, hp, hc, List.head_mem hn⟩

/-- A chosen edge in each cyclic component (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
noncomputable def cycleFeedbackEdge (c : CyclicComponents G) : Sym2 V :=
  (feedbackEdge_exists c).choose

/-- The feedback edge belongs to every cycle spanning that component. -/
theorem cycleFeedbackEdge_mem
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2)
    (c : CyclicComponents G) {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) (hc : p.toSubgraph.verts = c.val.supp) :
    cycleFeedbackEdge c ∈ p.edges := by
  classical
  obtain ⟨u, q, hq, hqc, he⟩ := (feedbackEdge_exists c).choose_spec
  have hout : s((cycleFeedbackEdge c).out.1, (cycleFeedbackEdge c).out.2) =
      cycleFeedbackEdge c := (cycleFeedbackEdge c).out_eq
  change cycleFeedbackEdge c ∈ q.edges at he
  have hadj : q.toSubgraph.Adj (cycleFeedbackEdge c).out.1
      (cycleFeedbackEdge c).out.2 := by
    apply Subgraph.mem_edgeSet.mp
    simpa only [hout, Walk.edgeSet_toSubgraph, Walk.edgeSet, Set.mem_setOf_eq] using he
  have hx : (cycleFeedbackEdge c).out.1 ∈ p.toSubgraph.verts := by
    rw [hc, ← hqc]
    exact hadj.fst_mem
  have hpAdj := (cycle_adj_iff_of_degree_le_two hdeg hp hx _).mpr (q.toSubgraph.adj_sub hadj)
  have hm := Subgraph.mem_edgeSet.mpr hpAdj
  simpa only [hout, Walk.edgeSet_toSubgraph, Walk.edgeSet, Set.mem_setOf_eq] using hm

/-- A graph of maximum degree two becomes acyclic after one edge of each
cyclic component is deleted (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem delete_cycleFeedbackEdges_isAcyclic
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    (G.deleteEdges (Set.range (cycleFeedbackEdge (G := G)))).IsAcyclic := by
  intro v p hp
  let q := p.mapLe (G.deleteEdges_le _)
  have hq : q.IsCycle := hp.mapLe _
  have hc := cycle_spans_component_of_degree_le_two hdeg hq
  let c : CyclicComponents G := ⟨G.connectedComponentMk v, v, q, hq, hc⟩
  have hm := cycleFeedbackEdge_mem hdeg c hq hc
  have hm' : cycleFeedbackEdge c ∈ p.edges := by simpa [q] using hm
  have hout : s((cycleFeedbackEdge c).out.1, (cycleFeedbackEdge c).out.2) =
      cycleFeedbackEdge c := (cycleFeedbackEdge c).out_eq
  have he := p.adj_of_mem_edges (show s((cycleFeedbackEdge c).out.1,
      (cycleFeedbackEdge c).out.2) ∈ p.edges by simpa only [hout] using hm')
  have hnot : cycleFeedbackEdge c ∉ Set.range (cycleFeedbackEdge (G := G)) := by
    simpa only [hout] using (SimpleGraph.deleteEdges_adj.mp he).2
  exact hnot ⟨c, rfl⟩

/-- Perfect matchings in a finite acyclic graph are unique. This is the path
clause of the proof of Lemma 3.9 [`lem:periodic-unions`], without a connectedness restriction. -/
theorem perfectMatching_unique_of_isAcyclic (hG : G.IsAcyclic)
    (M N : G.Subgraph) (hM : M.IsPerfectMatching) (hN : N.IsPerfectMatching) : M = N := by
  classical
  let D := M.spanningCoe ∆ N.spanningCoe
  have hDG : D ≤ G := by
    intro x y h
    rcases h with h | h
    · exact M.adj_sub h.1
    · exact N.adj_sub h.1
  have hcycles : D.IsCycles := hM.symmDiff_isCycles hN
  have hbot : D = ⊥ := by
    ext x y
    constructor
    · intro hxy
      let c := D.connectedComponentMk x
      obtain ⟨p, hp, _⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
        (c := c) (v := x) (by rfl) ⟨y, hxy⟩
      exact (hG.anti hDG) p hp
    · exact False.elim
  apply Subgraph.ext
  · ext v
    simp [hM.2 v, hN.2 v]
  · funext x y
    apply propext
    have hd : ¬ D.Adj x y := by rw [hbot]; exact id
    change (M.Adj x y ↔ N.Adj x y)
    change ¬ ((M.Adj x y ∧ ¬ N.Adj x y) ∨ (N.Adj x y ∧ ¬ M.Adj x y)) at hd
    tauto

/-- The symmetric difference of perfect matchings vanishes whenever it is
acyclic. This isolates the standard endpoint-forcing argument. -/
theorem perfectMatching_eq_of_symmDiff_isAcyclic
    (M N : G.Subgraph) (hM : M.IsPerfectMatching) (hN : N.IsPerfectMatching)
    (hD : (M.spanningCoe ∆ N.spanningCoe).IsAcyclic) : M = N := by
  classical
  let D := M.spanningCoe ∆ N.spanningCoe
  have hcycles : D.IsCycles := hM.symmDiff_isCycles hN
  have hbot : D = ⊥ := by
    ext x y
    constructor
    · intro hxy
      obtain ⟨p, hp, _⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
        (c := D.connectedComponentMk x) (v := x) (by rfl) ⟨y, hxy⟩
      exact hD p hp
    · exact False.elim
  apply Subgraph.ext
  · ext v
    simp [hM.2 v, hN.2 v]
  · funext x y
    apply propext
    have hd : ¬ D.Adj x y := by rw [hbot]; exact id
    change ¬ ((M.Adj x y ∧ ¬ N.Adj x y) ∨ (N.Adj x y ∧ ¬ M.Adj x y)) at hd
    tauto

/-- One binary edge decision per cyclic component determines a perfect
matching. Path components contribute no independent decision (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem perfectMatching_eq_of_feedbackEdges
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2)
    (M N : G.Subgraph) (hM : M.IsPerfectMatching) (hN : N.IsPerfectMatching)
    (hsame : ∀ c : CyclicComponents G,
      cycleFeedbackEdge c ∈ M.edgeSet ↔ cycleFeedbackEdge c ∈ N.edgeSet) : M = N := by
  apply perfectMatching_eq_of_symmDiff_isAcyclic M N hM hN
  apply (delete_cycleFeedbackEdges_isAcyclic hdeg).anti
  intro x y h
  have hG : G.Adj x y := by
    rcases h with h | h
    · exact M.adj_sub h.1
    · exact N.adj_sub h.1
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨hG, ?_⟩
  rintro ⟨c, hc⟩
  have hs := hsame c
  rw [hc] at hs
  simp only [Subgraph.mem_edgeSet] at hs
  rcases h with h | h
  · exact h.2 (hs.mp h.1)
  · exact h.2 (hs.mpr h.1)

/-- The number of perfect matchings of a finite degree-two graph is at most
two to the number of its cyclic components, the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem perfectMatching_count_le_two_pow_cycles
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    Nat.card {M : G.Subgraph // M.IsPerfectMatching} ≤
      2 ^ Nat.card (CyclicComponents G) := by
  classical
  let f : {M : G.Subgraph // M.IsPerfectMatching} → (CyclicComponents G → Bool) :=
    fun M c => decide (cycleFeedbackEdge c ∈ M.val.edgeSet)
  have hf : Function.Injective f := by
    intro M N h
    apply Subtype.ext
    apply perfectMatching_eq_of_feedbackEdges hdeg M.val N.val M.property N.property
    intro c
    have he := congrFun h c
    simpa [f] using he
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective f hf

/-- Disjoint cyclic components cannot use more vertices than the whole graph.
This is the packing argument behind the `Cs/lam` estimate, the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem cyclicComponents_card_mul_le (lam : ℝ)
    (hlam : ∀ c : CyclicComponents G, lam ≤ (c.val.supp.ncard : ℝ)) :
    (Nat.card (CyclicComponents G) : ℝ) * lam ≤ Nat.card V := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite (CyclicComponents G)
  letI (c : CyclicComponents G) := Fintype.ofFinite c.val.supp
  have hinj : Function.Injective
      (fun x : (Σ c : CyclicComponents G, c.val.supp) => x.2.val) := by
    rintro ⟨c,x⟩ ⟨d,y⟩ h
    change x.val = y.val at h
    have hcd : c = d := by
      apply Subtype.ext
      have hc : G.connectedComponentMk x.val = c.val := x.property
      have hd : G.connectedComponentMk y.val = d.val := y.property
      rw [h] at hc
      exact hc.symm.trans hd
    subst d
    exact congrArg (Sigma.mk c) (Subtype.ext h)
  have hsum := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_sigma] at hsum
  have hreal : (∑ c : CyclicComponents G, (Fintype.card c.val.supp : ℝ)) ≤
      Fintype.card V := by exact_mod_cast hsum
  calc
    (Nat.card (CyclicComponents G) : ℝ) * lam = ∑ _c : CyclicComponents G, lam := by
      simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ c : CyclicComponents G, (Fintype.card c.val.supp : ℝ) := by
      apply Finset.sum_le_sum
      intro c _
      simpa [Set.ncard, Nat.card_eq_fintype_card] using hlam c
    _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using hreal

/-- Deleting one orientation leaves at most two quotient neighbours, including
when the quotient identifies some planar neighbours (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem quotientWithoutOrientation_ncard_neighborSet_le_two
    (L : AddSubgroup HexCoord) (o : Fin 3) (v : QuotientHexVertex L) :
    ((quotientWithoutOrientation L o).neighborSet v).ncard ≤ 2 := by
  classical
  let S := (Finset.univ.erase o).image (quotientNeighbor L v)
  have heq : (quotientWithoutOrientation L o).neighborSet v = (S : Set _) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, quotientWithoutOrientation,
      Finset.mem_coe, S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
  rw [heq, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

/-- The graph remaining on a class support after exceptional edges and their
endpoints have been removed, the proof of Lemma 3.9 [`lem:periodic-unions`]. The vertex set is arbitrary,
so this also includes deletions caused by every possible exceptional-edge choice. -/
def periodicRemainingGraph (n Θ₁ Θ₂ : ℕ+) (o : Fin 3)
    (S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    SimpleGraph {v // v ∈ S} :=
  (quotientWithoutOrientation (diagonalLattice n Θ₁ Θ₂) o).induce (S : Set _)

/-- The actual finite remaining graph has maximum degree two. -/
theorem periodicRemainingGraph_ncard_neighborSet_le_two
    (n Θ₁ Θ₂ : ℕ+) (o : Fin 3)
    (S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (v : {v // v ∈ S}) : ((periodicRemainingGraph n Θ₁ Θ₂ o S).neighborSet v).ncard ≤ 2 := by
  classical
  have hfinite : ((quotientWithoutOrientation (diagonalLattice n Θ₁ Θ₂) o).neighborSet v.val).Finite := by
    let F := (Finset.univ.erase o).image (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) v.val)
    apply F.finite_toSet.subset
    rintro w ⟨i, hi, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
  apply le_trans _ (quotientWithoutOrientation_ncard_neighborSet_le_two _ o v.val)
  exact Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hw => hw)
    Subtype.val_injective.injOn hfinite

/-- A simple cycle uses at most as many edges as vertices in its component.
The tail support of a simple cycle has no duplicates (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem cycle_length_le_component_ncard {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) (c : G.ConnectedComponent) (hc : p.toSubgraph.verts = c.supp) :
    p.length ≤ c.supp.ncard := by
  classical
  have hcard : p.support.tail.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, Walk.length_support]
    omega
  rw [← hcard, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard (ht := Set.toFinite _)
  intro w hw
  rw [← hc]
  apply p.mem_verts_toSubgraph.mpr
  exact List.mem_of_mem_tail (List.mem_toFinset.mp hw)

/-- Each cyclic component of the deleted class graph contains at least a
systole's worth of vertices. The injective subtype map sends its cycle to an
actual two-orientation quotient cycle (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem periodicRemainingGraph_component_size
    (n Θ₁ Θ₂ : ℕ+) (o : Fin 3)
    (S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (c : CyclicComponents (periodicRemainingGraph n Θ₁ Θ₂ o S)) :
    flatTorusSystole n Θ₁ Θ₂ ≤ (c.val.supp.ncard : ℝ) := by
  obtain ⟨v, p, hp, hc⟩ := c.property
  let f : periodicRemainingGraph n Θ₁ Θ₂ o S →g
      quotientWithoutOrientation (diagonalLattice n Θ₁ Θ₂) o :=
    ⟨Subtype.val, fun h => h⟩
  have hcycle : (p.map f).IsCycle := hp.map Subtype.val_injective
  have hl := quotientWithoutOrientation_cycle_length n Θ₁ Θ₂ o (p.map f) hcycle
  simp only [Walk.length_map] at hl
  exact hl.trans (by exact_mod_cast cycle_length_le_component_ncard hp c.val hc)

/-- The number of cyclic components in one remaining class graph is at most
its vertex budget divided by the torus systole, the proof of Lemma 3.9 [`lem:periodic-unions`]. The
multiplicative form remains valid without a positivity premise on the systole. -/
theorem periodicRemainingGraph_cycle_budget
    (n Θ₁ Θ₂ : ℕ+) (o : Fin 3)
    (S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    (Nat.card (CyclicComponents (periodicRemainingGraph n Θ₁ Θ₂ o S)) : ℝ) *
      flatTorusSystole n Θ₁ Θ₂ ≤ S.card := by
  simpa using cyclicComponents_card_mul_le (G := periodicRemainingGraph n Θ₁ Θ₂ o S)
    (flatTorusSystole n Θ₁ Θ₂) (periodicRemainingGraph_component_size n Θ₁ Θ₂ o S)

/-- The matching choices on an arbitrary remaining quotient class support
are bounded by one bit per cyclic component, the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem periodicRemainingGraph_matching_count
    (n Θ₁ Θ₂ : ℕ+) (o : Fin 3)
    (S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Nat.card {M : (periodicRemainingGraph n Θ₁ Θ₂ o S).Subgraph // M.IsPerfectMatching} ≤
      2 ^ Nat.card (CyclicComponents (periodicRemainingGraph n Θ₁ Θ₂ o S)) :=
  perfectMatching_count_le_two_pow_cycles
    (periodicRemainingGraph_ncard_neighborSet_le_two n Θ₁ Θ₂ o S)

/-- The total cycle budget and matching-choice cost for the six remaining
class supports, the proof of Lemma 3.9 [`lem:periodic-unions`]. This is the extra periodic factor after the
exceptional edges and their endpoints have been specified and deleted. -/
theorem periodicSixClasses_cycle_cost
    (n Θ₁ Θ₂ : ℕ+) (s : ℕ) (orientations : Fin 6 → Fin 3)
    (supports : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hbudget : (∑ i, ((supports i).card : ℝ)) ≤ 12 * s) :
    let k := ∑ i, Nat.card (CyclicComponents
      (periodicRemainingGraph n Θ₁ Θ₂ (orientations i) (supports i)))
    (k : ℝ) ≤ 12 * s / flatTorusSystole n Θ₁ Θ₂ ∧
      (Nat.card (∀ i : Fin 6,
        {M : (periodicRemainingGraph n Θ₁ Θ₂ (orientations i) (supports i)).Subgraph //
          M.IsPerfectMatching}) : ℝ) ≤
        (2 : ℝ) ^ (12 * s / flatTorusSystole n Θ₁ Θ₂) := by
  classical
  dsimp only
  have hsys := flatTorusSystole_pos n Θ₁ Θ₂
  have hk : ((∑ i, Nat.card (CyclicComponents
      (periodicRemainingGraph n Θ₁ Θ₂ (orientations i) (supports i)))) : ℝ) *
      flatTorusSystole n Θ₁ Θ₂ ≤ 12 * s := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun i _ =>
      periodicRemainingGraph_cycle_budget n Θ₁ Θ₂ (orientations i) (supports i))).trans hbudget
  have hk' : ((∑ i, Nat.card (CyclicComponents
      (periodicRemainingGraph n Θ₁ Θ₂ (orientations i) (supports i))) : ℕ) : ℝ) ≤
      12 * s / flatTorusSystole n Θ₁ Θ₂ := by
    simpa only [Nat.cast_sum] using (le_div_iff₀ hsys).mpr hk
  refine ⟨hk', ?_⟩
  have hcount : Nat.card (∀ i : Fin 6,
        {M : (periodicRemainingGraph n Θ₁ Θ₂ (orientations i) (supports i)).Subgraph //
          M.IsPerfectMatching}) ≤
      2 ^ (∑ i, Nat.card (CyclicComponents
        (periodicRemainingGraph n Θ₁ Θ₂ (orientations i) (supports i)))) := by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun i _ =>
      periodicRemainingGraph_matching_count n Θ₁ Θ₂ (orientations i) (supports i))
  have hcountR : (Nat.card (∀ i : Fin 6,
        {M : (periodicRemainingGraph n Θ₁ Θ₂ (orientations i) (supports i)).Subgraph //
          M.IsPerfectMatching}) : ℝ) ≤
      (2 : ℝ) ^ (∑ i, Nat.card (CyclicComponents
        (periodicRemainingGraph n Θ₁ Θ₂ (orientations i) (supports i)))) := by
    exact_mod_cast hcount
  exact hcountR.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk')

end TiltedIsing.Impl.Lozenge
