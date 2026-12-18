-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TiltedIsing.Impl.Combinatorics.BinomialEntropy
public import TiltedIsing.Impl.Lozenge.Honeycomb

import Mathlib.Tactic

/-!
# Sparse-orientation entropy for honeycomb matchings

The plane statements formalize Lemma 3.4 [`lem:sparse-entropy`]. A support is a finite set
of honeycomb vertices, and a pattern is a perfect matching of the induced honeycomb graph.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open scoped symmDiff

/-- Vertices belonging to a finite honeycomb support. -/
abbrev SupportVertex (V : Finset HexVertex) :=
  {v : HexVertex // v ∈ (V : Set HexVertex)}

/-- The finite honeycomb graph induced by a finite vertex support. -/
def inducedHoneycomb (V : Finset HexVertex) :
    SimpleGraph (SupportVertex V) :=
  honeycomb.induce (V : Set HexVertex)

/-- The two-orientation subgraph obtained by deleting one orientation from the honeycomb. -/
def honeycombWithoutOrientation (o : Fin 3) : SimpleGraph HexVertex where
  Adj v w := honeycomb.Adj v w ∧ edgeOrientation v w ≠ o
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hadj, hor⟩
    exact ⟨hadj.symm, by simpa [edgeOrientation_symm hadj] using hor⟩⟩
  loopless := ⟨by
    intro v h
    exact honeycomb.loopless.1 v h.1⟩

/-- An integer coordinate along each zigzag component after one honeycomb orientation is removed.
The two neighbors of any vertex in the remaining graph have consecutive ranks on opposite sides.
See the proof of Lemma 3.4 [`lem:sparse-entropy`]. -/
def zigzagRank (o : Fin 3) (v : HexVertex) : ℤ :=
  match o with
  | 0 => if v.2 then 2 * v.1.1 else 2 * v.1.1 - 1
  | 1 => if v.2 then -2 * v.1.2 else -2 * v.1.2 - 1
  | 2 => v.1.1 + v.1.2

/-- Neighbors remaining after deleting an orientation differ by one in zigzag rank. -/
theorem zigzagRank_adjacent {o : Fin 3} {v w : HexVertex}
    (h : (honeycombWithoutOrientation o).Adj v w) :
    zigzagRank o w = zigzagRank o v - 1 ∨ zigzagRank o w = zigzagRank o v + 1 := by
  change honeycomb.Adj v w ∧ edgeOrientation v w ≠ o at h
  rcases h with ⟨hadj, hor⟩
  rcases v with ⟨p, b⟩
  cases b
  · have hwhite : ∃ i : Fin 3, w = blackVertex (honeycombWhiteNeighborCoord p i) :=
      (honeycomb_adj_white_iff p w).1 hadj
    rcases hwhite with ⟨i, rfl⟩
    change edgeOrientation (whiteVertex p) (blackVertex _) ≠ o at hor
    rw [edgeOrientation_whiteNeighbor] at hor
    fin_cases o <;> fin_cases i <;>
      simp_all [zigzagRank, honeycombWhiteNeighborCoord, blackVertex] <;> omega
  · have hblack : ∃ i : Fin 3, w = whiteVertex (honeycombNeighborCoord p i) :=
      (honeycomb_adj_black_iff p w).1 hadj
    rcases hblack with ⟨i, rfl⟩
    change edgeOrientation (blackVertex p) (whiteVertex _) ≠ o at hor
    rw [edgeOrientation_blackNeighbor] at hor
    fin_cases o <;> fin_cases i <;>
      simp_all [zigzagRank, honeycombNeighborCoord, whiteVertex] <;> omega

/-- At a vertex of the two-orientation honeycomb graph, there is at most one lower-rank neighbor.
This is the endpoint-forcing property of the zigzag paths. -/
theorem zigzag_lower_neighbor_unique {o : Fin 3} {v w w' : HexVertex}
    (hw : (honeycombWithoutOrientation o).Adj v w)
    (hw' : (honeycombWithoutOrientation o).Adj v w')
    (hlo : zigzagRank o w = zigzagRank o v - 1)
    (hlo' : zigzagRank o w' = zigzagRank o v - 1) : w = w' := by
  rcases v with ⟨p, b⟩
  cases b
  · rcases (honeycomb_adj_white_iff p w).1 hw.1 with ⟨i, hi⟩
    rcases (honeycomb_adj_white_iff p w').1 hw'.1 with ⟨j, hj⟩
    subst w
    subst w'
    have hwo := hw.2
    have hwo' := hw'.2
    change edgeOrientation (whiteVertex p) (blackVertex _) ≠ o at hwo
    change edgeOrientation (whiteVertex p) (blackVertex _) ≠ o at hwo'
    rw [edgeOrientation_whiteNeighbor] at hwo
    rw [edgeOrientation_whiteNeighbor] at hwo'
    clear hw hw'
    fin_cases o <;> fin_cases i <;> fin_cases j <;>
      simp [zigzagRank, honeycombWhiteNeighborCoord, blackVertex] at * <;> omega
  · rcases (honeycomb_adj_black_iff p w).1 hw.1 with ⟨i, hi⟩
    rcases (honeycomb_adj_black_iff p w').1 hw'.1 with ⟨j, hj⟩
    subst w
    subst w'
    have hwo := hw.2
    have hwo' := hw'.2
    change edgeOrientation (blackVertex p) (whiteVertex _) ≠ o at hwo
    change edgeOrientation (blackVertex p) (whiteVertex _) ≠ o at hwo'
    rw [edgeOrientation_blackNeighbor] at hwo
    rw [edgeOrientation_blackNeighbor] at hwo'
    clear hw hw'
    fin_cases o <;> fin_cases i <;> fin_cases j <;>
      simp [zigzagRank, honeycombNeighborCoord, whiteVertex] at * <;> omega

/-- The two-orientation honeycomb graph is a disjoint union of paths, hence has no cycles. -/
theorem honeycombWithoutOrientation_isAcyclic (o : Fin 3) :
    (honeycombWithoutOrientation o).IsAcyclic := by
  intro v p hp
  let s := p.support.toFinset
  have hs : s.Nonempty := ⟨v, by simp [s]⟩
  obtain ⟨x, hx, hxmax⟩ := s.exists_max_image (zigzagRank o) hs
  have hxSupport : x ∈ p.support := by simpa [s] using hx
  have hdegree := hp.ncard_neighborSet_toSubgraph_eq_two hxSupport
  obtain ⟨y, z, hyz, hneighbors⟩ := Set.ncard_eq_two.mp hdegree
  have hyNeighbor : y ∈ p.toSubgraph.neighborSet x := by
    rw [hneighbors]
    simp [hyz]
  have hzNeighbor : z ∈ p.toSubgraph.neighborSet x := by
    rw [hneighbors]
    simp [hyz]
  have hyAdj : p.toSubgraph.Adj x y := by
    exact (SimpleGraph.Subgraph.mem_neighborSet _ _ _).mp hyNeighbor
  have hzAdj : p.toSubgraph.Adj x z := by
    exact (SimpleGraph.Subgraph.mem_neighborSet _ _ _).mp hzNeighbor
  have hyGraph : (honeycombWithoutOrientation o).Adj x y := p.toSubgraph.adj_sub hyAdj
  have hzGraph : (honeycombWithoutOrientation o).Adj x z := p.toSubgraph.adj_sub hzAdj
  have hySupport : y ∈ s := by
    simpa [s] using p.mem_verts_toSubgraph.mp hyAdj.snd_mem
  have hzSupport : z ∈ s := by
    simpa [s] using p.mem_verts_toSubgraph.mp hzAdj.snd_mem
  have hyRank : zigzagRank o y = zigzagRank o x - 1 := by
    rcases zigzagRank_adjacent hyGraph with h | h
    · exact h
    · have := hxmax y hySupport
      omega
  have hzRank : zigzagRank o z = zigzagRank o x - 1 := by
    rcases zigzagRank_adjacent hzGraph with h | h
    · exact h
    · have := hxmax z hzSupport
      omega
  exact hyz (zigzag_lower_neighbor_unique hyGraph hzGraph hyRank hzRank)

/-- If a finite graph consists of cycles and is also acyclic, it has no edges. -/
private theorem isCycles_eq_bot_of_isAcyclic {α : Type*} [Finite α] {G : SimpleGraph α}
    (hcycles : G.IsCycles) (hacyclic : G.IsAcyclic) : G = ⊥ := by
  ext v w
  by_cases hadj : G.Adj v w
  · let c : G.ConnectedComponent := G.connectedComponentMk v
    have hv : v ∈ c.supp := by simp [c]
    obtain ⟨p, hp, _⟩ :=
      hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv ⟨w, hadj⟩
    exact False.elim (hacyclic p hp)
  · simp [hadj]

/-- The edges of a perfect matching that have a given honeycomb orientation. -/
def matchingOrientationEdges {V : Finset HexVertex}
    (M : (inducedHoneycomb V).Subgraph) (o : Fin 3) : Set (Sym2 (SupportVertex V)) :=
  {e | e ∈ M.edgeSet ∧ ∃ v w, e = s(v, w) ∧ edgeOrientation v.1 w.1 = o}

/-- The black vertices of a finite support, represented in its induced graph. -/
def blackSupportVertices (V : Finset HexVertex) : Finset (SupportVertex V) :=
  V.attach.filter fun v => v.1.2 = true

/-- The black vertices whose matching edge has the specified orientation. -/
noncomputable def matchingOrientationBlackVertices {V : Finset HexVertex}
    (M : (inducedHoneycomb V).Subgraph) (o : Fin 3) : Finset (SupportVertex V) := by
  classical
  exact (blackSupportVertices V).filter fun b =>
    ∃ w : SupportVertex V, M.Adj b w ∧ edgeOrientation b.1 w.1 = o

/-- The number of black vertices in a finite support. -/
def blackVertexCount (V : Finset HexVertex) : ℕ := (blackSupportVertices V).card

/-- The finite set of perfect matchings on a support with at most `δ n` edges of orientation `o`.
The count of selected black vertices equals the count of selected matching edges because each black
vertex has a unique neighbor of orientation `o`. -/
noncomputable def sparsePerfectMatchings (V : Finset HexVertex) (o : Fin 3) (δ : ℝ) :
    Finset (inducedHoneycomb V).Subgraph := by
  classical
  letI : Fintype (SupportVertex V) := Fintype.ofFinset V (by intro v; rfl)
  exact Finset.univ.filter fun M =>
    M.IsPerfectMatching ∧
      (matchingOrientationBlackVertices M o).card ≤ δ * (blackVertexCount V : ℝ)

private theorem matchingOrientationEdges_subset_of_blackVertices_subset {V : Finset HexVertex}
    {o : Fin 3} {M N : (inducedHoneycomb V).Subgraph}
    (hBlack : matchingOrientationBlackVertices M o ⊆ matchingOrientationBlackVertices N o) :
    matchingOrientationEdges M o ⊆ matchingOrientationEdges N o := by
  classical
  rintro e ⟨he, v, w, rfl, hor⟩
  have hMAdj : M.Adj v w := SimpleGraph.Subgraph.mem_edgeSet.mp he
  have hAdj : honeycomb.Adj v.1 w.1 := by
    simpa [inducedHoneycomb] using M.adj_sub hMAdj
  by_cases hvBlack : v.1.2 = true
  · have hvEq : v.1 = blackVertex v.1.1 := by
      cases h : v.1 with
      | mk p b => cases b <;> simp_all [blackVertex]
    have hvSel : v ∈ matchingOrientationBlackVertices M o := by
      apply Finset.mem_filter.mpr
      constructor
      · simp [blackSupportVertices, hvBlack]
      · exact ⟨w, hMAdj, hor⟩
    have hvSelN : v ∈ matchingOrientationBlackVertices N o := by
      exact hBlack hvSel
    obtain ⟨w', hNAdj, hNOrient⟩ := (Finset.mem_filter.mp hvSelN).2
    have hNAdjGraph : honeycomb.Adj v.1 w'.1 := by
      simpa [inducedHoneycomb] using N.adj_sub hNAdj
    obtain ⟨w₀, hw₀, hwUnique⟩ := black_has_unique_neighbor_of_orientation v.1.1 o
    have hOriginal : honeycomb.Adj (blackVertex v.1.1) w.1 ∧
        edgeOrientation (blackVertex v.1.1) w.1 = o := by
      rw [← hvEq]
      exact ⟨hAdj, hor⟩
    have hNew : honeycomb.Adj (blackVertex v.1.1) w'.1 ∧
        edgeOrientation (blackVertex v.1.1) w'.1 = o := by
      rw [← hvEq]
      exact ⟨hNAdjGraph, hNOrient⟩
    have hwEq : w'.1 = w.1 :=
      (hwUnique w'.1 hNew).trans (hwUnique w.1 hOriginal).symm
    have hwSubEq : w' = w := Subtype.ext hwEq
    have hNAdj' : N.Adj v w := by
      rw [hwSubEq] at hNAdj
      exact hNAdj
    exact ⟨SimpleGraph.Subgraph.mem_edgeSet.mpr hNAdj', v, w, rfl, hor⟩
  · have hvEq : v.1 = whiteVertex v.1.1 := by
      cases h : v.1 with
      | mk p b => cases b <;> simp_all [whiteVertex]
    have hWhiteAdj : honeycomb.Adj (whiteVertex v.1.1) w.1 := by
      rw [← hvEq]
      exact hAdj
    obtain ⟨i, hwEqCoord⟩ := (honeycomb_adj_white_iff v.1.1 w.1).1 hWhiteAdj
    have hwBlack : w.1.2 = true := by rw [hwEqCoord]; rfl
    have hwEq : w.1 = blackVertex w.1.1 := by
      rw [hwEqCoord]
      rfl
    have hMAdjRev : M.Adj w v := hMAdj.symm
    have hOrientRev : edgeOrientation w.1 v.1 = o := by
      simpa [edgeOrientation_symm hAdj] using hor
    have hwSel : w ∈ matchingOrientationBlackVertices M o := by
      apply Finset.mem_filter.mpr
      constructor
      · simp [blackSupportVertices, hwBlack]
      · exact ⟨v, hMAdjRev, hOrientRev⟩
    have hwSelN : w ∈ matchingOrientationBlackVertices N o := by
      exact hBlack hwSel
    obtain ⟨w', hNAdj, hNOrient⟩ := (Finset.mem_filter.mp hwSelN).2
    have hNAdjGraph : honeycomb.Adj w.1 w'.1 := by
      simpa [inducedHoneycomb] using N.adj_sub hNAdj
    obtain ⟨w₀, hw₀, hwUnique⟩ := black_has_unique_neighbor_of_orientation w.1.1 o
    have hOriginal : honeycomb.Adj (blackVertex w.1.1) v.1 ∧
        edgeOrientation (blackVertex w.1.1) v.1 = o := by
      rw [← hwEq]
      exact ⟨hAdj.symm, hOrientRev⟩
    have hNew : honeycomb.Adj (blackVertex w.1.1) w'.1 ∧
        edgeOrientation (blackVertex w.1.1) w'.1 = o := by
      rw [← hwEq]
      exact ⟨hNAdjGraph, hNOrient⟩
    have hvEq' : w'.1 = v.1 :=
      (hwUnique w'.1 hNew).trans (hwUnique v.1 hOriginal).symm
    have hvSubEq : w' = v := Subtype.ext hvEq'
    have hNAdj' : N.Adj v w := by
      have hNAdjRev : N.Adj w v := by
        rw [hvSubEq] at hNAdj
        exact hNAdj
      exact hNAdjRev.symm
    exact ⟨SimpleGraph.Subgraph.mem_edgeSet.mpr hNAdj', v, w, rfl, hor⟩

private theorem matchingOrientationEdges_eq_of_blackVertices_eq {V : Finset HexVertex}
    {o : Fin 3} {M N : (inducedHoneycomb V).Subgraph}
    (hBlack : matchingOrientationBlackVertices M o = matchingOrientationBlackVertices N o) :
    matchingOrientationEdges M o = matchingOrientationEdges N o := by
  apply Set.Subset.antisymm
  · exact matchingOrientationEdges_subset_of_blackVertices_subset (by
      intro b hb
      rw [← hBlack]
      exact hb)
  · exact matchingOrientationEdges_subset_of_blackVertices_subset (by
      intro b hb
      rw [hBlack]
      exact hb)

/- The uniqueness theorem is placed before the counting argument so that the injection proof below
can use it. -/

/-- A perfect honeycomb matching of a finite support is determined by its edges of one
orientation (the proof of Lemma 3.4 [`lem:sparse-entropy`]). -/
theorem matching_determined_by_orientation (V : Finset HexVertex) (o : Fin 3)
    (M N : (inducedHoneycomb V).Subgraph)
    (hM : M.IsPerfectMatching) (hN : N.IsPerfectMatching)
    (hSame : matchingOrientationEdges M o = matchingOrientationEdges N o) :
    M.edgeSet = N.edgeSet := by
  classical
  let G₀ := (honeycombWithoutOrientation o).induce (V : Set HexVertex)
  have hG₀Acyclic : G₀.IsAcyclic := by
    exact (honeycombWithoutOrientation_isAcyclic o).induce (V : Set HexVertex)
  have hSub : (M.spanningCoe ∆ N.spanningCoe) ≤ G₀ := by
    intro x y h
    simp only [symmDiff_def, SimpleGraph.Subgraph.spanningCoe_adj] at h
    rcases h with ⟨hm, hn⟩ | ⟨hn, hm⟩
    · have horient : edgeOrientation x.1 y.1 ≠ o := by
        intro horient
        have hmem : s(x, y) ∈ matchingOrientationEdges M o := by
          exact ⟨SimpleGraph.Subgraph.mem_edgeSet.mpr hm, x, y, rfl, horient⟩
        rw [hSame] at hmem
        exact hn (SimpleGraph.Subgraph.mem_edgeSet.mp hmem.1)
      have hadj : honeycomb.Adj x.1 y.1 := by
        simpa [inducedHoneycomb] using M.adj_sub hm
      change (honeycombWithoutOrientation o).Adj x.1 y.1
      exact ⟨hadj, horient⟩
    · have horient : edgeOrientation x.1 y.1 ≠ o := by
        intro horient
        have hmem : s(x, y) ∈ matchingOrientationEdges N o := by
          exact ⟨SimpleGraph.Subgraph.mem_edgeSet.mpr hn, x, y, rfl, horient⟩
        rw [← hSame] at hmem
        exact hm (SimpleGraph.Subgraph.mem_edgeSet.mp hmem.1)
      have hadj : honeycomb.Adj x.1 y.1 := by
        simpa [inducedHoneycomb] using N.adj_sub hn
      change (honeycombWithoutOrientation o).Adj x.1 y.1
      exact ⟨hadj, horient⟩
  have hCycles : (M.spanningCoe ∆ N.spanningCoe).IsCycles :=
    hM.symmDiff_isCycles hN
  letI : Fintype {v : HexVertex // v ∈ (V : Set HexVertex)} :=
    Fintype.ofFinset V (by intro v; rfl)
  have hBot : M.spanningCoe ∆ N.spanningCoe = ⊥ :=
    isCycles_eq_bot_of_isAcyclic hCycles (hG₀Acyclic.anti hSub)
  have hGraphs : M.spanningCoe = N.spanningCoe := by
    ext x y
    constructor
    · intro hxy
      by_contra hnot
      have hsym : (M.spanningCoe ∆ N.spanningCoe).Adj x y := by
        change (M.spanningCoe.Adj x y ∧ ¬N.spanningCoe.Adj x y) ∨
          (N.spanningCoe.Adj x y ∧ ¬M.spanningCoe.Adj x y)
        exact Or.inl ⟨hxy, hnot⟩
      rw [hBot] at hsym
      exact hsym
    · intro hxy
      by_contra hnot
      have hsym : (M.spanningCoe ∆ N.spanningCoe).Adj x y := by
        change (M.spanningCoe.Adj x y ∧ ¬N.spanningCoe.Adj x y) ∨
          (N.spanningCoe.Adj x y ∧ ¬M.spanningCoe.Adj x y)
        exact Or.inr ⟨hxy, hnot⟩
      rw [hBot] at hsym
      exact hsym
  calc
    M.edgeSet = M.spanningCoe.edgeSet := M.edgeSet_spanningCoe.symm
    _ = N.spanningCoe.edgeSet := congrArg SimpleGraph.edgeSet hGraphs
    _ = N.edgeSet := N.edgeSet_spanningCoe

private theorem matching_eq_of_orientationBlackVertices_eq {V : Finset HexVertex}
    {o : Fin 3} {M N : (inducedHoneycomb V).Subgraph}
    (hM : M.IsPerfectMatching) (hN : N.IsPerfectMatching)
    (hBlack : matchingOrientationBlackVertices M o = matchingOrientationBlackVertices N o) :
    M = N := by
  have hEdges := matchingOrientationEdges_eq_of_blackVertices_eq hBlack
  have hEdgeSet := matching_determined_by_orientation V o M N hM hN hEdges
  apply SimpleGraph.Subgraph.ext
  · rw [hM.2.verts_eq_univ, hN.2.verts_eq_univ]
  · funext v w
    apply propext
    rw [← SimpleGraph.Subgraph.mem_edgeSet, hEdgeSet,
      SimpleGraph.Subgraph.mem_edgeSet]

/-- Subsets of size at most `m` in an `n`-element set, counted by the binomial sum. -/
private theorem card_powerset_filter_card_le {α : Type*} [DecidableEq α] (s : Finset α)
    (m : ℕ) (_hm : m ≤ s.card) :
    ((s.powerset).filter fun t => t.card ≤ m).card =
      ∑ j ∈ Finset.range (m + 1), s.card.choose j := by
  classical
  have hfilter :
      (s.powerset).filter (fun t => t.card ≤ m) =
        (Finset.range (m + 1)).disjiUnion (fun j => s.powersetCard j)
          (s.pairwise_disjoint_powersetCard.pairwiseDisjoint _) := by
    ext t
    constructor
    · intro ht
      rcases Finset.mem_filter.mp ht with ⟨ht, htCard⟩
      have hts := Finset.mem_powerset.mp ht
      refine Finset.mem_disjiUnion.mpr ⟨t.card, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_powersetCard.mpr ⟨hts, rfl⟩
    · intro ht
      rcases Finset.mem_disjiUnion.mp ht with ⟨j, hj, hjCard⟩
      have hjP := Finset.mem_powersetCard.mp hjCard
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr hjP.1, ?_⟩
      rw [hjP.2]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [hfilter, Finset.card_disjiUnion]
  simp [Finset.card_powersetCard]

/-- On a finite honeycomb support, the number of perfect matchings with at most `δ n` edges of a
specified orientation is bounded by `exp (2 δ log(1/δ) n)` (Lemma 3.4 [`lem:sparse-entropy`]). -/
theorem sparseEntropy_plane (δ : ℝ) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (V : Finset HexVertex) (o : Fin 3) :
    (sparsePerfectMatchings V o δ).card ≤
      Real.exp (2 * δ * Real.log (δ⁻¹) * (blackVertexCount V : ℝ)) := by
  classical
  letI : Fintype (SupportVertex V) := Fintype.ofFinset V (by intro v; rfl)
  let S := sparsePerfectMatchings V o δ
  let B := blackSupportVertices V
  let m := Nat.floor (δ * (blackVertexCount V : ℝ))
  let Q := (B.powerset).filter fun T => T.card ≤ m
  let f : (inducedHoneycomb V).Subgraph → Finset (SupportVertex V) :=
    fun M => matchingOrientationBlackVertices M o
  have hImage : S.image f ⊆ Q := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨M, hM, rfl⟩
    have hMprop := (Finset.mem_filter.mp hM).2
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    · exact Nat.le_floor hMprop.2
  have hInj : Set.InjOn f (S : Set (inducedHoneycomb V).Subgraph) := by
    intro M hM N hN hEq
    have hMprop := (Finset.mem_filter.mp hM).2
    have hNprop := (Finset.mem_filter.mp hN).2
    exact matching_eq_of_orientationBlackVertices_eq hMprop.1 hNprop.1 hEq
  have hCardImage : (S.image f).card = S.card := Finset.card_image_iff.mpr hInj
  have hmleReal : (m : ℝ) ≤ δ * (blackVertexCount V : ℝ) := by
    dsimp [m]
    exact Nat.floor_le (by positivity)
  have hmle : m ≤ blackVertexCount V := by
    have hmReal : (m : ℝ) ≤ (blackVertexCount V : ℝ) := by
      dsimp [m] at hmleReal ⊢
      nlinarith [hδhalf]
    exact_mod_cast hmReal
  have hQcard : (Q.card : ℝ) =
      TiltedIsing.Impl.binomialSum δ (blackVertexCount V) := by
    change ((B.powerset.filter (fun T => T.card ≤ m)).card : ℝ) = _
    rw [card_powerset_filter_card_le B m hmle]
    simp only [TiltedIsing.Impl.binomialSum]
    rw [show B.card = blackVertexCount V by rfl]
    simp only [m]
    norm_cast
  calc
    (S.card : ℝ) = (S.image f).card := by rw [hCardImage]
    _ ≤ Q.card := by exact_mod_cast Finset.card_le_card hImage
    _ = TiltedIsing.Impl.binomialSum δ (blackVertexCount V) := hQcard
    _ ≤ Real.exp (2 * δ * Real.log (δ⁻¹) * (blackVertexCount V : ℝ)) :=
      TiltedIsing.Impl.binomialEntropyBound δ (blackVertexCount V) hδ hδhalf

/-- A finite family of supports with at most `exp (η n)` choices carries at most
`exp ((η + 2 δ log(1/δ)) n)` support-labeled sparse matching patterns. Here patterns are counted
as pairs consisting of a support in `family` and a perfect matching of its induced honeycomb graph.
This is the plane family assertion of Lemma 3.4 [`lem:sparse-entropy`]; its torus clause is
not treated here. -/
theorem sparseEntropy_family_plane (δ : ℝ) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (η : ℝ) (n : ℕ) (family : Finset (Finset HexVertex)) (o : Fin 3)
    (hSupportSize : ∀ V ∈ family, blackVertexCount V = n)
    (hRootedChoices : (family.card : ℝ) ≤ Real.exp (η * (n : ℝ))) :
    (∑ V ∈ family, ((sparsePerfectMatchings V o δ).card : ℝ)) ≤
      Real.exp ((η + 2 * δ * Real.log (δ⁻¹)) * (n : ℝ)) := by
  have hEach : ∀ V ∈ family,
      ((sparsePerfectMatchings V o δ).card : ℝ) ≤
        Real.exp (2 * δ * Real.log (δ⁻¹) * (n : ℝ)) := by
    intro V hV
    have hPlane := sparseEntropy_plane δ hδ hδhalf V o
    rw [hSupportSize V hV] at hPlane
    exact hPlane
  calc
    (∑ V ∈ family, ((sparsePerfectMatchings V o δ).card : ℝ)) ≤
        ∑ V ∈ family, Real.exp (2 * δ * Real.log (δ⁻¹) * (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro V hV
      exact hEach V hV
    _ = (family.card : ℝ) *
        Real.exp (2 * δ * Real.log (δ⁻¹) * (n : ℝ)) := by simp
    _ ≤ Real.exp (η * (n : ℝ)) *
        Real.exp (2 * δ * Real.log (δ⁻¹) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hRootedChoices (Real.exp_nonneg _)
    _ = Real.exp ((η + 2 * δ * Real.log (δ⁻¹)) * (n : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring


end TiltedIsing.Impl.Lozenge
