-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.SparseEntropy
public import TiltedIsing.Impl.Lozenge.TorusParity

import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic

/-!
# Sparse-orientation entropy on the honeycomb torus

The torus clause of Lemma 3.4 [`lem:sparse-entropy`].
The cycle count is the number of connected zigzag cycles in the quotient graph
after deleting the specified orientation.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open scoped symmDiff

/-- The quotient honeycomb graph with one edge orientation removed. -/
def torusHoneycombWithoutOrientation (L : AddSubgroup HexCoord) (o : Fin 3) :
    SimpleGraph (QuotientHexVertex L) where
  Adj v w := ∃ i : Fin 3, i ≠ o ∧ w = quotientNeighbor L v i
  symm := ⟨by
    rintro v w ⟨i, hi, rfl⟩
    exact ⟨i, hi, (quotientNeighbor_involutive L i v).symm⟩⟩
  loopless := ⟨by
    rintro v ⟨i, hi, hv⟩
    exact (quotientHoneycomb L).loopless.1 v ⟨i, hv⟩⟩

/-- The two-orientation subgraph on a physical honeycomb torus is a disjoint
union of cycles: each quotient triangle has its two remaining indexed
neighbours, and the local injectivity theorem keeps them distinct. -/
theorem torusHoneycombWithoutOrientation_isCycles
    (n Θ₁ Θ₂ : ℕ+) (o : Fin 3) :
    (torusHoneycombWithoutOrientation (diagonalLattice n Θ₁ Θ₂) o).IsCycles := by
  classical
  intro v hv
  have hneigh :
      (torusHoneycombWithoutOrientation (diagonalLattice n Θ₁ Θ₂) o).neighborSet v =
        Set.range (fun i : {i : Fin 3 // i ≠ o} =>
          quotientNeighbor (diagonalLattice n Θ₁ Θ₂) v i.1) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_range,
      torusHoneycombWithoutOrientation]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
  rw [hneigh, Set.ncard_range_of_injective]
  · have hcard : Nat.card {i : Fin 3 // i ≠ o} = 2 := by
      fin_cases o <;> norm_num [Nat.card_eq_fintype_card]
    exact hcard
  · intro i j hij
    apply Subtype.ext
    exact quotientNeighbor_injective_positive n Θ₁ Θ₂ v hij

/-- The source count `w` of two-orientation cycles on the physical honeycomb
torus, represented by connected components of the quotient graph. The theorem
`torusHoneycombWithoutOrientation_isCycles` proves that each component is a
cycle in the graph sense. -/
noncomputable def torusOtherOrientationCycleCount
    (n Θ₁ Θ₂ : ℕ+) (o : Fin 3) : ℕ :=
  Nat.card ((torusHoneycombWithoutOrientation
    (diagonalLattice n Θ₁ Θ₂) o).ConnectedComponent)

/-- A cycle subgraph is encoded by the connected components on which it has
edges. In a graph whose non-isolated components are cycles, a cycle subgraph
cannot select only part of a component. -/
noncomputable def cycleSubgraphCode {V : Type*} [Fintype V] [DecidableEq V]
    (G D : SimpleGraph V) : Finset (G.ConnectedComponent) := by
  classical
  letI : Fintype (G.ConnectedComponent) := Fintype.ofFinite _
  exact Finset.univ.filter fun c =>
    ∃ v ∈ c.supp, (D.neighborSet v).Nonempty

private theorem neighborSet_eq_of_cycles {V : Type*} [Fintype V] [DecidableEq V]
    (G D : SimpleGraph V) (hG : G.IsCycles) (hD : D.IsCycles) (hDG : D ≤ G)
    {v : V} (hv : (D.neighborSet v).Nonempty) :
    D.neighborSet v = G.neighborSet v := by
  have hsub : D.neighborSet v ⊆ G.neighborSet v := by
    intro w hw
    change D.Adj v w at hw
    change G.Adj v w
    exact hDG hw
  have hGne : (G.neighborSet v).Nonempty := hv.mono hsub
  apply Set.eq_of_subset_of_ncard_le hsub
  rw [hG hGne, hD hv]

private theorem neighbor_nonempty_propagates {V : Type*} [Fintype V] [DecidableEq V]
    (G D : SimpleGraph V) (hG : G.IsCycles) (hD : D.IsCycles) (hDG : D ≤ G)
    {v w : V} (hvw : G.Reachable v w) (hv : (D.neighborSet v).Nonempty) :
    (D.neighborSet w).Nonempty := by
  rcases hvw with ⟨p⟩
  induction p with
  | nil => exact hv
  | @cons u v w huv tail ih =>
      have hEq := neighborSet_eq_of_cycles G D hG hD hDG hv
      have hvD : D.Adj u v := by
        have hvMem : v ∈ D.neighborSet u := by
          rw [hEq]
          exact (SimpleGraph.mem_neighborSet G u v).mpr huv
        exact (SimpleGraph.mem_neighborSet D u v).mp hvMem
      apply ih
      exact ⟨u, (SimpleGraph.mem_neighborSet D v u).mpr ((D.adj_comm u v).mp hvD)⟩

private theorem cycleSubgraphCode_injective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsCycles) {D E : SimpleGraph V}
    (hD : D.IsCycles) (hE : E.IsCycles) (hDG : D ≤ G) (hEG : E ≤ G)
    (hcode : cycleSubgraphCode G D = cycleSubgraphCode G E) : D = E := by
  classical
  ext v w
  constructor
  · intro hdvw
    have hvD : (D.neighborSet v).Nonempty :=
      ⟨w, (SimpleGraph.mem_neighborSet D v w).mpr hdvw⟩
    have hcD : G.connectedComponentMk v ∈ cycleSubgraphCode G D := by
      simp only [cycleSubgraphCode, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, by simp, hvD⟩
    have hcE : G.connectedComponentMk v ∈ cycleSubgraphCode G E := by
      rw [← hcode]
      exact hcD
    simp only [cycleSubgraphCode, Finset.mem_filter, Finset.mem_univ, true_and] at hcE
    obtain ⟨x, hxC, hxE⟩ := hcE
    have hreach : G.Reachable x v := by
      have hxEq : G.connectedComponentMk x = G.connectedComponentMk v :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hxC
      exact (SimpleGraph.ConnectedComponent.eq).mp hxEq
    have hxE' : (E.neighborSet x).Nonempty := by simpa using hxE
    have hvE := neighbor_nonempty_propagates G E hG hE hEG hreach hxE'
    have hEqE := neighborSet_eq_of_cycles G E hG hE hEG hvE
    have hwG : w ∈ G.neighborSet v := by
      rw [← neighborSet_eq_of_cycles G D hG hD hDG hvD]
      exact (SimpleGraph.mem_neighborSet D v w).mpr hdvw
    have hwE : w ∈ E.neighborSet v := by rw [hEqE]; exact hwG
    exact (SimpleGraph.mem_neighborSet E v w).mp hwE
  · intro hevw
    have hvE : (E.neighborSet v).Nonempty :=
      ⟨w, (SimpleGraph.mem_neighborSet E v w).mpr hevw⟩
    have hcE : G.connectedComponentMk v ∈ cycleSubgraphCode G E := by
      simp only [cycleSubgraphCode, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, by simp, hvE⟩
    have hcD : G.connectedComponentMk v ∈ cycleSubgraphCode G D := by
      rw [hcode]
      exact hcE
    simp only [cycleSubgraphCode, Finset.mem_filter, Finset.mem_univ, true_and] at hcD
    obtain ⟨x, hxC, hxD⟩ := hcD
    have hreach : G.Reachable x v := by
      have hxEq : G.connectedComponentMk x = G.connectedComponentMk v :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hxC
      exact (SimpleGraph.ConnectedComponent.eq).mp hxEq
    have hxD' : (D.neighborSet x).Nonempty := by simpa using hxD
    have hvD := neighbor_nonempty_propagates G D hG hD hDG hreach hxD'
    have hEqD := neighborSet_eq_of_cycles G D hG hD hDG hvD
    have hwG : w ∈ G.neighborSet v := by
      rw [← neighborSet_eq_of_cycles G E hG hE hEG hvE]
      exact (SimpleGraph.mem_neighborSet E v w).mpr hevw
    have hwD : w ∈ D.neighborSet v := by rw [hEqD]; exact hwG
    exact (SimpleGraph.mem_neighborSet D v w).mp hwD

private theorem cycleSubgraphs_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsCycles) :
    Nat.card {D : SimpleGraph V // D.IsCycles ∧ D ≤ G} ≤
      2 ^ Nat.card (G.ConnectedComponent) := by
  classical
  letI : Fintype {D : SimpleGraph V // D.IsCycles ∧ D ≤ G} := Fintype.ofFinite _
  letI : Fintype (G.ConnectedComponent) := Fintype.ofFinite _
  let code : {D : SimpleGraph V // D.IsCycles ∧ D ≤ G} →
      Finset (G.ConnectedComponent) := fun D => cycleSubgraphCode G D.1
  have hinj : Function.Injective code := by
    intro D E h
    apply Subtype.ext
    exact cycleSubgraphCode_injective G hG D.2.1 E.2.1 D.2.2 E.2.2 h
  calc
    Nat.card {D : SimpleGraph V // D.IsCycles ∧ D ≤ G} ≤
        Fintype.card (Finset (G.ConnectedComponent)) := by
      simpa only [Nat.card_eq_fintype_card] using
        (Fintype.card_le_of_injective code hinj)
    _ = 2 ^ Nat.card (G.ConnectedComponent) := by
      rw [Fintype.card_finset, Nat.card_eq_fintype_card]

/-- A canonical perfect matching used only as a default for empty orientation
fibres. -/
noncomputable def canonicalHoneycombTorusMatching (L : AddSubgroup HexCoord) :
    HoneycombTorusMatching L where
  mate v := quotientNeighbor L v 2
  adjacent v := ⟨2, rfl⟩
  involutive := quotientNeighbor_involutive L 2

/-- Black-triangle anchors whose torus matching edge has orientation `o`. -/
noncomputable def torusOrientationBlackVertices {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (o : Fin 3) :
    Finset (DiagonalTorus n Θ₁ Θ₂) := by
  classical
  letI : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  exact Finset.univ.filter fun q => M.orientation (q, true) = o

/-- Sparse perfect matchings on the full physical honeycomb torus. -/
noncomputable def sparseTorusMatchings (δ : ℝ) (n Θ₁ Θ₂ : ℕ+) (o : Fin 3) :
    Finset (HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) := by
  classical
  letI := honeycombTorusMatchingFintype n Θ₁ Θ₂
  letI : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  exact Finset.univ.filter fun M =>
    (torusOrientationBlackVertices M o).card ≤ δ * (torusArea n Θ₁ Θ₂ : ℝ)

/-- A reference matching for each possible set of specified-orientation
lozenges. -/
noncomputable def torusReferenceMatching {n Θ₁ Θ₂ : ℕ+} (o : Fin 3)
    (S : Finset (DiagonalTorus n Θ₁ Θ₂)) :
    HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) := by
  classical
  exact if h : ∃ M, torusOrientationBlackVertices M o = S then Classical.choose h
    else canonicalHoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)

private theorem torusReferenceMatching_spec {n Θ₁ Θ₂ : ℕ+} (o : Fin 3)
    (S : Finset (DiagonalTorus n Θ₁ Θ₂))
    (hS : ∃ M, torusOrientationBlackVertices M o = S) :
    torusOrientationBlackVertices (torusReferenceMatching o S) o = S := by
  classical
  unfold torusReferenceMatching
  by_cases h : ∃ M, torusOrientationBlackVertices M o = S
  · simp only [dif_pos h]
    exact Classical.choose_spec h
  · simp only [dif_neg h]
    exact (h hS).elim

private theorem torusDiff_adj_le_otherOrientation_black {n Θ₁ Θ₂ : ℕ+}
    (o : Fin 3) (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : torusOrientationBlackVertices M o = torusOrientationBlackVertices N o)
    {b w : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)} (hb : b.2 = true)
    (hdiff :
      (M.subgraph.spanningCoe ∆ N.subgraph.spanningCoe).Adj b w) :
    (torusHoneycombWithoutOrientation (diagonalLattice n Θ₁ Θ₂) o).Adj b w := by
  classical
  simp only [symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj,
    SimpleGraph.Subgraph.spanningCoe_adj, HoneycombTorusMatching.subgraph] at hdiff
  rcases hdiff with ⟨hM, hnM⟩ | ⟨hN, hnN⟩
  · by_cases hi : M.orientation b = o
    · have hbPairEq : (b.1, true) = b := Prod.ext rfl hb.symm
      have hselM : b.1 ∈ torusOrientationBlackVertices M o := by
        simp only [torusOrientationBlackVertices, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rw [hbPairEq]
        exact hi
      have hselN : b.1 ∈ torusOrientationBlackVertices N o := by
        rw [← hS]
        exact hselM
      have hno := (Finset.mem_filter.mp hselN).2
      rw [hbPairEq] at hno
      have hMmate : M.mate b = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) b o := by
        rw [M.orientation_spec, hi]
      have hNmate : N.mate b = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) b o := by
        rw [N.orientation_spec, hno]
      exact False.elim (hnM (hNmate.trans (hMmate.symm.trans hM)))
    · have hw : w = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) b (M.orientation b) := by
        rw [← hM, M.orientation_spec]
      exact ⟨M.orientation b, hi, hw⟩
  · by_cases hi : N.orientation b = o
    · have hbPairEq : (b.1, true) = b := Prod.ext rfl hb.symm
      have hselN : b.1 ∈ torusOrientationBlackVertices N o := by
        simp only [torusOrientationBlackVertices, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rw [hbPairEq]
        exact hi
      have hselM : b.1 ∈ torusOrientationBlackVertices M o := by
        rw [hS]
        exact hselN
      have hmo := (Finset.mem_filter.mp hselM).2
      rw [hbPairEq] at hmo
      have hMmate : M.mate b = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) b o := by
        rw [M.orientation_spec, hmo]
      have hNmate : N.mate b = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) b o := by
        rw [N.orientation_spec, hi]
      exact False.elim (hnN (hMmate.trans (hNmate.symm.trans hN)))
    · have hw : w = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) b (N.orientation b) := by
        rw [← hN, N.orientation_spec]
      exact ⟨N.orientation b, hi, hw⟩

private theorem torusDiff_le_otherOrientation {n Θ₁ Θ₂ : ℕ+} (o : Fin 3)
    (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : torusOrientationBlackVertices M o = torusOrientationBlackVertices N o) :
    (M.subgraph.spanningCoe ∆ N.subgraph.spanningCoe) ≤
      torusHoneycombWithoutOrientation (diagonalLattice n Θ₁ Θ₂) o := by
  classical
  intro v w hd
  by_cases hv : v.2 = true
  · exact torusDiff_adj_le_otherOrientation_black o M N hS hv hd
  · have hcolor : w.2 = true := by
      simp only [symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj,
        SimpleGraph.Subgraph.spanningCoe_adj, HoneycombTorusMatching.subgraph] at hd
      rcases hd with ⟨hM, _⟩ | ⟨hN, _⟩
      · have hmate : (M.mate v).2 = !v.2 := by
          rw [M.orientation_spec]
          simp [quotientNeighbor]
        rw [hM] at hmate
        simpa [hv] using hmate
      · have hmate : (N.mate v).2 = !v.2 := by
          rw [N.orientation_spec]
          simp [quotientNeighbor]
        rw [hN] at hmate
        simpa [hv] using hmate
    have hd' : (M.subgraph.spanningCoe ∆ N.subgraph.spanningCoe).Adj w v :=
      ((M.subgraph.spanningCoe ∆ N.subgraph.spanningCoe).adj_comm v w).mp hd
    have hg' := torusDiff_adj_le_otherOrientation_black o M N hS hcolor hd'
    exact ((torusHoneycombWithoutOrientation (diagonalLattice n Θ₁ Θ₂) o).adj_comm w v).mp hg'

/-- The cycle code relative to the canonical reference in an orientation fibre. -/
noncomputable def torusMatchingCycleCode {n Θ₁ Θ₂ : ℕ+} (o : Fin 3)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Finset ((torusHoneycombWithoutOrientation
      (diagonalLattice n Θ₁ Θ₂) o).ConnectedComponent) := by
  classical
  letI : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _
  letI : Fintype ((torusHoneycombWithoutOrientation
    (diagonalLattice n Θ₁ Θ₂) o).ConnectedComponent) := Fintype.ofFinite _
  exact cycleSubgraphCode (torusHoneycombWithoutOrientation
    (diagonalLattice n Θ₁ Θ₂) o)
    (M.subgraph.spanningCoe ∆
      (torusReferenceMatching o (torusOrientationBlackVertices M o)).subgraph.spanningCoe)

/-- The chosen orientation set together with the relative cycle code determines
a torus matching. -/
private theorem torusMatching_cycleCode_injective {n Θ₁ Θ₂ : ℕ+} (o : Fin 3) :
    Function.Injective (fun M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) =>
      (torusOrientationBlackVertices M o, torusMatchingCycleCode o M)) := by
  classical
  letI : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _
  intro M N h
  have hS : torusOrientationBlackVertices M o = torusOrientationBlackVertices N o :=
    congrArg Prod.fst h
  let R := torusReferenceMatching o (torusOrientationBlackVertices M o)
  have hRM : torusOrientationBlackVertices R o = torusOrientationBlackVertices M o :=
    torusReferenceMatching_spec o _ ⟨M, rfl⟩
  have hRN : torusOrientationBlackVertices R o = torusOrientationBlackVertices N o :=
    hRM.trans hS
  let G := torusHoneycombWithoutOrientation (diagonalLattice n Θ₁ Θ₂) o
  let DM := M.subgraph.spanningCoe ∆ R.subgraph.spanningCoe
  let DN := N.subgraph.spanningCoe ∆ R.subgraph.spanningCoe
  have hDM : DM.IsCycles := by
    exact SimpleGraph.Subgraph.IsPerfectMatching.symmDiff_isCycles
      M.isPerfectMatching R.isPerfectMatching
  have hDN : DN.IsCycles := by
    exact SimpleGraph.Subgraph.IsPerfectMatching.symmDiff_isCycles
      N.isPerfectMatching R.isPerfectMatching
  have hDML : DM ≤ G := by
    exact torusDiff_le_otherOrientation o M R hRM.symm
  have hDNL : DN ≤ G := by
    exact torusDiff_le_otherOrientation o N R hRN.symm
  have hCode : cycleSubgraphCode G DM = cycleSubgraphCode G DN := by
    simpa [G, DM, DN, torusMatchingCycleCode, R, hS] using congrArg Prod.snd h
  have hDMN : DM = DN :=
    cycleSubgraphCode_injective G (torusHoneycombWithoutOrientation_isCycles n Θ₁ Θ₂ o)
      hDM hDN hDML hDNL hCode
  have hGraph : M.subgraph.spanningCoe = N.subgraph.spanningCoe := by
    ext v w
    have hAdj := congrArg (fun D : SimpleGraph (QuotientHexVertex
        (diagonalLattice n Θ₁ Θ₂)) => D.Adj v w) hDMN
    by_cases hR : R.subgraph.Adj v w
    · have hNeg : ¬M.subgraph.Adj v w ↔ ¬N.subgraph.Adj v w := by
        simpa [DM, DN, symmDiff_def, SimpleGraph.sup_adj,
          SimpleGraph.sdiff_adj, hR] using hAdj
      constructor
      · intro hM
        by_contra hN
        exact (hNeg.mpr hN) hM
      · intro hN
        by_contra hM
        exact (hNeg.mp hM) hN
    · simpa [DM, DN, symmDiff_def, SimpleGraph.sup_adj,
        SimpleGraph.sdiff_adj, hR] using hAdj
  apply HoneycombTorusMatching.ext
  funext v
  have hAdj : M.subgraph.spanningCoe.Adj v (N.mate v) := by
    rw [hGraph]
    simp [HoneycombTorusMatching.subgraph]
  exact hAdj

private theorem card_powerset_filter_card_le_torus {α : Type*} [DecidableEq α]
    (s : Finset α) (m : ℕ) (_hm : m ≤ s.card) :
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

/-- The torus sparse-orientation count. The cycle code has at most `2^w`
values once the chosen orientation edges are fixed; the remaining choice is
bounded by the same binomial entropy sum as in the plane lemma
(Lemma 3.4 [`lem:sparse-entropy`]). -/
theorem sparseEntropy_torus (δ : ℝ) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (n Θ₁ Θ₂ : ℕ+) (o : Fin 3) :
    ((sparseTorusMatchings δ n Θ₁ Θ₂ o).card : ℝ) ≤
      (2 : ℝ) ^ torusOtherOrientationCycleCount n Θ₁ Θ₂ o *
        Real.exp (2 * δ * Real.log (δ⁻¹) * (torusArea n Θ₁ Θ₂ : ℝ)) := by
  classical
  letI : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  letI : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _
  letI : Fintype (HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :=
    honeycombTorusMatchingFintype n Θ₁ Θ₂
  letI : Fintype ((torusHoneycombWithoutOrientation
      (diagonalLattice n Θ₁ Θ₂) o).ConnectedComponent) := Fintype.ofFinite _
  let B : Finset (DiagonalTorus n Θ₁ Θ₂) := Finset.univ
  let m : ℕ := Nat.floor (δ * (torusArea n Θ₁ Θ₂ : ℝ))
  let Q : Finset (Finset (DiagonalTorus n Θ₁ Θ₂)) :=
    (B.powerset).filter fun S => S.card ≤ m
  let S := sparseTorusMatchings δ n Θ₁ Θ₂ o
  let encode := fun M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) =>
    (torusOrientationBlackVertices M o, torusMatchingCycleCode o M)
  have hImage : S.image encode ⊆ Q ×ˢ (Finset.univ : Finset
      (Finset ((torusHoneycombWithoutOrientation
        (diagonalLattice n Θ₁ Θ₂) o).ConnectedComponent))) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨M, hM, rfl⟩
    have hcount := (Finset.mem_filter.mp hM).2
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_powerset.mpr (Finset.subset_univ _)
      · exact Nat.le_floor hcount
    · simp
  have hInj : Set.InjOn encode (S : Set (HoneycombTorusMatching
      (diagonalLattice n Θ₁ Θ₂))) := by
    intro M hM N hN hEq
    exact torusMatching_cycleCode_injective o hEq
  have hImageCard : (S.image encode).card = S.card := Finset.card_image_iff.mpr hInj
  have hFloorLe : (m : ℝ) ≤ δ * (torusArea n Θ₁ Θ₂ : ℝ) := by
    dsimp [m]
    exact Nat.floor_le (by positivity)
  have hmleReal : (m : ℝ) ≤ (torusArea n Θ₁ Θ₂ : ℝ) := by
    have hN : 0 ≤ (torusArea n Θ₁ Θ₂ : ℝ) := by positivity
    nlinarith [hFloorLe, hδhalf]
  have hmle : m ≤ B.card := by
    have hB : B.card = torusArea n Θ₁ Θ₂ := by
      dsimp [B]
      rw [← Nat.card_eq_fintype_card, diagonalTorus_card]
    rw [hB]
    exact_mod_cast hmleReal
  have hQcard : (Q.card : ℝ) = TiltedIsing.Impl.binomialSum δ (torusArea n Θ₁ Θ₂) := by
    have hB : B.card = torusArea n Θ₁ Θ₂ := by
      dsimp [B]
      rw [← Nat.card_eq_fintype_card, diagonalTorus_card]
    change (((B.powerset).filter fun T => T.card ≤ m).card : ℝ) = _
    rw [card_powerset_filter_card_le_torus B m hmle]
    simp only [TiltedIsing.Impl.binomialSum]
    rw [hB]
    simp [m]
  have hCodeCard : (Fintype.card
      (Finset ((torusHoneycombWithoutOrientation
        (diagonalLattice n Θ₁ Θ₂) o).ConnectedComponent)) : ℝ) =
        (2 : ℝ) ^ torusOtherOrientationCycleCount n Θ₁ Θ₂ o := by
    rw [Fintype.card_finset]
    have hcomp : torusOtherOrientationCycleCount n Θ₁ Θ₂ o =
        Fintype.card ((torusHoneycombWithoutOrientation
          (diagonalLattice n Θ₁ Θ₂) o).ConnectedComponent) := by
      simp [torusOtherOrientationCycleCount, Nat.card_eq_fintype_card]
    rw [hcomp]
    norm_cast
  calc
    (S.card : ℝ) = (S.image encode).card := by rw [hImageCard]
    _ ≤ (Q ×ˢ (Finset.univ : Finset
        (Finset ((torusHoneycombWithoutOrientation
          (diagonalLattice n Θ₁ Θ₂) o).ConnectedComponent)))).card := by
      exact_mod_cast Finset.card_le_card hImage
    _ = (Q.card : ℝ) * Fintype.card
        (Finset ((torusHoneycombWithoutOrientation
          (diagonalLattice n Θ₁ Θ₂) o).ConnectedComponent)) := by
      exact_mod_cast (show
        (Q ×ˢ (Finset.univ : Finset
          (Finset ((torusHoneycombWithoutOrientation
            (diagonalLattice n Θ₁ Θ₂) o).ConnectedComponent)))).card =
          Q.card * Fintype.card (Finset
            ((torusHoneycombWithoutOrientation
              (diagonalLattice n Θ₁ Θ₂) o).ConnectedComponent)) from by
          rw [Finset.card_product]
          simp)
    _ = TiltedIsing.Impl.binomialSum δ (torusArea n Θ₁ Θ₂) *
        ((2 : ℝ) ^ torusOtherOrientationCycleCount n Θ₁ Θ₂ o) := by
      rw [hQcard, hCodeCard]
    _ ≤ Real.exp (2 * δ * Real.log (δ⁻¹) * (torusArea n Θ₁ Θ₂ : ℝ)) *
        ((2 : ℝ) ^ torusOtherOrientationCycleCount n Θ₁ Θ₂ o) := by
      exact mul_le_mul_of_nonneg_right
        (TiltedIsing.Impl.binomialEntropyBound δ (torusArea n Θ₁ Θ₂) hδ hδhalf)
        (by positivity)
    _ = _ := by rw [mul_comm]

/-- The full plane and torus sparse-orientation entropy bounds from
Lemma 3.4 [`lem:sparse-entropy`]. -/
theorem sparseEntropy (δ : ℝ) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    (∀ (V : Finset HexVertex) (o : Fin 3),
      (sparsePerfectMatchings V o δ).card ≤
        Real.exp (2 * δ * Real.log (δ⁻¹) * (blackVertexCount V : ℝ))) ∧
    (∀ (η : ℝ) (n : ℕ) (family : Finset (Finset HexVertex)) (o : Fin 3),
      (∀ V ∈ family, blackVertexCount V = n) →
      (family.card : ℝ) ≤ Real.exp (η * (n : ℝ)) →
      (∑ V ∈ family, ((sparsePerfectMatchings V o δ).card : ℝ)) ≤
        Real.exp ((η + 2 * δ * Real.log (δ⁻¹)) * (n : ℝ))) ∧
    (∀ (n Θ₁ Θ₂ : ℕ+) (o : Fin 3),
      ((sparseTorusMatchings δ n Θ₁ Θ₂ o).card : ℝ) ≤
        (2 : ℝ) ^ torusOtherOrientationCycleCount n Θ₁ Θ₂ o *
          Real.exp (2 * δ * Real.log (δ⁻¹) * (torusArea n Θ₁ Θ₂ : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V o
    exact sparseEntropy_plane δ hδ hδhalf V o
  · intro η n family o hSize hRooted
    exact sparseEntropy_family_plane δ hδ hδhalf η n family o hSize hRooted
  · intro n Θ₁ Θ₂ o
    exact sparseEntropy_torus δ hδ hδhalf n Θ₁ Θ₂ o

/-
Statement — `lem:sparse-entropy`

Lean statement verbatim:

`theorem sparseEntropy (δ : ℝ) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    (∀ (V : Finset HexVertex) (o : Fin 3),
      (sparsePerfectMatchings V o δ).card ≤
        Real.exp (2 * δ * Real.log (δ⁻¹) * (blackVertexCount V : ℝ))) ∧
    (∀ (η : ℝ) (n : ℕ) (family : Finset (Finset HexVertex)) (o : Fin 3),
      (∀ V ∈ family, blackVertexCount V = n) →
      (family.card : ℝ) ≤ Real.exp (η * (n : ℝ)) →
      (∑ V ∈ family, ((sparsePerfectMatchings V o δ).card : ℝ)) ≤
        Real.exp ((η + 2 * δ * Real.log (δ⁻¹)) * (n : ℝ))) ∧
    (∀ (n Θ₁ Θ₂ : ℕ+) (o : Fin 3),
      ((sparseTorusMatchings δ n Θ₁ Θ₂ o).card : ℝ) ≤
        (2 : ℝ) ^ torusOtherOrientationCycleCount n Θ₁ Θ₂ o *
          Real.exp (2 * δ * Real.log (δ⁻¹) * (torusArea n Θ₁ Θ₂ : ℝ)))`

Source-hypothesis `0 < δ ≤ 1/2`: appears as `hδ` and `hδhalf`.
Source quantifier, finite plane support and specified orientation: `∀ V : Finset HexVertex` and `∀ o : Fin 3`, in conjunct one.
Source single-support entropy conclusion: the cardinal and exponential bound in conjunct one.
Source rooted family quantifier and uniform black-vertex count: `∀ η n family o` and `∀ V ∈ family, blackVertexCount V = n`, in conjunct two.
Source rooted-choice count premise: `(family.card : ℝ) ≤ Real.exp (η * (n : ℝ))`, in conjunct two.
Source family entropy conclusion: the double sum and exponential bound in conjunct two.
Source torus quantifier and cycle multiplicity: `∀ n Θ₁ Θ₂ o` and `2 ^ torusOtherOrientationCycleCount ...`, in conjunct three.
Source torus entropy conclusion: the sparse torus matching cardinal bound in conjunct three.
-/

end TiltedIsing.Impl.Lozenge

end
