-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Basic.ENNReal.Basic
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicProposition
public import TiltedIsing.Impl.Lozenge.GeometryProposition
public import TiltedIsing.Impl.Lozenge.GeometryArea

import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

/-!
# Fatness and anchored tree norms
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-! ### §5.3 [`sec:first-integration`] -/

/-- A field occurrence records one of the four color/Fermi labels and its lattice location
(§5.3 [`sec:first-integration`]). -/
abbrev FieldOccurrence := Fin 4 × (ℤ × ℤ)

/-- The stretched-distance cost of an unordered pair of occurrences, `√(1+|x-y|)`, with the
Euclidean norm on their lattice coordinates. -/
noncomputable def occurrenceEdgeCost (x y : FieldOccurrence) : ℝ :=
  Real.sqrt (1 + Real.sqrt
    (((x.2.1 - y.2.1 : ℤ) : ℝ) ^ 2 + ((x.2.2 - y.2.2 : ℤ) : ℝ) ^ 2))

/-- The cost assigned to an edge of a graph on a finite support (§5.3 [`sec:first-integration`]). -/
noncomputable def supportTreeEdgeCost {S : Finset FieldOccurrence}
    (e : Sym2 {x // x ∈ S}) : ℝ :=
  (Sym2.lift ⟨fun x y => occurrenceEdgeCost x.1 y.1,
    by
      intro x y
      simp only [occurrenceEdgeCost]
      congr 2
      push_cast
      ring⟩) e

/-- Total stretched-distance length of a tree spanning `S` (§5.3 [`sec:first-integration`]). -/
noncomputable def supportTreeCost (S : Finset FieldOccurrence)
    (T : SimpleGraph {x // x ∈ S}) : ℝ := by
  classical
  exact ∑ e ∈ T.edgeFinset, supportTreeEdgeCost e

/-- The minimum over spanning-tree lengths, represented by the infimum of their costs. For
finite `S` the graph carrier is finite, so on nonempty supports this infimum is the source
minimum; the empty support has the standard value zero. See §5.3 [`sec:first-integration`]. -/
noncomputable def anchoredTreeLength (S : Finset FieldOccurrence) : ℝ :=
  sInf {r : ℝ | ∃ T : SimpleGraph {x // x ∈ S}, T.IsTree ∧ r = supportTreeCost S T}

private noncomputable def supportSpanningTreeCandidates (S : Finset FieldOccurrence) :
    Finset (SimpleGraph {x // x ∈ S}) := by
  classical
  exact Finset.univ.filter fun T => T.IsTree

private noncomputable def supportSpanningTreeCosts (S : Finset FieldOccurrence) : Finset ℝ :=
  (supportSpanningTreeCandidates S).image (supportTreeCost S)

private theorem supportSpanningTreeCandidates_nonempty {S : Finset FieldOccurrence}
    (hS : S.Nonempty) : (supportSpanningTreeCandidates S).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hS
  refine ⟨SimpleGraph.starGraph ⟨x, hx⟩, Finset.mem_filter.mpr ?_⟩
  exact ⟨Finset.mem_univ _, SimpleGraph.isTree_starGraph _⟩

/-- On every nonempty finite occurrence set, `ℓ(S)` is attained by a spanning tree and is
less than or equal to every spanning-tree length. This verifies that the infimum notation in
`anchoredTreeLength` is the source minimum (§5.3 [`sec:first-integration`]). -/
theorem anchoredTreeLength_attains_minimum (S : Finset FieldOccurrence) (hS : S.Nonempty) :
    ∃ T : SimpleGraph {x // x ∈ S},
      T.IsTree ∧ anchoredTreeLength S = supportTreeCost S T ∧
        ∀ U : SimpleGraph {x // x ∈ S}, U.IsTree →
          anchoredTreeLength S ≤ supportTreeCost S U := by
  classical
  let trees := supportSpanningTreeCandidates S
  let costs := supportSpanningTreeCosts S
  have htrees : trees.Nonempty := supportSpanningTreeCandidates_nonempty hS
  have hcosts : costs.Nonempty := htrees.image (supportTreeCost S)
  have hset :
      {r : ℝ | ∃ T : SimpleGraph {x // x ∈ S}, T.IsTree ∧
        r = supportTreeCost S T} = (costs : Set ℝ) := by
    ext r
    constructor
    · rintro ⟨T, hT, rfl⟩
      exact Finset.mem_coe.mpr <| Finset.mem_image.mpr
        ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, rfl⟩
    · intro hr
      obtain ⟨T, hT, hcost⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
      exact ⟨T, (Finset.mem_filter.mp hT).2, hcost.symm⟩
  have hminle : costs.min' hcosts ≤ sInf (costs : Set ℝ) :=
    le_csInf hcosts fun r hr => Finset.min'_le _ _ (Finset.mem_coe.mp hr)
  have hbdd : BddBelow (costs : Set ℝ) :=
    ⟨costs.min' hcosts, fun r hr => Finset.min'_le _ _ (Finset.mem_coe.mp hr)⟩
  have hsInfle : sInf (costs : Set ℝ) ≤ costs.min' hcosts :=
    csInf_le hbdd (Finset.mem_coe.mpr (Finset.min'_mem costs hcosts))
  have hlength : anchoredTreeLength S = costs.min' hcosts := by
    unfold anchoredTreeLength
    rw [hset]
    exact le_antisymm hsInfle hminle
  obtain ⟨T, hT, hcost⟩ := Finset.mem_image.mp (Finset.min'_mem costs hcosts)
  refine ⟨T, (Finset.mem_filter.mp hT).2, ?_, ?_⟩
  · calc
      anchoredTreeLength S = costs.min' hcosts := hlength
      _ = supportTreeCost S T := hcost.symm
  · intro U hU
    have hUmem : U ∈ trees := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩
    have hUcost : supportTreeCost S U ∈ costs :=
      Finset.mem_image.mpr ⟨U, hUmem, rfl⟩
    calc
      anchoredTreeLength S = costs.min' hcosts := hlength
      _ ≤ supportTreeCost S U := Finset.min'_le _ _ hUcost

/-- The anchored positive-weight kernel norm of §5.3 [`sec:first-integration`] and the displayed RG norm at
eq. (5.5) [`eq:correct-rg-norm`]. The support sum is over all
finite occurrence sets containing the anchor, with field-degree factor `c^|S|` and positive
spatial factor `exp(a ℓ(S))`. -/
noncomputable def anchoredKernelNorm (w : Finset FieldOccurrence → ℂ)
    (a c : {x : ℝ // 0 < x}) : ENNReal :=
  ⨆ x : FieldOccurrence,
    ∑' S : Finset FieldOccurrence,
      if x ∈ S then ENNReal.ofReal
        (‖w S‖ * c.1 ^ S.card * Real.exp (a.1 * anchoredTreeLength S)) else 0

/-! ### `lem:fat-coverage#boundary-layer-count`, the proof of Lemma 5.4 [`lem:fat-coverage`] -/

/-- A finite family of matching tiles contained in a measurable boundary layer has cardinality
bounded by its area times the inverse fixed inset area. This is the area-to-tile conversion used
in the fixed-width layer estimate in the proof of Lemma 5.4 [`lem:fat-coverage`]; `blackInset` has area `1/16` by the
geometric tile-area lemma at §3.1.2 [`sec:fattening`]. -/
theorem tileCount_le_of_coveredRegion_subset
    (φ : Set (Lozenge.HexVertex × Lozenge.HexVertex))
    (hφ : Lozenge.IsPerfectHoneycombMatching φ)
    (T : Finset (Lozenge.HexVertex × Lozenge.HexVertex))
    (hT : (T : Set _) ⊆ φ) (A : Set Lozenge.DiagonalPoint)
    (hA : Lozenge.coveredRegion (T : Set _) ⊆ A) :
    ENNReal.ofReal (1 / 16) * T.card ≤ MeasureTheory.volume A := by
  exact (Lozenge.card_le_volume_coveredRegion φ hφ T hT).trans
    (MeasureTheory.measure_mono hA)

end TiltedIsing.Impl.RG
