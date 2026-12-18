-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointWeights
public import TiltedIsing.Impl.RG.FirstTreesSpatial
import Mathlib.Tactic

/-! # Comparing the endpoint and support edge metrics

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Both metrics use the original Euclidean distance on
lattice sites. Flavor labels do not affect either edge cost.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The first-step edge cost is the stretched Euclidean site distance. -/
theorem initialEndpoint_occurrenceEdgeCost_eq (u v : FieldOccurrence) :
    occurrenceEdgeCost u v = Real.sqrt (1 +
      momentumNorm ((u.2.1 : ℝ) - (v.2.1 : ℝ), (u.2.2 : ℝ) - (v.2.2 : ℝ))) := by
  simp [occurrenceEdgeCost, momentumNorm, Int.cast_sub]

/-- Scaling the infrared edge metric costs at most `sqrt(s)` times
the first-step edge metric. The constant is independent of the labels. -/
theorem initialEndpoint_scaledEdgeLength_le (s : ℝ) (hs : 0 ≤ s)
    (u v : FieldOccurrence) :
    conditionalRGScaledEdgeLength s u.2 v.2 ≤ Real.sqrt s * occurrenceEdgeCost u v := by
  rw [conditionalRGScaledEdgeLength, Real.sqrt_mul hs, initialEndpoint_occurrenceEdgeCost_eq]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg s)
  apply Real.sqrt_le_sqrt
  linarith

/-- Every candidate infrared tree has a nonnegative cost. -/
theorem initialEndpoint_positionTreeCost_nonneg {n : ℕ} (s : ℝ)
    (x : Fin n → ℤ × ℤ) (T : SimpleGraph (Fin n)) :
    0 ≤ conditionalRGPositionTreeCost s x T := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- The set defining the infrared minimum tree length is bounded below.
This also applies before any spatial summability estimate is available. -/
theorem initialEndpoint_positionTreeCosts_bddBelow {n : ℕ} (s : ℝ)
    (x : Fin n → ℤ × ℤ) :
    BddBelow {r : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧
      r = conditionalRGPositionTreeCost s x T} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨T, _, rfl⟩
  exact initialEndpoint_positionTreeCost_nonneg s x T

/-- The source minimum is bounded by every actual candidate tree. -/
theorem initialEndpoint_positionTreeLength_le {n : ℕ} (s : ℝ)
    (x : Fin n → ℤ × ℤ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    conditionalRGPositionTreeLength s x ≤ conditionalRGPositionTreeCost s x T := by
  exact csInf_le (initialEndpoint_positionTreeCosts_bddBelow s x) ⟨T, hT, rfl⟩

/-- Counting each unordered tree edge by its smaller endpoint agrees
with the edge-finset convention of the first-step norm. -/
theorem initialEndpoint_sum_upperEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (f : Sym2 (Fin n) → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then f s(i,j) else 0) =
      ∑ e ∈ G.edgeFinset, f e := by
  let P := (Finset.univ ×ˢ Finset.univ).filter
    (fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ G.Adj ij.1 ij.2)
  have hsum : (∑ ij ∈ P, f s(ij.1,ij.2)) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then f s(i,j) else 0 := by
    simp only [P, Finset.sum_filter, Finset.sum_product]
  rw [← hsum]
  apply Finset.sum_bij (fun ij _ => s(ij.1,ij.2))
  · intro ij hij
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hij).2.2
  · intro ij hij kl hkl he
    have hij' := (Finset.mem_filter.mp hij).2.1
    have hkl' := (Finset.mem_filter.mp hkl).2.1
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext h.1 h.2
    · have h₁ := h.1
      have h₂ := h.2
      have hr : ij.2 < ij.1 := by simpa only [← h₁, ← h₂] using hkl'
      exact (lt_asymm hij' hr).elim
  · intro e he
    induction e using Sym2.inductionOn with
    | hf i j =>
      have ha : G.Adj i j := (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases lt_or_gt_of_ne ha.ne with h | h
      · exact ⟨(i,j), by simp [P,h,ha], rfl⟩
      · exact ⟨(j,i), by simp [P,h,ha.symm], Sym2.eq_swap⟩
  · intro ij _
    rfl

/-- The scaled edge cost as a function of an unordered tuple edge. -/
@[expose] noncomputable def initialEndpoint_scaledSym2Cost {n : ℕ} (s : ℝ)
    (x : Fin n → ℤ × ℤ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun i j => conditionalRGScaledEdgeLength s (x i) (x j), by
    intro i j
    simp only [conditionalRGScaledEdgeLength, momentumNorm]
    congr 3 <;> push_cast <;> ring⟩

/-- The source's infrared tuple-tree cost uses each unordered edge once. -/
theorem initialEndpoint_positionTreeCost_eq {n : ℕ} (s : ℝ)
    (x : Fin n → ℤ × ℤ) (G : SimpleGraph (Fin n)) :
    conditionalRGPositionTreeCost s x G =
      ∑ e ∈ G.edgeFinset, initialEndpoint_scaledSym2Cost s x e := by
  simpa only [conditionalRGPositionTreeCost, initialEndpoint_scaledSym2Cost, Sym2.lift_mk] using
    initialEndpoint_sum_upperEdges G (initialEndpoint_scaledSym2Cost s x)

/-- The minimum infrared tuple-tree length is at most `sqrt(s)` times
the original support-tree length, with no degree or range constant.
Repeated positions of different physical fields are allowed. -/
theorem initialEndpoint_positionTreeLength_le_support {n : ℕ} (hn : 0 < n)
    (s : ℝ) (hs : 0 ≤ s) (v : Fin n → FieldOccurrence) (hv : Function.Injective v) :
    conditionalRGPositionTreeLength s (fun i => (v i).2) ≤
      Real.sqrt s * anchoredTreeLength (Finset.univ.image v) := by
  let S := Finset.univ.image v
  have hS : S.Nonempty := ⟨v ⟨0, hn⟩, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  let e : Fin n ≃ S := Equiv.ofBijective
    (fun i => ⟨v i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => hv (congrArg Subtype.val h), by
      intro u
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp u.property
      exact ⟨i, Subtype.ext hi⟩⟩
  have he (u : S) : v (e.symm u) = u.val := congrArg Subtype.val (e.apply_symm_apply u)
  obtain ⟨T, hT, hmin, _⟩ := anchoredTreeLength_attains_minimum S hS
  let G := T.map e.symm.toEmbedding
  have hG : G.IsTree := (SimpleGraph.Iso.map e.symm T).isTree_iff.mp hT
  calc
    _ ≤ conditionalRGPositionTreeCost s (fun i => (v i).2) G :=
      initialEndpoint_positionTreeLength_le s _ G hG
    _ = ∑ a ∈ T.edgeFinset,
        initialEndpoint_scaledSym2Cost s (fun i => (v i).2) (a.map e.symm) := by
      rw [initialEndpoint_positionTreeCost_eq]
      trans ∑ a ∈ T.edgeFinset.map e.symm.toEmbedding.sym2Map,
        initialEndpoint_scaledSym2Cost s (fun i => (v i).2) a
      · apply Finset.sum_congr
        · ext a
          simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map]
          change a ∈ (T.map e.symm.toEmbedding).edgeSet ↔ _
          rw [SimpleGraph.edgeSet_map e.symm.toEmbedding T]
          rfl
        · intro a _
          rfl
      · rw [Finset.sum_map]
        rfl
    _ ≤ ∑ a ∈ T.edgeFinset, Real.sqrt s * supportTreeEdgeCost a := by
      apply Finset.sum_le_sum
      intro a _
      induction a using Sym2.inductionOn with
      | hf u w =>
        simpa only [Sym2.map_mk, initialEndpoint_scaledSym2Cost, Sym2.lift_mk,
          he, supportTreeEdgeCost] using initialEndpoint_scaledEdgeLength_le s hs u.val w.val
    _ = Real.sqrt s * anchoredTreeLength S := by
      rw [← Finset.mul_sum, hmin]
      rfl

end TiltedIsing.Impl.RG

/-!
## Statement — internal EndpointGeometry helpers

These declarations are internal proof ingredients for the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. They are not the endpoint-verification source node.

Verbatim statements:

```lean
theorem initialEndpoint_occurrenceEdgeCost_eq (u v : FieldOccurrence) :
    occurrenceEdgeCost u v = Real.sqrt (1 +
      momentumNorm ((u.2.1 : ℝ) - (v.2.1 : ℝ), (u.2.2 : ℝ) - (v.2.2 : ℝ)))

theorem initialEndpoint_scaledEdgeLength_le (s : ℝ) (hs : 0 ≤ s)
    (u v : FieldOccurrence) :
    conditionalRGScaledEdgeLength s u.2 v.2 ≤ Real.sqrt s * occurrenceEdgeCost u v

theorem initialEndpoint_positionTreeCost_nonneg {n : ℕ} (s : ℝ)
    (x : Fin n → ℤ × ℤ) (T : SimpleGraph (Fin n)) :
    0 ≤ conditionalRGPositionTreeCost s x T

theorem initialEndpoint_positionTreeCosts_bddBelow {n : ℕ} (s : ℝ)
    (x : Fin n → ℤ × ℤ) :
    BddBelow {r : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧
      r = conditionalRGPositionTreeCost s x T}

theorem initialEndpoint_positionTreeLength_le {n : ℕ} (s : ℝ)
    (x : Fin n → ℤ × ℤ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    conditionalRGPositionTreeLength s x ≤ conditionalRGPositionTreeCost s x T

theorem initialEndpoint_sum_upperEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (f : Sym2 (Fin n) → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then f s(i,j) else 0) =
      ∑ e ∈ G.edgeFinset, f e

theorem initialEndpoint_positionTreeCost_eq {n : ℕ} (s : ℝ)
    (x : Fin n → ℤ × ℤ) (G : SimpleGraph (Fin n)) :
    conditionalRGPositionTreeCost s x G =
      ∑ e ∈ G.edgeFinset, initialEndpoint_scaledSym2Cost s x e

theorem initialEndpoint_positionTreeLength_le_support {n : ℕ} (hn : 0 < n)
    (s : ℝ) (hs : 0 ≤ s) (v : Fin n → FieldOccurrence) (hv : Function.Injective v) :
    conditionalRGPositionTreeLength s (fun i => (v i).2) ≤
      Real.sqrt s * anchoredTreeLength (Finset.univ.image v)
```

- Both source edge metrics use the original Euclidean lattice distance.
- The sum over upper ordered edges counts each unordered edge exactly once.
- The support comparison transports an actual minimizing spanning tree by the injective tuple enumeration.
- The comparison constant is exactly sqrt(s), independent of degree and range.
-/
