-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointGeometry
public import TiltedIsing.Impl.RG.FirstTreesWeightedCoverage
import Mathlib.Tactic

/-! # The positive support-tree weight controls the localization diameter

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. A spanning tree can be rooted at any prescribed
occurrence, with its total edge cost unchanged. The stretched Euclidean
distance from the root is bounded by that cost.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Square-root Euclidean distance of physical occurrence sites. Unlike
the first-step edge cost, this distance vanishes on the diagonal. -/
@[expose] noncomputable def initialEndpoint_stretchedDistance (u v : FieldOccurrence) : ℝ :=
  Real.sqrt ‖firstTreeOccurrencePosition u - firstTreeOccurrencePosition v‖

/-- Triangle inequality for the square-root Euclidean site distance. -/
theorem initialEndpoint_stretchedDistance_triangle (u v w : FieldOccurrence) :
    initialEndpoint_stretchedDistance u w ≤
      initialEndpoint_stretchedDistance u v + initialEndpoint_stretchedDistance v w := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (firstTreeOccurrencePosition u)
    (firstTreeOccurrencePosition v) (firstTreeOccurrencePosition w)
  have h₁ := Real.sq_sqrt (norm_nonneg
    (firstTreeOccurrencePosition u - firstTreeOccurrencePosition w))
  have h₂ := Real.sq_sqrt (norm_nonneg
    (firstTreeOccurrencePosition u - firstTreeOccurrencePosition v))
  have h₃ := Real.sq_sqrt (norm_nonneg
    (firstTreeOccurrencePosition v - firstTreeOccurrencePosition w))
  have h₄ := Real.sqrt_nonneg ‖firstTreeOccurrencePosition u - firstTreeOccurrencePosition w‖
  have h₅ := Real.sqrt_nonneg ‖firstTreeOccurrencePosition u - firstTreeOccurrencePosition v‖
  have h₆ := Real.sqrt_nonneg ‖firstTreeOccurrencePosition v - firstTreeOccurrencePosition w‖
  unfold initialEndpoint_stretchedDistance
  nlinarith [mul_nonneg h₅ h₆]

/-- Each stretched-distance edge is bounded by the first-step edge cost. -/
theorem initialEndpoint_stretchedDistance_le_edgeCost (u v : FieldOccurrence) :
    initialEndpoint_stretchedDistance u v ≤ occurrenceEdgeCost u v := by
  rw [initialEndpoint_stretchedDistance, firstTreeOccurrenceEdgeCost_eq]
  apply Real.sqrt_le_sqrt
  linarith

/-- Every actual traversal plan has nonnegative total tree cost. -/
theorem initialEndpoint_planCost_nonneg (p : FirstTreeTraversalPlan) : 0 ≤ p.cost := by
  induction p with
  | point u => exact le_rfl
  | join p q hp hq =>
    exact add_nonneg (add_nonneg hp hq) (firstTreeOccurrenceEdgeCost_nonneg _ _)

/-- Root-to-vertex distance is paid by the actual tree cost, once per edge. -/
theorem initialEndpoint_plan_rootDistance (p : FirstTreeTraversalPlan)
    (v : FieldOccurrence) (hv : v ∈ p.support) :
    initialEndpoint_stretchedDistance p.root v ≤ p.cost := by
  induction p with
  | point u =>
    have h : v = u := by simpa only [FirstTreeTraversalPlan.support, Finset.mem_singleton] using hv
    subst v
    simp [FirstTreeTraversalPlan.root, FirstTreeTraversalPlan.cost, initialEndpoint_stretchedDistance]
  | join p q hp hq =>
    rcases Finset.mem_union.mp hv with hv | hv
    · have hh := hp hv
      have hq₀ := initialEndpoint_planCost_nonneg q
      have he := firstTreeOccurrenceEdgeCost_nonneg p.root q.root
      change initialEndpoint_stretchedDistance p.root v ≤ p.cost + q.cost + occurrenceEdgeCost p.root q.root
      linarith
    · have hh := hq hv
      have hp₀ := initialEndpoint_planCost_nonneg p
      have ht := initialEndpoint_stretchedDistance_triangle p.root q.root v
      have he := initialEndpoint_stretchedDistance_le_edgeCost p.root q.root
      change initialEndpoint_stretchedDistance p.root v ≤ p.cost + q.cost + occurrenceEdgeCost p.root q.root
      linarith

/-- Every pair of sites of a support is controlled by the minimum
support-tree length. No label or degree multiplicity occurs. -/
theorem initialEndpoint_stretchedDistance_le_support (S : Finset FieldOccurrence)
    (u v : FieldOccurrence) (hu : u ∈ S) (hv : v ∈ S) :
    initialEndpoint_stretchedDistance u v ≤ anchoredTreeLength S := by
  obtain ⟨T, hT, hmin, _⟩ := anchoredTreeLength_attains_minimum S ⟨u, hu⟩
  obtain ⟨p, hroot, hsupp, hcost⟩ := firstTreeWeightedSupport_exists_plan T hT.connected
    Subtype.val (⟨u, hu⟩ : S)
  have hvp : v ∈ p.support := by
    rw [hsupp]
    exact Finset.mem_image.mpr ⟨⟨v,hv⟩, Finset.mem_univ _, rfl⟩
  have hdist := initialEndpoint_plan_rootDistance p v hvp
  rw [hroot] at hdist
  apply hdist.trans
  apply hcost.trans_eq
  rw [hmin]
  rfl

/-- The full tuple diameter, including coincident sites, is bounded
by the square of the original minimum support-tree length. -/
theorem initialEndpoint_positionDiameter_le_support {n : ℕ} (hn : 0 < n)
    (v : Fin n → FieldOccurrence) :
    conditionalRGTupleDiameter (fun i => (v i).2) ≤
      anchoredTreeLength (Finset.univ.image v) ^ 2 := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S := Finset.univ.image v
  have hmem (i : Fin n) : v i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hnonneg : 0 ≤ anchoredTreeLength S := by
    simpa only [initialEndpoint_stretchedDistance, sub_self, norm_zero, Real.sqrt_zero] using
      initialEndpoint_stretchedDistance_le_support S (v ⟨0,hn⟩) (v ⟨0,hn⟩)
        (hmem _) (hmem _)
  apply csSup_le
  · exact Set.range_nonempty (fun ij : Fin n × Fin n =>
      momentumNorm (((v ij.1).2.1 : ℝ) - ((v ij.2).2.1 : ℝ),
        ((v ij.1).2.2 : ℝ) - ((v ij.2).2.2 : ℝ)))
  · rintro _ ⟨⟨i,j⟩, rfl⟩
    have hd := initialEndpoint_stretchedDistance_le_support S (v i) (v j) (hmem i) (hmem j)
    have he : momentumNorm (((v i).2.1 : ℝ) - ((v j).2.1 : ℝ),
        ((v i).2.2 : ℝ) - ((v j).2.2 : ℝ)) =
        ‖firstTreeOccurrencePosition (v i) - firstTreeOccurrencePosition (v j)‖ := by
      simp [momentumNorm, firstTreeOccurrencePosition, Complex.norm_def, Complex.normSq_apply, pow_two]
    dsimp only
    rw [he]
    have hs := Real.sq_sqrt (norm_nonneg
      (firstTreeOccurrencePosition (v i) - firstTreeOccurrencePosition (v j)))
    have hz := Real.sqrt_nonneg ‖firstTreeOccurrencePosition (v i) - firstTreeOccurrencePosition (v j)‖
    unfold initialEndpoint_stretchedDistance at hd
    nlinarith

/-- The exact two source tree metrics and the diameter satisfy the
numerical reserve estimate, with constants fixed before temperature. -/
theorem initialEndpoint_supportSpatialWeight_le {n : ℕ} (hn : 0 < n)
    (v : Fin n → FieldOccurrence) (hv : Function.Injective v)
    (s κ a η : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ) (hη : 0 < η)
    (hmargin : 2 * κ * Real.sqrt s + η ≤ a) :
    (1 + s * conditionalRGTupleDiameter (fun i => (v i).2)) ^ 2 *
        Real.exp (2 * κ * conditionalRGPositionTreeLength s (fun i => (v i).2)) ≤
      (1 + 4 / η ^ 2 + 24 / η ^ 4) *
        Real.exp (a * anchoredTreeLength (Finset.univ.image v)) := by
  let S := Finset.univ.image v
  have hmem (i : Fin n) : v i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have ht : 0 ≤ anchoredTreeLength S := by
    simpa only [initialEndpoint_stretchedDistance, sub_self, norm_zero, Real.sqrt_zero] using
      initialEndpoint_stretchedDistance_le_support S (v ⟨0,hn⟩) (v ⟨0,hn⟩) (hmem _) (hmem _)
  have hd : 0 ≤ conditionalRGTupleDiameter (fun i => (v i).2) := by
    apply le_csSup
    · exact (Set.finite_range _).bddAbove
    · exact ⟨(⟨0,hn⟩,⟨0,hn⟩), by simp [momentumNorm]⟩
  exact initialEndpoint_spatialWeight_le s κ a η _ _ _ hs.le hs₁ hκ hη ht hd
    (initialEndpoint_positionDiameter_le_support hn v)
    (initialEndpoint_positionTreeLength_le_support hn s hs.le v hv) hmargin

end TiltedIsing.Impl.RG

/-!
## Statement — internal EndpointDiameter helpers

These declarations are internal proof ingredients for the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. They are not the endpoint-verification source node.

Verbatim statements:

```lean
theorem initialEndpoint_stretchedDistance_triangle (u v w : FieldOccurrence) :
    initialEndpoint_stretchedDistance u w ≤
      initialEndpoint_stretchedDistance u v + initialEndpoint_stretchedDistance v w

theorem initialEndpoint_stretchedDistance_le_edgeCost (u v : FieldOccurrence) :
    initialEndpoint_stretchedDistance u v ≤ occurrenceEdgeCost u v

theorem initialEndpoint_planCost_nonneg (p : FirstTreeTraversalPlan) : 0 ≤ p.cost

theorem initialEndpoint_plan_rootDistance (p : FirstTreeTraversalPlan)
    (v : FieldOccurrence) (hv : v ∈ p.support) :
    initialEndpoint_stretchedDistance p.root v ≤ p.cost

theorem initialEndpoint_stretchedDistance_le_support (S : Finset FieldOccurrence)
    (u v : FieldOccurrence) (hu : u ∈ S) (hv : v ∈ S) :
    initialEndpoint_stretchedDistance u v ≤ anchoredTreeLength S

theorem initialEndpoint_positionDiameter_le_support {n : ℕ} (hn : 0 < n)
    (v : Fin n → FieldOccurrence) :
    conditionalRGTupleDiameter (fun i => (v i).2) ≤
      anchoredTreeLength (Finset.univ.image v) ^ 2

theorem initialEndpoint_supportSpatialWeight_le {n : ℕ} (hn : 0 < n)
    (v : Fin n → FieldOccurrence) (hv : Function.Injective v)
    (s κ a η : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ) (hη : 0 < η)
    (hmargin : 2 * κ * Real.sqrt s + η ≤ a) :
    (1 + s * conditionalRGTupleDiameter (fun i => (v i).2)) ^ 2 *
        Real.exp (2 * κ * conditionalRGPositionTreeLength s (fun i => (v i).2)) ≤
      (1 + 4 / η ^ 2 + 24 / η ^ 4) *
        Real.exp (a * anchoredTreeLength (Finset.univ.image v))
```

- Traversal plans retain their actual tree costs and can be rooted at any occurrence.
- Pairwise square-root distance is bounded by the minimum support-tree length.
- Taking the finite supremum gives diameter ≤ treeLength², including coincident sites.
- The final spatial-weight inequality uses the actual source metrics with only the explicit exponent margin.
-/
