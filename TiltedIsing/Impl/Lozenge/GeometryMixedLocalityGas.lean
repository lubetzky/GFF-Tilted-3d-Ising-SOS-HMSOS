-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedGasIdentity
public import TiltedIsing.Impl.Lozenge.GeometryMixedUnionConnectivity

/-!
# The source mixed gas on connected patterns in the reference tiling

Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. The actual component bijection
preserves restrictions and weights. Its coefficient expansion is over
exactly the source's connected patterns with disjoint triangle supports.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Connected finite patterns of the fixed reference tiling, with
pairwise disjoint triangle supports (eq. (3.10) [`eq:mixed-gas`]; Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
abbrev TilingPatternCollection (φ : PlanarFootprintReference) :=
  ↥{G : DisjointPatternCollection | ∀ P ∈ G.val,
    (P : Set (HexVertex × HexVertex)) ⊆ φ.tiling ∧
      (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected}

theorem restrictedMixedCoefficient_eq_zero_of_not_pattern (φ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (A : Set (Finset Square))
    (P : Finset (HexVertex × HexVertex))
    (hn : ¬ ((P : Set _) ⊆ φ.tiling ∧
      (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected)) :
    restrictedMixedCoefficient φ β hR A P = 0 := by
  unfold restrictedMixedCoefficient
  apply ENNReal.tsum_eq_zero.mpr
  intro F
  split_ifs with hF
  · exact False.elim (hn (mixedSummand_pattern φ β hR P F hF.1))
  · rfl

/-- Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]: grouping by actual
components is a weight-preserving bijection, giving the exact pattern
gas identity, for any availability restriction. In particular the
source's finite local restrictions are covered. -/
theorem mixedLocality_gas (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset Square)) :
    (∃ e : AvailableDefectFamily A ≃ MixedPatternDecoration φ β hR A,
      (∀ F, patternDecorationBlocks φ β hR A (e F) = mixedComponents φ β hR F.val) ∧
      (∀ F, (∏ D ∈ F.val, hmsosDefectActivity φ β D) =
        ∏ P : ↥(e F).1.val, ∏ D ∈ ((e F).2 P).val, hmsosDefectActivity φ β D) ∧
      (∀ F, ∀ P : ↥(e F).1.val,
        (P.val : Set _) ⊆ φ.tiling ∧
          (honeycomb.induce (triangleSupport P.val : Set HexVertex)).Connected)) ∧
    hmsosSupportGas φ β A =
      ∑' G : TilingPatternCollection φ,
        ∏ P ∈ G.val.val, restrictedMixedCoefficient φ β hR A P := by
  obtain ⟨⟨e,he,hw⟩,hgas⟩ := mixedGas_grouping φ β hR A
  refine ⟨⟨e,he,hw,?_⟩,?_⟩
  · intro F P
    exact mixedSummand_pattern φ β hR P.val ((e F).2 P).val ((e F).2 P).property.1
  · rw [hgas]
    apply Eq.symm
    apply tsum_subtype_eq_of_support_subset
      (f := fun G : DisjointPatternCollection =>
        ∏ P ∈ G.val, restrictedMixedCoefficient φ β hR A P)
      (s := {G : DisjointPatternCollection | ∀ P ∈ G.val,
        (P : Set (HexVertex × HexVertex)) ⊆ φ.tiling ∧
          (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected})
    intro G hG P hP
    by_contra hn
    have hz := restrictedMixedCoefficient_eq_zero_of_not_pattern φ β hR A P hn
    exact hG (Finset.prod_eq_zero hP hz)

end
end TiltedIsing.Impl.Lozenge

/-!
## `st:mixed-locality-gas`

```lean
theorem mixedLocality_gas (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset Square)) :
    (∃ e : AvailableDefectFamily A ≃ MixedPatternDecoration φ β hR A,
      (∀ F, patternDecorationBlocks φ β hR A (e F) = mixedComponents φ β hR F.val) ∧
      (∀ F, (∏ D ∈ F.val, hmsosDefectActivity φ β D) =
        ∏ P : ↥(e F).1.val, ∏ D ∈ ((e F).2 P).val, hmsosDefectActivity φ β D) ∧
      (∀ F, ∀ P : ↥(e F).1.val,
        (P.val : Set _) ⊆ φ.tiling ∧
          (honeycomb.induce (triangleSupport P.val : Set HexVertex)).Connected)) ∧
    hmsosSupportGas φ β A =
      ∑' G : TilingPatternCollection φ,
        ∏ P ∈ G.val.val, restrictedMixedCoefficient φ β hR A P
```

* Reference and scale regime: `φ`, `β`, `hR` are the monotone reference and history scales.
* Any source availability restriction: `A`; the theorem is stronger than the finite local case, with no extra finiteness or summability premise.
* Every compatible family and every decorated collection: the equivalence `e` quantifies over the full carriers `AvailableDefectFamily A` and `MixedPatternDecoration φ β hR A`.
* The forward map is actual component grouping: `patternDecorationBlocks ... (e F) = mixedComponents ... F.val`.
* The inverse is actual union: `availableComponentEquiv` and `patternDecorationEquiv` are composed in `mixedGasEquiv`; their two inverse laws are proved, rather than inferred from carrier cardinalities.
* Connected coefficient summands with exact union P: each fiber in `MixedPatternDecoration` contains precisely `IsPlanarMixedSummand` and the availability test.
* Disjoint triangle supports: `DisjointPatternCollection` in the decoration and `TilingPatternCollection` in the gas; touching geometric boundaries are permitted.
* Actual activity products: the second bijection clause is the product identity, including the empty family.
* Patterns are connected and lie in φ: the third bijection clause, and the definition of `TilingPatternCollection`.
* The displayed gas identity: the second main conclusion equates the source compatible-support gas `hmsosSupportGas` with the sum of products of `restrictedMixedCoefficient`.
* The defect-gas side is the compatible-polymer expansion at Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`], using the actual HMSOS-restricted one-step counts already proved in `hmsosDefectActivity`; no independent tiling weights are substituted.
* No new constants: all sums are in ENNReal, retaining an infinite area/partition value when present.
-/
