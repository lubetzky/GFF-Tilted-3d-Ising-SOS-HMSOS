-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryBulkCoefficient
public import TiltedIsing.Impl.Sos.MixedEnvelopesGasSum

/-! # Complete finite planar decorated collections
§3.2.5 [`sec:sos-mixed-coefficients`]; §4.2 [`sec:sos-canonical`].
Every index carries its entire actual two-stage history. There are no
window or realization labels in the counting carrier. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- A source collection of distinct connected patterns with disjoint
triangle supports. Containment in a window or reference is imposed
separately, without altering the component's physical history carrier. -/
abbrev SosPlanarPatternCollection :=
  {F : Finset SosPlanarHistoryPattern // (F : Set SosPlanarHistoryPattern).Pairwise fun P Q =>
    Disjoint (triangleSupport P.tiles) (triangleSupport Q.tiles)}

/-- Complete actual decorations of one collection in a containing reference.
Outer defects, intermediate, inner defects and final spins are all retained. -/
abbrev SosPlanarCollectionDecorations (φ : PlanarFootprintReference) (β : ℝ)
    (F : Finset SosPlanarHistoryPattern) :=
  ∀ P : ↥F, SosPlanarContributingHistory φ β P.1.tiles

/-- Literal product of physical component Boltzmann weights. -/
def sosPlanarCollectionWeight (φ : PlanarFootprintReference) (β : ℝ)
    (F : Finset SosPlanarHistoryPattern) (d : SosPlanarCollectionDecorations φ β F) : ENNReal :=
  ∏ P : ↥F, ENNReal.ofReal (Real.exp (-β * (d P).1.excess))

/-- Independent inverse transports of every complete decorated component.
The geometric source collection itself is unchanged. -/
def sosPlanarCollectionReferenceEquiv (φ ψ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (F : Finset SosPlanarHistoryPattern)
    (hφ : ∀ P ∈ F, (P.tiles : Set _) ⊆ φ.tiling)
    (hψ : ∀ P ∈ F, (P.tiles : Set _) ⊆ ψ.tiling) :
    SosPlanarCollectionDecorations φ β F ≃ SosPlanarCollectionDecorations ψ β F :=
  Equiv.piCongrRight fun P => planarHistory_contributingReferenceEquiv_of_radius
    φ ψ β hR P.1.tiles (hφ P.1 P.2) (hψ P.1 P.2) P.1.connected

/-- Collection transport preserves the two physical energies separately
at every connected component, as well as its thin/fat label. -/
theorem sosPlanarCollectionReferenceEquiv_data (φ ψ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (F : Finset SosPlanarHistoryPattern)
    (hφ : ∀ P ∈ F, (P.tiles : Set _) ⊆ φ.tiling)
    (hψ : ∀ P ∈ F, (P.tiles : Set _) ⊆ ψ.tiling)
    (d : SosPlanarCollectionDecorations φ β F) (P : ↥F) :
    let e := sosPlanarCollectionReferenceEquiv φ ψ β hR F hφ hψ
    (e d P).1.excess1 = (d P).1.excess1 ∧
    (e d P).1.excess2 = (d P).1.excess2 ∧
    ((e d P).1.summandThin β P.1.tiles ↔ (d P).1.summandThin β P.1.tiles) :=
  planarHistory_contributingReferenceEquiv_data_of_radius φ ψ β hR P.1.tiles
    (hφ P.1 P.2) (hψ P.1 P.2) P.1.connected (d P)

/-- Full decorated collection weights agree before any internal sum. -/
theorem sosPlanarCollectionReferenceEquiv_weight (φ ψ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (F : Finset SosPlanarHistoryPattern)
    (hφ : ∀ P ∈ F, (P.tiles : Set _) ⊆ φ.tiling)
    (hψ : ∀ P ∈ F, (P.tiles : Set _) ⊆ ψ.tiling)
    (d : SosPlanarCollectionDecorations φ β F) :
    sosPlanarCollectionWeight ψ β F (sosPlanarCollectionReferenceEquiv φ ψ β hR F hφ hψ d) =
      sosPlanarCollectionWeight φ β F d := by
  apply Finset.prod_congr rfl
  intro P _
  have he := sosPlanarCollectionReferenceEquiv_data φ ψ β hR F hφ hψ d P
  simp only [SosFinitePlanarHistory.excess, he.1, he.2.1]

/-- The collection partition is literally the sum over all complete
component histories; reference independence holds before or after summing. -/
theorem sosPlanarCollectionPartition_reference_independent (φ ψ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (F : Finset SosPlanarHistoryPattern)
    (hφ : ∀ P ∈ F, (P.tiles : Set _) ⊆ φ.tiling)
    (hψ : ∀ P ∈ F, (P.tiles : Set _) ⊆ ψ.tiling) :
    (∑' d : SosPlanarCollectionDecorations φ β F, sosPlanarCollectionWeight φ β F d) =
      ∑' d : SosPlanarCollectionDecorations ψ β F, sosPlanarCollectionWeight ψ β F d := by
  rw [← (sosPlanarCollectionReferenceEquiv φ ψ β hR F hφ hψ).tsum_eq]
  exact tsum_congr fun d => (sosPlanarCollectionReferenceEquiv_weight φ ψ β hR F hφ hψ d).symm

/-- Restricting the literal sum to its contributing subtype removes
only zero summands, without introducing any representation labels. -/
theorem sosPlanarContributingHistory_tsum (φ : PlanarFootprintReference) (β : ℝ)
    (Q : Finset (HexVertex × HexVertex)) :
    (∑' h : SosPlanarContributingHistory φ β Q,
      ENNReal.ofReal (Real.exp (-β * h.1.excess))) = sosPlanarEnlargedCoefficientAt φ β Q := by
  classical
  let e : SosPlanarContributingHistory φ β Q ≃
      ↥{h : SosFinitePlanarHistory φ | h.summandIncluded β Q} := {
    toFun := fun h => ⟨h.1, h.2⟩
    invFun := fun h => ⟨h.1, h.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  calc
    _ = ∑' h : ↥{h : SosFinitePlanarHistory φ | h.summandIncluded β Q},
        ENNReal.ofReal (Real.exp (-β * h.1.excess)) := e.tsum_eq _
    _ = _ := by
      unfold sosPlanarEnlargedCoefficientAt
      simpa only [Set.indicator, Set.mem_setOf_eq] using
        (tsum_subtype {h : SosFinitePlanarHistory φ | h.summandIncluded β Q}
          (fun h => ENNReal.ofReal (Real.exp (-β * h.excess))))

/-- Every internal history has been summed in the coefficient product.
This identity holds also when a pattern has no contributing histories. -/
theorem sosPlanarCollectionPartition_eq_product (φ : PlanarFootprintReference) (β : ℝ)
    (F : Finset SosPlanarHistoryPattern) :
    (∑' d : SosPlanarCollectionDecorations φ β F, sosPlanarCollectionWeight φ β F d) =
      ∏ P ∈ F, sosPlanarEnlargedCoefficientAt φ β P.tiles := by
  unfold sosPlanarCollectionWeight SosPlanarCollectionDecorations
  rw [sosBudget_tsum_pi_prod (fun P : ↥F => SosPlanarContributingHistory φ β P.1.tiles)
    (fun P h => ENNReal.ofReal (Real.exp (-β * h.1.excess)))]
  simp_rw [sosPlanarContributingHistory_tsum]
  exact Finset.prod_coe_sort F (fun P => sosPlanarEnlargedCoefficientAt φ β P.tiles)

/-- A containing reference can be eliminated separately at every member
of a compatible finite collection, giving the literal bulk coefficient. -/
theorem sosPlanarCollectionPartition_eq_bulk_product (φ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (F : Finset SosPlanarHistoryPattern)
    (hφ : ∀ P ∈ F, (P.tiles : Set _) ⊆ φ.tiling) :
    (∑' d : SosPlanarCollectionDecorations φ β F, sosPlanarCollectionWeight φ β F d) =
      ∏ P ∈ F, (sosPlanarEnlargedParts β P).1 := by
  rw [sosPlanarCollectionPartition_eq_product]
  apply Finset.prod_congr rfl
  intro P hP
  exact (congrArg Prod.fst (sosPlanarEnlargedParts_eq_literal β hR P φ (hφ P hP))).symm

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `SosPlanarPatternCollection`

```lean
abbrev SosPlanarPatternCollection
```

### `SosPlanarCollectionDecorations`

```lean
abbrev SosPlanarCollectionDecorations (φ : PlanarFootprintReference) (β : ℝ)
 (F: Finset SosPlanarHistoryPattern)
```

### `sosPlanarCollectionWeight`

```lean
def sosPlanarCollectionWeight (φ : PlanarFootprintReference) (β : ℝ)
 (F: Finset SosPlanarHistoryPattern) (d: SosPlanarCollectionDecorations φ β F): ENNReal
```

### `sosPlanarCollectionReferenceEquiv`

```lean
def sosPlanarCollectionReferenceEquiv (φ ψ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (F: Finset SosPlanarHistoryPattern)
 (hφ : ∀ P ∈ F, (P.tiles: Set _) ⊆ φ.tiling)
 (hψ : ∀ P ∈ F, (P.tiles: Set _) ⊆ ψ.tiling):
 SosPlanarCollectionDecorations φ β F ≃ SosPlanarCollectionDecorations ψ β F
```

### `sosPlanarCollectionReferenceEquiv_data`

```lean
theorem sosPlanarCollectionReferenceEquiv_data (φ ψ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (F: Finset SosPlanarHistoryPattern)
 (hφ : ∀ P ∈ F, (P.tiles: Set _) ⊆ φ.tiling)
 (hψ : ∀ P ∈ F, (P.tiles: Set _) ⊆ ψ.tiling)
 (d: SosPlanarCollectionDecorations φ β F) (P: ↥F):
 let e
```

### `sosPlanarCollectionReferenceEquiv_weight`

```lean
theorem sosPlanarCollectionReferenceEquiv_weight (φ ψ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (F: Finset SosPlanarHistoryPattern)
 (hφ : ∀ P ∈ F, (P.tiles: Set _) ⊆ φ.tiling)
 (hψ : ∀ P ∈ F, (P.tiles: Set _) ⊆ ψ.tiling)
 (d: SosPlanarCollectionDecorations φ β F):
 sosPlanarCollectionWeight ψ β F (sosPlanarCollectionReferenceEquiv φ ψ β hR F hφ hψ d) =
 sosPlanarCollectionWeight φ β F d
```

### `sosPlanarCollectionPartition_reference_independent`

```lean
theorem sosPlanarCollectionPartition_reference_independent (φ ψ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (F: Finset SosPlanarHistoryPattern)
 (hφ : ∀ P ∈ F, (P.tiles: Set _) ⊆ φ.tiling)
 (hψ : ∀ P ∈ F, (P.tiles: Set _) ⊆ ψ.tiling):
 (∑' d: SosPlanarCollectionDecorations φ β F, sosPlanarCollectionWeight φ β F d) =
 ∑' d: SosPlanarCollectionDecorations ψ β F, sosPlanarCollectionWeight ψ β F d
```

### `sosPlanarContributingHistory_tsum`

```lean
theorem sosPlanarContributingHistory_tsum (φ : PlanarFootprintReference) (β : ℝ)
 (Q: Finset (HexVertex × HexVertex)):
 (∑' h: SosPlanarContributingHistory φ β Q,
 ENNReal.ofReal (Real.exp (-β * h.1.excess))) = sosPlanarEnlargedCoefficientAt φ β Q
```

### `sosPlanarCollectionPartition_eq_product`

```lean
theorem sosPlanarCollectionPartition_eq_product (φ : PlanarFootprintReference) (β : ℝ)
 (F: Finset SosPlanarHistoryPattern):
 (∑' d: SosPlanarCollectionDecorations φ β F, sosPlanarCollectionWeight φ β F d) =
 ∏ P ∈ F, sosPlanarEnlargedCoefficientAt φ β P.tiles
```

### `sosPlanarCollectionPartition_eq_bulk_product`

```lean
theorem sosPlanarCollectionPartition_eq_bulk_product (φ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (F: Finset SosPlanarHistoryPattern)
 (hφ : ∀ P ∈ F, (P.tiles: Set _) ⊆ φ.tiling):
 (∑' d: SosPlanarCollectionDecorations φ β F, sosPlanarCollectionWeight φ β F d) =
 ∏ P ∈ F, (sosPlanarEnlargedParts β P).1
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
