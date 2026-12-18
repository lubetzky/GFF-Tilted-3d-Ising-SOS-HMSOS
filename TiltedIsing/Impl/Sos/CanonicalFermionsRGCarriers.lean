-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryFatGeometry
public import TiltedIsing.Impl.Sos.CanonicalFermionsEntropy
public import TiltedIsing.Impl.RG.HmsosRgLiftCarrier
public import TiltedIsing.Impl.RG.PropFermionInputPlanar

/-! # Actual SOS coefficients in the generic RG edge carriers
§4.2 [`sec:sos-canonical`]. Geometry maps retain every edge orbit and orientation.
No one-step coefficient is substituted for an SOS history coefficient. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance sosRGTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The intrinsic physical planar pattern as an actual generic RG partial matching. -/
def SosPlanarHistoryPattern.toRG (P : SosPlanarHistoryPattern) : RGPlanarPattern := by
  let φ := Classical.choose P.extendable
  have hφ := Classical.choose_spec P.extendable
  apply hmsosRgPatternOfEdges P.tiles
    (fun e he => φ.isPerfectMatching.1 e (hφ he)) _ P.connected
    (fun _ he => planarReference_edge_black φ (hφ he))
  intro e he f hf hshare
  rcases hshare with h | h | h | h
  · obtain ⟨g, hg, hu⟩ := φ.isPerfectMatching.2 e.1
    exact (hu e ⟨hφ he, Or.inl rfl⟩).trans (hu f ⟨hφ hf, Or.inl h⟩).symm
  · obtain ⟨g, hg, hu⟩ := φ.isPerfectMatching.2 e.1
    exact (hu e ⟨hφ he, Or.inl rfl⟩).trans (hu f ⟨hφ hf, Or.inr h⟩).symm
  · obtain ⟨g, hg, hu⟩ := φ.isPerfectMatching.2 e.2
    exact (hu e ⟨hφ he, Or.inr rfl⟩).trans (hu f ⟨hφ hf, Or.inl h⟩).symm
  · obtain ⟨g, hg, hu⟩ := φ.isPerfectMatching.2 e.2
    exact (hu e ⟨hφ he, Or.inr rfl⟩).trans (hu f ⟨hφ hf, Or.inr h⟩).symm

@[simp] theorem SosPlanarHistoryPattern.toRG_edges (P : SosPlanarHistoryPattern) :
    hmsosRgPlanarEdges P.toRG = P.tiles := by
  unfold SosPlanarHistoryPattern.toRG
  rw [hmsosRgPatternOfEdges_edges]

/-- The RG carrier counts exactly the same physical lozenges. -/
theorem SosPlanarHistoryPattern.toRG_size (P : SosPlanarHistoryPattern) :
    rgPlanarPatternSize P.toRG = P.tiles.card := by
  rw [← hmsosRgPlanarEdges_card, P.toRG_edges]

/-- The literal planar history triple on every generic connected partial
matching. Nonextendable patterns have the source zero coefficient. -/
def sosRGPlanarParts (β : ℝ) (P : RGPlanarPattern) : ENNReal × ENNReal × ENNReal :=
  if h : ∃ φ : PlanarFootprintReference, (hmsosRgPlanarEdges P : Set _) ⊆ φ.tiling then
    sosPlanarEnlargedParts β ⟨hmsosRgPlanarEdges P, h, hmsosRgPlanarEdges_connected P⟩
  else (0,0,0)

/-- On the intrinsic planar carrier the adapter is precisely its literal triple. -/
theorem sosRGPlanarParts_toRG (β : ℝ) (P : SosPlanarHistoryPattern) :
    sosRGPlanarParts β P.toRG = sosPlanarEnlargedParts β P := by
  have he : ∃ φ : PlanarFootprintReference, (hmsosRgPlanarEdges P.toRG : Set _) ⊆ φ.tiling := by
    rw [P.toRG_edges]
    exact P.extendable
  rw [sosRGPlanarParts, dif_pos he]
  congr 1
  apply SosPlanarHistoryPattern.tiles_injective
  exact P.toRG_edges

/-- Actual canonical SOS coefficients on generic RG edge orbits, with
no merging of parallel orientations and no substitution of HMSOS scalars. -/
def sosRGTorusParts (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (T : RGTorusShape) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : RGTorusPattern T) : ENNReal × ENNReal × ENNReal :=
  sosCanonicalCoefficients K hK B (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)

/-- Entire labelled planar source coefficient, including all internal
SOS histories already summed and the actual liquid Kasteleyn factors. -/
def sosRGPlanarLabelledScalar (β : ℝ) (P : RGPlanarPattern) (a : ENNReal)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (A : ↥(hmsosRgPlanarEdges P) → ℂ) : ℂ :=
  (a.toReal : ℂ) * ∏ e : ↥(hmsosRgPlanarEdges P),
    rgPlanarBerezinEdgeCoefficient w y e.1 * Complex.exp (A e)

/-- Entire source dependence of every fully summed planar SOS coefficient. -/
theorem sosRGPlanarLabelledScalar_entire (β : ℝ) (P : RGPlanarPattern) (a : ENNReal)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    Differentiable ℂ (fun A => sosRGPlanarLabelledScalar β P a w y A) := by
  unfold sosRGPlanarLabelledScalar
  fun_prop

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `SosPlanarHistoryPattern.toRG`

```lean
def SosPlanarHistoryPattern.toRG (P: SosPlanarHistoryPattern): RGPlanarPattern
```

### `SosPlanarHistoryPattern.toRG_edges`

```lean
@[simp] theorem SosPlanarHistoryPattern.toRG_edges (P: SosPlanarHistoryPattern):
 hmsosRgPlanarEdges P.toRG = P.tiles
```

### `SosPlanarHistoryPattern.toRG_size`

```lean
theorem SosPlanarHistoryPattern.toRG_size (P: SosPlanarHistoryPattern):
 rgPlanarPatternSize P.toRG = P.tiles.card
```

### `sosRGPlanarParts`

```lean
def sosRGPlanarParts (β : ℝ) (P: RGPlanarPattern): ENNReal × ENNReal × ENNReal
```

### `sosRGPlanarParts_toRG`

```lean
theorem sosRGPlanarParts_toRG (β : ℝ) (P: SosPlanarHistoryPattern):
 sosRGPlanarParts β P.toRG = sosPlanarEnlargedParts β P
```

### `sosRGTorusParts`

```lean
def sosRGTorusParts (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (T: RGTorusShape) (hL: rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
 (P: RGTorusPattern T): ENNReal × ENNReal × ENNReal
```

### `sosRGPlanarLabelledScalar`

```lean
def sosRGPlanarLabelledScalar (β : ℝ) (P: RGPlanarPattern) (a: ENNReal)
 (w: LiquidHoneycombWeights) (y: Fin 3 → ℂ) (A: ↥(hmsosRgPlanarEdges P) → ℂ): ℂ
```

### `sosRGPlanarLabelledScalar_entire`

```lean
theorem sosRGPlanarLabelledScalar_entire (β : ℝ) (P: RGPlanarPattern) (a: ENNReal)
 (w: LiquidHoneycombWeights) (y: Fin 3 → ℂ):
 Differentiable ℂ (fun A => sosRGPlanarLabelledScalar β P a w y A)
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
