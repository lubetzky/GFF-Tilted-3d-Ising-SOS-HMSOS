-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesConvolutionRootedSummation
public import TiltedIsing.Impl.RG.FirstTreesPatternSeries
import Mathlib.Tactic

/-! # Occurrence-labelled torus trees factor through pattern supports

The tree sum keeps every labelled torus pattern assignment, including distinct patterns with
the same support.  The generic pattern-to-support identity therefore applies on the quotient
torus without replacing the occurrence carrier or discarding fibre multiplicities
(the proof of Theorem 5.15 [`thm:torus-first-step`]; planar model `firstTreePatternSeries_eq_supportSeries`).
-/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

/-- Exact torus occurrence-to-support comparison for the actual reduced-node activity.  The
left side sums over every labelled pattern at every vertex of every tree; the right side first
aggregates those labels over each support fibre, preserving multiplicity. -/
theorem torusFirstTrees_actualOccurrenceSeries_eq_supportSeries
    {T : RGTorusShape}
    (activity : RGTorusPattern T → ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
    firstTreePatternSeries rgTorusPatternSupport activity edge root =
      firstTreeLabelledSupportSeries
        (firstTreeSupportActivity rgTorusPatternSupport activity) edge root := by
  exact firstTreePatternSeries_eq_supportSeries
    rgTorusPatternSupport activity edge root

/-- The same exact factorization for the actual all-mode Gaussian-convolution node. -/
theorem torusFirstTrees_convolutionOccurrenceSeries_eq_supportSeries
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
    firstTreePatternSeries rgTorusPatternSupport
        (fun P => torusFirstTreesConvolutionPatternActivity
          D β ξ hT w y cutoff A P) edge root =
      firstTreeLabelledSupportSeries
        (firstTreeSupportActivity rgTorusPatternSupport
          (fun P => torusFirstTreesConvolutionPatternActivity
            D β ξ hT w y cutoff A P)) edge root := by
  exact torusFirstTrees_actualOccurrenceSeries_eq_supportSeries
    (fun P => torusFirstTreesConvolutionPatternActivity
      D β ξ hT w y cutoff A P) edge root

/-! ## Statements

### Actual torus occurrence-to-support comparison

Lean statement, verbatim:

```lean
theorem torusFirstTrees_actualOccurrenceSeries_eq_supportSeries
    {T : RGTorusShape}
    (activity : RGTorusPattern T → ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
    firstTreePatternSeries rgTorusPatternSupport activity edge root =
      firstTreeLabelledSupportSeries
        (firstTreeSupportActivity rgTorusPatternSupport activity) edge root
```

- Pattern labels: `activity` is evaluated on the full `RGTorusPattern T` carrier and is summed
  before support aggregation.
- Support map: `rgTorusPatternSupport` sends each labelled pattern to its actual finite quotient
  support.
- Tree kernel and root: `edge` and `root` are the torus contraction-edge kernel and its fixed
  quotient root.
- Conclusion: the original labelled tree series equals the support series whose activity is the
  sum over every fibre; equal supports retain all their original labels.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`]; planar identity
  `firstTreePatternSeries_eq_supportSeries`.

### Actual convolution activity

Lean statement, verbatim:

```lean
theorem torusFirstTrees_convolutionOccurrenceSeries_eq_supportSeries
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
    firstTreePatternSeries rgTorusPatternSupport
        (fun P => torusFirstTreesConvolutionPatternActivity
          D β ξ hT w y cutoff A P) edge root =
      firstTreeLabelledSupportSeries
        (firstTreeSupportActivity rgTorusPatternSupport
          (fun P => torusFirstTreesConvolutionPatternActivity
            D β ξ hT w y cutoff A P)) edge root
```

- All actual first-integration parameters occur in
  `torusFirstTreesConvolutionPatternActivity` without additional assumptions.
- The conclusion factors the actual reduced-node occurrence activity through quotient supports,
  preserving support-fibre multiplicity exactly.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG
