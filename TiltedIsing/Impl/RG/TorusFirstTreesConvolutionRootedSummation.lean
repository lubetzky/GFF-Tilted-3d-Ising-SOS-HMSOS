-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualConvolution
public import TiltedIsing.Impl.RG.FirstTreesSupportActivity
import Mathlib.Tactic

/-! # Rooted-tree summation for all-mode torus convolution nodes

The pattern activity in this module is the coefficient 1-norm of the all-character Gaussian
convolution node. The torus support and rooted-tree recursion are unchanged; the anchored
activity estimate is kept explicit as an input (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

noncomputable section

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns

local instance torusFirstTreesConvolutionVertexDecidableEq (T : RGTorusShape) :
    DecidableEq (QuotientHexVertex (rgPeriodLattice T.basis)) := Classical.decEq _

/-- The actual all-mode one-pattern activity: the coefficient 1-norm of its normalized fast
Gaussian convolution polynomial, with the unnormalized slow Gaussian factor retained. -/
@[expose] noncomputable def torusFirstTreesConvolutionPatternActivity
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (P : RGTorusPattern T) : ℝ≥0∞ :=
  ∑ U : Finset (Fin (2 * Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))),
    ENNReal.ofReal ‖(monomialBasis
      (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))).coord U
      (torusFirstTreesActualConvolutionReducedNode D β ξ hT w y cutoff A {P})‖

/-- Aggregate all labelled torus patterns with a fixed quotient support, preserving
multiplicity when different orientations or edge data have the same support. -/
@[expose] noncomputable def torusFirstTreesConvolutionSupportActivity
    {T : RGTorusShape} (activity : RGTorusPattern T → ℝ≥0∞)
    (S : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) : ℝ≥0∞ :=
  firstTreeSupportActivity rgTorusPatternSupport activity S

/-- Rooted-tree summation for the actual all-mode convolution activity, conditional on its
anchored rooted estimate. -/
theorem torusFirstTrees_convolution_tree_bound_of_rootedInput
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (G u δ : ℝ≥0∞)
    (hG : G = ⨆ x, ∑' z, edge x z) (hfinite : G < ⊤)
    (hrooted : ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' P, if x ∈ rgTorusPatternSupport P then
        torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P *
          TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0) ≤ δ)
    (hsmall : G * δ ≤ u)
    (S : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    TiltedIsing.Impl.treeSum (torusFirstTreesConvolutionSupportActivity
        (fun P => torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P))
        edge S ≤
      torusFirstTreesConvolutionSupportActivity
        (fun P => torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P) S *
        TiltedIsing.Impl.rootedTreeExpWeight u S := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  letI : Fintype (QuotientHexVertex (rgPeriodLattice T.basis)) := Fintype.ofFinite _
  exact firstTreePattern_bound_of_rooted rgTorusPatternSupport
    (fun P => torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P)
    edge G u δ hG hfinite hrooted hsmall S

/-- Separate anchored thin and fat estimates combine into the rooted input for the all-mode
convolution node. This helper does not assume either analytic estimate inside a source result. -/
theorem torusFirstTrees_convolution_rootedInput_add_of_thinFat
    {T : RGTorusShape} (activity thin fat : RGTorusPattern T → ℝ≥0∞)
    (hdom : ∀ P, activity P ≤ thin P + fat P)
    (u δthin δfat : ℝ≥0∞)
    (hthin : ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' P, if x ∈ rgTorusPatternSupport P then
        thin P * TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0)
          ≤ δthin)
    (hfat : ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' P, if x ∈ rgTorusPatternSupport P then
        fat P * TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0)
          ≤ δfat) :
    ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' P, if x ∈ rgTorusPatternSupport P then
        activity P * TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0)
          ≤ δthin + δfat := by
  intro x
  calc
    (∑' P, if x ∈ rgTorusPatternSupport P then
        activity P * TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0)
      ≤ ∑' P, if x ∈ rgTorusPatternSupport P then
          (thin P + fat P) *
            TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0 := by
          apply ENNReal.tsum_le_tsum
          intro P
          by_cases hx : x ∈ rgTorusPatternSupport P
          · simp only [hx, ite_true]
            exact mul_le_mul_of_nonneg_right (hdom P) bot_le
          · simp [hx]
    _ = (∑' P, if x ∈ rgTorusPatternSupport P then
          thin P * TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0) +
        ∑' P, if x ∈ rgTorusPatternSupport P then
          fat P * TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0 := by
          rw [← ENNReal.tsum_add]
          apply tsum_congr
          intro P
          by_cases hx : x ∈ rgTorusPatternSupport P
          · simp [hx, add_mul]
          · simp [hx]
    _ ≤ δthin + δfat := add_le_add (hthin x) (hfat x)

/-! ## Statements

### All-mode rooted-tree bound

Lean statement, verbatim:

```lean
theorem torusFirstTrees_convolution_tree_bound_of_rootedInput
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (G u δ : ℝ≥0∞)
    (hG : G = ⨆ x, ∑' z, edge x z) (hfinite : G < ⊤)
    (hrooted : ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' P, if x ∈ rgTorusPatternSupport P then
        torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P *
          TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0) ≤ δ)
    (hsmall : G * δ ≤ u)
    (S : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    TiltedIsing.Impl.treeSum (torusFirstTreesConvolutionSupportActivity
        (fun P => torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P))
        edge S ≤
      torusFirstTreesConvolutionSupportActivity
        (fun P => torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P) S *
        TiltedIsing.Impl.rootedTreeExpWeight u S
```

- Actual carrier: each activity is the coefficient 1-norm of the all-character Gaussian convolution node.
- Torus support: pattern support is `rgTorusPatternSupport P`; multiplicities are retained by the support activity.
- Rooted input and conclusion: `hrooted`, `hsmall`, and the edge row-sum hypotheses are exactly the generic rooted-tree inputs.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`]; the analytic rooted input remains a separate estimate.

### Thin/fat rooted-input combination

Lean statement, verbatim:

```lean
theorem torusFirstTrees_convolution_rootedInput_add_of_thinFat
    {T : RGTorusShape} (activity thin fat : RGTorusPattern T → ℝ≥0∞)
    (hdom : ∀ P, activity P ≤ thin P + fat P)
    (u δthin δfat : ℝ≥0∞)
    (hthin : ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' P, if x ∈ rgTorusPatternSupport P then
        thin P * TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0)
          ≤ δthin)
    (hfat : ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' P, if x ∈ rgTorusPatternSupport P then
        fat P * TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0)
          ≤ δfat) :
    ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' P, if x ∈ rgTorusPatternSupport P then
        activity P * TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0)
          ≤ δthin + δfat
```

- Thin and fat inputs: `hthin` and `hfat` are separate anchored sums; `hdom` transfers them to the actual activity.
- Conclusion: the all-mode rooted activity input is bounded by `δthin + δfat`.
- Source: bookkeeping in the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end

end TiltedIsing.Impl.RG

end
