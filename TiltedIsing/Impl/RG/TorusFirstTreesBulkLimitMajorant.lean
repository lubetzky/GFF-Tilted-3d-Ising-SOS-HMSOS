-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesConvolutionRootedSummation
public import TiltedIsing.Impl.RG.FirstSourcesExternalLog
public import TiltedIsing.Impl.RG.TorusFirstTreesCarrierBridge
public import TiltedIsing.Impl.RG.FirstTreesPatternSeries
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Uniform rooted majorants from torus thin/fat node bounds

The thin and fat anchored node estimates are the only activity inputs to the rooted-tree
summation.  The finite rooted-kernel criterion is explicit, so the entropy-patch conclusion can
be supplied as the fat component when it lands (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open Filter
open scoped BigOperators ENNReal
open scoped Topology

namespace TiltedIsing.Impl.RG

noncomputable section

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns

local instance torusFirstTreesBulkMajorantPatternDecidableEq (T : RGTorusShape) :
    DecidableEq (RGTorusPattern T) := Classical.decEq _

local instance torusFirstTreesBulkMajorantVertexDecidableEq (T : RGTorusShape) :
    DecidableEq (QuotientHexVertex (rgPeriodLattice T.basis)) := Classical.decEq _

/-- The exact thin/fat node input to the torus rooted majorant. The first clause says that the
actual node activity is covered by the two envelopes; the remaining clauses are the anchored
rooted sums asserted for thin and fat nodes. -/
structure TorusFirstTreesThinFatNodeBounds {T : RGTorusShape}
    (activity thin fat : RGTorusPattern T → ℝ≥0∞)
    (u δthin δfat : ℝ≥0∞) : Prop where
  actual_le_thin_add_fat : ∀ P, activity P ≤ thin P + fat P
  thin_rooted : ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
    (∑' P, if x ∈ rgTorusPatternSupport P then
      thin P * TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0)
        ≤ δthin
  fat_rooted : ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
    (∑' P, if x ∈ rgTorusPatternSupport P then
      fat P * TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0)
        ≤ δfat

/-- The exact thin/fat node bounds give the anchored rooted sum of the actual torus activity.
No entropy-patch or fat-node estimate is built into this theorem. -/
theorem torusFirstTrees_actualRootedActivity_le_of_thinFatNodeBounds
    {T : RGTorusShape} (activity thin fat : RGTorusPattern T → ℝ≥0∞)
    (u δthin δfat : ℝ≥0∞)
    (hnode : TorusFirstTreesThinFatNodeBounds activity thin fat u δthin δfat) :
    ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' P, if x ∈ rgTorusPatternSupport P then
        activity P * TiltedIsing.Impl.rootedTreeExpWeight u (rgTorusPatternSupport P) else 0)
          ≤ δthin + δfat := by
  exact torusFirstTrees_convolution_rootedInput_add_of_thinFat activity thin fat
    hnode.actual_le_thin_add_fat u δthin δfat hnode.thin_rooted hnode.fat_rooted

/-- The rooted tree series of the actual torus pattern activities has a uniform absolute bound
and is finite, assuming only the exact thin/fat node-bound package in addition to the already
specified rooted-kernel criterion. The numeric right-hand side is independent of the root, the
torus shape, and the twist whenever the data and node-bound package are uniform in those
parameters. -/
theorem torusFirstTrees_uniformRootedMajorant_of_thinFatNodeBounds
    {T : RGTorusShape} (activity thin fat : RGTorusPattern T → ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (u : ℝ) (G δthin δfat : ℝ≥0∞)
    (hu : 0 < u)
    (hrow : ∀ x, (∑' y, edge x y) ≤ G)
    (hsmall : 4 * (G * (δthin + δfat) / ENNReal.ofReal u) < 1)
    (hfinite : δthin + δfat ≠ ⊤)
    (hnode : TorusFirstTreesThinFatNodeBounds activity thin fat
      (ENNReal.ofReal u) δthin δfat) :
    ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      firstTreePatternSeries rgTorusPatternSupport activity edge x ≤
          (δthin + δfat) /
            (1 - 4 * (G * (δthin + δfat) / ENNReal.ofReal u)) ∧
        firstTreePatternSeries rgTorusPatternSupport activity edge x ≠ ⊤ := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  letI : Fintype (QuotientHexVertex (rgPeriodLattice T.basis)) := Fintype.ofFinite _
  have hrooted := torusFirstTrees_actualRootedActivity_le_of_thinFatNodeBounds
    activity thin fat (ENNReal.ofReal u) δthin δfat hnode
  intro x
  exact ⟨firstTreePatternSeries_bound rgTorusPatternSupport activity edge u hu G
      (δthin + δfat) hrow hrooted x,
    firstTreePatternSeries_ne_top rgTorusPatternSupport activity edge u hu G
      (δthin + δfat) hfinite hrow hrooted hsmall x⟩

/-- The rooted-majorant theorem specialized to the actual all-mode torus convolution activity.
Its only additional activity input is `TorusFirstTreesThinFatNodeBounds`, which can be filled
by the thin envelope and the entropy-patch fat estimate without changing this statement. -/
theorem torusFirstTrees_convolution_uniformRootedMajorant_of_thinFatNodeBounds
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (thin fat : RGTorusPattern T → ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (u : ℝ) (G δthin δfat : ℝ≥0∞)
    (hu : 0 < u)
    (hrow : ∀ x, (∑' y, edge x y) ≤ G)
    (hsmall : 4 * (G * (δthin + δfat) / ENNReal.ofReal u) < 1)
    (hfinite : δthin + δfat ≠ ⊤)
    (hnode : TorusFirstTreesThinFatNodeBounds
      (fun P => torusFirstTreesConvolutionPatternActivity
        D β ξ hT w y cutoff A P) thin fat (ENNReal.ofReal u) δthin δfat) :
    ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      firstTreePatternSeries rgTorusPatternSupport
        (fun P => torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P)
        edge x ≤
          (δthin + δfat) /
            (1 - 4 * (G * (δthin + δfat) / ENNReal.ofReal u)) ∧
        firstTreePatternSeries rgTorusPatternSupport
          (fun P => torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P)
          edge x ≠ ⊤ := by
  exact torusFirstTrees_uniformRootedMajorant_of_thinFatNodeBounds
    (fun P => torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P)
    thin fat edge u G δthin δfat hu hrow hsmall hfinite hnode

/-- Uniform-in-torus and uniform-in-twist version of the convolution rooted majorant. The same
rooted-kernel constants and the same thin/fat bounds are used for every admissible torus, every
boundary phase, every source assignment, and every quotient root. -/
theorem torusFirstTrees_convolution_uniformInTorusRootedMajorant_of_thinFatNodeBounds
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (cutoff : FirstIntegrationCutoff)
    (thin fat : ∀ (T : RGTorusShape), T ∈ D.tori →
      (Fin 3 → ℂ) → (RGTorusEdgeOrbit T → ℂ) → RGTorusPattern T → ℝ≥0∞)
    (edge : ∀ (T : RGTorusShape), T ∈ D.tori →
      QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (u : ℝ) (G δthin δfat : ℝ≥0∞)
    (hu : 0 < u)
    (hrow : ∀ (T : RGTorusShape) (hT : T ∈ D.tori)
      (x : QuotientHexVertex (rgPeriodLattice T.basis)),
        (∑' y, edge T hT x y) ≤ G)
    (hsmall : 4 * (G * (δthin + δfat) / ENNReal.ofReal u) < 1)
    (hfinite : δthin + δfat ≠ ⊤)
    (hnode : ∀ (T : RGTorusShape) (hT : T ∈ D.tori)
      (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ),
        TorusFirstTreesThinFatNodeBounds
          (fun P => torusFirstTreesConvolutionPatternActivity
            D β ξ hT w y cutoff A P)
          (thin T hT y A) (fat T hT y A) (ENNReal.ofReal u) δthin δfat) :
    ∀ (T : RGTorusShape) (hT : T ∈ D.tori)
      (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
      (x : QuotientHexVertex (rgPeriodLattice T.basis)),
      firstTreePatternSeries rgTorusPatternSupport
          (fun P => torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P)
          (edge T hT) x ≤
            (δthin + δfat) /
              (1 - 4 * (G * (δthin + δfat) / ENNReal.ofReal u)) ∧
        firstTreePatternSeries rgTorusPatternSupport
          (fun P => torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P)
          (edge T hT) x ≠ ⊤ := by
  intro T hT y A x
  exact torusFirstTrees_uniformRootedMajorant_of_thinFatNodeBounds
    (fun P => torusFirstTreesConvolutionPatternActivity D β ξ hT w y cutoff A P)
    (thin T hT y A) (fat T hT y A) (edge T hT)
    u G δthin δfat hu (hrow T hT) hsmall hfinite (hnode T hT y A) x

/-- Source-carrier form of the rooted majorant. The source activity itself is the positive
position-space occurrence envelope. Thin and fat rooted sums are stated directly for that
spatial activity; no Fourier coefficient norm is part of this node route (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_uniformRootedMajorant_of_spatialThinFat
    {T : RGTorusShape}
    (spatialActivity thin fat : RGTorusPattern T → ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (u : ℝ) (G δthin δfat : ℝ≥0∞)
    (hu : 0 < u)
    (hrow : ∀ x, (∑' y, edge x y) ≤ G)
    (hsmall : 4 * (G * (δthin + δfat) / ENNReal.ofReal u) < 1)
    (hfinite : δthin + δfat ≠ ⊤)
    (hspatial : TorusFirstTreesThinFatNodeBounds
      spatialActivity thin fat (ENNReal.ofReal u) δthin δfat) :
    ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      firstTreePatternSeries rgTorusPatternSupport spatialActivity edge x ≤
          (δthin + δfat) /
            (1 - 4 * (G * (δthin + δfat) / ENNReal.ofReal u)) ∧
        firstTreePatternSeries rgTorusPatternSupport spatialActivity edge x ≠ ⊤ := by
  exact torusFirstTrees_uniformRootedMajorant_of_thinFatNodeBounds
    spatialActivity thin fat edge u G δthin δfat hu hrow hsmall hfinite hspatial

/-- Once the finite torus expansion pieces converge locally and one summable function bounds
their absolute values uniformly, the whole connected expansion converges to its bulk series.
The rooted support-tree estimate supplies this majorant after the occurrence-to-support-tree
comparison is established (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_bulkLimit_tsum_of_uniformSummableMajorant
    {ι : Type} {f : ℕ → ι → ℂ} {g : ι → ℂ} {b : ι → ℝ}
    (hb : Summable b)
    (hlocal : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i)))
    (hdom : ∀ᶠ n : ℕ in atTop, ∀ i, ‖f n i‖ ≤ b i) :
    Tendsto (fun n => ∑' i, f n i) atTop (𝓝 (∑' i, g i)) := by
  exact tendsto_tsum_of_dominated_convergence hb hlocal hdom

/-! ## Torus rooted majorants

### Spatial occurrence route

Lean statement, verbatim: `torusFirstTrees_uniformRootedMajorant_of_spatialThinFat` above.

- Carrier: `spatialActivity` itself is the source-weighted position-space occurrence envelope.
- Node input: `hspatial` is the thin/fat package for that same activity, including its three
 clauses (pointwise split and the two anchored rooted sums).
- No Fourier coefficient norm comparison occurs in this route.
- Conclusion: the rooted spatial pattern series is bounded and finite at every quotient root.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].

### Auxiliary all-mode convolution route

Lean statement, verbatim: `torusFirstTrees_convolution_uniformRootedMajorant_of_thinFatNodeBounds`
above.

- The actual node activity is `torusFirstTreesConvolutionPatternActivity`, the coefficient
 1-norm of the all-character fast-convolution reduced node.
- The only thin/fat activity hypothesis is `hnode: TorusFirstTreesThinFatNodeBounds ...`.
 Its three clauses are verbatim: actual activity `≤ thin + fat`; for every quotient root, the
 thin activity times `rootedTreeExpWeight` sums to at most `δthin`; and the corresponding fat
 sum is at most `δfat`.
- The row bound `hrow`, positive spatial weight `hu`, finite total activity `hfinite`, and
 rooted-tree smallness `hsmall` are the explicit generic rooted-kernel criterion. They are
 fixed independently of the torus and twist for uniform use.
- Conclusion: uniformly at every quotient root, the full labelled connected support-tree
 series is bounded by `(δthin + δfat) / (1 - 4 * G * (δthin + δfat) / ENNReal.ofReal u)` and
 is not infinite.
- Uniform torus/twist form: `torusFirstTrees_convolution_uniformInTorusRootedMajorant_of_thinFatNodeBounds`
 quantifies over every `T ∈ D.tori`, every boundary phase `y`, every source assignment `A`, and
 every root, using the same numeric constants. Its `hnode` is the exact family of thin/fat node
 bounds, with no extra premise on an individual torus or twist.
- Connected coefficient: `torusFirstTrees_actualPatternLog_connectedExpansion` in the public
 import `TorusFirstTreesConnectedCumulants` identifies the squarefree log coefficient with the
 ordered connected cumulant. `TorusFirstTreesForestComparison` now proves the finite-torus
 occurrence-word cumulant's signed forest identity and its whole-determinant Gram–Hadamard
 majorant, `torusFirstTreesKernelWickMajorant`. This file does not identify that occurrence-level majorant
 with the support-tree series: it contains no factorization from
 multi-node forest terms to the coefficient 1-norm activities of individually convolved
 pattern nodes.
- Bulk-series passage: `torusFirstTrees_bulkLimit_tsum_of_uniformSummableMajorant` is the
 compiled dominated-convergence step. Its pointwise premise is supplied by finite-piece locality
 and `#twisted-kernels`; its summable majorant still requires the missing occurrence-to-support
 comparison just described.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-! ### Dominated convergence for the bulk series

Lean statement, verbatim:

```lean
theorem torusFirstTrees_bulkLimit_tsum_of_uniformSummableMajorant
    {ι : Type} {f : ℕ → ι → ℂ} {g : ι → ℂ} {b : ι → ℝ}
    (hb : Summable b)
    (hlocal : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i)))
    (hdom : ∀ᶠ n : ℕ in atTop, ∀ i, ‖f n i‖ ≤ b i) :
    Tendsto (fun n => ∑' i, f n i) atTop (𝓝 (∑' i, g i))
```

- Expansion labels: `ι` indexes the connected-expansion terms; `f n i` is the finite-torus
  coefficient of term `i`, and `g i` is its bulk limit.
- Locality and kernel convergence: `hlocal` gives convergence for each fixed term.
- Uniform rooted tail: `hb` is the summable majorant, and `hdom` bounds all finite-torus
  summands by it eventually.
- Conclusion: the full finite-torus series converges to the full bulk series.
- Limitation: the theorem is the Tannery step only; the occurrence-to-support comparison must
  still instantiate `b` from the torus rooted support-tree series.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end
end TiltedIsing.Impl.RG
